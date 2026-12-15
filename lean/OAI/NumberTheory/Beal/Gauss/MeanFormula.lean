module
public import OAI.NumberTheory.Beal.Gauss.Box
import OAI.NumberTheory.Beal.Gauss.Descent
import OAI.NumberTheory.Beal.Mean.Solve
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.Transcendence.Arith.Place.Product

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor Filter Topology
open scoped BigOperators

variable {A B K : Type} [Field A] [Field B] [Field K] [NumberField K]
  {H : ColdPrice A} {a : Arena A B} {i : K →+* A}

private structure Test (i : K →+* A) where
  X : Type
  [fin : Fintype X]
  L : Layout Plane X
  T : X → A
  ne : T ≠ 0
  int : ∀ x, IsIntegral ℤ (T x)
  M : (K →+* ℂ) → ℝ
  arch : Arch i T M

attribute [instance] Test.fin

private def unitTest (i : K →+* A) : Test i :=
  ⟨Unit, Layout.atom 0 _, fun _ => 1, fun h => one_ne_zero (congrFun h ()),
    fun _ => isIntegral_one, fun _ => 0, fun _ => by simp⟩

private def Test.prod (r q : Test i) : Test i :=
  ⟨_, r.L.prod q.L, tmul r.T q.T, tmul_ne_zero r.ne q.ne, fun _ => (r.int _).mul (q.int _),
    r.M + q.M, fun σ => by
      simp only [tmul,map_mul,norm_mul,Fintype.sum_prod_type, ← Finset.mul_sum,
        ← Finset.sum_mul,Pi.add_apply,Real.exp_add]
      exact mul_le_mul (r.arch _) (q.arch _) (by positivity) (Real.exp_pos _).le⟩

namespace Box

section
omit [NumberField K]

private def loss (b : Box H a) (r : Test i) (s : b.Ω) : ℝ :=
  H.real r.L r.T - (b.lab s).price.real r.L (a.emb ∘ r.T)

private theorem nonneg (b : Box H a) (r : Test i) (s : b.Ω) : 0 ≤ b.loss r s :=
  sub_nonneg.mpr (b.upper s r.L r.int)

private theorem continuous_loss (b : Box H a) (r : Test i) : Continuous (b.loss r) :=
  continuous_const.sub (b.continuous_price _ _)

private theorem loss_prod (b : Box H a) (r q : Test i) (s : b.Ω) :
    b.loss (r.prod q) s = b.loss r s + b.loss q s := by
  have ne (r : Test i) : a.emb ∘ r.T ≠ 0 := by simpa [funext_iff] using r.ne
  simp only [loss, Test.prod]
  rw [show a.emb ∘ tmul r.T q.T = tmul (a.emb ∘ r.T) (a.emb ∘ q.T)
      from funext fun _ => map_mul _ _ _,
    H.real_tmul _ _ r.ne q.ne, (b.lab s).price.real_tmul _ _ (ne r) (ne q)]
  ring

end

private def Base (b : Box H a) (i : K →+* A) (v : FinPlace K) (t : ℝ) :=
  ∀ (s : b.Ω) (x : K), (b.lab s).av (a.emb (i x)) = v.abv x ^ t

private theorem slice {b : Box H a} {v t} (h : b.Covers i v t) :
    ∃ b' : Box H a, b'.Covers i v t ∧ b'.Base i v t := by
  let S := {s : b.Ω | ∀ x, (b.lab s).av (a.emb (i x)) = v.abv x ^ t}
  have : CompactSpace S := by
    apply isCompact_iff_compactSpace.mp
    apply IsClosed.isCompact
    unfold S
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (b.continuous_av _) continuous_const
  refine ⟨⟨S,b.lab ∘ Subtype.val, fun s => b.good _, fun s => b.upper _,
    fun _ => (b.continuous_av _).comp continuous_subtype_val,
    fun _ _ => (b.continuous_price _ _).comp continuous_subtype_val⟩, ?_, fun s => s.property⟩
  intro p
  obtain ⟨s,ha,hq⟩ := h p
  exact ⟨⟨s,fun x => (ha (i x)).trans (p.av_map x)⟩,ha,hq⟩

end Box

private def charge (t : ℝ) (b : FinPlace K → Box H a) (r : Test i)
    (V : Finset (FinPlace K)) (s : ∀ v, (b v).Ω) :=
  t * (𝔼 σ, r.M σ) - ∑ v ∈ V, v.place.weight * (b v).loss r (s v)

private theorem charge_mono (t : ℝ) (b : FinPlace K → Box H a) (r : Test i)
    {V W : Finset (FinPlace K)} (h : V ⊆ W) (s : ∀ v, (b v).Ω) :
    charge t b r W s ≤ charge t b r V s :=
  sub_le_sub le_rfl (Finset.sum_le_sum_of_subset_of_nonneg h
    fun v _ _ => mul_nonneg v.place.weight_pos.le ((b v).nonneg _ _))

private theorem charge_prod (t : ℝ) (b : FinPlace K → Box H a) (r q : Test i)
    (V : Finset (FinPlace K)) (s : ∀ v, (b v).Ω) :
    charge t b (r.prod q) V s = charge t b r V s + charge t b q V s := by
  simp only [charge, Box.loss_prod, show (r.prod q).M = r.M + q.M from rfl,
    Pi.add_apply, Finset.expect_add_distrib, mul_add, Finset.sum_add_distrib]
  ring

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

private theorem charge_witness (pf : H.ProductFormula)
    {t} (ht : 0 < t) (b : FinPlace K → Box H a) (hb : ∀ v, (b v).Covers i v t)
    (r : Test i) (V : Finset (FinPlace K)) :
    ∃ s, 0 ≤ charge t b r V s := by
  obtain ⟨p,h⟩ := descend pf i r.L r.ne r.int r.arch V ht
  choose s _ hs using fun v => hb v (p v)
  exact ⟨s,sub_nonneg.mpr (by simpa only [Box.loss, hs])⟩

private def PFMean (i : K →+* A) (t : ℝ) (b : FinPlace K → Box H a)
    (M : ∀ v, Mean (b v).Ω) : Prop :=
  ∀ (r : Test i) (V : Finset (FinPlace K)),
    ∑ v ∈ V, v.place.weight * M v ((b v).loss r) ≤ t * 𝔼 σ, r.M σ

private theorem pf_mean (pf : H.ProductFormula)
    {t} (ht : 0 < t) (b : FinPlace K → Box H a) (hb : ∀ v, (b v).Covers i v t) :
    ∃ M : ∀ v, Mean (b v).Ω, (∀ v, (M v).Regular) ∧ PFMean i t b M := by
  classical
  let S := {f | ∃ (r : Test i) (V : Finset (FinPlace K)), f = charge t b r V}
  have hz : 0 ∈ S := ⟨unitTest i,∅,funext fun s => by simp [charge,unitTest]⟩
  have ha : ∀ f ∈ S, ∀ g ∈ S, ∃ h ∈ S, ∀ s, h s ≤ f s + g s := by
    rintro _ ⟨r,V,rfl⟩ _ ⟨q,W,rfl⟩
    exact ⟨_,⟨r.prod q,V ∪ W,rfl⟩,fun s => (charge_prod ..).le.trans
      (add_le_add (charge_mono _ _ _ Finset.subset_union_left _)
        (charge_mono _ _ _ Finset.subset_union_right _))⟩
  have hw : ∀ f ∈ S, ∀ ε : ℝ, 0 < ε → ∃ s, 0 ≤ f s + ε := by
    rintro _ ⟨r,V,rfl⟩ ε hε
    exact (charge_witness pf ht b hb r V).imp fun _ h => add_nonneg h hε.le
  have hc : ∀ f ∈ S, Mean.Bdd f := by
    rintro _ ⟨r,V,rfl⟩
    exact Mean.bdd_of_continuous (continuous_const.sub
      (continuous_finsetSum _ (fun v _ => continuous_const.mul
        (((b v).continuous_loss _).comp (continuous_apply _)))))
  obtain ⟨n,hn⟩ := Mean.solve S hz ha hw hc
  choose M hr eq using fun v => (n.map (fun s => s v)).exists_regular
  refine ⟨M,hr,fun r V => ?_⟩
  have h := hn _ ⟨r,V,rfl⟩
  unfold charge at h
  rw [n.sub, n.const, n.sum V (fun v s => v.place.weight * (b v).loss r (s v)),
    sub_nonneg] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) h
  rw [eq v _ ((b v).continuous_loss _), n.mul]
  rfl

variable [IsAlgClosed A]

private theorem thermal (pf : H.ProductFormula) (he : Extending a)
    (i : K →+* A) (t : ℝ) :
    ∃ b : FinPlace K → Box H a, ∃ M : ∀ v, Mean (b v).Ω, (∀ v, (M v).Regular) ∧
      (0 < t → (∀ v, (b v).Base i v t) ∧ PFMean i t b M) := by
  obtain ⟨u,hu,eq⟩ : ∃ u : ℝ, 0 < u ∧ (0 < t → t = u) := by
    by_cases h : 0 < t
    · exact ⟨t,h,fun _ => rfl⟩
    exact ⟨1,zero_lt_one,fun ht => (h ht).elim⟩
  choose b₀ hb₀ using fun v => exists_box he H i v u
  choose b hb base using fun v => Box.slice (hb₀ v u hu le_rfl)
  obtain ⟨M,hr,hm⟩ := pf_mean pf hu b hb
  exact ⟨b,M,hr,fun ht => by rw [eq ht]; exact ⟨base,hm⟩⟩

private def Exact (H : ColdPrice A) (a : Arena A B) (p : PriceAt B) :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → A},
    (∀ x, IsIntegral ℤ (T x)) → p.price.real L (a.emb ∘ T) = H.real L T

private theorem cold (pf : H.ProductFormula) (he : Extending a) (i : K →+* A) :
    ∃ p : PriceAt B, Good a p ∧ Exact H a p := by
  obtain ⟨v⟩ : Nonempty (FinPlace K) := by
    obtain ⟨(_ | v),h⟩ := Place.base_surjective (K := K) (some ⟨2,Nat.prime_two⟩)
    · cases h
    exact ⟨v⟩
  choose b hb using fun v => exists_box he H i v 1
  let S (r : Test i) := {s | (b v).loss r s ≤ 0}
  have dir : Directed (· ⊇ ·) S := by
    intro r q
    have h (s) (hs : s ∈ S (r.prod q)) : s ∈ S r ∧ s ∈ S q := by
      simp only [S,Set.mem_ofPred_eq,Box.loss_prod] at hs ⊢
      constructor <;> linarith only [hs,(b v).nonneg r s,(b v).nonneg q s]
    exact ⟨r.prod q,fun s hs => (h s hs).1,fun s hs => (h s hs).2⟩
  have ne (r) : (S r).Nonempty := by
    have small {t : ℝ} (ht : 0 < t) (hle : t ≤ 1) :
        ∃ s, v.place.weight * (b v).loss r s ≤ t * 𝔼 σ, r.M σ := by
      obtain ⟨s,hs⟩ := charge_witness pf ht b (fun u => hb u _ ht hle) r {v}
      exact ⟨s v, by simpa [charge] using hs⟩
    have : Nonempty (b v).Ω := (small zero_lt_one le_rfl).nonempty
    obtain ⟨s,-,hs⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      ((b v).continuous_loss r).continuousOn
    refine ⟨s, nonpos_of_mul_nonpos_right ?_ v.place.weight_pos⟩
    have lim : Tendsto (fun t : ℝ => t * 𝔼 σ, r.M σ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id'.mpr (show (𝓝[>] (0:ℝ)) ≤ _ from nhdsWithin_le_nhds)).mul_const (𝔼 σ, r.M σ)
    apply ge_of_tendsto lim
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    obtain ⟨x,hx⟩ := small ht.1 ht.2
    exact (mul_le_mul_of_nonneg_left (hs (Set.mem_univ x)) v.place.weight_pos.le).trans hx
  have cl (r) : IsClosed (S r) := isClosed_le ((b v).continuous_loss _) continuous_const
  let : Nonempty (Test i) := ⟨unitTest i⟩
  obtain ⟨s,hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S dir ne (fun r => (cl r).isCompact) cl
  refine ⟨_,(b v).good s, ?_⟩
  intro X _ L T hi
  rcases eq_or_ne T 0 with rfl | hn
  · rw [show a.emb ∘ (0 : X → A) = 0 from funext (fun _ => map_zero _)]
    simp
  let := Fintype.ofFinite X
  obtain ⟨M,h⟩ := exists_arch i T
  exact le_antisymm ((b v).upper _ _ hi)
    (sub_nonpos.mp (Set.mem_iInter.mp hs ⟨X,L,T,hn,hi,M,h⟩))

omit [IsAlgClosed A] in
private theorem Exact.av {p : PriceAt B} (eq : Exact H a p) (x : A) :
    p.av (a.emb x) = trivAV A x := by
  have one (x : A) (hn : x ≠ 0) (hi : IsIntegral ℤ x) : p.av (a.emb x) = 1 := by
    let L : Layout Plane Unit := .atom 0 _
    have he : logBot (p.av (a.emb x)) = logBot (trivAV A x) := by
      rw [← p.price.val_const L, ← H.val_const L, p.price.val_eq_real _
          (fun e => ((map_ne_zero a.emb).mpr hn) (congrFun e ())),
          H.val_eq_real _ (fun e => hn (congrFun e ()))]
      exact congrArg _ (eq L (fun _ => hi))
    simpa [expBot_logBot (p.av.nonneg _), trivAV_eq_one hn] using congrArg expBot he
  rcases eq_or_ne x 0 with rfl | hn
  · simp
  obtain ⟨d,hd,hi⟩ := denominator x
  have nd : (d : A) ≠ 0 := by exact_mod_cast hd
  have e := one _ (mul_ne_zero nd hn) hi
  rw [map_mul,map_mul,one d nd (isIntegral_intCast _),one_mul] at e
  exact e.trans (trivAV_eq_one hn).symm

public theorem core_of_prices [CharZero B] (pf : H.ProductFormula) (he : Extending a) (i : K →+* A) :
    ∃ S : System i, Core S := by
  obtain ⟨p,hp,eq⟩ := cold pf he i
  choose b M hr hm using thermal pf he i
  let S : System i := {
    B := B
    arena := a
    cold := p
    Ω := fun v t => (b t v).Ω
    lab := fun {v t} => (b t v).lab
    mean := fun v t => M t v
    cold_emb := eq.av
    av_base := fun ht => (hm _ ht).1 _
    generic_cold := hp.generic
    generic_lab := fun {v t} s => ((b t v).good s).generic
  }
  refine ⟨S,hp,fun {v t} => (b t v).good, ?_, ?_, ?_, ?_⟩
  · intro v t s X _ L T hT
    exact ((b t v).upper s L hT).trans (eq L hT).ge
  · intro X _ L T hT g hg
    change (p.scale hg).price.real L (a.emb ∘ T) = p.price.real _ _
    rw [PriceAt.scale_real, eq _ hT, eq _ hT]
    rcases eq_or_ne T 0 with rfl | hn
    · simp
    have h := H.hom L T hg
    rw [H.val_eq_real _ hn,H.val_eq_real _ hn, scaleBot_coe,WithBot.coe_eq_coe] at h
    rw [h, inv_mul_cancel_left₀ hg.ne']
  · intro v t
    exact ⟨(b t v).top, (b t v).compact, hr t v, (b t v).continuous_price⟩
  · intro X _ L T hn hi m h V t ht
    change ∑ v ∈ V, v.place.weight * M t v (fun s =>
        p.price.real L (a.emb ∘ T) - ((b t v).lab s).price.real L (a.emb ∘ T)) ≤ _
    rw [eq _ hi]
    exact (hm _ ht).2 ⟨X,L,T,hn,hi,m,h⟩ V

end OAI.NumberTheory.Beal.Gauss
