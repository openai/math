module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Build.Desk.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Build.Perron
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.GlobalDefs
public import Mathlib.Algebra.BigOperators.Expect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree

/-! Product inequality for nonzero integral tensors over a number field,
and stationary-state version. Dyadic average replaced by single best-price
G in compact set of dyadic prices. The tests are additive on tensor products, and each
has nonnegative supremum. Separating their convex cone from the strictly
negative functions gives a state with nonnegative means for all the
tests. It can be chosen invariant under translations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.H BSD.Flat BSD.Flat.Envelope _root_.Filter Filter Topology
open scoped BigOperators

namespace BSD.Ad.Build

variable {E K : Type} [Field K] [NumberField K] [Places K]

section
-- Adapt Height: only need allowance on support.
open Height
variable {F : TF E K} {c r : ℝ} (h : F.Triv)

private lemma split (v : FPlace K) (hr : 0 < r) {b : Box E} {x : b.I → K} {d : ℝ}
    (hc : ∀ x y, F (b.tensor (x+y)) ≤ max (F (b.tensor x)) (F (b.tensor y)) + c)
    (w : (base h (placeVal v r hr)).Tree c b x d) (a : ℝ) :
    F.HasSplit v (b.tensor x) (d-r*a) a := by
  induction w with
  | @leaf x d hw =>
    obtain ⟨q,hq,hx⟩ := hw
    rcases le_total (r*a) q with e|e
    · exact ⟨x,0,(add_zero x).symm,hq.trans (WithBot.coe_le_coe.mpr (by linarith)),
        fun i => by simp [(Real.exp_pos _).le]⟩
    · refine ⟨0,x,(zero_add x).symm,?_,fun i => ?_⟩
      · have hz : ¬ (b.tensor (0 : b.I → K)).NZ := not_not.mpr rfl
        exact ((F.eq_bot_iff _).mpr hz).trans_le bot_le
      · exact (absScaled_le _ _ hr _ _).mp
          ((hx i).trans (WithBot.coe_le_coe.mpr e))
  | mono _ e ih => exact ih.mono (by linarith)
  | @add x y d _ _ ix iy =>
    obtain ⟨p,m,hx,hp,hm⟩ := ix
    obtain ⟨q,n,hy,hq,hn⟩ := iy
    rw [add_sub_right_comm]
    exact ⟨p+q,m+n,(congrArg₂ (·+·) hx hy).trans (add_add_add_comm ..),(hc ..).trans (add_le_add (max_le hp hq) le_rfl),
      fun i => (v.isNonarchimedean_abs ..).trans (max_le (hm i) (hn i))⟩


include h

private lemma finite (hr : 0 < r) (v : FPlace K) {t : Ten E K} (ht : t.NZ) :
    ∃ G, Local F v hr G ∧ ∀ g b, G.real t < g + r*b →
      ∀ᶠ n : ℕ in atTop, F.HasSplit v (t^n) (n*g) (n*b) := by
  obtain ⟨q,hq⟩ := F.add_bound t.support
  let R := (base h (placeVal v r hr)).rate (max q 0) (le_max_right ..)
  obtain ⟨G,hG,hb,hw⟩ := R.minorant t
  refine ⟨G,⟨hG,fun u hu => ?_⟩,fun g b low => ?_⟩
  · apply real_le_iff.mpr
    apply (hb u).trans
    exact Rate.le_wb fun _ e => R.price_le
      (.leaf ⟨0,by simpa using e.le,fun i => (placeVal_nonpos _ hr _).mpr (hu i)⟩)
  · have he : G t < ↑(g + r*b) := by
      rw [← G.coe_real ht,WithBot.coe_lt_coe]; exact low
    filter_upwards [hw _ he] with n hn
    refine (split h v hr ?_ hn _).mono (le_of_eq (by ring))
    exact fun x y => (hq _ (t.on_support.pow n) x y).trans
      (add_le_add le_rfl (WithBot.coe_le_coe.mpr (le_max_left ..)))
end

/-- Dyadic weights. -/
structure Pool (K : Type) [Field K] [NumberField K] [Places K] where
  spots : Finset (FPlace K)
  norm : ∀ v ∈ spots, v.abs 2 = 2⁻¹
  mass : ∑ v ∈ spots, wf v = 1

-- As in Packet.Stack
instance : Nonempty (Pool K) := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  refine ⟨Finset.univ.map (Function.Embedding.subtype (fun v => v.below ℚ = ratPlace p)),?_,?_⟩
  · intro v hv
    have pv : v.p = p := by
      obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hv
      change w.1.p = p
      rw [← w.1.p_below ℚ,w.2]
      rfl
    simpa [pv,p] using v.abs_p
  · rw [Finset.sum_map]
    change ∑ v : {v : FPlace K // v.below ℚ = ratPlace p},
      (v.1.localDegree : ℝ) / Module.finrank ℚ K = 1
    rw [← Finset.sum_div,← Nat.cast_sum,FPlace.sum_localDegree,FPlace.localDegree_rat,one_mul]
    exact div_self (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')

open NumberField

def residence (σ : K →+* ℂ) : IPlace K :=
  IPlace.equivInfinite.symm (InfinitePlace.mk σ)

lemma card_residence [DecidableEq (IPlace K)] (v : IPlace K) :
    Finset.card {σ | residence σ = v} = v.localDegree := by
  classical
  rw [v.localDegree_eq_mult,← InfinitePlace.card_filter_mk_eq]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ => Equiv.symm_apply_eq _)

lemma arch_expect (f : IPlace K → ℝ) : arch f = 𝔼 σ, f (residence σ) := by
  classical
  let := Fintype.ofFinite (IPlace K)
  rw [arch_eq,Fintype.expect_eq_sum_div_card,Embeddings.card,
    ← Finset.sum_fiberwise',Finset.sum_div]
  exact Finset.sum_congr rfl (fun v _ => by
    rw [Finset.sum_const,card_residence v,nsmul_eq_mul,wi,div_mul_eq_mul_div])

lemma arch_l2 (σ : K →+* ℂ) {I : Type} [Finite I] (x : I → K) :
    archNorm (residence σ) x = l2 (σ ∘ x) := by
  have e : (residence σ).toInfinite = InfinitePlace.mk σ :=
    IPlace.equivInfinite.apply_symm_apply _
  let := Fintype.ofFinite I
  simp only [archNorm_eq,IPlace.abs_apply,IPlace.norm_eq,e]
  rw [← Real.sqrt_sq (l2_nonneg _), l2_sq]
  rfl

private theorem bound (pool : Pool K)
    {F : TF E K} (global : F.GlobalCondition)
    {t : Ten E K} (ht : Test t) {lam} (hl : 0 < lam)
    (q : ℝ) (p : (K →+* ℂ) → ℝ)
    (fin : ∀ v ∈ pool.spots, ∀ g b, q < g + lam*b →
      ∀ᶠ n : ℕ in atTop, F.HasSplit v (t^n) (n*g) (n*b))
    (inf : ∀ σ g b, p σ < g + lam*b →
      ∀ᶠ n : ℕ in atTop, F.HasSplitArch (residence σ) (t^n) (n*g) (n*b)) :
    2 * F.real t ≤ (𝔼 σ, p σ) + q := by
  classical
  refine le_of_forall_pos_le_add (fun ε he => ?_)
  let δ := ε/4
  let g := F.real t - δ
  let r z := (g-δ-z)/lam
  have hd : 0 < δ := by positivity
  have low z : z < g + lam*(-r z) := by
    rw [mul_neg,mul_div_cancel₀ _ hl.ne']
    linarith only [hd]
  choose s hs best using fun v : IPlace K =>
    Finset.exists_min_image {σ | residence σ = v} p
      (by rw [← Finset.card_pos,card_residence v]; exact v.localDegree_pos)
  have bnd (v) := inf (s v) g _ (low _)
  have h : r q + arch (fun v => r (p (s v))) ≤ 0 := by
    have := global t ht.nz ht.basic pool.spots (fun _ => r q) (fun v => r (p (s v))) δ hd
    rw [← Finset.sum_mul, pool.mass, one_mul] at this
    refine this (fun N => ?_)
    obtain ⟨n,hn,f,i⟩ := ((eventually_ge_atTop N).and
      ((eventually_all.mpr (fun v : pool.spots => fin v v.2 g _ (low q))).and
        (eventually_all.mpr bnd))).exists
    simp only [← mul_neg]
    refine ⟨n,hn, fun v hv => f ⟨v,hv⟩,fun v => ?_⟩
    specialize i v
    rwa [(Finset.mem_filter.mp (hs v)).2] at i
  rw [arch_expect] at h
  have e : r (𝔼 σ, p σ) = 𝔼 σ, r (p σ) := by
    unfold r
    rw [← Finset.expect_div,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  have l : r q + r (𝔼 σ, p σ) ≤ 0 := by
    rw [e]
    refine le_trans (add_le_add le_rfl (Finset.expect_le_expect (fun σ _ => ?_))) h
    exact div_le_div_of_nonneg_right
      (sub_le_sub le_rfl (best (residence σ) σ (by simp))) hl.le
  unfold r g δ at l
  rw [← add_div, div_le_iff₀ hl] at l
  linarith only [l]

section Iso
variable [PseudoMetricSpace E] {lam : ℝ} {f : E → E}

def pull (P : Price E lam) (hf : Isometry f) : Price E lam where
  pos := P.pos
  toFun t := P (t.push f)
  ne_bot_iff _ := P.ne_bot_iff _
  scalar := by simp
  mul := by simp
  kraus k h x := P.kraus (fun i => (k i).push f) h x
  add_bound s := by
    classical
    obtain ⟨C,h⟩ := P.add_bound (s.image f)
    exact ⟨C,fun b hb => h (b.push f)
      (Format.On.map hb fun _ hx => Finset.mem_image_of_mem f hx)⟩
  teleport a ha hx hy x := by
    have i := hx.map f; have j := hy.map f
    rw [Format.map_legs] at i j
    simpa only [hf.dist_eq] using! P.teleport a ha i j x

end Iso

omit [Field K] [NumberField K] [Places K] in
lemma choi_push (c b : Box E) (M : Matrix c.I b.I K) (f : E → E) :
    (Ten.choi c b M).push f = Ten.choi (c.push f) (b.push f) M :=
  Ten.of_fmt_eq (Format.map_prod f) _

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Triangle reference half-perimeter. -/
def semi (x y z : E) := (dist x y + dist y z + dist z x) / 2

structure Anchor (E K : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Field K] [NumberField K] [Places K] where
  H : TF E K
  triv : H.Triv
  real : H.Realizes
  shift z : H.Invariant (· + z)
  tri (s : Finset E) (x y z : E) (sub : (s : Set E) ⊆ convexHull ℝ {x,y,z}) :
    H.width s ≤ semi x y z
  global : H.GlobalCondition
  dense (σ : K →+* ℂ) : DenseRange σ

lemma Anchor.move (d : Anchor E K) (z : E) (t) :
    d.H.real (t.push (· + z)) = d.H.real t := by rw [TF.real,d.shift z]; rfl

structure Docket (E K : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Field K] [NumberField K] [Places K] extends Anchor E K where
  lam : ℝ
  pos : 0 < lam
  pool : Pool K

namespace Docket
variable (d : Docket E K)

abbrev Arch (σ : K →+* ℂ) := {P : Price E d.lam // P.Inherits d.H σ}
abbrev Dyad := {G : TF E K // ∃ v ∈ d.pool.spots, Local d.H v d.pos G}
abbrev X := ((σ : K →+* ℂ) → d.Arch σ) × d.Dyad

instance (σ : K →+* ℂ) : CompactSpace (d.Arch σ) :=
  isCompact_iff_compactSpace.mp (IsClosed.isCompact (by
    change IsClosed {P : Price E d.lam | P.Inherits d.H σ}
    simp only [Price.Inherits,_root_.Set.ofPred_forall]
    repeat' apply isClosed_iInter; intro
    exact isClosed_le (Price.continuous_apply _)
      (((Price.continuous_apply _).add continuous_const).add continuous_const)))

instance : CompactSpace d.Dyad := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact {G | ∃ v ∈ (d.pool.spots : Set _), Local d.H v d.pos G}
  simp only [← exists_prop,_root_.Set.ofPred_exists]
  apply d.pool.spots.finite_toSet.isCompact_biUnion
  intro v _
  refine TF.isCompact_of_bdd ?_
    (fun x => ⟨placeVal v d.lam d.pos x,fun G h => by rw [h.logVal]⟩)
    (fun x y => ⟨_,fun _ h => h.dist x y⟩)
  have e (G) : Local d.H v d.pos G ↔ G.logVal = placeVal v d.lam d.pos ∧
      ∀ t : Ten E K, t.BasicAt v → G.real t ≤ d.H.real t :=
    ⟨fun h => ⟨h.logVal,h.le⟩,fun h => ⟨h.1,h.2⟩⟩
  simp only [e,_root_.Set.ofPred_and,_root_.Set.ofPred_forall]
  exact (isClosed_eq TF.continuous_logVal continuous_const).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (TF.continuous_real _) continuous_const)

def pullArch (z : E) {σ} (P : d.Arch σ) : d.Arch σ :=
  ⟨pull P.val (isometry_add_right z), by
    intro c b _ M x
    let f := (· + z)
    let : Fintype (b.push f).I := inferInstanceAs (Fintype b.I)
    have := P.property (c.push f) (b.push f) M x
    rw [← choi_push,d.shift z] at this
    exact this⟩

def pullDyad (z : E) (G : d.Dyad) : d.Dyad :=
  ⟨G.val.pull (· + z), by
    obtain ⟨v,hv,h⟩ := G.property
    have := h.pull (· + z)
    rw [show d.H.pull (· + z) = d.H by ext t; exact d.shift z t] at this
    exact ⟨v,hv,this⟩⟩

def slide (z : E) : C(d.X, d.X) where
  toFun x := (fun σ => d.pullArch z (x.1 σ), d.pullDyad z x.2)
  continuous_toFun := by
    refine Continuous.prodMk (continuous_pi fun σ => ?_) ?_
    · apply continuous_induced_rng.mpr
      rw [Price.continuous_iff]
      intro t
      exact (Price.continuous_apply (t.push (·+z))).comp
        (continuous_subtype_val.comp ((continuous_apply σ).comp continuous_fst))
    · apply continuous_induced_rng.mpr
      exact (TF.continuous_pull (·+z)).comp (continuous_subtype_val.comp continuous_snd)

lemma slide_comm (z w) (x : d.X) :
    d.slide z (d.slide w x) = d.slide w (d.slide z x) := by
  have e {K} (t : Ten E K) :
      (t.push (·+z)).push (·+w) = (t.push (·+w)).push (·+z) := by
    simp [add_right_comm _ z w]
  refine Prod.ext (funext fun σ => Subtype.ext (Price.ext fun t =>
    congrArg (x.1 σ).val (e t))) ?_
  ext t; exact congrArg x.2.val (e t)

def infEval (σ : K →+* ℂ) (t : Ten E ℂ) : C(d.X,ℝ) where
  toFun x := (x.1 σ).val.real t
  continuous_toFun := (Price.continuous_real t).comp
    (continuous_subtype_val.comp ((continuous_apply σ).comp continuous_fst))

def archEval (t : Ten E K) : C(d.X,ℝ) where
  toFun x := 𝔼 σ, d.infEval σ (t.mapCoeff σ) x
  continuous_toFun := by
    simp only [Fintype.expect_eq_sum_div_card]; fun_prop

def dyadEval (t : Ten E K) : C(d.X,ℝ) where
  toFun x := x.2.val.real t
  continuous_toFun := (TF.continuous_real t).comp
    (continuous_subtype_val.comp continuous_snd)

theorem archEval_mul {t u : Ten E K} (ht : t.NZ) (hu : u.NZ) :
    d.archEval (t*u) = d.archEval t + d.archEval u := by
  ext x
  simp only [archEval, infEval, ContinuousMap.coe_mk,ContinuousMap.add_apply,Ten.mapCoeff_mul]
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_congr rfl (fun _ _ => Price.real_mul _ (by simp [ht]) (by simp [hu]))

theorem dyadEval_mul {t u : Ten E K} (ht : t.NZ) (hu : u.NZ) :
    d.dyadEval (t*u) = d.dyadEval t + d.dyadEval u :=
  ContinuousMap.ext fun x => x.2.val.real_mul ht hu

lemma feasible {t : Ten E K} (ht : Test t) :
    ∃ x, 2 * d.H.real t ≤ d.archEval t x + d.dyadEval t x := by
  choose P hP hp using fun σ => Desk.infinity d.pos d.triv d.real (d.dense σ) ht.nz
  choose G hG hg using fun v => finite d.triv d.pos v ht.nz
  have ne : d.pool.spots.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro e; simpa [e] using d.pool.mass)
  obtain ⟨v,hv,best⟩ := Finset.exists_max_image _ (fun v => (G v).real t) ne
  let x : d.X := (fun σ => ⟨P σ,hP σ⟩, ⟨G v,v,hv,hG v⟩)
  refine ⟨x,bound d.pool d.global ht d.pos ((G v).real t)
    (fun σ => (P σ).real (t.mapCoeff σ)) ?_ ?_⟩
  · exact fun w hw g b low => hg w g b ((best w hw).trans_lt low)
  intro σ g b low
  simpa only [TF.HasSplitArch,arch_l2] using hp σ g b low

def surplus (t : Ten E K) : C(d.X,ℝ) :=
  d.archEval t + d.dyadEval t - ContinuousMap.const _ (2 * d.H.real t)

lemma exists_mean :
    ∃ m, State m ∧ (∀ z f, m (f.comp (d.slide z)) = m f) ∧
      ∀ t : Ten E K, Test t → 2 * d.H.real t ≤ m (d.archEval t) + m (d.dyadEval t) := by
  let S := insert 0 (d.surplus '' {t | Test t})
  refine Exists.elim (State.stationary d.slide S (.inl rfl) ?_ ?_ ?_ d.slide_comm) ?_
  rotate_left 3
  · rintro m ⟨h,p,inv⟩
    refine ⟨m,h,inv,fun t ht => ?_⟩
    have := p _ (.inr ⟨_,ht,rfl⟩)
    rwa [surplus,h.sub,h.add,h.const,sub_nonneg] at this
  · intro f hf g hg
    rcases hf with rfl|⟨t,ht : Test _,rfl⟩
    · rwa [zero_add]
    rcases hg with rfl|⟨u,hu : Test _,rfl⟩
    · rw [add_zero]; exact .inr ⟨_,ht,rfl⟩
    refine .inr ⟨_,ht.mul hu,?_⟩
    rw [surplus,d.archEval_mul ht.nz hu.nz,d.dyadEval_mul ht.nz hu.nz,
      d.H.real_mul ht.nz hu.nz,surplus,surplus]
    ext
    simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.const_apply]
    ring
  · rintro f (rfl|⟨t,ht,rfl⟩)
    · exact ⟨(d.feasible .one).choose,le_rfl⟩
    obtain ⟨x,hx⟩ := d.feasible ht
    exact ⟨x, sub_nonneg.mpr hx⟩
  · rintro z f (rfl|⟨t,ht : Test _,rfl⟩)
    · exact .inl rfl
    refine .inr ⟨_,ht.push (·+z),?_⟩
    rw [surplus,d.toAnchor.move]
    rfl

def mean := d.exists_mean.choose

lemma state : State d.mean := d.exists_mean.choose_spec.1

lemma invariant (z f) : d.mean (f.comp (d.slide z)) = d.mean f :=
  d.exists_mean.choose_spec.2.1 ..

def atMean (σ : K →+* ℂ) (t : Ten E ℂ) := d.mean (d.infEval σ t)
def A (t : Ten E K) := d.mean (d.archEval t)
def D (t : Ten E K) := d.mean (d.dyadEval t)

lemma A_exp (t) : d.A t = 𝔼 σ, d.atMean σ (t.mapCoeff σ) := by
  let f σ := d.infEval σ (t.mapCoeff σ)
  let n : ℝ := Fintype.card (K →+* ℂ)
  have e : d.archEval t = n⁻¹ • ∑ σ, f σ := by
    ext
    simp only [archEval,ContinuousMap.coe_mk,Fintype.expect_eq_sum_div_card,
      ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_eq_mul,div_eq_inv_mul]
    rfl
  rw [A,e,d.state.smul,d.state.sum,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]; rfl

lemma product {t} (h : Test t) : 2*d.H.real t ≤ d.A t + d.D t :=
  d.exists_mean.choose_spec.2.2 t h

lemma A_mul {t u : Ten E K} (ht : t.NZ) (hu : u.NZ) :
    d.A (t*u) = d.A t + d.A u := by rw [A,d.archEval_mul ht hu,d.state.add]; rfl

lemma D_mul {t u : Ten E K} (ht : t.NZ) (hu : u.NZ) :
    d.D (t*u) = d.D t + d.D u := by rw [D,d.dyadEval_mul ht hu,d.state.add]; rfl

lemma A_move (z : E) (t) : d.A (t.push (· + z)) = d.A t :=
  d.invariant z (d.archEval t)
lemma D_move (z : E) (t) : d.D (t.push (· + z)) = d.D t :=
  d.invariant z (d.dyadEval t)
lemma at_move (σ : K →+* ℂ) (z : E) (t) :
    d.atMean σ (t.push (· + z)) = d.atMean σ t :=
  d.invariant z (d.infEval σ t)

lemma at_le (σ : K →+* ℂ) (t : Ten E K) :
    d.atMean σ (t.mapCoeff σ) ≤ d.H.real t + d.lam * Real.log (t.mapCoeff σ).frob :=
  d.state.le_const fun x => (x.1 σ).property.real_le t

lemma D_le {t} (h : Test t) : d.D t ≤ d.H.real t := by
  refine d.state.le_const fun x => ?_
  obtain ⟨_,_,hv⟩ := x.2.property
  exact hv.le t (h.basic _)

lemma A_le_add {t u c} (h : ∀ (σ : K →+* ℂ) (P : d.Arch σ),
    P.val.real (t.mapCoeff σ) ≤ P.val.real (u.mapCoeff σ) + c) :
    d.A t ≤ d.A u + c := by
  rw [d.A_exp,d.A_exp, ← Finset.expect_const
    (Finset.univ_nonempty (α := K →+* ℂ)) c, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect (fun σ _ => ?_)
  rw [atMean,atMean,← d.state.const c,← d.state.add]
  exact d.state.mono fun x => h σ (x.1 σ)

lemma D_le_add {t u c} (h : ∀ G : d.Dyad, G.val.real t ≤ G.val.real u + c) :
    d.D t ≤ d.D u + c := by
  rw [D,D,← d.state.const c,← d.state.add]
  exact d.state.mono fun x => h x.2

end Docket
end BSD.Ad.Build

end OAI.NumberTheory.BirchSwinnertonDyer
