module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Rate
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Expand
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Lists

/-!
# A criterion for the arithmetical estimates

One approval per place. Each carries a shelf (finite set of already
priced tensors). At each power n we have a polynomial size list such
that each term is supplied by a basket of n shelf items. Their total
price plus the temperature-weighted log-mass of the term may not exceed
n times the approval budget.

This leads to a list in the parent by refinement at negligible cost.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (Obj)
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open scoped Classical

variable {K S : Type} [Field K] [MetricSpace S] [Zero S] [SMul ℝ S]
variable {P : Parent S K}
variable {X : Type} [Finite X]

@[expose] public section

structure Shelf (S K : Type) [MetricSpace S] [Zero S] [SMul ℝ S] [Field K] where
  I : Type
  [fintype : Fintype I]
  item : I → Obj K (Pages S)
  price : I → ℝ
  certified (i) : Cert (item i) (price i)

attribute [instance] Shelf.fintype

def Shelf.Basket (s : Shelf S K) (n : ℕ) (x : Obj K (Pages S)) (b : ℝ) : Prop :=
  ∃ f : Fin n → s.I, Obj.Res (∏ j, s.item (f j)) x ∧ ∑ j, s.price (f j) ≤ b

def Approved (q : Till K) (τ : ℝ) (L : Layout (Pages S) X) (T : X → K) (b : ℝ) : Prop :=
  ∃ (s : Shelf S K) (M : ℝ), 0 ≤ M ∧ ∀ n, ∃ z : Split (tpow T n),
    logsize z.I ≤ M * overhead n ∧ ∀ i, z.piece i ≠ 0 →
      s.Basket n (entry (L.pow n) (z.piece i)) (n*b - τ * q.ν (z.piece i))

end

namespace Shelf

variable (s : Shelf S K)

lemma counts {n x b} (h : s.Basket n x b) :
    ∃ k : s.I → ℕ,
      Obj.Res (∏ i, s.item i ^ (k i)) x ∧ ∑ i, k i * s.price i ≤ b ∧
      ∀ i, k i ≤ n := by
  obtain ⟨f,h,g⟩ := h
  refine ⟨fun i => Fintype.card {j // f j = i}, ?_, ?_, fun i => ?_⟩
  · rw [← Fintype.prod_fiberwise' f] at h
    simpa using h
  · rw [← Fintype.sum_fiberwise' f] at g
    simpa using g
  · simpa using Fintype.card_subtype_le (fun j => f j = i)

lemma bound :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ⦃P : Parent S K⦄ (t : Bench P) (l : t.D → ℕ)
      (x : t.D → Obj K (Pages S)) (b : t.D → ℝ),
      (∀ d, s.Basket (l d) (x d) (b d)) → t.ω x ≤ t.sum b + c * t.fee l := by
  choose c hc g using s.certified
  refine ⟨∑ i, c i, Finset.sum_nonneg (fun _ _ => hc _), fun _ t l x b h => ?_⟩
  choose k hk pay le using fun d => s.counts (h d)
  refine (t.mono hk).trans ((t.sub_prod _ (fun i d => _)).trans ?_)
  refine (Finset.sum_le_sum (fun i _ => g i t (fun d => k d i))).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_mul]
  exact add_le_add
    (by simp only [Bench.copies,t.sum_mul,t.sum_comm]; exact t.sum_le pay)
    (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (t.fee_mono (fun d => le d i)) (hc i)))

end Shelf

namespace Bench

variable (t : Bench P)

lemma combine {t u : Bench P} (k : u.D → t.D)
    (e : logsize u.A = logsize t.A)
    (dist : ∀ f, u.sum (fun d => f (k d)) = t.sum f)
    (l : t.D → ℕ)
    (a : u.D → ℝ) {τ b c x y : ℝ} (hτ : 0 ≤ τ)
    (hx : x ≤ u.sum (fun d => l (k d)*b - τ*a d) + c * u.fee (fun d => l (k d)))
    (hy : y ≤ logsize t.A + u.sum a) :
    x + τ*y ≤ t.copies l * b + (c+τ) * t.fee l := by
  have add : u.sum (fun d => l (k d)*b - τ*a d) + τ*u.sum a = t.copies l * b := by
    rw [u.mul_sum,← u.sum_add, copies, t.sum_mul]
    simpa only [sub_add_cancel] using dist (fun d => l d * b)
  have eq : u.fee (fun d => l (k d)) = t.fee l := by
    rw [fee,fee,e,dist (fun d => overhead (l d))]
  rw [eq] at hx
  linarith only [hx,add,mul_le_mul_of_nonneg_left hy hτ,
    mul_le_mul_of_nonneg_left (t.fee_letters l) hτ]

abbrev portfolio (l : t.D → ℕ) (L : Layout (Pages S) X) :=
  t.lay (fun d => L.pow (l d))

def stock (l : t.D → ℕ) (L : Layout (Pages S) X) (T : X → K) :=
  t.twist (fun d => L.pow (l d)) (fun d => tpow T (l d))

lemma stock_price (l : t.D → ℕ) (L : Layout (Pages S) X) (T) :
    P.H.ice.real (t.portfolio l L) (t.stock l L T) =
      t.ω (fun d => entry L T ^ l d) := by
  simp only [← entry_pow,ω_entry]
  rfl

end Bench

variable {τ : ℝ} {q : Till K} {L : Layout (Pages S) X} {T : X → K}

lemma Approved.transfer {b} (h : Approved q τ L T b) (hτ : 0 ≤ τ)
    {p : ℝ} (hp : 0 ≤ p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ⦃P : Parent S K⦄ (t : Bench P) (l : t.D → ℕ),
      ∃ z : Split (t.stock l L T), ∀ i, z.piece i ≠ 0 →
        P.H.ice.real (t.portfolio l L) (z.piece i) + τ * q.ν (z.piece i) +
          (Nat.card P.J * p) * logsize z.I ≤ t.copies l * b + c * t.fee l := by
  obtain ⟨s,M,hM,all⟩ := h
  obtain ⟨c,hc,bound⟩ := s.bound
  let R : ℝ := 1 + (Nat.card Ray : ℝ)
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨(c + τ) + p*R*M,by positivity,fun P t l => ?_⟩
  choose hd size basket using fun d => all (l d)
  obtain ⟨z,count,each⟩ := t.expand (fun d => L.pow (l d)) hd
  have small : (Nat.card P.J * p) * logsize z.I ≤ p*R*M * t.fee l := by
    rw [count]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (t.sum_le size) hR) (by positivity)).trans ?_
    rw [← t.mul_sum]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (t.fee_bulk l) (show 0 ≤ p*R*M by positivity))
  refine ⟨z,fun i hn => ?_⟩
  rw [add_mul (c + τ), ← add_assoc]
  refine add_le_add ?_ small
  obtain ⟨u,k,j,e,dist,nz,hprice,hmass⟩ := each i hn
  exact Bench.combine k e dist l _ hτ
    (hprice.trans (bound u _ _ _ (fun d => basket _ _ (nz d)))) (hmass q)

namespace Bench

variable (t : Bench P)

def zoneOf (P : Parent S K) (s : Finset (Pages S)) :=
  (Finset.univ ×ˢ s).image (fun a : P.J × Pages S => P.site a.1 a.2)

lemma site_mem (j : P.J) {s} {x} (h : x ∈ s) : P.site j x ∈ zoneOf P s :=
  Finset.mem_image.mpr ⟨(j,x),Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

lemma stamp_bound (s : Finset (Pages S)) (hτ : 0 ≤ τ) :
    postage (dist 0) (zoneOf P s) τ ≤ Nat.card P.J * postage rad s τ := by
  let w (x : P.J × Pages S) := rad x.2
  refine (postage_image (r' := w) (fun _ => dist_nonneg) _
    (fun x => (P.radius x.1 x.2.2).le) _ hτ).trans ?_
  have h := size_ge P.J
  simp only [postage, w, Finset.sum_product, Finset.sum_const, nsmul_eq_mul,
    Finset.card_product, Finset.card_univ,Nat.cast_mul, ← Nat.card_eq_fintype_card]
  linarith only [mul_le_mul_of_nonneg_right h hτ]

lemma balance (l : t.D → ℕ) {s} (hs : (0,0) ∈ s)
    (hL : L.supp ⊆ (s : Finset (Pages S)))
    (ht : T ≠ 0) (it : ∀ x, IsIntegral ℤ (T x)) :
    Balance (t.stock l L T)
      (fun U => P.H.ice.real (t.portfolio l L) U - t.ω (fun d => entry L T ^ l d))
      (fun τ => Nat.card P.J * postage rad s τ) := by
  have zero : 0 ∈ zoneOf P s := by
    let j := Classical.arbitrary P.J
    rw [← (P.cone j).zero]
    exact site_mem j hs
  rw [← t.stock_price]
  refine Balance.mono (P.lists (zoneOf P s) ⟨0,zero⟩ (t.portfolio l L) ?_ _ ?_ ?_)
    (fun _ _ => le_rfl) (fun _ => stamp_bound s)
  · refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    · exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr zero)
    · refine (Layout.supp_pi ..).trans (Set.iUnion_subset fun d =>
        (Layout.supp_pi ..).trans (Set.iUnion_subset fun _ => ?_))
      rw [Layout.supp_map]
      rintro _ ⟨x,hx,rfl⟩
      exact site_mem _ (hL (L.supp_pow _ hx))
  · exact (t.twist_ne _).mpr fun d => OAI.NumberTheory.ExtendedRiemannHypothesis.tpi_ne_zero (fun _ => ht)
  · intro x
    exact IsIntegral.prod _ (fun _ _ => IsIntegral.prod _
      (fun _ _ => IsIntegral.prod _ (fun _ _ => it _)))

end Bench

open Filter Topology

lemma Balance.closed {Z : Type} {T : Z → K} {price : (Z → K) → ℝ} {p stamp}
    (bal : Balance T (fun y => price y - p) stamp)
    (hτ : 0 ≤ τ) (σ : Arch K) {s} (hs : Team s) (b : Flavor K → ℝ)
    (h : ∀ v ∈ s, ∃ l : Split T, ∀ i, l.piece i ≠ 0 →
      price (l.piece i) + τ * v.mass (v.emb σ ∘ l.piece i) +
        stamp τ * logsize l.I ≤ b v) :
    s.card * p ≤ ∑ v ∈ s, b v := by
  suffices 0 ≤ ∑ v ∈ s, (b v + 0 - p) by
    simpa [Finset.sum_sub_distrib] using this
  have f : Continuous (fun e => ∑ v ∈ s, (b v + e - p)) := by fun_prop
  refine ge_of_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (f.tendsto 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  refine bal τ hτ σ s hs _ (fun v hv => ?_)
  obtain ⟨l,g⟩ := h v hv
  refine ⟨l,fun i hi => ?_⟩
  unfold logsize at g
  linarith only [g i hi,he]

public theorem fiscal (r : Rich S K) (L : Layout (Pages S) X)
    (ht : T ≠ 0) (it : ∀ x, IsIntegral ℤ (T x))
    (hτ : 0 ≤ τ) (σ : Arch K) {vs} (team : Team vs)
    (b : Flavor K → ℝ)
    (app : ∀ v ∈ vs, ∀ hv : v ≠ .cold, Approved ⟨σ,v,hv⟩ τ L T (b v)) :
    vs.card * rate (entry L T) ≤ ∑ v ∈ vs, b v := by
  let s := insert (0,0) L.finite_supp.toFinset
  have zero : (0,0) ∈ s := Finset.mem_insert_self ..
  have hL : L.supp ⊆ s := by simp [s]
  have hp := postage_nn (r := rad) (fun _ => dist_nonneg) s hτ
  choose! c hc transfer using fun v hv =>
    (app v hv (ne_of_mem_of_not_mem hv team.2)).transfer hτ hp
  have card : 0 < (vs.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_,team.1 σ⟩
  rw [← le_div_iff₀' card]
  refine Cert.bound ?_ r
  refine ⟨(∑ v ∈ vs, c v) / vs.card, div_nonneg (Finset.sum_nonneg hc) card.le,
    fun P t l => ?_⟩
  rw [← mul_div_assoc,div_mul_eq_mul_div, ← add_div, le_div_iff₀' card,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact (t.balance l zero hL ht it).closed hτ σ team _ (fun v hv => transfer v hv t l)

end OAI.NumberTheory.BSD.RADCOM.TPM
