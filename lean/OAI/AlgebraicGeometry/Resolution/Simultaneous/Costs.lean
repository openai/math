module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Cutoff
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.OrbitFamily
import Mathlib.Data.Set.Finite.Lemmas
import OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff.Stabilization

/-!
# Pricing new motions

Here we extend the alphabet of contracting motions and pass to the joint orbit valuation,
preserving marks. All this runs in families. The new letters have cost caps; we discount them
by a **common** amount, chosen pointwise to be nonnegative and as small as possible under
the finite-word inequalities of `OrbitCutoff.uniform_cutoff`.

Indeed, each relevant inequality reads as a lower bound (`discountBound`) on the discount, so we take
a finite max. This ensures:

* If the discount is nonzero, some new letter acts nontrivially (achieves equality in
  contraction, at positive order, on some nonzero word coefficient of an (enlarged) mark).
* Common-maxima formulas for the caps give common-maxima formulas for the adjusted costs.

Both properties work with further refinements of the orbit valuation, when contracting
at the adjusted costs and preserving enough marks. The main result is `exists_adjustedCosts`.
-/

open OAI.RingTheory

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

open FormalMotion OrbitCutoff

universe u

variable {k K ι X : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}

/-- Adjusted motion costs `d` preserving the marks `L` along the orbit `μ`. Only
motions selected by `p` can have their costs reduced. The extended marks `N` witness
equality at positive order if a reduction was necessary. -/
public structure AdjustedCosts (p : ι → Prop) (σ : ι → FormalMotion A)
    (m : X → LogValuation K ValueField) (c : X → ι → ValueField) (L : Set K)
    (d : X → ι → ValueField) (μ : X → LogValuation K ValueField) (N : Set K) : Prop where
  cost_le : ∀ x i, d x i ≤ c x i
  cost_eq : ∀ x i, ¬ p i → d x i = c x i
  orbit : OrbitOn Set.univ σ m d μ
  eqOn_marks : ∀ x, Set.EqOn (m x) (μ x) L
  marks_mono : L ⊆ N
  marks_finite : N.Finite
  marks_subset : N ⊆ (A : Set K)
  progress : ∀ x v, (μ x).LeOn A v → Set.EqOn (μ x) v N →
    (∀ i, (σ i).Contracts v (d x i)) →
    d x = c x ∨ ∃ i, p i ∧ d x i < c x i ∧
      ∃ f ∈ N, f ≠ 0 ∧ ∃ j : ℕ, 0 < j ∧ v f ≤ v ((σ i).taylor j f) + ↑(j • d x i)
  commonMax : ∀ g : X → LogValuation K ValueField, (∀ x, Set.EqOn (μ x) (g x) N) →
    (∀ x i, (σ i).Contracts (g x) (d x i)) →
    ∀ P, (∀ i, CommonMax Set.univ P (entries A m) (entries A g) (fun x => c x i)) →
    ∀ i, CommonMax Set.univ P (entries A m) (entries A g) (fun x => d x i)

namespace CostAdjustment

noncomputable section
open scoped Classical

/-! ### How far to discount -/

variable (p : ι → Prop) (σ : ι → FormalMotion A) (m : LogValuation K ValueField)
variable (c : ι → ValueField) (M : Set K) (D : ℕ)

/-- Discount by `t` on new letters only. -/
def adjustedCost (t : ValueField) : ι → ValueField :=
  fun i => c i - if p i then t else 0

lemma adjustedCost_le {t} (ht : 0 ≤ t) (i) : adjustedCost p c t i ≤ c i :=
  sub_le_self _ (ite_nonneg ht le_rfl)

lemma adjustedCost_old (t) (i) (hi : ¬ p i) : adjustedCost p c t i = c i := by
  rw [adjustedCost, ite_eq_right hi, sub_zero]

/-- Test pairs: marked elements and short words. -/
def pairs : Set (K × Word ι) := M ×ˢ {w | w.degree ≤ D}

omit [Field K] in
lemma finite_pairs [Finite ι] (hM : M.Finite) : (pairs (ι := ι) M D).Finite :=
  hM.prod (Word.finite_degree_le D)

/-- The tests with nonzero coefficient whose word contains a new letter. -/
def active : Set (K × Word ι) :=
  {r ∈ pairs M D | 0 < r.2.degreeP p ∧ r.2.taylor σ r.1 ≠ 0}

lemma finite_active [Finite ι] (hM : M.Finite) : (active p σ M D).Finite :=
  (finite_pairs M D hM).sep _

/-- Discount amount at which an active test has equality. -/
def discountBound (f : K) (w : Word ι) : ValueField :=
  (m.value (w.taylor σ f) + w.cost c - m.value f) / w.degreeP p

lemma discountBound_le_iff {f : K} {w : Word ι} (hn : 0 < w.degreeP p)
    (hne : w.taylor σ f ≠ 0)
    (t : ValueField) :
    (discountBound p σ m c f w ≤ t ↔ w.weightedValue σ m (adjustedCost p c t) f ≤ m f) ∧
    (discountBound p σ m c f w = t ↔ w.weightedValue σ m (adjustedCost p c t) f = m f) := by
  have hn' : 0 < (w.degreeP p : ValueField) := Nat.cast_pos.mpr hn
  have hf : f ≠ 0 := fun h => hne (by rw [h, map_zero])
  rw [discountBound, w.weightedValue_eq_value σ m _ hne, m.eq_value hf, WithBot.coe_le_coe, WithBot.coe_eq_coe]
  unfold adjustedCost
  rw [Word.cost_sub, Word.cost_ite, ← add_sub_assoc, nsmul_eq_mul,
    div_le_iff₀ hn', div_eq_iff hn'.ne', mul_comm t,
    sub_le_iff_le_add', sub_le_iff_le_add, sub_eq_iff_eq_add', sub_eq_iff_eq_add]
  exact ⟨.rfl, .rfl⟩

/-- Discount satisfying the finite tests, with witness that it's sharp. -/
structure OptimalDiscount (t : ValueField) : Prop where
  nonneg : 0 ≤ t
  pass : RespectsMarks σ m (adjustedCost p c t) M D
  attained : t = 0 ∨ ∃ r ∈ active p σ M D, discountBound p σ m c r.1 r.2 = t

lemma exists_optimalDiscount [Finite ι] (hold : ∀ i, ¬ p i → (σ i).Contracts m (c i))
    (hM : M.Finite) : ∃ t, OptimalDiscount p σ m c M D t := by
  -- Take the largest of zero and all the active bids.
  obtain ⟨t, hatt, hmax⟩ := Set.exists_max_image _ (fun x : ValueField => x)
    (((finite_active p σ M D hM).image (fun r => discountBound p σ m c r.1 r.2)).insert 0)
    (Set.insert_nonempty ..)
  refine ⟨t, hmax _ (Set.mem_insert ..), ?_, hatt⟩
  intro f hf w hw
  by_cases hne : w.taylor σ f = 0
  · rw [(w.weightedValue_eq_bot_iff ..).mpr hne]
    exact bot_le
  by_cases hn : 0 < w.degreeP p
  · apply (discountBound_le_iff p σ m c hn hne t).1.mp
    exact hmax _ (.inr ⟨(f, w), ⟨⟨hf, hw⟩, hn, hne⟩, rfl⟩)
  -- Word of old letters: automatic.
  refine w.weightedValue_le_of_contractsOn (fun i hi => ?_) f
  have hi' : ¬ p i := fun hp => hn ((w.degreeP_pos p).mpr ⟨i, hi, hp⟩)
  rw [adjustedCost_old p c t i hi']
  exact hold i hi'

/-! ### Progress -/

variable {p σ m c M D} {t : ValueField}

/-- If a nonzero term has equality, every letter of the word acts nontrivially
on a suffix coefficient (we return its degree bound). -/
lemma move_of_mem {i : ι} {f : K} {w : Word ι}
    (hcon : ∀ a, (σ a).Contracts m (c a))
    (hi : i ∈ w) (hne : w.taylor σ f ≠ 0) (hle : m f ≤ w.weightedValue σ m c f) :
    ∃ u : Word ι, u.degree ≤ w.degree ∧ u.taylor σ f ≠ 0 ∧ ∃ j : ℕ, 0 < j ∧
      m (u.taylor σ f) ≤ m ((σ i).taylor j (u.taylor σ f)) + ↑(j • c i) := by
  induction w using Word.recPre with
  | nil => simp at hi
  | pre a j w hj ih =>
    rw [Word.pre, Word.weightedValue_append, Word.weightedValue_single] at hle
    have hn : w.taylor σ f ≠ 0 := fun h => hne (by rw [Word.taylor_pre, h, map_zero])
    have hdeg : w.degree ≤ (w.pre a j).degree := by simp
    rw [Word.mem_pre] at hi
    rcases hi with ⟨_, rfl⟩ | hi
    · refine ⟨w, hdeg, hn, j, hj, ?_⟩
      exact WithBot.le_of_add_le_add_right WithBot.coe_ne_bot
        ((w.weightedValue_le_of_contracts hcon f).trans hle)
    · obtain ⟨u, hu, hu'⟩ := ih hi hn (hle.trans (add_le_add (hcon a j _) le_rfl))
      exact ⟨u, hu.trans hdeg, hu'⟩

lemma OptimalDiscount.progress {N : Set K} {v : LogValuation K ValueField}
    (ht : OptimalDiscount p σ m c M D t)
    (hA : M ⊆ (A : Set K)) (hN : ∀ f ∈ M, ∀ w : Word ι, w.degree ≤ D → w.taylor σ f ∈ N)
    (hle : m.LeOn A v) (heq : Set.EqOn m v M)
    (hcon : ∀ i, (σ i).Contracts v (adjustedCost p c t i)) :
    adjustedCost p c t = c ∨ ∃ i, p i ∧ adjustedCost p c t i < c i ∧
      ∃ g ∈ N, g ≠ 0 ∧ ∃ j : ℕ, 0 < j ∧ v g ≤ v ((σ i).taylor j g) + ↑(j • adjustedCost p c t i) := by
  rcases ht.nonneg.eq_or_lt with he | hpos
  · left; ext; simp [adjustedCost, ← he]
  -- Take an active test with equality. It stays tight at v.
  obtain ⟨⟨f, w⟩, ⟨⟨hf, hw⟩, hn, hne⟩, hatt⟩ := ht.attained.resolve_left hpos.ne'
  have tight : v f ≤ w.weightedValue σ v (adjustedCost p c t) f := by
    rw [← heq hf, ← (discountBound_le_iff p σ m c hn hne t).2.mp hatt]
    exact add_le_add (hle (w.taylor_mem σ (hA hf))) le_rfl
  obtain ⟨i, hi, hp⟩ := (w.degreeP_pos p).mp hn
  obtain ⟨u, hu, hmove⟩ := move_of_mem hcon hi hne tight
  right
  exact ⟨i, hp, by simpa only [adjustedCost, ite_eq_left hp] using sub_lt_self (c i) hpos,
    _, hN f hf u (hu.trans hw), hmove⟩

/-! ### Billing -/

lemma adjustedCost_commonMax [Finite ι] {m g : X → LogValuation K ValueField}
    {c : X → ι → ValueField} {t : X → ValueField}
    (ht : ∀ x, OptimalDiscount p σ (m x) (c x) M D (t x))
    (hfin : M.Finite) (hA : M ⊆ (A : Set K))
    (heq : ∀ x, Set.EqOn (m x) (g x) M)
    (hcon : ∀ x i, (σ i).Contracts (g x) (adjustedCost p (c x) (t x) i))
    (P) (hc : ∀ i, CommonMax Set.univ P (entries A m) (entries A g) (fun x => c x i)) (i) :
    CommonMax Set.univ P (entries A m) (entries A g) (fun x => adjustedCost p (c x) (t x) i) := by
  suffices ht' : CommonMax Set.univ P (entries A m) (entries A g) t by
    unfold adjustedCost
    refine (hc i).sub ?_
    by_cases hp : p i
    · simp only [ite_eq_left hp]
      exact ht'
    · simp only [ite_eq_right hp]
      exact .zero
  -- Cover by zero and the active bids.
  let b (r : K × Word ι) (x) := discountBound p σ (m x) (c x) r.1 r.2
  refine TropicalBounds.of_cover_mem (F := id)
    (((finite_active p σ M D hfin).image b).insert (fun _ => 0)) ?_ ?_
  · rintro _ (rfl | ⟨⟨f, w⟩, ⟨⟨hf, _⟩, hn, hne⟩, rfl⟩)
    · exact TropicalBounds.zero.weaken_right fun x _ => (ht x).nonneg
    -- TropicalBounds the bid. Only a shared entry is subtracted (the mark).
    have he (x) : (m x).value f = (g x).value f := by
      unfold LogValuation.value
      rw [heq x hf]
    have cmf : CommonMax Set.univ P (entries A m) (entries A g) (fun x => (m x).value f) :=
      (TropicalBounds.entry (⟨f, hA hf⟩ : A)).weaken_right fun x _ => (he x).ge
    let a : A := ⟨w.taylor σ f, w.taylor_mem σ (hA hf)⟩
    refine ((((TropicalBounds.entry a).add (w.commonMax_cost hc)).sub cmf).div_natCast _).weaken_right ?_
    -- Evaluated at g, the same bid is ≤ t by contraction.
    intro x _
    rw [he x]
    exact (discountBound_le_iff p σ (g x) (c x) hn hne (t x)).1.mpr
      (w.weightedValue_le_of_contracts (hcon x) f)
  · intro x _
    rcases (ht x).attained with h | ⟨r, hr, h⟩
    · exact ⟨_, Set.mem_insert .., h.le⟩
    · exact ⟨_, .inr ⟨r, hr, rfl⟩, h.ge⟩

end

end CostAdjustment

open CostAdjustment

/-- Keeping old motions at full cost, price the new ones so the joint orbit respects
the marks. If prices had to drop we get a nontrivial-action witness. The prices allow
tropical bounds in terms of the original costs. -/
public theorem exists_adjustedCosts [Algebra.FiniteType k A] [IsFractionRing A K] [Finite ι]
    (p : ι → Prop) (σ : ι → FormalMotion A)
    (m : X → LogValuation K ValueField) (c : X → ι → ValueField) (L : Set K)
    (hfin : L.Finite) (hA : L ⊆ (A : Set K))
    (hold : ∀ x i, ¬ p i → (σ i).Contracts (m x) (c x i))
    (hpoly : ∀ i, (σ i).IsAlgebraic)
    (hcert : ∀ i, (σ i).HasCutoff Set.univ m (fun x => c x i) L) :
    ∃ d μ N, AdjustedCosts p σ m c L d μ N := by
  -- Get uniform tests, with the discount amount a free parameter.
  let s := {z : X × ValueField | 0 ≤ z.2}
  let c' (z : X × ValueField) := adjustedCost p (c z.1) z.2
  have cert' (i) : (σ i).HasCutoff s (fun z => m z.1) (fun z => c' z i) L :=
    FormalMotion.HasCutoff.mono
      (FormalMotion.HasCutoff.pullback (g := Prod.fst) (hcert i) (fun _ _ => Set.mem_univ _))
      (fun _ _ => .refl) (fun _ _ => Set.eqOn_refl ..)
      (fun z hz => adjustedCost_le p (c z.1) hz i) (Set.Subset.refl L)
  obtain ⟨M, D, hLM, hmfin, hmA, ν, horbit, heq⟩ :=
    uniform_cutoff s σ (fun z => m z.1) c' L hfin hA hpoly cert'
  -- Specialize at the sharp discount.
  choose t ht using fun x => exists_optimalDiscount p σ (m x) (c x) M D (hold x) hmfin
  let d (x) := adjustedCost p (c x) (t x)
  let μ (x) := ν (x, t x)
  have orb : OrbitOn Set.univ σ m d μ :=
    horbit.pullback (g := fun x => (x, t x)) (fun x _ => ⟨(ht x).nonneg, (ht x).pass⟩)
  have eq (x) : Set.EqOn (m x) (μ x) M :=
    heq (x, t x) ⟨(ht x).nonneg, (ht x).pass⟩
  -- New marks: all short word coefficients.
  let N := (fun r => r.2.taylor σ r.1) '' pairs (ι := ι) M D
  have hN (f) (hf : f ∈ M) (w : Word ι) (hw : w.degree ≤ D) : w.taylor σ f ∈ N :=
    ⟨(f, w), ⟨hf, hw⟩, rfl⟩
  have hMN : M ⊆ N := fun f hf => hN f hf .nil (Nat.zero_le D)
  refine ⟨d, μ, N, {
    cost_le := fun x => adjustedCost_le p (c x) (ht x).nonneg
    cost_eq := fun x => adjustedCost_old p (c x) (t x)
    orbit := orb
    eqOn_marks := fun x => (eq x).mono hLM
    marks_mono := hLM.trans hMN
    marks_finite := (finite_pairs M D hmfin).image _
    marks_subset := ?_
    progress := fun x v hle hv => ?_
    commonMax := fun g hg => ?_
  }⟩
  · rintro _ ⟨⟨f, w⟩, ⟨hf, _⟩, rfl⟩
    exact w.taylor_mem σ (hmA hf)
  · exact (ht x).progress hmA hN ((orb.leOn (Set.mem_univ x)).trans hle)
      ((eq x).trans (hv.mono hMN))
  · exact adjustedCost_commonMax ht hmfin hmA fun x => (eq x).trans ((hg x).mono hMN)

end OAI.AlgebraicGeometry.Resolution.Simultaneous
