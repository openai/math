module

public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.PartitionOfUnity

/-!
# Schauder fixed point theorem

This includes Brouwer's theorem. The proof:

* Use mod 2 degree on a cubical lattice. The local degree vanishes unless
  every label varies nearby. Total degree here is a finite sum, unchanged
  under finite changes to the labeling (difference is a coboundary
  with finite support primitive).
* `zero_of_perturb`: apply to compactly supported perturbations of identity.
* `balance`: use degree in a coefficient space (partition weights).
* Apply the balance principle to a finite subcover.
-/

namespace OAI.Analysis.FixedPoint

noncomputable section
namespace Cubical

open Filter Function Metric
open scoped Topology

namespace ModTwoDegree
variable {ι : Type*} [DecidableEq ι]

abbrev LatticePoint (ι : Type*) := ι → ℤ
abbrev Cochain (ι : Type*) := Finset ι → LatticePoint ι → ZMod 2
abbrev Labels (ι : Type*) := ι → LatticePoint ι → ZMod 2

def unitStep (i : ι) : LatticePoint ι := Pi.single i 1

/-- Mod 2 coboundary. -/
def coboundary (g : Cochain ι) : Cochain ι := fun s x =>
  ∑ i ∈ s, (g (s.erase i) (x + unitStep i) - g (s.erase i) x)

lemma coboundary_sq (g : Cochain ι) (s : Finset ι)
    (x : LatticePoint ι) : coboundary (coboundary g) s x = 0 := by
  simp only [coboundary, ← Finset.sum_sub_distrib]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun a _ => ⟨a.2, a.1⟩) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨i, j⟩ -
    dsimp
    rw [Finset.erase_right_comm, add_right_comm x]
    apply (show ∀ a b : ZMod 2, a = b → a + b = 0 from by
      rintro a _ rfl; exact CharTwo.add_self_eq_zero a)
    abel
  · intro a ha _ he
    exact (Finset.mem_erase.mp (Finset.mem_sigma.mp ha).2).1 (congrArg Sigma.fst he)
  · simp only [Finset.mem_sigma, Finset.mem_erase]
    exact fun _ ⟨h1, h2, h3⟩ => ⟨h3, h2.symm, h1⟩

/-- Local mod 2 winding cochain for a list of labels, evaluated on the cell
`x+[0, 1]^s`. We need only cells of dimension equal to the list length. -/
def wind (f : Labels ι) : List ι → Cochain ι
  | [] => fun _ _ => 1
  | i :: l => coboundary (fun s x => f i x * wind f l s x)

lemma coboundary_wind (f : Labels ι) (l : List ι) (s : Finset ι)
    (x : LatticePoint ι) : coboundary (wind f l) s x = 0 := by
  cases l with
  | nil => simp [coboundary, wind]
  | cons => rw [wind, coboundary_sq]

/-- Like a wedge of differentials: here we peel off the first. -/
lemma wind_cons (f : Labels ι) (i : ι) (l : List ι) (s : Finset ι) (x : LatticePoint ι) :
    wind f (i :: l) s x =
      ∑ j ∈ s, (f i (x + unitStep j) - f i x) * wind f l (s.erase j) (x + unitStep j) := by
  conv_lhs =>
    rw [← sub_zero (wind _ _ _ _), ← mul_zero (f i x), ← coboundary_wind f l s x, wind]
  rw [coboundary, coboundary, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def axes : Labels ι := fun i x => if 0 < x i then 1 else 0

lemma axes_diff (x : LatticePoint ι) (i j : ι) :
    axes i (x + unitStep j) - axes i x = if j = i ∧ x i = 0 then 1 else 0 := by
  by_cases h : j = i
  · subst j
    simp only [axes, Pi.add_apply, unitStep, Pi.single_eq_same, true_and]
    split_ifs <;> first | omega | simp
  simp [h, axes, unitStep, Ne.symm h]

/-- Standard labeling: local degree concentrated on the axis intersection. -/
lemma wind_axes (l : List ι) (h : l.Nodup) (x : LatticePoint ι) :
    wind axes l l.toFinset x = if ∀ i ∈ l, x i = 0 then 1 else 0 := by
  induction l generalizing x with
  | nil => simp [wind]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp h
    rw [wind_cons, Finset.sum_eq_single_of_mem i (by simp)]
    · rw [axes_diff]
      rw [List.toFinset_cons, Finset.erase_insert (by simpa using hi), ih hl]
      have : (∀ j ∈ l, (x + unitStep i) j = 0) ↔ ∀ j ∈ l, x j = 0 := by
        apply forall₂_congr
        intro j hj
        simp [unitStep, show j ≠ i from by rintro rfl; contradiction]
      rw [if_congr this rfl rfl]
      by_cases hx : x i = 0 <;> simp [hx]
    · intros j _ hj
      simp [axes_diff, hj]

lemma sum_coboundary (g : Cochain ι) (hg : ∀ s, ∀ᶠ x in cofinite, g s x = 0) (s : Finset ι) :
    (∀ᶠ x in cofinite, coboundary g s x = 0) ∧ ∑ᶠ x, coboundary g s x = 0 := by
  have h (i : ι) t : ∀ᶠ x in cofinite, g t (x + unitStep i) = 0 :=
    (Equiv.addRight (unitStep i)).injective.tendsto_cofinite.eventually (hg t)
  have h' (i : ι) : ∀ᶠ x in cofinite, g (s.erase i) (x + unitStep i) - g (s.erase i) x = 0 := by
    filter_upwards [hg (s.erase i), h i (s.erase i)] with x h1 h2
    rw [h1, h2, sub_zero]
  unfold coboundary
  constructor
  · filter_upwards [s.eventually_all.mpr fun i _ => h' i] with x hx
    exact Finset.sum_eq_zero hx
  · rw [finsum_sum_comm _ _ (fun i _ => h' i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [finsum_sub_distrib (h i _) (hg _)]
    exact sub_eq_zero.mpr (finsum_comp_equiv (Equiv.addRight (unitStep i)))

/-- Invariance under finite changes. -/
lemma sum_wind {f g : Labels ι} (h : ∀ i, f i =ᶠ[cofinite] g i) (l : List ι) (s : Finset ι) :
    (∀ᶠ x in cofinite, wind f l s x - wind g l s x = 0) ∧
    ∑ᶠ x, (wind f l s x - wind g l s x) = 0 := by
  induction l generalizing s with
  | nil => simp [wind]
  | cons i l ih =>
    let G : Cochain ι := fun t x => f i x * wind f l t x - g i x * wind g l t x
    have he x : wind f (i :: l) s x - wind g (i :: l) s x = coboundary G s x := by
      simp only [wind, coboundary, G, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by abel
    simp_rw [he]
    refine sum_coboundary G (fun t => ?_) s
    filter_upwards [h i, (ih t).1] with x h1 h2
    simp only [G, h1, sub_eq_zero.mp h2, sub_self]

variable [Fintype ι]

lemma obstruction {f : Labels ι} (h : ∀ i, f i =ᶠ[cofinite] axes i)
    (l : List ι) (hl : l = Finset.univ.toList) :
    ∃ x, wind f l l.toFinset x ≠ 0 := by
  by_contra! h0
  have H := (sum_wind (fun i => (h i).symm) l l.toFinset).2
  simp only [h0, sub_zero, wind_axes l (hl ▸ Finset.nodup_toList _)] at H
  rw [finsum_eq_single _ 0] at H
  · simp at H
  · intro x hx
    rw [ite_eq_right]
    exact fun hz => hx (funext fun i => hz i (by simp [hl]))

lemma wind_eq_zero (f : Labels ι) (l : List ι) (s : Finset ι)
    (x : LatticePoint ι) (i : ι) (c : ZMod 2) (hi : i ∈ l)
    (h : ∀ y, dist y x ≤ l.length → f i y = c) :
    wind f l s x = 0 := by
  induction l generalizing s x with
  | nil => simp at hi
  | cons k l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    rw [wind_cons]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hd : dist (x + unitStep j) x = 1 := by
      rw [dist_eq_norm, add_sub_cancel_left, unitStep, Pi.norm_single]
      norm_num
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [h _ (by rw [hd]; simp), h x (by rw [dist_self]; positivity), sub_self, zero_mul]
    · rw [ih _ _ hi, mul_zero]
      exact fun y hy => h y ((dist_triangle ..).trans (add_le_add hy hd.le))

/-- Apply the obstruction on a sufficiently fine lattice, labeling by signs. -/
lemma zero_of_perturb {G : (ι → ℝ) → (ι → ℝ)}
    (hG : UniformContinuous G) (he : ∀ᶠ y in cocompact _, G y = y) :
    ∃ x, G x = 0 := by
  obtain ⟨p, hp⟩ := hG.continuous.norm.exists_forall_le
    (tendsto_norm_cocompact_atTop.congr' (he.mono fun _ h => congrArg _ h.symm))
  refine ⟨p, ?_⟩
  by_contra hn
  have hpos := norm_pos_iff.mpr hn
  obtain ⟨r, hr, hur⟩ := Metric.uniformContinuous_iff.mp hG _ hpos
  let l := (Finset.univ : Finset ι).toList
  let δ : ℝ := r / (l.length + 1)
  have hd : 0 < δ := by unfold δ; positivity
  let I : LatticePoint ι → ι → ℝ := fun x i => x i
  have hI : Isometry I :=
    Isometry.piMap (fun _ => (↑) : ι → ℤ → ℝ) (fun _ => Real.isometry_intCast)
  let J x := δ • I x
  have hJ : Tendsto J cofinite (cocompact _) := by
    rw [← cocompact_eq_cofinite]
    exact ((Homeomorph.smulOfNeZero δ hd.ne').isClosedEmbedding.comp
      hI.isClosedEmbedding).tendsto_cocompact
  let f : Labels ι := fun i x => if 0 < G (J x) i then 1 else 0
  have hf i : f i =ᶠ[cofinite] axes i := by
    filter_upwards [hJ.eventually he] with x hx
    unfold f axes
    rw [hx]
    simp [J, I, mul_pos_iff_of_pos_left hd]
  obtain ⟨x, hx⟩ := obstruction hf l rfl
  -- At least one coordinate too large to vary in sign near x.
  obtain ⟨i, hi⟩ : ∃ i, ‖G p‖ ≤ |G (J x) i| := by
    by_contra! hk
    exact (hp (J x)).not_gt ((pi_norm_lt_iff hpos).mpr hk)
  refine hx (wind_eq_zero f _ _ _ i (f i x) (by simp [l]) ?_)
  intro y hy
  have : dist (J y) (J x) < r := by
    rw [dist_smul₀, hI.dist_eq, Real.norm_of_nonneg hd.le]
    exact (mul_lt_mul_of_pos_left (hy.trans_lt (lt_add_one _)) hd).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  have hij := (dist_pi_lt_iff hpos).mp (hur this) i
  rw [Real.dist_eq, abs_lt] at hij
  refine if_congr ?_ rfl rfl
  rcases le_abs.mp hi with h | h <;>
    constructor <;> intro h' <;> linarith only [hij, h, hpos, h']

open Set

/-- For a finite open cover of a vector space by sets marked with points,
find a point in the convex hull of the markings of all sets containing it.

Apply the degree obstruction in the coefficient space to find
coefficients that are partition weights. The partition needs only to cover
the unit cube. -/
lemma balance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ι → E) (U : ι → Set E) (ho : ∀ i, IsOpen (U i))
    (h : ∀ y, ∃ i, y ∈ U i) :
    ∃ y, ∀ t : Set E, Convex ℝ t → (∀ i, y ∈ U i → v i ∈ t) → y ∈ t := by
  let b (x : ι → ℝ) := ∑ᶠ i, x i • v i
  have hb : Continuous b := by simp only [b, finsum_eq_sum_of_fintype]; fun_prop
  obtain ⟨ρ, sub, cut⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space
    (isCompact_Icc (a := 0) (b := 1)) (fun i => b ⁻¹' U i)
    (fun i => (ho i).preimage hb) (locallyFinite_of_finite _) (fun x _ => mem_iUnion.mpr (h (b x)))
  let w x i := ρ i x
  have hw : UniformContinuous w :=
    uniformContinuous_pi.mpr fun i => (cut i).uniformContinuous_of_continuous (ρ i).continuous
  have quiet : ∀ᶠ x in cocompact _, ∀ i, w x i = 0 := by
    rw [← coclosedCompact_eq_cocompact]
    exact eventually_all.mpr fun i => hasCompactSupport_iff_eventuallyEq.mp (cut i)
  obtain ⟨x, hx⟩ := zero_of_perturb (uniformContinuous_id.sub hw)
    (quiet.mono fun _ h => sub_eq_self.mpr (funext h))
  have fixed : x = w x := sub_eq_zero.mp hx
  have box : x ∈ Icc 0 1 := by
    rw [fixed]; exact ⟨fun _ => ρ.nonneg .., fun _ => ρ.le_one ..⟩
  refine ⟨b x, fun t cv mark => ?_⟩
  rw [fixed]
  exact cv.finsum_mem (fun _ => ρ.nonneg ..) (ρ.sum_eq_one box)
    (fun i hi => mark i (sub i (subset_closure hi)))

end ModTwoDegree

open Set

/-- Schauder's fixed point theorem (compact convex set version). -/
public theorem schauder_fixed_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hne : s.Nonempty) (hcv : Convex ℝ s) (hcp : IsCompact s)
    {f : s → s} (hf : Continuous f) : ∃ x, f x = x := by
  classical
  by_contra! h
  -- Cover by sets marked by a point closer to f x than x is.
  -- Allow anything outside s; those points won't matter.
  let U (i : s) := (Subtype.val '' {x : s | dist x (f x) ≤ dist i (f x)})ᶜ
  have ho i : IsOpen (U i) := (hcp.isClosed.isClosedMap_subtype_val _
    (isClosed_le (continuous_id.dist hf) (continuous_const.dist hf))).isOpen_compl
  have all : s ⊆ ⋃ i, U i := by
    intro x hx
    refine mem_iUnion.mpr ⟨f ⟨x, hx⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact (show dist (f y) (f y) < dist y (f y) by simpa using (h y).symm).not_ge hy
  obtain ⟨a, ha⟩ := hcp.elim_finite_subcover U ho all
  have pick x (hx : x ∈ s) : ∃ i : a, x ∈ U i := by
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (ha hx)
    exact ⟨⟨i, hi⟩, hi'⟩
  have ambient x : ∃ i : a, x ∈ U i := by
    by_cases hx : x ∈ s
    · exact pick x hx
    obtain ⟨i, -⟩ := pick _ hne.choose_spec
    refine ⟨i, ?_⟩
    rintro ⟨y, -, rfl⟩
    exact hx y.property
  obtain ⟨y, hy⟩ := ModTwoDegree.balance (fun i : a => i.val.val) (fun i => U i)
    (fun i => ho i) ambient
  have ys : y ∈ s := hy s hcv fun i _ => i.val.property
  let z := f ⟨y, ys⟩
  -- The markings covering y all lie in this ball, so y should too.
  apply lt_irrefl (dist y z)
  refine hy _ (convex_ball (z : E) _) fun i hi => ?_
  rw [mem_ball]
  exact lt_of_not_ge fun h' => hi ⟨⟨y, ys⟩, h', rfl⟩

end Cubical

end

end OAI.Analysis.FixedPoint
