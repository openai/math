module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Soft
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

/-!
Volumes of boxes, allowing a shear of the axes (e.g. replacing
one coordinate by the total).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u
open BSD.P3.Radial Filter MeasureTheory

open scoped ENNReal
variable {I : Type} [Fintype I]


lemma volume_rect (a b : I → ℝ) :
    volume (rect a b).carrier = ∏ i, ENNReal.ofReal (b i - a i) := by
  have e : (rect a b).carrier = Set.univ.pi (fun i => Set.Ico (a i) (b i)) := by
    ext x
    change x ∈ rect a b ↔ _
    simp [Set.mem_pi]
  rw [e, Real.volume_pi_Ico]

lemma vol_rect (a b : I → ℝ) : vol (rect a b) = ∏ i, max (b i - a i) 0 := by
  simp [vol, measureReal_def, volume_rect, ENNReal.toReal_prod, ENNReal.toReal_ofReal']

lemma vol_rect_of_le {a b : I → ℝ} (h : a ≤ b) :
    vol (rect a b) = ∏ i, (b i - a i) := by
  rw [vol_rect]
  exact Finset.prod_congr rfl (fun i _ => max_eq_left (sub_nonneg.mpr (h i)))

lemma vol_cell {c : I → ℝ} (hc : ∀ i, 0 < c i) (m) :
    vol (cell c m) = ∏ i, c i := by
  unfold cell; rw [vol_rect]
  apply Finset.prod_congr rfl
  intro i _
  simpa [add_mul] using max_eq_left (hc i).le

lemma vol_pull {p : (I → ℝ) →ₗ[ℝ] (I → ℝ)} (h : p.det = 1) (s : Zone I) :
    vol (s.pull p) = vol s := by
  change (volume (p ⁻¹' s.carrier)).toReal = (volume s.carrier).toReal
  rw [volume.addHaar_preimage_linearMap (by rw [h]; exact one_ne_zero), h]
  simp


lemma bdd_pull {p : (I → ℝ) →ₗ[ℝ] (I → ℝ)} (h : p.det ≠ 0)
    {s : Zone I} (hs : s.Bdd) : (s.pull p).Bdd := by
  intro i
  let e := p.equivOfDetNeZero h
  obtain ⟨a, b, hab⟩ := hs.form ((ax i).comp e.symm.toLinearMap)
  exact ⟨a, b, fun x hx => by simpa using hab (e x) hx⟩

/-- Replace coordinate $r$ by $f$. -/
def replaceAxis (r : I) (f : Form I) : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
  LinearMap.pi (fun i => if i = r then f else ax i)

omit [Fintype I] in
lemma replaceAxis_apply (r : I) (f : Form I) (x i) :
    replaceAxis r f x i = if i = r then f x else x i := by
  change (if i = r then f else ax i) x = _
  split <;> rfl

lemma det_replaceAxis (r : I) (f : Form I) :
    (replaceAxis r f).det = coeff f r := by
  let idm : Matrix I I ℝ := 1
  have e : LinearMap.toMatrix' (replaceAxis r f) =
      idm.updateRow r (∑ k, coeff f k • idm k) := by
    ext i j
    rw [LinearMap.toMatrix'_apply, replaceAxis_apply]
    by_cases h : i = r
    · subst i
      simp [idm, Matrix.one_apply, coeff]
    · simp [h, idm, Pi.single_apply, Matrix.one_apply]
  rw [← LinearMap.det_toMatrix', e, Matrix.det_updateRow_sum]
  simp [idm]


lemma mem_rect_replace {r : I} {a b : I → ℝ} {x f} :
    x ∈ (rect a b).pull (replaceAxis r f) ↔
      f x ∈ Set.Ico (a r) (b r) ∧ ∀ i ≠ r, x i ∈ Set.Ico (a i) (b i) := by
  change (replaceAxis r f x) ∈ rect a b ↔ _
  rw [mem_rect]
  constructor
  · intro h
    exact ⟨by simpa [replaceAxis_apply] using h r,
      fun i hi => by simpa [replaceAxis_apply, hi] using h i⟩
  · rintro ⟨h, h'⟩ i
    rw [replaceAxis_apply]
    split
    · subst i; exact h
    · exact h' i ‹_›

lemma window_eq (r : I) (a b : I → ℝ) :
    window r a b = (rect a b).pull (replaceAxis r total) := by
  ext x
  rw [mem_window, mem_rect_replace]

lemma vol_window (r : I) (a b : I → ℝ) :
    vol (window r a b) = ∏ i, max (b i - a i) 0 := by
  rw [window_eq, vol_pull (by rw [det_replaceAxis, coeff_total]), vol_rect]

lemma vol_window_of_le (r : I) {a b : I → ℝ} (h : a ≤ b) :
    vol (window r a b) = ∏ i, (b i - a i) := by
  rw [window_eq, vol_pull (by rw [det_replaceAxis, coeff_total]), vol_rect_of_le h]

lemma vol_nonneg (s : Zone I) : 0 ≤ vol s := measureReal_nonneg

lemma vol_mono {s t : Zone I} (ht : t.Bdd) (h : s ≤ t) : vol s ≤ vol t :=
  measureReal_mono h (volume_zone_lt ht).ne

lemma vol_cells {c : I → ℝ} (hc : ∀ i, 0 < c i) {s : Zone I} {S : Finset (Cell I)}
    (hs : cells c s ⊆ S) :
    vol s = ∑ m ∈ S, vol (s ⊓ cell c m) := by
  have e : s.carrier = ⋃ m ∈ S, (s ⊓ cell c m).carrier := by
    ext x
    rw [Set.mem_iUnion₂]
    constructor
    · intro hx
      exact ⟨_, hs (address_mem_cells hc hx), hx, mem_cell_address hc x⟩
    · rintro ⟨_, _, hx⟩; exact hx.1
  rw [vol, e]
  apply measureReal_biUnion_finset
  · intro m _ n _ h
    apply Set.disjoint_left.mpr
    exact fun _ hm hn => h (((mem_cell_iff_address hc).mp hm.2).symm.trans
      ((mem_cell_iff_address hc).mp hn.2))
  · exact fun _ _ => measurable_zone _
  · exact fun _ _ => (volume_zone_lt ((bdd_cell _ _).mono inf_le_right)).ne

/-! ### Two-axis window -/

lemma band_window (i : Bool) (a b t u : ℝ) :
    slab (ax i) a b ⊓ slab total t u =
      window (!i) (fun j => if j = i then a else t) (fun j => if j = i then b else u) := by
  ext x
  cases i <;> simp [and_comm]

lemma bdd_band (i : Bool) (a b t u : ℝ) :
    (slab (ax i) a b ⊓ slab total t u).Bdd := by
  rw [band_window]; apply bdd_window

lemma vol_band (i : Bool) (a b t u : ℝ) :
    vol (slab (ax i) a b ⊓ slab total t u) = max (b-a) 0 * max (u-t) 0 := by
  rw [band_window, vol_window]
  cases i <;> simp [mul_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
