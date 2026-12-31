module

public import OAI.AlgebraicGeometry.Langlands.Betti.Change
public import OAI.AlgebraicGeometry.Langlands.Betti.Criterion

/-!
Finite-degree mass bound for tuple maps.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology Set _root_.MeasureTheory
open scoped ENNReal

variable {X Y : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y] {f : X → Y}

lemma IsoAt.section_exists {x : X} (h : IsoAt f x) {y} (hy : f x = y) :
    ∃ g : Y → X, g y = x ∧ ContinuousAt g y ∧
      ∀ᶠ z in 𝓝 y, f (g z) = z ∧ IsoAt f (g z) := by
  obtain ⟨e,hx,he⟩ := h
  have h' : IsoAt f x := ⟨e,hx,he⟩
  rw [he.self_of_nhds] at hy
  subst y
  have hc := (e.holoAt_symm (e.map_source hx)).continuousAt
  refine ⟨e.symm, e.left_inv hx, hc, ?_⟩
  unfold ContinuousAt at hc
  rw [e.left_inv hx] at hc
  filter_upwards [hc.eventually he, hc.eventually h'.eventually,
    e.eventually_right_inverse (e.map_source hx)] with _ h1 h2 h3
  exact ⟨h1.trans h3,h2⟩

lemma regular_fiber_bound [T2Space X] {m : ℕ}
    (hd : Dense {y | {x | f x = y ∧ IsoAt f x}.encard ≤ m})
    {ι : Type} [Fintype ι] {y : Y} (x : ι → X)
    (hi : ∀ i, IsoAt f (x i)) (hy : ∀ i, f (x i) = y)
    (hj : Function.Injective x) :
    Fintype.card ι ≤ m := by
  choose g he hc hs using fun i => (hi i).section_exists (hy i)
  have hn : ∀ᶠ z in 𝓝 y, ∀ i j, i ≠ j → g i z ≠ g j z := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · simp [h]
    have hne : g i y ≠ g j y := by rw [he, he]; exact hj.ne h
    simp only [Ne, h, not_false_eq_true, true_implies]
    exact (hc i).prodMk_nhds (hc j)
      (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  obtain ⟨z,⟨hz,hz'⟩,hz''⟩ := mem_closure_iff_nhds.mp (hd y) _
    (hn.and (eventually_all.mpr hs))
  have hj' : Function.Injective (fun i => g i z) :=
    fun _ _ he => by_contra fun h => hz _ _ h he
  have hle : (univ : Set ι).encard ≤ (m : ℕ∞) :=
    le_trans (encard_le_encard_of_injOn (t := {x | f x = z ∧ IsoAt f x})
      (fun i _ => hz' i) hj'.injOn) hz''
  simpa [encard_univ] using hle

lemma SheetLaw.finite [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
    (h : SheetLaw f {x | IsoAt f x} μ ν)
    (hd : DegreeBound f) (ht : ν univ < ⊤) : μ univ < ⊤ := by
  classical
  obtain ⟨m,hd⟩ := hd
  obtain ⟨s,hr,hj,hm,he⟩ := h.pieces
  rw [he, ENNReal.tsum_eq_iSup_sum]
  refine lt_of_le_of_lt (b := (m : ℝ≥0∞) * ν univ) (iSup_le fun t => ?_)
    (ENNReal.mul_lt_top (by simp) ht)
  calc
    _ = ∫⁻ y, ∑ i ∈ t, (f '' s i).indicator (fun _ => 1) y ∂ν := by
      rw [lintegral_finsetSum t (fun i _ => measurable_const.indicator (hm i))]
      simp [lintegral_indicator (hm _)]
    _ ≤ ∫⁻ _y, (m : ℝ≥0∞) ∂ν := by
      refine lintegral_mono fun y => ?_
      let u := t.filter fun i => y ∈ f '' s i
      choose x hx he using fun i : u =>
        show ∃ z ∈ s i, f z = y from (Finset.mem_filter.mp i.property).2
      have hxi : Function.Injective x := fun i j heq => by
        by_contra hn
        exact disjoint_left.mp (hj (Subtype.coe_injective.ne hn)) (hx i) (heq.symm ▸ hx j)
      have hi i : IsoAt f (x i) :=
        hr.subset (mem_iUnion.mpr ⟨_,hx i⟩)
      have hle : u.card ≤ m := by simpa using regular_fiber_bound hd x hi he hxi
      simp only [indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hle
    _ = _ := lintegral_const _

namespace Form
variable [MeasurableSpace X] [BorelSpace X] [Nice X]
  {n : ℕ} [PureDim X n]

/-- Top-norm density is a pullback via a finite-degree map. -/
lemma lOne_pull {f : X → V n} (hf : Holo f) (hd : DegreeBound f)
    {a : Form X} {g : V n → ℝ} (hg : Integrable g)
    (h : ∀ e : Patch X n, ∀ z ∈ e.source,
      ‖a.read e z‖ = (fderiv ℝ (f ∘ e) z).det * g (f (e z))) :
    LOne n a := by
  let ν := volume.withDensity fun z => ENNReal.ofReal (g z)
  have hν : ν univ < ⊤ := by
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hg.lintegral_lt_top
  rw [lOne_iff_mass]
  refine SheetLaw.finite ⟨?_,?_⟩ hd hν
  · have ho : IsOpen {x | IsoAt f x} :=
      isOpen_iff_mem_nhds.mpr fun _ hx => IsoAt.eventually hx
    apply mass_full _ _ _ ho.measurableSet
    intro x hx
    obtain ⟨e,z,hz,rfl⟩ := PureDim.param n x
    have hz0 : (fderiv ℝ (f ∘ e) z).det = 0 := by
      by_contra hn
      exact hx ((e.isoAt hz).comp_iff.mp
        ((jac_ne_iff (hf.plot (e.plot hz))).mp hn))
    have ha : a.read e z = 0 :=
      norm_eq_zero.mp (by rw [h e z hz, hz0, zero_mul])
    rw [ratio_patch a hz, ha, zero_div]
  · intro x hx
    obtain ⟨w,hw,he⟩ := show IsoAt f x from hx
    obtain ⟨u,hu,ho,hxu⟩ := mem_nhds_iff.mp (inter_mem (IsoAt.eventually hx)
      (inter_mem (w.open_source.mem_nhds hw) he))
    refine ⟨u, hxu, ho, fun _ hy => (hu hy).1, fun s hs hm => ?_⟩
    have hs' : s ⊆ w.source := fun _ hy => (hu (hs hy)).2.1
    have heq : EqOn f w u := fun _ hy => (hu hy).2.2
    rw [image_congr (heq.mono hs)]
    have him := w.mimg hm hs'
    have ht : w '' s ⊆ w.flip.source :=
      image_subset_iff.mpr fun _ hy => w.map_source (hs' hy)
    have hback : w.flip '' (w '' s) = s := by
      rw [image_image]
      exact (image_congr (g := id) (fun _ hy => w.left_inv (hs' hy))).trans (image_id _)
    refine ⟨him, ?_⟩
    nth_rw 1 [← hback]
    dsimp only [ν]
    rw [mass_image _ _ _ him ht, withDensity_apply _ him]
    apply setLIntegral_congr_fun him
    intro z hz
    have hzu : w.flip z ∈ u := hs (hback.subset (mem_image_of_mem w.flip hz))
    have he' : (f ∘ w.flip) =ᶠ[𝓝 z] id :=
      ((heq.eventuallyEq_of_mem (ho.mem_nhds hzu)).comp_tendsto
        (w.flip.holoAt (ht hz)).continuousAt).trans (w.eventually_right_inverse (ht hz))
    have hj : (fderiv ℝ (f ∘ w.flip) z).det = 1 := by
      rw [he'.fderiv_eq, fderiv_id]
      exact LinearMap.det_id
    change ‖a.read _ _‖ₑ = _
    have he'' : f (w.flip z) = z := he'.self_of_nhds
    rw [← ofReal_norm, h w.flip z (ht hz), hj, one_mul, he'']

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
