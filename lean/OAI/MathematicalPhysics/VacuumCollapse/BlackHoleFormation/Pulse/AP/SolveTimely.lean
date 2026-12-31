module

public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSolveSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveUniform
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinFiber

/-! # Choosing a common time -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {Y : Type*} [TopologicalSpace Y] {K : Set Y}

public lemma Box.Tidy.compact_image {Z : Type*} [TopologicalSpace Z] {B : Box} (hB : B.Tidy)
    (hK : IsCompact K) {f : Y × Pt → Z}
    (cf : ContinuousOn f (K ×ˢ B.set))
    (rf : ∀ x ∈ K ×ˢ B.set, ∀ r : ℝ, 0 < r → f (x.1, x.2.turn r) = f x) :
    IsCompact (f '' (K ×ˢ B.set)) := by
  let D := K ×ˢ B.footprint ×ˢ {u | qsq u = 1}
  have sub : D ⊆ K ×ˢ B.set := by
    rw [B.set_eq]
    rintro ⟨y, x, u⟩ ⟨hy, hx, hu⟩
    exact ⟨hy, hx, ne_zero_of_qsq hu⟩
  have e : f '' (K ×ˢ B.set) = f '' D := by
    refine subset_antisymm ?_ (image_mono sub)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, h⟩ := exists_smul_qsq_real hx.2.2.2
    exact ⟨(x.1, x.2.turn r), ⟨hx.1, ⟨hx.2.1, hx.2.2.1⟩, h⟩, rf x hx r hr⟩
  rw [e]
  exact (hK.prod (hB.compact.prod isCompact_qsq)).image_of_continuousOn (cf.mono sub)

private lemma lower {Z : Type*} {f : Z → ℝ} {D : Set Z} (h : IsCompact (f '' D)) :
    ∃ d, ∀ x ∈ D, d < f x := by
  obtain ⟨b, hb⟩ := h.bddBelow
  obtain ⟨d, hd⟩ := exists_lt b
  exact ⟨d, fun x hx => hd.trans_le (hb ⟨x, hx, rfl⟩)⟩

private lemma continuous_speed {x : Y} {s : Y → State} {w l : Y → ℝ}
    (cs : ContinuousAt s x) (cw : ContinuousAt w x) (cl : ContinuousAt l x)
    (h : (s x).Good (w x) (l x)) : ContinuousAt (fun z => (s z).speed (w z) (l z)) x :=
  (ap_speed_tuple 1 (s x, w x, l x) h).continuousAt.comp
    (f := fun y => (s y, w y, l y)) (cs.prodMk (cw.prodMk cl))

public lemma exists_lt_speed (hK : IsCompact K)
    {w l : Y → ℝ} {s : Y → State}
    (cw : ∀ y ∈ K, ContinuousAt w y)
    (cl : ∀ y ∈ K, ContinuousAt l y)
    (cs : ∀ y ∈ K, ContinuousAt s y)
    (hg : ∀ y ∈ K, (s y).Good (w y) (l y)) :
    ∃ d, ∀ y ∈ K, d < (s y).speed (w y) (l y) :=
  lower (hK.image_of_continuousOn fun y hy =>
    (continuous_speed (cs y hy) (cw y hy) (cl y hy) (hg y hy)).continuousWithinAt)

open Function (uncurry)

public lemma apLaw_timely_exists (hK : IsCompact K) {B : Box} (hB : B.Tidy)
    {l : Y → Pt → ℝ} {s : Y → Pt → State}
    (cl : ∀ x ∈ K ×ˢ B.set, ContinuousAt (uncurry l) x)
    (cs : ∀ x ∈ K ×ˢ B.set, ContinuousAt (uncurry s) x)
    (hg : ∀ x ∈ K ×ˢ B.set, (uncurry s x).Good x.2.w (uncurry l x))
    (rl : ∀ y ∈ K, RadialSpin (l y))
    (rs : ∀ y ∈ K, RadialSpin (s y)) (e : Y → ℝ) :
    ∃ d, ∀ x ∈ K ×ˢ B.set,
      apLaw.Timely d (apParam (e x.1) (l x.1) x.2, uncurry s x) := by
  suffices ∃ d, ∀ x ∈ K ×ˢ B.set, d < (uncurry s x).speed x.2.w (uncurry l x) from
    this.imp fun _ hd x hx => apLaw_timely _ (hg x hx) (hd x hx)
  apply lower
  apply hB.compact_image hK
  · exact fun x hx =>
      (continuous_speed (cs x hx) continuousAt_snd.fst.snd (cl x hx) (hg x hx)).continuousWithinAt
  · rintro ⟨y, p⟩ ⟨hy, hp⟩ r hr
    change (s y (p.turn r)).speed p.w (l y (p.turn r)) = (s y p).speed p.w (l y p)
    rw [rl y hy p hp.2.2 r hr, rs y hy p hp.2.2 r hr]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
