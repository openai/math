module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Flight.InterpolationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Flight.Gap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TriangleKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TriangleAction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DetectionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SeamsMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.UL.SpaceDiag
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceULClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatTheoryClosure

/-!
# Flight closure: gap invariance by passing to a saturated scene
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}
variable {α : Type} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}
variable {A : Slots G ι S}

namespace Flight

attribute [local instance] detection satTheory
variable [Infinite ι]

private lemma first [A.DetectionLaws] (h : A.Scene) {P R Q : Chart G ι}
    (hp : P.wire ≠ Q.wire) (hr : R.wire ≠ Q.wire) (hw : P.width = R.width)
    (g x y u v) :
    (A.kernel P Q g x y).gap (A.kernel P Q g u v) =
      (A.kernel R Q g x y).gap (A.kernel R Q g u v) := by
  have dp := Chart.apart_iff.mpr hp.symm
  have dr := Chart.apart_iff.mpr hr.symm
  obtain ⟨a, iso, da⟩ := h.fresh_iso dp dr hw
  have ac : A.Act Q P R a := ⟨h.toGenerated, iso.horizontal, dp, dr, da⟩
  have w := iso.iso.wk (A.bare_obj Q) ac.dp' ac.dr' ac.da'
  have ker (x y) :
      (A.auxBox Q P R a).image (A.kernel P Q g x y) = A.kernel R Q g x y := by
    -- Both triangle and projection wall map exactly.
    have lift {V : Type} [MulAction Sym V] {v : V} (d : Apart Q v) :
        Apart (A.obj Q, A.slot Q y) v :=
      ((ac.mob.apart_obj d.symm).prod (ac.mob.apart_slot d.symm y)).symm
    have t := iso.iso.image_corect (h.mds.has_slot P x) (h.mds.has_slot Q y) (A.bare_obj Q)
      (lift (ac.mob.apart_obj dp)) (lift (ac.mob.apart_obj dr)) (lift da)
      (lift (ac.mob.apart_slot dp x))
    rw [iso.slot] at t
    unfold Slots.kernel
    exact (w.image_inf (A.has_tri ..) _).trans (congrArg₂ (· ⊓ ·) (ac.tri_eq iso.good g) t)
  rw [← ker, ← ker]
  exact (w.gap_image (h.mds.has_kernel ..) (h.mds.has_kernel ..)).symm

private lemma inScene [A.DetectionLaws] (h : A.Scene) : GapInvariant A := by
  intro P Q P' Q' hp hp' e e' g x y u v
  obtain ⟨R, r, away⟩ := ((Local.singleton Q.wire).insert Q'.wire).exists_width G ι P.width
  simp at away
  rw [first h hp away.2 r.symm, first h hp' away.1 (r.trans e).symm]
  simpa only [Slots.kernel_dual] using
    first h (Ne.symm away.2) (Ne.symm away.1) e' g.dual y x v u

variable [T2Space G] [SecondCountableTopology G]

lemma invariant (h : A.Seams) : GapInvariant A := by
  obtain ⟨T, ⟨q⟩⟩ := Space.ULExists.exists_ul UFrame.omega (fun _ => S) (by
    simpa using (Cardinal.aleph0_lt_continuum.{0}).le)
  let e := q.diagEmb
  have z := inScene ⟨h.map e, q.gaugeSat.sat⟩
  intro P Q P' Q' hp hp' c d g x y u v
  have t := z hp hp' c d g x y u v
  simpa only [← A.map_kernel e.cut_isometry.continuous, e.gap_map] using t

/-- Target. -/
theorem conclusions (F : Flight A l z f m) : F.Conclusions :=
  viaGapInvariant (invariant F.seams)

end Flight

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
