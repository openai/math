module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.PathSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CKb.Angle
public import OAI.MathematicalPhysics.NewtonianGravity.Three.RayCut.Ray
import OAI.MathematicalPhysics.NewtonianGravity.Three.CKb.Path.PathMain
import OAI.MathematicalPhysics.NewtonianGravity.Three.CKb.Prediction
import OAI.MathematicalPhysics.NewtonianGravity.Three.Terminal.Unique
import OAI.MathematicalPhysics.NewtonianGravity.Three.CKb.Flight

/-!
# Physical terminals (§CK)
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Two Final Filter CKb
open scoped FastNormed FastBox FastBoxCLM FastCoord FastCenter

/-- Supply the physical terminals and their claims in T. -/
public theorem Terminal.glue (api : CrossingAPI) : Terminal.Glue := by
  classical
  intro D A E
  filter_upwards [Knobs.eventually_strong, Path.lanes D, CKb.Prediction.works D]
    with k hk lanes works
  intro S M speeds l p t lab dock arms micro ch f chart ha hf

  have site := lab.site.site
  have place : CK.PlaceSpec k (fun out _ => t.band out) arms.rule := by
    rw [lab.site.band]
    exact ha.placement
  have chart' : ChartsSpec S k t.j micro ch := by
    have e : t.j = l.j := congrArg Prod.fst lab.site.ref
    rw [e]
    exact chart

  -- Terminal lanes of the installation, with flights to all the accesses.
  choose wing hw using (fun a va => CKb.Flight.solve api site (lab.site.wing a va))
  let kit : Kit D := ⟨S, k, t, arms.rule, arms.mag, ch, micro⟩
  let lane (a) (va) : Path.Lane D :=
    ⟨k, S, A, E, l, p, t, a, micro, ch, dock, f, arms, wing a va,
      hk, lab.good.lab, lab.site, va, hf, ha, hw a va⟩
  let d : Device D :=
    ⟨kit, fun a => if h : a.Valid t.plant then (lane a h).path else ⟨0, 0⟩⟩

  use d.result.term
  change d.result.Spec S k
  refine ⟨site, place, fun a va => ?_⟩
  change a.Valid t.plant at va
  have w := lab.site.wing a va
  have path : (d.paths a).Spec kit a := by
    simp only [d, dite_eq_left va]
    exact lanes (lane a va) rfl

  let b : Bench D := ⟨d, a⟩
  let : b.k.Strong := hk
  have hg : b.Good := {
    patch := site.access a va
    depth := site.depth
    mag := ha.mag
    place := place
    mag_nc := ha.scale
    tau_nc := fun C => by
      change NC.RunsR _ _ (fun i => t.τ (C.n i))
      rw [lab.site.scale]
      exact lab.good.lab.predict.depth C
    label := w.label
    axis := w.axis
    read := (hw a va).read
    path := path }

  intro K hK
  exact works b rfl hk hg K hK (hg.buffered.valid api chart' hK)

end OAI.MathematicalPhysics.NewtonianGravity.Three
