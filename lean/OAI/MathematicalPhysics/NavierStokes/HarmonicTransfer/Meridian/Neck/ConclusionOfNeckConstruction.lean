module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Neck.Statement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Neck.Check
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Neck.Boat


open OAI.Analysis.AsymptoticField.ChangeOfScale
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace HarmonicTransfer.Meridian.Neck
open Analysis.AsymptoticField Set Zoom

private lemma replay
    [Zoom] {b n} {r : ↑z[𝓡]} {m : ↑z[PolyB b 𝓡]}
    (sel : ↓z[∀ r ∈ Ioc 0 (Sat.radius .arch n), 1 ≼ₐ r → Radius r])
    (hr : ↑z[r ∈ Ioc 0 (Sat.radius .arch n)]) (hf : ↑z[1 ≼ₐ r])
    (slack : ↑z[∀ x, Zone x → Patch.Slack r m.eval x]) :
    Replay r m := by
  intro r' m' p q
  obtain ⟨hr', hf'⟩ := radius_descend p hr hf
  have sm : ↓z[∀ x, Zone x → Patch.Slack r' m'.eval x] :=
    slack_descend p hr.1 (.poly q) slack
  let := wee
  -- Build a driver in the lesser scale, using just static target estimates.
  intro N _ hn prog works A hp h
  have rr := sel _ hr' hf'
  let B : Boat :=
    ⟨b, prog, N, m', r', _, Install.launch works rr hn sm, _, adm rr.lim⟩
  exact B.armed hp h

public theorem theory : Theory := by
  constructor
  intro inst
  obtain ⟨n, sel⟩ := exists_radius
  obtain ⟨h0, hf⟩ := Sat.radius_props .arch n
  refine ⟨_, h0, hf, fun r hr hr' b hb => ?_⟩
  have radius := sel r hr hr'
  obtain ⟨δ, hδ, hd, target⟩ := Patch.implant_top radius hb
  refine ⟨δ, hδ, hd, fun Z W hz hw => ?_⟩
  obtain ⟨m, hm, hl, hZ, hW, origin, slack⟩ := target Z W hz hw
  refine ⟨m, ?_, ?_, hZ, hW, hl⟩
  · have hb' : 0 < b := by omega
    rw [m.eval_origin, dirDerivWithin_univ, m.axial_origin hb'] at origin
    exact ⟨hb', .const _, .const hm, fun _ => rfl, fun _ => origin.1, fun _ => origin.2⟩
  · intro s h
    let : Zoom := ⟨inst, s, h⟩
    exact replay (@sel s) hr hr' slack

end HarmonicTransfer.Meridian.Neck

end OAI.MathematicalPhysics.NavierStokes
