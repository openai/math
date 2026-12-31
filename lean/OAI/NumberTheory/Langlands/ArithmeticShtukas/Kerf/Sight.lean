module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Special
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sight.Light

/-!
# Down through a year's sight
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open LatticeModifications Stereo
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {g : Foundry B S} {shop : g.Shop} {W : WireSys B.N}

lemma speak_down (z : Sight shop W) {u : z.x.a.View} {r : ℝ}
    (s : (z.x.a.eye u).Slide (z.x.a.eye z.v))
    (valid : s.Valid r) (send : SpecialSend z.x s)
    (p : z.cut) :
    (s.down z.shot.cell).push (z.speak p) ≤ s.incl.sub ({z with v := u}.speak p) := by
  let y : Sight shop W := {z with v := u}
  have ff : z.shot.feed ≫ₐ s.down _ = s.down _ ≫ₐ s.incl.map y.shot.feed :=
    valid.natural (z.x.a.B.F.map z.shot.fire)
  change (s.down _).push (z.shot.feed.push _) ≤ s.incl.sub (y.shot.feed.push _)
  rw [← Mor.seq_push, ff, Mor.seq_push, valid.scales.exact.sub_push]
  apply Mor.push_mono
  change (s.down _).push (z.shot.port.tag (z.glare (z.seal p))) ≤
    s.incl.sub (y.shot.port.tag (y.glare (y.seal p)))
  rw [z.seal_glare, y.seal_glare]
  exact send _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
