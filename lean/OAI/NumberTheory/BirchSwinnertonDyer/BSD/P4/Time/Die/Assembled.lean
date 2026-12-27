module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Flicker
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Die.Die

/-! # Huge Boolean masks, assembled on the marked slot -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Die

open Log P2

variable {C : Context} {W : WX C}

lemma assembled (t : W.Tray) (blank : t.Blank) (one : t.w = fun _ => 1)
    (c : MarkCRT t.slot) {x y} (mx : Marked t.slot x) (my : Marked t.slot y) (n : x ≠ y)
    {d : W.I → W.P} {R : W.vp} (r : Snap t.slot (LegTwist.rectangle d) R)
    (a : W.α → Tile) (u : ∀ i, Set (a i).Cell) :
    VP.Good R R (fun i => (r.photo r (flame t.slot x y (a i) (u i))).raw i) := by
  exact assembled_impl t blank one c mx my n r a u

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Die
