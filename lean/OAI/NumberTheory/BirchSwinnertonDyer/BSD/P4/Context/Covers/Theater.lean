module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Compose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Screen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PaintUnit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MotionCoherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Perform

/-!
# Motion action on model sections and slots

The action is a theta: on the nominal restriction of the archimedean
sheaf, an endomorphism after extending to the square-zero extension;
it reduces to zero on dropping the edge component. On represented sections
it is an edge arrow. Laws:

* natural along the quotient by scaled cuts;
* compatible with step and product;
* intertwined by single-gate operations with fixed matrix;
* acts by mask when the scalar baseline goes to the unit.

The construction is the placement argument, including uniform error ranks.
-/
public noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable (h : C.Covers G s)

/-- Placement action on slots. -/
noncomputable def theta (h : C.Covers G s) (u : I → ℝ) (x : I × Cab k → Wrd ↥s)
    (ps : List (Cut (h.wx u).T)) :
    Theta (h.edge u) (h.panel u x ps) := by
  exact h.score.some.song u x ps

lemma theta_π (x) {ps} (hp : h.CutsOK (u := u) ps) :
    (h.theta u x []).Natural (h.theta u x ps) (h.onMap (QSlot.π ((h.ink u).pa x) _)) := by
  exact h.score.some.song_π x hp

lemma theta_step_model (r : J → I) (hr : Lin v (u ∘ r))
    {x y} (hx : (h.wx u).Valid x) (sx : Still x)
    (e : (h.step r hr).word x = y) :
    (h.onStep r hr ((h.inkAlong r hr).model hx e)).Matches
      (h.pull r hr) (h.theta u x []) (h.theta v y []) := by
  exact h.score.some.song_step r hr hx sx e

lemma theta_join_model (hz : C.Covers G z) (d : SplitZone s t z)
    {x y w}
    (p : WX.Limb.Weft (hz.limbL d u) (hz.limbR d u) x y w)
    (hp : hz.FixedPair d p) (sx : Still x) (sy : Still y) (sw : Still w) :
    (hz.onJoin d ((hz.inkPair d u).model p)).Matches
      (hz.tensor d u)
      ((hz.left d).theta u x []) ((hz.right d).theta u y []) (hz.theta u w []) := by
  exact Duet.perform ⟨hz.score.some⟩ (hz.left d).score.some (hz.right d).score.some p hp sx sy sw

lemma theta_eval {x y} (a : Gate (h.wx u).b ↥s) (ha : a.WF)
    {ps} (e : ps = a.cuts (h.wx u).dial) (hp : h.CutsOK ps)
    (sx : Still x) (sy : Still y) {f : ∀ i, WOp (x i) (y i)}
    {d : (h.wx u).T} (hf : (h.wx u).station.Has ps d f)
    (sg : ∀ i, (f i).Single (a.key i)) (mf : FixedMat f)
    {d₀} (le : d ≤ (h.tm u).lin d₀) :
    (h.theta u x ps).Respects (h.theta u y ps)
      (((h.ink u).push ((h.wx u).station.eval ps d f)).trunc (h.tm u) le) := by
  exact h.score.some.song_eval a ha e hp sx sy hf sg mf le

/-- Scalar baseline embeds in the unit, intertwining placement
action with the mask. -/
lemma theta_unit {X : C.exactCat s (mag u k)}
    (r : RepAt (h.panel u (fun _ => 1) []) (reference C.R u s) X)
    (le : h.tm u (reference C.R u s) ≤ .base (h.wx u).ref) :
    (h.edge u).Equivar
      (r.send (h.ink u).unitRep
        ((Γ ((h.ink u).tray (h.wx u).unitTray)).map (homOfLE le)))
      ((h.theta u (fun _ => 1) []).act r) (G.unit (h.base u)) := by
  exact h.score.some.song_unit r le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
