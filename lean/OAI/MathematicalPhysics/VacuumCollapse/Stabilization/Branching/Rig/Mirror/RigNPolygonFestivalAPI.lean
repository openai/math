module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror.Strong
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Play.RigNPolygonPlayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.RigMPotentialDesignAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror

/-!
# The strong scaffold

Statement of the polygon construction used in strong placement (Nb).
After timing the circuit and requesting the scales we accept a prelude
specifying the external legs and their calibration freedom. We return
the entire placed springboard: players equipped with legs, and the
geometry/clearance conclusions for use in identifying the ray paths.
This is set up in the challenge format of `Forte.Hire`, which we are
working toward contradicting. So, we get a bad family above our dials,
and it is on that family we must eventually win.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig

open Set Cal SmoothBranching.Rig.Strong SmoothBranching.Bichar SmoothBranching.Ultra
open SmoothBranching.Hb (Arm)
open scoped Matrix.Norms.Elementwise

sb_fix_matrix

namespace Festival

def model (f : Forte) (s : Tune) (x : Param) : Met :=
  Cyl.gi (f.g (Forte.dial s.b x))

/-- The slot taps align with echoes of the host before repetition. -/
structure Timed (f : Forte) (c : ScorePlan) (A : ℝ) (s : Hy Tune) : Prop where
  style : Tune.Style s
  plan : Ev (s.toScorePlan = c)
  tempo : Ev (s.A = A)
  bar : Ev (∃ n : ℤ, s.H = n * Cyl.shift f.p)
  pin : Ev (∀ x ∈ cube, Forte.dial s.b x ∈ f.basis.K)

/-- Input at gates. -/
structure Offers (f : Forte) (w M : ℝ) (s : Hy Tune) (F : Hy (Param → Prelude)) : Prop where
  family : Ev (Prelude.Family F cube s)
  style {x : Hy Param} : Ev (x ∈ cube) → Prelude.Style (F x) s w M (model f s x)
  write {x : Hy Param} {a : Hy Arm} :
    Ev (x ∈ cube) → Ev (a ∈ s.c.arms) → Ev (¬ a.gate.Emits) → ‖(F x).x a.gate‖ ≐ 1
  trail {x : Hy Param} {a : Hy Arm} {u : Hy ℝ} :
    Ev (x ∈ cube) → Ev (a ∈ s.c.arms) →
    Ev (u ∈ uIcc (s.gateTime w a.gate) (s.termTime a)) →
    ‖(ray (model f s x) (s.gateTime w a.gate) ((F x).seat a) u).2‖ ≐ 1
  swing {x : Hy Param} {a : Hy Arm} :
    Ev (x ∈ cube) → Ev (a ∈ s.c.arms) →
    dist ((F x).back s w (model f s x) a) ((F 0).back s w (model f s 0) a) ≲ s.b ^ 2000

def delay (s : Tune) (d : Param) (t : Tick) : ℝ :=
  (Key.shim (s.rep t)).read d

/-- Played on the barrier family. Slots for cuts and hinges are fixed
throughout that family. -/
structure Tour where
  n : ℕ
  B : ℝ
  W : ℝ
  a : KitFamily Param
  d : Bad Param
  p : Param → Player
  wick : Param → Wick
  slots : Slots

structure Tour.Setup [SiteCore] (t : Tour) (m : Brief) (f : Forte)
    (R : Profile.Long) (β τ : ℝ) (s : Tune) : Prop where
  period : s.P = Cyl.shift (f.p * t.n)
  order : f.Order m t.n (R.p s.L) t.B s.b s.r t.a
  trouble : f.Trouble m t.n t.B t.W s.b s.r t.a t.d
  spots {x} : x ∈ t.d.T →
    slotSet (t.a.d (t.d.σ x)) = (t.p x).z '' {i | s.Spot i}
  play : Play.PlayerFamily t.d.T t.p s (R.p s.L)
    (s.amp β τ ∘ t.d.σ) (delay s ∘ t.d.σ) (fun x => (t.d.shell x).i)

/-- Geometry for a player. Includes roundness for emitters near
the vertex and similarly orientated. -/
structure Equipped (s : Hy Tune) (w M : ℝ) (F : Hy Prelude)
    (p : Hy Player) (e : Hy Wick) (g G : Hy Met) (slots : Hy Slots) : Prop where
  booth : Booth p.toDrum e s w F g slots
  style : Player.Style p s M G
  live : Live p e s g G
  ward : Ward p s g G
  round {i : Hy Tick} {v : Hy Vertex} :
    Ev (s.Corner i) → (dist v.x (p.z i) ≺ 1) → (‖v.E - (p.v i).E‖ ≺ 1) →
    Ev (IsRound (G v.x) (v.E.col 0) 0.0001)

structure Itinerary [SiteCore] (m : Brief) (f : Forte) (R : Profile.Long) (w M β τ : ℝ)
    (s : Hy Tune) (F : Hy (Param → Prelude)) (t : Hy Tour) : Prop where
  window : Near Filter.atTop t.B
  huge : 1 ≺[Budget.level 1] t.B
  setup : Ev (t.Setup m f R β τ s)
  equipped {x : Hy Param} : Ev (x ∈ t.d.T) →
    Equipped s w M (F (t.d.σ x)) (t.p x) (t.wick x)
      (model f s (t.d.σ x)) (t.d.shell x).i t.slots

end Festival
open Festival

class FestivalAPI [SiteCore] : Prop where
  arrange {m : Brief} {f : Forte} (R : Profile.Long)
      {c : ScorePlan} {w M β τ A : ℝ} :
    m.Valid → f.Hire m → c.Good → 0 < w → 2 ≤ M → 0 < τ → τ < β → 0 < A →
    ∃ s : Hy Tune, Timed f c A s ∧
      ∀ F : Hy (Param → Prelude), Offers f w M s F → ∃ t, Itinerary m f R w M β τ s F t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Mirror
