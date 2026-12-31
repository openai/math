module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCalClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Event
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkCoarse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCkMarker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoPermit

/-!
# Geometry for event certificates (Ck6)

The rules of the event calculus follow from geometry of actual beam
directions and licenses for pins. The keys are frequency vectors
modulo soft errors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param Event Code Cal

def Event.Bank.shelf : Bank → Shelf
  | .logic => .logic
  | .write => .write

/-- Group of keys (in a scale), frequency map to it, scenes at each
spacetime point. -/
class EventKit where
  Key : [Scale] → Type
  group [Scale] : AddCommGroup Key
  tone [Scale] : Hy (V 4) → Key
  scene [Scale] : Hy (V 4) → Scene Key

attribute [instance_reducible, instance] EventKit.group
export EventKit (tone scene)

/-- In the chamber and at coarse frequency d through 1000. -/
structure Note [Clock] [Scale] (b : Hy Beam) (d : ℝ) : Prop where
  ch : InCh b.x
  coarse : ∃ r : Hy ℝ, Freq b.k r ∧ Freq0 r d
  cap : d ≤ 1000

variable [Device] [Drum] [Built] [Ribbons] [Badges] [EventKit]

class EventKitOK : Prop where
  tone_congr [Scale] {k p : Hy (V 4)} : Ev (k = p) → tone k = tone p
  scene_congr [Scale] {x y : Hy (V 4)} : Ev (x = y) → scene x = scene y
  tone_add [Scale] (k p : Hy (V 4)) : tone (k + p) = tone k + tone p
  tone_close [Scale] {k p : Hy (V 4)} :
    ‖k - p‖ ≲[sub] hh ^ (-(0.43 : ℝ)) → tone k = tone p

  rules [Scale] {x : Hy (V 4)} : InCh x → Rules (scene x)
  freq [Scale] {b : Hy Beam} {d : ℝ} :
    Note b d → (scene b.x).freq (tone b.k) = max 430 d
  char [Scale] {b : Hy Beam} {d : ℝ} :
    Note b d → 430 < d → NearCone b → (scene b.x).char (tone b.k)
  fast [Scale] {b : Hy Beam} {a : Hy ℝ} {v : ℝ} :
    Note b 1000 → NearCone b → Fire 0.30 a b → Price0 a v →
      (scene b.x).fast (tone b.k) v
  caught [Scale] {b : Hy Beam} {d : ℝ} {a : Hy ℝ} {v : ℝ} :
    Note b d → 488 ≤ d → NearCone b → Catch 0.001 a b → Price0 a v →
      (scene b.x).target (tone b.k) v
  horizon [Scale] {b : Hy Beam} {d : ℝ} :
    Note b d → 488 ≤ d → NearCone b → Horizon b →
      (scene b.x).target (tone b.k) 1000
  ell [Scale] {b : Hy Beam} {d : ℝ} :
    Note b d → (scene b.x).ell (tone b.k) →
      d = 1000 ∧ hh ^ (-(1.990 : ℝ)) ≲[sub] beamSym b
  shift [Scale] {b b' : Hy Beam} {d : ℝ} :
    Note b d → Note b' d → 430 < d → NearCone b → NearCone b' →
    RayRel 0.001 b b' →
    (948 ≤ d → RayRel 0.20 b b') →
    (d = 1000 → RayRel 0.30 b b') →
      Shift (scene b.x) (scene b'.x) (tone b.k) (tone b'.k)
  marked [Scale] {b : Hy Beam} {d : ℝ} {s : Bank} {u : Bool} :
    Note b d → (scene b.x).marked s u (tone b.k) →
      let j := (scene b.x).arm s (tone b.k)
      ∃ (g : Hy Gate) (i : Hy ℤ), StampOn s.shelf g i ∧
        Hot (inFace g i j) (b.polar (armPol u j))
  output [Scale] {b : Hy Beam} {d : ℝ} {u : Bool} :
    Note b d → (scene b.x).output u (tone b.k) →
      ∃ (g : Hy Gate) (i : Hy ℤ), StampOn .logic g i ∧ Hot (outFace g i) (b.polar u)

  matched_price [Scale] {g : Hy Gate} {i : Hy ℤ} {j : Hy (Fin 4)}
      {u : Bool} {a : Hy ℝ} {b : Hy Beam} :
    Stamp g i → Matches (inFace g i j) (b.polar u) → Fire 0.30 a b →
      Ev (volts.target ⟨g, j⟩ ≤ a)
  matched_not_red [Scale] {g : Hy Gate} {i : Hy ℤ} {u : Bool} {b : Hy Beam} :
    StampOn .logic g i → Matches (outFace g i) (b.polar u) → ¬ Horizon b

export EventKitOK (tone_congr scene_congr tone_add tone_close matched_price matched_not_red)

variable [EventKitOK] [Scale] {b : Hy Beam} {d : ℝ}

namespace Note
export EventKitOK (freq char fast caught horizon ell shift marked output)

lemma rules (h : Note b d) : Rules (scene b.x) := EventKitOK.rules h.ch

lemma zero (h : Note b d) : tone b.k = 0 ↔ d ≤ 430 := by
  constructor
  · intro e
    have := h.freq
    rw [e, h.rules.at_zero] at this
    exact (le_max_right _ _).trans this.ge
  · intro e
    by_contra n
    exact (h.rules.lower n).ne' (h.freq.trans (max_eq_left e))
end Note

lemma tone_zero : tone 0 = 0 := by
  have e := tone_add 0 0
  rw [zero_add] at e
  exact (add_left_cancel (e.symm.trans (add_zero _).symm))

lemma tone_neg (k : Hy (V 4)) : tone (-k) = -tone k :=
  neg_eq_of_add_eq_zero_right (by rw [← tone_add]; simp only [add_neg_cancel, tone_zero]) |>.symm

lemma tone_sub (k p : Hy (V 4)) : tone (k - p) = tone k - tone p := by
  simp only [sub_eq_add_neg]
  rw [tone_add, tone_neg]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
