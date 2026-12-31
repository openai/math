module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Lamp
public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgePulse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
public import OAI.NumberTheory.Langlands.Profile.ZoomBasic

/-!
# Light: transpose

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

namespace Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D}
  {d : D} {a b : Pole K} {F G : Profile K} {r : ℝ}


section
variable (p)
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

@[simp] lemma turn_x : p.turn.x = p.y := rfl
@[simp] lemma turn_y : p.turn.y = p.x := rfl
@[simp] lemma turn_u : p.turn.u = p.v := rfl
@[simp] lemma turn_v : p.turn.v = p.u := rfl
@[simp] lemma turn_f : p.turn.f = p.f := rfl
@[simp] lemma turn_w : p.turn.w = p.w := rfl

@[simp] lemma turn_z (F) : p.turn.z F = p.z F.dual := rfl
lemma turn_cut (x) : p.turn.cut x = p.cut (fun i => x (!i)) := add_comm ..

@[simp] lemma turn_turn : p.turn.turn = p := by
  cases p
  simp [turn]

@[simp] lemma turn_wide : p.turn.Wide r d ↔ p.Wide r d := and_comm

end

lemma Lit.turn [R.Valid] (l : p.Lit R) : p.turn.Lit R where
  clear := l.clear
  u_cut d a := by rw [turn_u,turn_cut,l.v_cut]; rfl
  v_cut d a := by rw [turn_v,turn_cut,l.u_cut]; rfl
  f_cut d a := by rw [turn_f,turn_cut,l.f_cut]
  f_nonneg := l.f_nonneg
  meet h d := by
    rw [turn_w,turn_cut,turn_cut]
    exact l.meet (by funext i; exact congrFun h (!i)) d
  small := l.small
  length d := by rw [mul_comm (max _ _)]; exact l.length d
  pull g h d := by
    rw [turn_cut]
    refine l.pull g.dual ?_ d
    exact fun i => h (!i)
  upper g d := by
    rw [mul_comm (max _ _),turn_u,turn_v]
    simpa using! l.upper g.dual d
  high h x y := by
    rw [mul_comm (_ - _) (_ - _),turn_u,turn_v]
    simpa [R.energy_dual h.gentle] using! l.high h.dual y x
  guard t f g k x y := by
    rw [turn_cut,turn_cut,turn_cut]
    exact l.guard (Rates.pulse_flip t) f.dual g.dual k.dual y x
  read g d N := by
    rw [turn_z,l.read g.dual,turn_w,turn_x,turn_y]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro h a b r
      rw [sup_comm]
      exact h _ _ r.dual
    · intro h a b r
      rw [sup_comm]
      exact h _ _ (by simpa using r.dual)

end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
