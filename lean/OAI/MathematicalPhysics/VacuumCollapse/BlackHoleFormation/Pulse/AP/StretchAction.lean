module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnBasic

/-! # Action properties of stretches and zooms -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

namespace State

private lemma fields {s s' : State} (ha : ∀ i, s.a i = s'.a i)
    (hb : ∀ i, s.b i = s'.b i) (hc : ∀ i, s.c i = s'.c i)
    (ht : ∀ i, s.t i = s'.t i) (hq : ∀ i, s.q i = s'.q i)
    (hp : ∀ j, s.ψ j = s'.ψ j) : s = s' :=
  ext_ψ (Conn.ext (funext ha) (funext hb) (funext hc) (funext ht) (funext hq)) (fun j _ => hp j)

public section

attribute [local simp] stretch_a stretch_b stretch_c stretch_t stretch_q stretch_ψ
  zoom_a zoom_b zoom_c zoom_t zoom_q zoom_ψ turn_a turn_b turn_c turn_t turn_q turn_ψ

@[simp] lemma stretch_one (s : State) : s.stretch 1 = s := by
  apply fields <;> intro <;> simp

lemma stretch_mul (r t : ℝ) (s : State) : s.stretch (r * t) = (s.stretch t).stretch r := by
  apply fields <;> intro <;> simp [mul_pow, mul_assoc]

lemma turn_stretch (d : ℂ) (r : ℝ) (s : State) :
    (s.turn d).stretch r = (s.stretch r).turn d := by
  apply fields <;> intro <;> simp [mul_left_comm]

@[simp] lemma zoom_one (s : State) : s.zoom 1 = s := by
  apply fields <;> intro <;> simp

lemma zoom_mul (r t : ℝ) (s : State) : s.zoom (r * t) = (s.zoom t).zoom r := by
  apply fields <;> intro <;> simp [mul_zpow, mul_assoc]

lemma turn_zoom (d : ℂ) (r : ℝ) (s : State) :
    (s.turn d).zoom r = (s.zoom r).turn d := by
  apply fields <;> intro <;> simp [mul_left_comm]

lemma stretch_zoom (r t : ℝ) (s : State) :
    (s.stretch r).zoom t = (s.zoom t).stretch r := by
  apply fields <;> intro <;> simp [mul_left_comm]

end
end State

public section

namespace Pt
variable (r : ℝ) (p : Pt)

@[simp] lemma zoom_v : (p.zoom r).v = r * p.v := rfl
@[simp] lemma zoom_w : (p.zoom r).w = r⁻¹ * p.w := rfl
@[simp] lemma zoom_u : (p.zoom r).u = p.u := rfl

@[simp] lemma zoom_one : p.zoom 1 = p := by
  simp only [zoom, inv_one, one_mul]

lemma zoom_mul (r t : ℝ) (p : Pt) : p.zoom (r * t) = (p.zoom r).zoom t :=
  Prod.ext (Prod.ext (by change r * t * p.v = t * (r * p.v); ring)
    (by change (r * t)⁻¹ * p.w = t⁻¹ * (r⁻¹ * p.w); rw [mul_inv_rev, mul_assoc])) rfl

lemma zoom_turn (d : ℂ) (r : ℝ) (p : Pt) : (p.turn d).zoom r = (p.zoom r).turn d := rfl

end Pt

namespace Stretch
variable (r v₀ : ℝ) (p : Pt)

@[simp] lemma time_v : (time r v₀ p).v = v₀ + r ^ 2 * p.v := rfl
@[simp] lemma time_w : (time r v₀ p).w = p.w := rfl
@[simp] lemma time_u : (time r v₀ p).u = p.u := rfl

lemma time_turn (d : ℂ) : time r v₀ (p.turn d) = (time r v₀ p).turn d := rfl

end Stretch

variable {s : Pt → State}

lemma IsEquiv.stretch (hs : IsEquiv s) (r v₀ : ℝ) :
    IsEquiv (fun p => (s (Stretch.time r v₀ p)).stretch r) := by
  intro p hp d hd
  dsimp only
  rw [Stretch.time_turn, hs (Stretch.time r v₀ p) hp d hd, State.turn_stretch]

lemma IsEquiv.zoom (hs : IsEquiv s) (r : ℝ) :
    IsEquiv (fun p => (s (p.zoom r)).zoom r) := by
  intro p hp d hd
  dsimp only
  rw [Pt.zoom_turn, hs (p.zoom r) hp d hd, State.turn_zoom]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
