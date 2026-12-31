module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTime
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Envelope calculus

Basic operations and examples for the time envelopes of `Time`. Also
`LocalEnv.uniform` for interpreting the local condition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

public section
noncomputable section

open scoped Price

variable {G : Gauge} {u v : ℋ (ℝ → ℝ)} {a : ℋ ℝ}

theorem LocalEnv.mul (hu : G.LocalEnv u) (hv : G.LocalEnv v) :
    G.LocalEnv (fun t => u t * v t) where
  pos := by
    evt [hu.pos, hv.pos] with h k
    exact fun t => mul_pos (h t) (k t)
  near h := (hu.near h).mul (hv.near h)

/-- The infinitesimal condition applies on some appreciable scale. -/
theorem LocalEnv.uniform (hu : G.LocalEnv u) :
    ∃ C : ℋ ℝ, G.Dom C 1 ∧ Ev (1 ≤ C ∧
      ∀ t s, |s - t| ≤ C⁻¹ → u s ≤ C * u t) := by
  apply Dom.underspill (p := fun C => ∀ t s, |s - t| ≤ C⁻¹ → u s ≤ C * u t)
  intro C hc hone
  rw [Ev.forall_iff]; intro t
  rw [Ev.forall_iff]; intro s
  rw [Ev.imp_iff]; intro h
  have nh : ¬ G.Dom (1 : ℋ ℝ) (s - t) := by
    intro he
    have hx := he.mul_left C
    simp only [mul_one] at hx
    apply hc
    apply hx.mono
    evt [h, hone]
    price
  evt [(hu.near nh).factor_big hc, hu.pos, hone] with e p c
  price [p t]

theorem StepEnv.const (h : Ev (0 < a)) : G.StepEnv (fun _ => a) where
  pos := h.mono fun h _ => h
  near _ := Dom.refl
  past _ := Dom.refl

theorem StepEnv.one : G.StepEnv 1 :=
  StepEnv.const (Ev.all zero_lt_one)

theorem StepEnv.mul (hu : G.StepEnv u) (hv : G.StepEnv v) :
    G.StepEnv (fun t => u t * v t) where
  toLocalEnv := hu.toLocalEnv.mul hv.toLocalEnv
  past h := (hu.past h).mul (hv.past h)

theorem StepEnv.soft (hu : G.StepEnv u) : G.SoftEnv u where
  toLocalEnv := hu.toLocalEnv
  bounded := by
    rw [Ev.forall_iff]; intro t
    obtain ⟨C, -, h⟩ := Dom.uniform
      (x := u) (a := fun _ => u t) (p := fun s => s ≤ t) (fun _ hs => hu.past hs)
    evt [h]
    exact ⟨_, fun _ hs => (le_abs_self _).trans (h.2 _ hs)⟩
  power := ⟨0, by intro t s h; simpa using hu.past h⟩

theorem StepEnv.const_mul (hu : G.StepEnv u) (h : Ev (0 < a)) :
    G.StepEnv (fun t => a * u t) := (StepEnv.const h).mul hu

theorem StepEnv.exp (hn : Ev (0 ≤ a)) (h : G.Dom a 1) :
    G.StepEnv (fun t => Real.exp (a * t)) where
  pos := Ev.all (fun _ => Real.exp_pos _)
  past hx := Dom.of_le (by
    evt [hx, hn]
    price +logs)
  near {t s} he := by
    have hl : Ev (a * (s - t) ≤ 1) := by
      by_contra hg
      rw [← Ev.not_iff] at hg
      have hm := h.mul_right (s - t)
      simp only [one_mul] at hm
      apply he
      apply hm.mono_left
      evt [hg]
      price
    apply Dom.of_const (C := Real.exp 1)
    evt [hl]
    price +logs

theorem SoftEnv.const (h : Ev (0 < a)) : G.SoftEnv (fun _ => a) :=
  (StepEnv.const h).soft

theorem SoftEnv.one : G.SoftEnv 1 := StepEnv.one.soft

theorem SoftEnv.mul (hu : G.SoftEnv u) (hv : G.SoftEnv v) :
    G.SoftEnv (fun t => u t * v t) where
  toLocalEnv := hu.toLocalEnv.mul hv.toLocalEnv
  bounded := by
    evt [hu.pos, hv.pos, hu.bounded, hv.bounded] with f g h k
    intro t
    obtain ⟨x, hx⟩ := h t
    obtain ⟨y, hy⟩ := k t
    exact ⟨x*y, fun s hs =>
      mul_le_mul (hx s hs) (hy s hs) (g s).le ((f s).le.trans (hx s hs))⟩
  power := by
    obtain ⟨m, hm⟩ := hu.power
    obtain ⟨n, hn⟩ := hv.power
    refine ⟨m+n, fun h => ((hm h).mul (hn h)).congr_right (Ev.all ?_)⟩
    intro
    rw [pow_add, mul_mul_mul_comm]

theorem SoftEnv.const_mul (hu : G.SoftEnv u) (h : Ev (0 < a)) :
    G.SoftEnv (fun t => a * u t) := (SoftEnv.const h).mul hu

/-- On intervals of limited length we can freeze at the right endpoint. -/
theorem SoftEnv.short (hu : G.SoftEnv u) {s t : ℋ ℝ}
    (hle : Ev (s ≤ t)) (hd : G.Dom (t - s) 1) : G.Dom (u s) (u t) := by
  obtain ⟨m, hm⟩ := hu.power
  apply (hm hle).trans
  have hw : G.Dom (1 + t - s) 1 := by
    simp only [add_sub_assoc]
    exact Dom.refl.add hd
  simpa using (hw.pow m).mul_left (u t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
