module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Code
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Transport

/-! # Evaluation of lifted maps: transport and branching -/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter NC

universe u
variable {α β : Type u} {C : Ctx α} {D : Ctx β} {m m' : NC.Mode}

theorem Below.runs {γ : Type*} [Encode γ] {x : α → γ}
    (h : Below m m') (hx : Runs m C x) :
    Runs m' C x := by
  cases m
  · exact hx.up
  cases m'
  · exact False.elim h
  exact hx.rate_mono h

theorem Below.runsR {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X] {x : α → X}
    (h : Below m m') (hx : RunsR m C x) :
    RunsR m' C x := by
  cases m
  · exact hx.up
  cases m'
  · exact False.elim h
  exact hx.rate_mono h

namespace RunsLift

variable {d : ℕ} {x y : α → Lift d ℂ}

@[nc_via] theorem up (h : RunsLift .nc C x) : RunsLift m C x :=
  h.mono (Below.nc _)

@[nc_forward] theorem lift {p} (h : RunsLift m C x) (e : Ext C D p) :
    RunsLift m D (fun b => x (p b)) :=
  fun _ _ _ e' => h (e.trans e')

theorem on (h : RunsLift m C x) (s : Set α) : RunsLift m (C.on s) x :=
  h.lift (Ext.on C s)

theorem of_false (h : ∀ᶠ _ in C.l, False) : RunsLift m C x :=
  one.congr (h.mono fun _ => False.elim)

theorem cases {p : α → Prop} (hp : Runs m C p)
    (ht : RunsLift m (C.on {a | p a}) x)
    (hf : RunsLift m (C.on {a | ¬ p a}) x) :
    RunsLift m C x := by
  intro β D k e m' h y hy
  have hk := h.runs (hp.lift e)
  let et := Ext.on D {b | p (k b)}
  let ef := Ext.on D {b | ¬ p (k b)}
  obtain ⟨ht₁, ht₂⟩ := ht ((e.trans et).of_on D.mem_on) h (hy.lift et)
  obtain ⟨hf₁, hf₂⟩ := hf ((e.trans ef).of_on D.mem_on) h (hy.lift ef)
  exact ⟨RunsR.cases hk ht₁ hf₁, RunsR.cases hk ht₂ hf₂⟩

theorem ite_on {p : α → Prop} [DecidablePred p] (hp : Runs m C p)
    (hx : RunsLift m (C.on {a | p a}) x) (hy : RunsLift m (C.on {a | ¬ p a}) y) :
    RunsLift m C (fun a => if p a then x a else y a) :=
  cases hp (hx.congr (C.mem_on.mono fun _ h => (ite_eq_left h).symm))
    (hy.congr (C.mem_on.mono fun _ h => (ite_eq_right h).symm))

@[nc] theorem ite {p : α → Prop} [DecidablePred p] (hp : Runs m C p)
    (hx : RunsLift m C x) (hy : RunsLift m C y) :
    RunsLift m C (fun a => if p a then x a else y a) :=
  ite_on hp (hx.on _) (hy.on _)

theorem of_subtype {s : Set α} (hs : ∀ᶠ a in C.l, a ∈ s)
    (h : RunsLift m (C.pull (Subtype.val : s → α)) (fun a => x a.val)) :
    RunsLift m C x := by
  intro β D p e m' hm y hy
  let t := {b | p b ∈ s}
  have ht : ∀ᶠ b in D.l, b ∈ t := e.tendsto.eventually hs
  have et := Ext.pull D (Subtype.val : t → β)
  obtain ⟨h₁, h₂⟩ := h (Ext.of_pull (p := fun b => ⟨p b.val, b.property⟩) (e.trans et))
    hm (hy.lift et)
  exact ⟨RunsR.of_subtype ht h₁, RunsR.of_subtype ht h₂⟩

end RunsLift

end OAI.MathematicalPhysics.NewtonianGravity.Three
