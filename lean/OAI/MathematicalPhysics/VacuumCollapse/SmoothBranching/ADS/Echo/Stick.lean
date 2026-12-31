module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Palette

/-!
# Using family estimates on individual arcs

Part of the reflecting construction (see ADS `qecho`, `qpackwall`).
When applying a solver or estimate for families to obtain analytic
motion along some curve, we are *not* asking for joint liftability in
a curve parameter and a field variable. We can pack the curve into a
family with a discrete (`Reps.standard`) parameter type.

`Family.curve k P f`: one path in plan space, motion `f` on null coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Wave Wave.Lab

section
variable [Zoom]

/-- Arc parameter with standard representatives. -/
structure Stick where
  val : K

instance : Reps Stick Stick := .standard _

namespace Stick
variable {A B R S : Type} [Reps A R] [Reps B S]

theorem reads_iff {t : Stick} {x : Hy Stick} : Reads t x ↔ Ev (x = t) :=
  Iff.rfl

theorem lifts (φ : Stick → A) : Lifts φ :=
  ⟨fun x => rep (φ x), fun _ _ _ h =>
    (.rep _ : Reads ..).congr ((reads_iff.mp h).mono fun e => by rw [e])⟩

/-- To lift jointly with a discrete parameter, just lift at fixed parameter. -/
theorem liftsOn {U : Set (Stick × A)} {φ : Stick × A → B}
    (h : ∀ t, LiftsOn (fun a => φ (t, a)) {a | (t, a) ∈ U}) : LiftsOn φ U :=
  ⟨fun x => (h x.1).model x.2, fun _ ha _ hx =>
    ((h _).models ha hx.snd).congr ((reads_iff.mp hx.fst).mono fun e => by dsimp only; rw [e])⟩

/-- Variant convenient when the domain in the parameter is `delta`. -/
theorem liftsOn_delta {U : Set (Stick × A)} {φ : Stick × A → B}
    (hU : ∀ p ∈ U, p.1.val ∈ delta)
    (h : ∀ t : Stick, t.val ∈ delta →
      LiftsOn (fun a => φ (t, a)) {a | (t, a) ∈ U}) : LiftsOn φ U := by
  apply liftsOn
  intro t
  by_cases ht : t.val ∈ delta
  · exact h t ht
  · exact ⟨(h ⟨0⟩ zero_mem_delta).model, fun a ha => (ht (hU (t, a) ha)).elim⟩

end Stick
end

variable [Request] [Design] [Block] [Loom]

namespace Family

def curve (k : ℝ) (P : K → Plan) (f : K → K → K) : Family Stick where
  k := k
  plan t := P t.val
  dom := {t | t.val ∈ delta}
  paths μ g := μ = Stick.mk ∧ g = f

variable {k w : ℝ} {P : K → Plan} {f : K → K → K}

theorem curve_path : (curve k P f).paths Stick.mk f :=
  ⟨rfl, rfl⟩

theorem valid_curve : (curve k P f).Valid ↔
    (∀ t ∈ delta, (P t).Valid k) ∧ Strip.Slide (fun t => (P t).s) k f := by
  refine ⟨fun h => ⟨fun t => h.plan ⟨t⟩, h.slide curve_path⟩, ?_⟩
  rintro ⟨h, hf⟩
  exact {
    lower := (h 0 zero_mem_delta).lower
    plan := fun _ => h _
    joint :=
      ⟨Stick.liftsOn_delta (fun _ => id) (fun _ ht => ((h _ ht).strip.liftL).restrict _),
       Stick.liftsOn_delta (fun _ => id) (fun _ ht => ((h _ ht).strip.step.lifts).restrict _)⟩
    mapsTo := by rintro _ _ ⟨rfl, rfl⟩ _ ht; exact ht
    slide := by rintro _ _ ⟨rfl, rfl⟩; exact hf
  }

theorem item_curve {B T : Type} [Prices B] [Arcs B] [Reps B T] {b : Stick → B} :
    (curve k P f).Item w b ↔
      (∀ t ∈ delta, Price w (b ⟨t⟩)) ∧ Arc (fun t => b ⟨t⟩) := by
  refine ⟨fun h => ⟨fun t => h.price ⟨t⟩, h.arc curve_path⟩, ?_⟩
  rintro ⟨hp, ha⟩
  exact ⟨fun _ => hp _, (Stick.lifts b).restrict _, by rintro _ _ ⟨rfl, rfl⟩; exact ha⟩

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem bulk_curve {u : Stick → TField A} :
    (curve k P f).Bulk w u ↔
      (∀ t ∈ delta, (P t).Bulk k (u ⟨t⟩)) ∧
      (∀ t ∈ delta, ∀ θ x, x ∈ kTube → Price w (u ⟨t⟩ θ x)) ∧
      (∀ θ x, x ∈ kTube → Arc (fun t => u ⟨t⟩ θ (Box.turnT (f t) x))) := by
  refine ⟨fun h => ⟨fun t => h.bulk ⟨t⟩, fun t => h.price ⟨t⟩, h.arc curve_path⟩, ?_⟩
  rintro ⟨h, hp, ha⟩ i
  refine ⟨fun _ ht => h _ ht i, fun _ ht θ x hx => Cart.price_iff.mp (hp _ ht θ x hx) i,
    Stick.liftsOn_delta (fun _ hx => hx.1) (fun _ ht =>
      (h _ ht i).regular.liftsOn.mono fun _ hx => hx.2), ?_⟩
  rintro _ _ ⟨rfl, rfl⟩ θ x hx
  exact Cart.arc_iff.mp (ha θ x hx) i

theorem face_curve {u : Stick → WField A} :
    (curve k P f).Face w u ↔
      (∀ t ∈ delta, (P t).Face k (u ⟨t⟩)) ∧
      (∀ t ∈ delta, ∀ θ x, Price w (u ⟨t⟩ θ x)) ∧
      (∀ θ x, Arc (fun t => u ⟨t⟩ θ (Box.turnW (f t) x))) := by
  refine ⟨fun h => ⟨fun t => h.face ⟨t⟩, fun t => h.price ⟨t⟩, h.arc curve_path⟩, ?_⟩
  rintro ⟨h, hp, ha⟩ i
  refine ⟨fun _ ht => h _ ht i, fun _ ht θ x => Cart.price_iff.mp (hp _ ht θ x) i,
    Stick.liftsOn_delta (fun _ hx => hx.1) (fun _ ht =>
      (h _ ht i).regular.liftsOn.mono fun _ hx => hx.2), ?_⟩
  rintro _ _ ⟨rfl, rfl⟩ θ x
  exact Cart.arc_iff.mp (ha θ x) i

end Family

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
