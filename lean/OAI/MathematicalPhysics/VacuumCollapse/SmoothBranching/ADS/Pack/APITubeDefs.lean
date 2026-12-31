module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBasics

/-!
# Changes and unions of tubes
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

/-- The sum of the two spaces. -/
def Blend {A : Type} [Add A] (P Q : A → Prop) (z : A) : Prop :=
  ∃ x y, P x ∧ Q y ∧ z = x+y

theorem Blend.map {A B : Type} [Add A] [Add B] {P Q : A → Prop} {R S : B → Prop}
    {z : A} (h : Blend P Q z) (f : A → B) (hP : ∀ ⦃x⦄, P x → R (f x)) (hQ : ∀ ⦃x⦄, Q x → S (f x))
    (hadd : ∀ ⦃x y⦄, P x → Q y → f (x+y) = f x + f y) : Blend R S (f z) :=
  let ⟨_, _, h₁, h₂, e⟩ := h
  ⟨_, _, hP h₁, hQ h₂, (congrArg f e).trans (hadd h₁ h₂)⟩

variable [Zoom]

/-- Two rows in a common frame; either coincident, or separated times
(so the tubes are orthogonal). -/
structure RowPair (p : ℝ) (s s' : RayRow) : Prop where
  fst : RowGood p s
  snd : RowGood p s'
  frame : s.r = s'.r
  gap : s = s' ∨ ExactPrice 0 (s.τ - s'.τ)

theorem RowGood.refl {p : ℝ} {s : RayRow} (h : RowGood p s) : RowPair p s s :=
  ⟨h,h,rfl,Or.inl rfl⟩

/-- Changes of the row data that preserve membership of a tube. -/
structure RowNear (p : ℝ) (s s' : RayRow) : Prop where
  frame : Price p (s.r.1 - s'.r.1)
  time : Price (-p) (s.F 0 * (s.τ - s'.τ))
  freq : Price (-p) (s.F - s'.F)
  ang : Price (-p) (s.G - s'.G)

def RayRow.rotate (s : RayRow) (r : KS3) : RayRow :=
  { s with r := r * s.r }

def RayRow.shift (s : RayRow) (t : K) : RayRow :=
  { s with τ := t + s.τ }

def RayRow.dilate (s : RayRow) (a : K) : RayRow :=
  { s with τ := a * s.τ, F := fun φ => s.F φ / a }

/-- Polar-tube condition directly on a film (so `Tube` is essentially
`PolarTube` applied to `polar s.r a`). -/
structure PolarTube (p : ℝ) (s : RayRow) (g : Film) : Prop where
  lifts : Lifts g
  periodic (E φ z : K) {k : K} : IntK k → g (E, φ + 2*K.pi*k, z) = g (E, φ, z)
  support (E φ z : K) : g (E, φ, z) ≠ 0 →
    Price (-p) (E - s.F φ) ∧ Price (-p) (s.F 0 * z)
  hol : FilmHol p s (s.F 0) (fun _ => -s.τ) g

/-- Inner product in either film representation. -/
def filmIP (f g : Film) : KC :=
  ∫ᶻ φ in 0..2*K.pi, ∫ᶻ z in -1..1, ∫ᶻ t, kip (f (t,φ,z)) (g (t,φ,z))

/-- Union tube on profiles. Intended for `RowPair`. -/
abbrev BlendTube (p : ℝ) (s s' : RayRow) : Rad → Prop :=
  Blend (Tube p s) (Tube p s')

/-- Union tube on scalar wall fields. -/
def BlendWall (q u : K) (p : ℝ) (s s' : RayRow) (f : KCyl → KC) : Prop :=
  Blend (WallTube q u p s) (WallTube q u p s') (Function.curry f)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
