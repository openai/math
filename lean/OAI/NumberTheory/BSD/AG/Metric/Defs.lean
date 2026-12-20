module
public import OAI.NumberTheory.BSD.AG.Metric.PointDefs
public import OAI.NumberTheory.BSD.AG.Curve.Theta
public import OAI.NumberTheory.BSD.AG.Stage.Defs

/-!
# Metric on theta-like lines

For lines built strictly out of pullbacks of the theta line along
maps commuting with doubling, use likewise the pullback metric.
This is well defined (including compatibility across **different**
such lines via rigidified isomorphism), as we prove separately.
The metric is given on complex points, at all worlds, even when
the line and sections themselves are over some smaller field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.stage
open RankCircuits RankCircuits.EC ShaFiniteness

variable {E : Geo} {A : Type} [CommRing A] {t : Bool} {J : Scope}

/-- Line and metric built out of theta pulls. -/
inductive Builds : Line (stage E A t J) → (World → stage E A t J (.of ℂ) → ℝ) → Prop
  | zero : Builds 0 (fun _ _ => 1)
  | add {L M m n} : Builds L m → Builds M n →
      Builds (L + M) (fun w x => m w x * n w x)
  | neg {L m} : Builds L m → Builds (-L) (fun w x => (m w x)⁻¹)
  | theta {G : Geo} {f : Hom (stage E A t J) (Curve G)} :
      f.comp (mul E A t J 2) = (2 : ℤ) • f →
      Builds ((Curve.θ G).pull f) (fun w x => green G w (Curve.toPt G (f x)))

/-- Line built out of theta pulls. -/
def Thetalike (L : Line (stage E A t J)) : Prop := ∃ m, Builds L m

open Classical in
/-- Norm of the raw frame at this point. Use on theta-like lines. -/
@[irreducible]
def metric (L : Line (stage E A t J)) : World → stage E A t J (.of ℂ) → ℝ :=
  if h : Thetalike L then h.choose else fun _ _ => 1

/-- Pointwise norm. -/
def fee (L : Line (stage E A t J)) (w : World) (s : Val (stage E A t J))
    (x : stage E A t J (.of ℂ)) : ℝ :=
  w.v (s x) * metric L w x

/-- Sup norm on a fiber. Use for sections of theta-like lines. -/
def sNorm (L : Line (stage E A t J)) (e : A →+* ℂ)
    (w : World) (s : Val (stage E A t J)) : ℝ :=
  ⨆ x, fee L w s (e,x)

end OAI.NumberTheory.BSD.AG.stage
