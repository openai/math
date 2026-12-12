module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard

open OAI.NumberTheory.Transcendence.Schanuel.CAT Metric

/- Recentering for unit disk. -/
open Classical in
def pivotCircle (z : ℂ) : C(Circle, Circle) :=
  if h : z ∈ ball 0 1 then OAI.Analysis.Harmonic.discMove.circle z h
  else if h : z ∈ sphere 0 1 then .const _ ⟨z,h⟩ else .const _ 1

lemma fill_pivot {X : Type*} [MetricSpace X] [WSpace X] (u : C(Circle, X)) (z : ℂ) :
    fill u z = wCenter (u.comp (pivotCircle z)) := by
  rw [fill,pivotCircle]
  split_ifs
  · rfl
  · exact (wCenter_const _).symm
  · exact (wCenter_const _).symm

section
variable [M : World] {a : ★ Arena}

abbrev CircleFactor := ★ Circle
@[implicit_reducible] def CircleFactor.z (w : CircleFactor) : ★ ℂ := ☆(w : ℂ)
@[implicit_reducible] def CircleFactor.pivot (z : ★ ℂ) (w : CircleFactor) : CircleFactor := ☆(pivotCircle z w)

namespace Wire

@[implicit_reducible] def Field (a : ★ Arena) (A : Wire) := ★ (ℂ → a A.X)
@[implicit_reducible] def Rim (a : ★ Arena) (A : Wire) := ★ C(Circle,a A.X)

variable {A : Wire}

namespace Field

@[coe, implicit_reducible] def atZ (x : A.Field a) (z : ★ ℂ) : A.Register a := ☆(x z)
instance : CoeFun (A.Field a) (fun _ => ★ ℂ → A.Register a) := ⟨atZ⟩

@[implicit_reducible] def WireDisk (R : ★ ℝ) (x : A.Field a) : Prop :=
  ☆(WHolo x (closedBall 0 R))

end Field

namespace Rim

@[coe, implicit_reducible] def atSpoke (u : A.Rim a) (w : CircleFactor) : A.Register a := ☆(u w)
instance : CoeFun (A.Rim a) (fun _ => CircleFactor → A.Register a) := ⟨atSpoke⟩

@[implicit_reducible] def hub (u : A.Rim a) : A.Register a := ☆(wCenter u)
@[implicit_reducible] def film (u : A.Rim a) : A.Field a := ☆(fill u)

end Rim

end Wire
end

namespace RegisterModel

variable [M : World] [Arith M] [ExactWireKit M] {a : ★ Arena} {ρ : ★ ℝ} {t : Temp} {A : Wire}

/-- On a closed disk inclusive boundary. -/
def DiskRep (b : RegisterModel ρ a t) (R : ★ ℝ) (X : ★ ℂ → b.Obj A) :=
  ∃ x : A.Field a, x.WireDisk R ∧ ∀ z, cnorm z ≤ R → b.Rep (x z) (X z)

end RegisterModel

end OAI.AlgebraicGeometry.ZilberPink.Grid
