module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.Defs
public import OAI.NumberTheory.Langlands.EngineSide
public import OAI.NumberTheory.Langlands.BlochKato.Turn
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Turning an engine

Exchange orientations of the two degrees and axis sites. Ray slope `r`
reads from slope `r⁻¹`, and solar units are multiplied by `r`. At relative
coordinate `z`, the unit change factor is `u z⁻¹`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {X : Geo finiteKit} {A A' : Lab finiteKit}

def Grades.flip {K : LabelKit} {Y : Geo K} (D : Grades Y) : Grades Y :=
  ⟨fun A => ⟨(D A).v, (D A).h, (D A).nonempty.imp (fun _ h => ⟨h.2,h.1⟩)⟩⟩

@[simp] theorem Grades.flip_side {K : LabelKit} {Y : Geo K} (D : Grades Y) (i) :
    D.flip.side i = D.side (!i) := by cases i <;> rfl

/-- Pull back phase readings with a change of local units by the
multiplier `c` (positive). -/
def Eye.change {Ω Ω' : Type} (e : Eye X Ω) (f : Ω' → Ω) (c : Ω' → ℝ) : Eye X Ω' where
  J x t z := c z * e.J x ((c z)⁻¹ • t) (f z)
  δ x y s z := c z * e.δ x y (s / c z) (f z)

/-- Isometry for inverting the spectra. -/
def Surface.turnScore (B : Surface G) : B.score.Space →ₗᵢ[ℝ] B.score.Space :=
  Classical.epsilon fun T => ∀ f, T (B.score.vec f) = B.score.vec f.check

namespace Engine

open Analysis.Langlands

variable (E : Engine B)

/-- Interchange axes. -/
@[instance_reducible] def flip : Engine B where
  X := E.X
  free := E.free.flip
  remote := E.remote.flip
  rel := E.rel.change (·⁻¹) (fun z => Age.u z⁻¹)
  axis i p := E.axis (!i) p
  ray p r := (E.ray p (r⁻¹)).change Prod.swap (fun _ => r)
  H i d := E.H (!i) (B.turn d)
  J i d := E.J (!i) (B.turn d)
  pay m := E.pay m.unflip
  w s x := B.turnScore (E.w s.flip x)
  dark p r x z := r * E.dark p (r⁻¹) x z.swap

theorem flip_pay (m : Act E.remote.flip A) :
    E.flip.pay m = E.pay m.unflip := rfl

@[simp] theorem flip_pay_flip (m : Act E.remote A) :
    E.flip.pay m.flip = E.pay m := by rw [flip_pay, Act.unflip_flip]

theorem flip_cost (P : Plan E.remote.flip A) :
    E.flip.cost P = E.cost P.unflip := by
  unfold cost Plan.both
  rw [Lottery.prod_avg, Lottery.prod_avg, Lottery.avg_comm]
  simp only [flip_pay, Plan.unflip_cell]
  rfl

@[simp] theorem flip_cost_flip (P : Plan E.remote A) :
    E.flip.cost P.flip = E.cost P := by
  unfold cost Plan.both
  rw [Lottery.prod_avg, Lottery.prod_avg, Lottery.avg_comm]
  simp only [Plan.flip_cell, flip_pay_flip]
  rfl

end Engine
end OAI.NumberTheory.Langlands.BlochKato
