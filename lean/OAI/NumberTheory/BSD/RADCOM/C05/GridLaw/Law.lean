module

public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Input
public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Cloud
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.HasMom
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis

/-!
# The limiting moment laws
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.GridLaw

open Filter MeasureTheory Topology Gauss

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

structure IsShift (k : Kinds) (p : Pairs) (n : ℕ)
    (M : ℕ → ℝ) (μ : Measure X) (g : X → HMat ℕ) : Prop where
  valid (a) : k.Valid (p.axes n) true (g a)
  hasMom : HasMom μ g
  moment (j r s : ℕ) : avg μ (fun a ↦ ‖g a r s‖ ^ j) ≤ M j

/-- Exact limiting conditions, used on probability spaces. -/
structure Law (k : Kinds) (p : Pairs) (n : ℕ)
    (β : ℝ) (M : ℕ → ℝ)
    (μ : Measure X) (ν : Measure Y)
    (g : X → HMat ℕ) (h : Y → HMat ℕ) : Prop where
  lane : IsShift k p n M μ g
  step : IsShift k p n M ν h
  orth {m} (c : Fin m → Bool) (x : Fin m → QCol ℕ) :
    Orth k p n c x →
    avg ν (fun a ↦ ∏ j, (h a).quad (x j)) =
      avg μ (fun a ↦ ∏ j, (g a).quad (x j))

  mixed (x y : QCol ℕ) :
    Active k false x → Active k true y →
    avg ν (fun a ↦ (h a).quad x * (h a).quad y) -
      avg μ (fun a ↦ (g a).quad x * (g a).quad y) =
      β * ((x.adj * p.pairing n * y).tr) ^ 2

/-- Convergence of finite shifts to a limiting shift. -/
structure Lift {l : Ultrafilter ℕ} {D : ℕ → Deck} (C : Cloud l D)
    (g : (i : ℕ) → (D i).α → HMat ℕ) (g' : C.Ω → HMat ℕ) : Prop where
  good (j : ℕ) : C.Good (fun i a ↦ (1 + ‖g i a‖) ^ j)
  tendsto (x) : Tendsto (fun z ↦ g (C.index z) (C.draw z)) (C.u x) (𝓝 (g' x))

/-- Passage to the limiting laws on probabilities of ultrafilters. -/
class CloudService : Prop where
  exists_cloud {k : Kinds} {p : Pairs} {n} {β} {M} {l : Ultrafilter ℕ}
      {D E} {g h} :
    Input k p n β M l D E g h →
    ∃ (C : Cloud l D) (J : Cloud l E)
      (g' : C.Ω → HMat ℕ) (h' : J.Ω → HMat ℕ),
      Lift C g g' ∧ Lift J h h' ∧
      Law k p n β M C.μ J.μ g' h'

end OAI.NumberTheory.BSD.RADCOM.C05.GridLaw
