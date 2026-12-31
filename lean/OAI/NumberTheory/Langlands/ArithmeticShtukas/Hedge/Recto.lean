module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Bond
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SolutionStatement

/-!
# Charging primal displays via reversal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

universe u

open Workshop SatakeEq ArithmeticIntersections Arith FundamentalCurve

/-- Primal reading of this display, at a chosen bond. -/
structure Pair (e : Display.{u}) where
  [emitter : e.B.Valid]
  B : Base
  [valid : B.Valid]
  r : Reversal B.R e.B.R
  ν : Back e.T B
  towerValid : (turn e.T ν).Valid
  bond : Bond r (turn e.T ν) e.T.motion

def Pair.read {e : Display.{u}} (p : Pair e) : Display.{u} :=
  @Display.mk e.F e.field e.number e.g p.B (turn e.T p.ν) e.a e.t

theorem Pair.boot {e e' : Display.{u}} (p : Pair e) (h : e' = e) :
    ∃ p' : Pair e', (⟨e', p'⟩ : Sigma Pair) = ⟨e, p⟩ := by
  subst e'
  exact ⟨p, rfl⟩

section
variable {B E : Base} [B.Valid] [E.Valid] (T : Tower B) [T.Valid]
variable {r : Reversal B.R E.R} {ξ : Back T E}
variable {F : Type} [Field F] [NumberField F] (g : Config F)
variable (a : Basic F g.n g.b) (t : Triple.{u} (ZF T.K g.ι) g.n)

def via (h : Bond r T ξ) : Pair (display g (turn T ξ) a t) where
  emitter := inferInstanceAs E.Valid
  B := B
  r := r
  ν := T.motion
  towerValid := inferInstanceAs T.Valid
  bond := h

theorem read_via (h : Bond r T ξ) : (via T g a t h).read = display g T a t := rfl

end

def Recto (s : Set Display.{u}) : Set Display.{u} :=
  {d | ∃ e ∈ s, ∃ p : Pair e, p.read = d}

variable [HaveStabilizers]

def BondedCharge (s : Set Display.{u}) : Prop :=
  ∀ {B : Base} [B.Valid] (T : Tower B) [T.Valid],
  ∀ {E : Base} [E.Valid] {r : Reversal B.R E.R} {ξ : Back T E}, Bond r T ξ →
  ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {n : ℕ}, 2 ≤ n → ∀ π : UCusp F n, π.Centered →
    ∀ {Φ}, IsVector π Φ →
      (∃ b, 0 < b ∧ AtLevel Φ b) ∧
      ∀ {b}, 0 < b → AtLevel Φ b →
        ∃ a : Basic F n b, a.Φ = Φ ∧ a.roots = π.satake ∧
          ∃ t : Triple (ZF T.K ι) n,
            (∃ d : Config.Data ι n b, display d.config (turn T ξ) a t ∈ s) ∧
            t.Equations motionWeight (motionPlacements T.K ι) π.satake

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
