module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Orchard
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard

open OAI.NumberTheory.HeckeWeil.AR Energy Filter MeasureTheory

variable {B : Blocks} {v : Dims B} (O : Orchard v)

/-- Centered slab for the degree tested at identity. -/
def slabTrace (i : O.Stage) (f : ℝ → O.Term) (t : ℝ) : ℝ :=
  (1 : Form v).dot (O.d i (f t) - if t ≤ 0 then O.d i ⊤ else 0)

variable {C : Sheet} [C.Length] [C.Complete]

/-- A stage realization representing a stack flag and providing a lower bound on
trace degree. -/
structure Launch (X : C.Stack O.Lane) (F : X.total.Flag) (d₀ : ℝ) where
  stage : O.Stage
  μ : ℝ
  pos : 0 < μ
  ev : O.Term → C.Cut
  bot : ev ⊥ = ⊥
  top : ev ⊤ = X.total.full
  inf (U V) : ev (U ⊓ V) = ev U ⊓ ev V
  sup (U V) : ev (U ⊔ V) = ev U ⊔ ev V
  piece (a) : ev (O.piece {a}) = (X.inc a).im
  rank (U) : O.r stage U = μ * len (ev U)
  lifts : ℝ → O.Term
  fresh (t) : O.Fresh stage (lifts t)
  finite : (Set.range lifts).Finite
  represents (t) : ev (lifts t) = F.atCut t
  integrable : Integrable (O.slabTrace stage lifts)
  lower : d₀ ≤ ∫ t, O.slabTrace stage lifts t

def Launched (C : Sheet) [C.Length] [C.Complete]
    {I : Type} [Fintype I] [DecidableEq I] (π : O.Lane → Equiv.Perm I)
    (K γ : ℝ) (n : ℕ) (τ : ℝ) : Prop :=
  ∃ P : PermObj C O.Lane I, P.π = π ∧ P.GoodWidth K γ n ∧
    Nonempty (O.Launch P.X P.F (-τ * Real.sqrt n))

end OAI.NumberTheory.BSD.RADCOM.Orchard
