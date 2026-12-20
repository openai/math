module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.GrAssign
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Sec
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.ThetaMat
public import OAI.NumberTheory.BSD.RADCOM.Selector.SheetDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.SelDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11

open Sheet OAI.NumberTheory.HeckeWeil.AR C11EC AG

variable {I : Type} [Fintype I] {Λ : Type*}

/-- Size conditions for path tests. -/
structure Large (T : Λ → Matrix I I ℤ) (w : I → ℤ) (d : ℤ) (S : Finset Γ) : Prop where
  pos : 0 < d
  lt : d < S.card
  pos_add (t : Λ) : 0 < d + qval (T t) w
  lt_add (t : Λ) : d + qval (T t) w < S.card

namespace GrAssign

variable {Ω : Type*} {C : Ω → Sheet} {D : Sheet}
variable {X : (ω : Ω) → (C ω).Ob} {W : D.Ob}
variable [∀ ω, (C ω).Linear KB] [D.Linear KB]

variable (gr : GrAssign X W)

/-- Valid interpolation parameters. -/
structure Setup [∀ ω, (C ω).Length] [D.Length] [Fintype Λ]
    (sel : Selector W.End Λ) (T : Λ → Matrix I I ℤ) : Prop where
  valid : gr.Valid KB
  keeps (s) : gr.Keeps (sel s)
  symm (t) : (T t).IsSymm
  moment (i j) : ∑ t, len (sel.cut {t}) * (T t i j : ℝ) = 0

def grSec (ops : (ω : Ω) → GaugeOp (X ω) I)
    (a : I → Γ) (w : I → ℤ) (L : Line M) (d : ℤ) (S : Finset Γ) : D.Cut :=
  gr.cut S (fun ω => (ops ω).sec a w L d S)

def grSurfSec (ops : (ω : Ω) → GaugeOp (X ω) (Fin 2))
    (L : Line surf) (B : BMat) (S : Finset Tor2) : D.Cut :=
  gr.cut S (fun ω => (ops ω).surfSec L B S)

/-- Sharp detection property in unary, primitive paths. -/
def Detect (ops : (ω : Ω) → GaugeOp (X ω) (Fin 2))
    (sel : Selector W.End Λ) (T : Λ → BMat) : Prop :=
  ∀ a w, IsCoprime (w 0) (w 1) → ∀ {L d S}, IsTwist L d → Large T w d S →
  ∀ t (R : Finset Γ) (hR : R ⊆ S), (R.card : ℤ) = d + qval (T t) w →
    ((sel {t}).cols S).arr.map (gr.grSec ops a w L d S) ⊓ (W.colsRes hR).ker = ⊥

/-- All large section tests in direction `w` match on each label. -/
def MatchAt (ops : (ω : Ω) → GaugeOp (X ω) I)
    (sel : Selector W.End Λ) (T : Λ → Matrix I I ℤ)
    (P : GaugeOp W I) (w : I → ℤ) : Prop :=
  ∀ a {L d S}, IsTwist L d → Large T w d S → ∀ t,
    ((sel {t}).cols S).arr.map (gr.grSec ops a w L d S) =
      ((sel {t}).cols S).arr.map (P.sec a w (L + adj a w (T t)) (d + qval (T t) w) S)

end GrAssign
end OAI.NumberTheory.BSD.RADCOM.C11
