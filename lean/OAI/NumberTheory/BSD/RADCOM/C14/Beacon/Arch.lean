module

public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Fold
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zonal
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon

open Sheet

/-- Resolution of identity. -/
structure Resolves {C : Sheet} (A : C.Ob) {ι : Type} [Fintype ι]
    (e : ι → C.Arr) : Prop where
  typed (j) : e j :ₒ A ⟶ A
  idem (j) : e j ⊚ e j = e j
  orth {j k} : j ≠ k → e j ⊚ e k = A.zero A
  sum : A.sumAll A e = A.id

variable {W : Coh} [W.Zonal] {σ : Type}

abbrev red (W : Coh) [W.Zonal] := (W.place none).bred 2
abbrev redArr (W : Coh) [W.Zonal] := (W.place none).bredArr 2

/-- Resolution by blocks each belonging to a zone. -/
structure Blocks (W : Coh) [W.Zonal] (Z : σ → Zone none)
    (L : W.C.Ob) (ι : Type) [Fintype ι] where
  op : ι → W.C.Back.Arr
  parent : ι → σ
  resolves : Resolves (red W L) op
  sub (j) : (W.project (Z (parent j)) (red W L).front).back ⊚ op j = op j

/-- A fold appropriate to zone-indexed inputs and block outputs.
The same fold works for all widths and all block resolutions. -/
structure Fold.For (P : Fold W σ) (Z : σ → Zone none) : Prop
    extends P.Valid where
  support {ι : Type} [Fintype ι]
    {L A : W.C.Ob} (D : Blocks W Z L ι) (hL : W.Register L)
    {y : ι → Fl W} {a : ℝ}
    (hy : Family W A y) (hb : ∀ j, (y j).InCap (-1) 1) (hm : ∀ j, (y j).mean ≤ a) :
    ∃ F : Fl W, F.host = W.H (A*L) ∧ F.mean ≤ a ∧
      ∀ ⦃x : σ → Fl W⦄ ⦃T : W.C.Ob⦄ ⦃t : ℝ⦄ ⦃f : W.C.Back.Arr⦄,
        Good W A x → W.Affordable T t (W.H T).full →
        f :ₒ T.back ⟶ L.back →
        (∀ j, x (D.parent j) ≤ y j ∨ D.op j ⊚ redArr W f = (red W T).zero (red W L)) →
        ∀ s, (P A x).cut s * (W.Harr f).im ≤ F.cut (s - t)

class Arch : Prop where
  fold {W : Coh} [W.Zonal] {σ : Type} [Fintype σ] [Nonempty σ]
    (Z : σ → Zone none)
    (orth : Pairwise (Function.onFun Disjoint Z))
    (sup : Finset.univ.sup Z = ⊤) :
    ∃ P : Fold W σ, P.For Z

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
