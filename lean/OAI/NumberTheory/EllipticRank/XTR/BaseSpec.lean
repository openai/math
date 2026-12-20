module
public import OAI.NumberTheory.EllipticRank.Scale
public import OAI.NumberTheory.EllipticRank.XTR.Vertical
public import OAI.NumberTheory.EllipticRank.XTR.Iter
public import OAI.NumberTheory.RankCircuits.HX.Pi
public import OAI.NumberTheory.RankCircuits.HX.Iso

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth ScaleSeq HX
set_option synthInstance.maxSize 4096

abbrev ledgerD := QS 510000000
abbrev iterCap := SlackN 680000000

variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ}
variable {κ₂ : HX.Sig H} {E : HX H κ₂}

/-- A sector on D-moderate copies. -/
def Stack (O W : C.Obj) : Prop :=
  ∃ (I : NSA.Obj.{0}) (_ : ledgerD.Small I) (_ : G.Small I)
    (s : (Πₕ _ : I, O).Sector), Nonempty (s.obj ≃ₕ W)

/-- Recipient predicate: object with allowed cuts.
In application, a positive vertical window with live cuts. -/
abbrev Recipient (E : HX H κ₂) := (W : E.Obj) → (W.Sub → Prop) → Prop

/-- Bridge with iteration support. See `focus` for use on stacks. -/
structure Equipped (O : C.Obj) (P : Recipient E) : Prop where
  coarse : ledgerD ≤ G
  fine : G < H
  issues (I : NSA.Obj.{0}) [ledgerD.Small I] [G.Small I] :
    ∃ (V : E.Obj) (v : Vertical ledgerD V (Πₕ _ : I, O)),
      V.IDC iterCap ∧ ∀ w : v.Window, P w.obj w.Live

end OAI.NumberTheory.RankCircuits.XTR
