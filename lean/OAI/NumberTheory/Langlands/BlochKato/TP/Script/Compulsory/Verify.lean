module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Coding.CodingCol
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.CodingTrim
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Compulsory.Almost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Compulsory.CellCert
public import OAI.ArithmeticGeometry.Langlands.Script.Scalar.ULScalarBase
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Compulsory.Certify
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Compulsory.CompareSol
import OAI.ArithmeticGeometry.Langlands.Script.PalColumn.PalColumnUL
import OAI.ArithmeticGeometry.Langlands.Script.Scalar.ULScalarSeq
import OAI.NumberTheory.Langlands.ULPlan.HugeColumns

/-!
# Verification of the compulsory reindexing trick
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ArithmeticGeometry.Langlands.Script Filter
open scoped Ac

namespace Compulsory

variable {P : Type} [AddSemigroup P] [SemilatticeSup P] [Nonempty P]
variable {L : Type} {ar : L → Type} [∀ l, Finite (ar l)]
variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [∀ i, Scalar (C i)]
variable [Serre.Available.{0}] {U : UFrame I}

local notation "P₀" => U.ranked C
local notation "P∞" => U.huge (ULPlan.weight (U.ranked C))

private theorem pres_up : Scalar.Pres (P₀).up := by
  intro X a
  rw [← Scalar.map_op, ULPlan.up_map]
  exact Scalar.map_op _ _ _

omit [∀ i, Measured (C i)] in
private theorem sols (Q : ULPlan U C) {J : Type} [Fintype J] (R : Req ar J)
    (Y : Q.cat) (g : ∀ i, Pal ar (Y.rep i)) (w : ∀ i, J → Sb (Y.rep i)) :
    Q.columns Y (fun i => R.sol (g i) (w i)) =
      R.sol (fun l => Q.columns Y (fun i => g i l))
        (fun x => Q.sub Y (fun i => w i x)) :=
  R.solutionColumn.columns Q (Scalar.pres_q Q) (Scalar.pres_eval Q) Y g w

theorem verify {a : ∀ i, Raw (C i) P} {g : ∀ i, Pal ar (a i).Y}
    {d : Grid (P₀).cat P} (c : Raw.Coding a d)
    (b : ∀ p, Pal ar (d.obj p)) (hb : ∀ p l, b p l = c.cols p (fun i => g i l))
    {valid : L → Prop} {pad : ℕ → P}
    (ht : Trim (Raw.huge U a).w pad)
    (ha : Almost U valid pad a g) :
    Harvest b valid pad := by
  let G : Pal ar (Raw.huge U a).Y :=
    fun l => (P∞).columns _ (fun i => g i l)
  have hc : Compare b c.ambient G := by
    refine compare_sol b c.ambient G pres_up (fun p l => ?_)
    rw [hb, Raw.Coding.cols, ULPlan.up_columns]
    rw [c.ambient_out]
    unfold G
    rw [← ULPlan.columns_pull]
  refine harvest b c.ambient G hc valid pad ?_
  rw [c.ambient_w]
  exact certify (P∞) (fun _ => rfl) (Raw.huge U a).Y (fun i => (a i).w) g _ G
    (fun j u => sols _ _ (Raw.huge U a).Y g (fun i => (a i).w ∘ shift j u))
    (fun _ => rfl) valid pad ht ha

end Compulsory

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
