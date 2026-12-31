module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Compulsory.CellTransfer
public import OAI.ArithmeticGeometry.Langlands.Script.Req.RequestColumn
import OAI.ArithmeticGeometry.Langlands.Script.Req.PullSol

/-!
# Matching solutions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ArithmeticGeometry.Langlands.Script Generic
open scoped Ac

namespace Compulsory

variable {P : Type} [AddSemigroup P] [SemilatticeSup P] [Nonempty P]
variable {L : Type} {ar : L → Type} [∀ l, Finite (ar l)]
variable {C D : Ac.{0}} [Abel C] [Scalar C] [Abel D] [Scalar D]

theorem columns_sol (F : AF C D) (he : F.Exact) (hs : Scalar.Pres F)
    {J : Type} [Fintype J] (R : Req ar J) {X : C}
    (g : Pal ar X) (p : J → Sb X) :
    F.columns (R.sol g p) = R.sol (fun l => F.columns (g l)) (fun j => F.sub (p j)) := by
  simpa only [AF.colVia_refl, AF.subVia_refl] using R.colVia_sol F (.refl _) he hs g p

variable {F : AF C D} {Y : D} {g : Grid C P} (b : ∀ p, Pal ar (g.obj p))
variable (e : g.Ambient F Y) (G : Pal ar Y)

theorem compare_sol (hs : Scalar.Pres F)
    (hb : ∀ p l, F.columns (b p l) =
      (bipro.map fun _ => e.out p).pull (G l)) :
    Compare b e G := by
  intro j u p h
  unfold envelope
  rw [Mor.seq_pull]
  suffices hm : F.columns (cell b j h) =
      (bipro.map fun _ => e.out p).pull (j.R.sol G (e.w ∘ shift j u)) by
    rw [← hm, AF.columns, AF.subVia, (F.biproIso _).hom_monic.pull_push]
  rw [cell, columns_sol _ e.exactF hs,
    j.R.pull_solution_monic _ (e.monic p)]
  simp only [hb, e.sub_inc]
  rfl

end Compulsory

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
