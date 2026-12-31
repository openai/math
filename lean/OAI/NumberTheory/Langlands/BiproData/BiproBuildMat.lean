module

public import OAI.NumberTheory.Langlands.BiproData.BiproBuild
public import OAI.NumberTheory.Langlands.BiproData.AbelBiproMat
public import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Matrices and biproduct constructions
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BiproData

open scoped Ac

variable {C D : Ac} [QLinear C] [QLinear D] {X X' Y Y' : C}
variable {ι : Type*} {κ : Type*} [Finite ι] [Finite κ]
variable (P : BiproData (fun _ : ι => X)) (Q : BiproData (fun _ : κ => Y))

lemma replace_mat (x : IsoA X' X) (y : IsoA Y' Y) (M : Matrix κ ι ℚ)
    (f : Mor X' Y') :
    (P.replace (fun _ => x)).mat (Q.replace (fun _ => y)) M f =
      P.mat Q M (x.inv ≫ₐ f ≫ₐ y.hom) := by
  symm
  rw [eq_mat_iff (P.replace _) (Q.replace _)]
  intro j i
  change (_ ≫ₐ P.incl _) ≫ₐ _ ≫ₐ Q.proj _ ≫ₐ _ = _
  rw [Mor.seq_assoc, ← Mor.seq_assoc (P.mat ..), ← Mor.seq_assoc (P.incl _), mat_spec]
  simp

theorem mapBipro_mat (F : AF C D) (M : Matrix κ ι ℚ) (f : Mor X Y) :
    (F.mapBipro P).mat (F.mapBipro Q) M (F.map f) = F.map (P.mat Q M f) := by
  symm
  refine (eq_mat_iff (F.mapBipro P) (F.mapBipro Q) ..).mpr ?_
  intro j i
  change F.map _ ≫ₐ F.map _ ≫ₐ F.map _ = _
  rw [← F.map_seq, ← F.map_seq, mat_spec, F.map_qsmul]

end OAI.NumberTheory.Langlands.BiproData
