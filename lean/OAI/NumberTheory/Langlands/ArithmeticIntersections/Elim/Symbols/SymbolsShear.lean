module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Symbols
public import OAI.NumberTheory.Langlands.AbelShear

/-!
# Matching shears for symbols

Consequently degrees of diagonal graphs are top degrees.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Symbols

open scoped Ac
open bip

private theorem conjugate {C : Ac} {X Y : C} (e : IsoA X Y) (f : IsoA X X) (g : IsoA Y Y)
    (h : f.hom ≫ₐ e.hom = e.hom ≫ₐ g.hom) :
    e.symm.trans (f.trans e) = g := IsoA.ext (by simp [h])

private theorem shearFun {C D : Ac} (F : AF C D) (X : C) :
    (F.bipIso X X).symm.trans ((F.iso (shear (aid X))).trans (F.bipIso X X)) =
      shear (aid (F X)) := by
  apply conjugate
  change F.map (shear (aid X)).hom ≫ₐ _ = _
  simp [shear, AF.bipIso_lift, seq_lift, Mor.seq_add]

private theorem shearIso {C : Ac} {X Y : C} (e : IsoA X Y) :
    (iso e e).symm.trans ((shear (aid X)).trans (iso e e)) = shear (aid Y) := by
  apply conjugate
  apply ext_in
  · simp [iso]
  · simp [iso, Mor.seq_add, shear_hom_snd_seq]

/-- A shear by the identity matches two copies of any label. -/
theorem match_shear_aid {C : Ac} [Tensor C] (S : Symbols C) {X : C} (x : S.sym X) :
    S.Match (shear (aid X)) (S.sum x x) (S.sum x x) := by
  rw [← shearIso (tRUnit X)]
  have h := S.match_sum (S.match_tRUnit x) (S.match_tRUnit x)
  refine S.match_trans (S.match_symm h) (S.match_trans ?_ h)
  change S.Match (shear (aid ((tLeft X) _))) _ _
  rw [← shearFun]
  have k := S.match_bipIsoLeft x (S.base (tUnit C)) (S.base (tUnit C))
  refine S.match_trans (S.match_symm k) (S.match_trans ?_ k)
  rw [S.sum_base]
  exact S.match_tensor (S.match_refl x) (S.match_base _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Symbols
