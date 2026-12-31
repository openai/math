module

public import OAI.NumberTheory.Langlands.ResolutionMinus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.RangeSq

/-! Generating wire subobjects via diagrams -/

namespace OAI.NumberTheory.Langlands.AF

open ArithmeticIntersections Arith
open scoped Ac

private theorem lift {C D : Ac} (F : AF C D) {X Y : C} {Z : D}
    (f : Mor Z (F X)) (g : Mor Z (F Y)) :
    ∃ h : Mor Z (F (bip X Y)), h ≫ₐ F.map bip.fst = f ∧ h ≫ₐ F.map bip.snd = g := by
  refine ⟨bip.lift f g ≫ₐ (F.bipIso ..).inv, ?_, ?_⟩
  · rw [← bipIso_hom_fst, ← Mor.seq_assoc, Mor.seq_assoc (bip.lift ..) _ (IsoA.hom _),
      IsoA.inv_hom, Mor.seq_aid, bip.lift_fst]
  · rw [← bipIso_hom_snd, ← Mor.seq_assoc, Mor.seq_assoc (bip.lift ..) _ (IsoA.hom _),
      IsoA.inv_hom, Mor.seq_aid, bip.lift_snd]

variable {C : Ac.{0}} {R : Arith} (F : AF C R.B)

public theorem spans_of_sat (U : (F.seq R.obj).pp.Closed)
    (sat : ∀ ⦃X : C⦄ ⦃p : (F.bundle X).Cut⦄ ⦃V : Sb (F.bundle X).obj⦄,
      (F.bundle X).IsSat p V → U.mem (X := X) V)
    (h : ∀ (A : R.Bundle), ∃ (Y : C) (B D : R.Bundle) (i : Mor B.obj D.obj)
      (p : Mor B.obj A.obj) (j : Mor D.obj (F.bundle Y).obj),
      i.SatMono ∧ p.Epic ∧ j.Monic ∧ U.mem (X := Y) j.range)
    {X : C} (V : Sb (F.bundle X).obj) : U.mem (X := X) V := by
  obtain ⟨Y,B,D,i,p,j,hi,hp,hj,hj'⟩ := h (.of V.obj)
  obtain ⟨f,hf,hg⟩ := lift (F.seq R.obj) (i ≫ₐ j) (p ≫ₐ V.incl)
  let W := F.bundle (bip Y X)
  have hm : U.mem (X := bip Y X) f.range := by
    rw [B.range_sq W (F.bundle Y) D _ _ _ _ hf hi hj]
    exact U.inf (sat (B.rational_range W f).isSat) (U.pre bip.fst hj')
  have hn : U.mem (X := X) (((F.seq R.obj).map bip.snd).push f.range) := U.map bip.snd hm
  rwa [← Mor.range_seq, hg, hp.range_seq, Sb.range_incl] at hn

end OAI.NumberTheory.Langlands.AF
