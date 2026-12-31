module

import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Hit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Chart.Bend
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AFExact

/-!
# Projection formula from stage formulas
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Install
variable {M : Ac} [Tensor M]
def slide {X Y : M} (g : Mor X Y) : AT (tRight X) (tRight Y) where
  app W := W ◁ₐ g
  natural {_ _} f := (wr_seq_wl f g).trans (wl_seq_wr f g).symm

def wrap (X Y : M) : AT ((tRight X).seq (tRight Y)) (tRight (X ⊗ₒ Y)) where
  app W := (tAssoc W X Y).hom
  natural {_ _} f := by
    change ((f ▷ₐ X) ▷ₐ Y) ≫ₐ _ = _ ≫ₐ f ▷ₐ (X ⊗ₒ Y)
    rw [tAssoc_nat,tMap_aid]

def unwrap (M : Ac) [Tensor M] : AT (tRight (tUnit M)) (AF.id M) where
  app W := (tRUnit W).hom
  natural := tRUnit_nat

end Install

namespace Chart

open CategoryTheory.Langlands

open Install
open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {d : Anchor} {r : Page} {w : ℝ} (C : k.Chart d r w)

def Projects (p : Projection i (incT H) C.F) : Prop :=
  ∀ X A, ((C.shot X).tensor (const A)).Pose (C.shot (X ⊗ₒ A))
    ((p.move (i X) A).hom ≫ₐ C.F.map (i.mul X A).hom) (fun _ => (tAssoc ..).hom)

variable {C} {b : ∀ A, C.Turn A} (hb : ∀ A, C.Turns (b A))

include hb

private theorem nat {A B : H} (g : Mor A B) (Y) :
    C.F Y ◁ₐ (inc H).map g ≫ₐ ((b B).app Y).hom =
    ((b A).app Y).hom ≫ₐ C.F.map (Y ◁ₐ i.map g) := by
  refine k.test (((slide ((inc H).map g)).pre C.F).seq (b B).hom)
    ((b A).hom.seq ((slide (i.map g)).post C.F))
    (C.exact.seq (tRight_exact _)) ((k.right_exact _).seq C.exact) ?_ Y
  intro X
  change C.F (i X) ◁ₐ (inc H).map g ≫ₐ ((b B).app (i X)).hom =
    ((b A).app (i X)).hom ≫ₐ C.F.map (i X ◁ₐ i.map g)
  apply (C.F.iso (i.mul X B)).hom_monic.cancel.mp
  rw [AF.iso_hom,Mor.seq_assoc,Mor.seq_assoc,← C.F.map_seq,i.mul_nat_left,C.F.map_seq,
    ← Mor.seq_assoc ((b A).app _).hom]
  exact (((C.shot X).id.tensor (const_map g)).seq (hb B X)).eq
    ((hb A X).seq (C.pose (X ◁ₐ g))) (fun _ => by
      simpa only [tMap_aid] using! tAssoc_nat (aid _) (aid X) g)

private theorem pent (Y) (A B) :
    ((b A).app Y).hom ▷ₐ inc H B ≫ₐ ((b B).app (Y ⊗ₒ i A)).hom ≫ₐ
        (C.F.map (tAssoc Y _ _).hom ≫ₐ C.F.map (Y ◁ₐ (i.mul A B).hom)) =
    (tAssoc _ _ _).hom ≫ₐ C.F Y ◁ₐ ((incT H).mul A B).hom ≫ₐ
        ((b (A ⊗ₒ B)).app Y).hom := by
  refine k.test (((b A).hom.post (tRight (inc H B))).seq
    (((b B).hom.pre (tRight (i A))).seq
      (((wrap (i A) (i B)).post C.F).seq ((slide (i.mul A B).hom).post C.F))))
    (((wrap _ _).pre C.F).seq
      (((slide ((incT H).mul A B).hom).pre C.F).seq (b _).hom))
    ((C.exact.seq (tRight_exact _)).seq (tRight_exact _))
    ((k.right_exact _).seq C.exact) ?_ Y
  intro X
  apply (C.F.iso (i.mul X (A ⊗ₒ B))).hom_monic.cancel.mp
  dsimp only [AT.seq_app,AT.pre_app,AT.post_app,AI.hom_app,wrap,slide,AF.iso_hom,tRight]
  -- slide horizontal multiplication through turn B
  have nat :
      C.F.map (i.mul X A).hom ▷ₐ inc H B ≫ₐ ((b B).app _).hom =
      ((b B).app _).hom ≫ₐ C.F.map ((i.mul X A).hom ▷ₐ i B) :=
    (b B).natural (i.mul X A).hom
  simp only [Mor.seq_assoc,← C.F.map_seq]
  rw [← i.assoc, C.F.map_seq,C.F.map_seq,
    ← Mor.seq_assoc ((b B).app _).hom, ← nat]
  simp only [Mor.seq_assoc]
  rw [← Mor.seq_assoc, ← wr_seq]

  rw [← Mor.seq_assoc ((b B).app _).hom]
  refine (((hb A X).tensor (const B).id).seq
      ((hb B (X ⊗ₒ A)).seq (C.pose (tAssoc X A B).hom))).eq
    ((assoc (C.shot X) (const A) (const B)).seq
      (((C.shot X).id.tensor (inc_mul A B)).seq (hb (A ⊗ₒ B) X))) ?_
  intro n
  change (tAssoc (k.obj (r.slot w n)) X A).hom ▷ₐ B ≫ₐ _ = _ ≫ₐ
    aid ((C.shot X).atN n) ⊗ₐ aid (A ⊗ₒ B) ≫ₐ _
  erw [tMap_aid,Mor.aid_seq]
  exact tPentagon ..

private theorem one (Y) :
    C.F Y ◁ₐ (incT H).unit.hom ≫ₐ ((b (tUnit H)).app Y).hom ≫ₐ
      (C.F.map (Y ◁ₐ i.unit.inv) ≫ₐ C.F.map (tRUnit Y).hom) = (tRUnit _).hom := by
  refine k.test (((slide (incT H).unit.hom).pre C.F).seq
      ((b (tUnit H)).hom.seq (((slide i.unit.inv).post C.F).seq ((unwrap _).post C.F))))
    ((unwrap _).pre C.F)
    (C.exact.seq (tRight_exact _)) C.exact ?_ Y
  intro X
  dsimp only [AT.seq_app,AT.pre_app,AT.post_app,AI.hom_app,slide,unwrap]
  rw [← C.F.map_seq,← i.runit,← Mor.seq_assoc (_ ◁ₐ i.unit.inv),tMap_seq_tMap,
    IsoA.inv_hom,Mor.aid_seq,tMap_aid,Mor.aid_seq,C.F.map_seq,
    ← Mor.seq_assoc ((b _).app _).hom]
  refine (((C.shot X).id.tensor inc_unit).seq
      ((hb _ X).seq (C.pose (tRUnit X).hom))).eq (right_unit _) ?_
  intro n
  change aid ((C.shot X).atN n) ⊗ₐ aid (tUnit H) ≫ₐ _ = _
  erw [tMap_aid,Mor.aid_seq]
  exact tAssoc_tRUnit ..

omit hb in
theorem project_exists [k.Ready] (C : k.Chart d r w) : ∃ p, C.Projects p := by
  choose b hb using C.turn_exists
  refine ⟨{ move := fun X A => (b A).app X, natural := ?_, assoc := ?_, unit := ?_ },
    fun X A => hb A X⟩
  · intro X Y A B f g
    change C.F.map f ⊗ₐ (inc H).map g ≫ₐ _ = _
    have h :
        C.F.map f ▷ₐ inc H A ≫ₐ ((b A).app Y).hom =
        ((b A).app X).hom ≫ₐ C.F.map (f ▷ₐ i A) :=
      (b A).natural f
    rw [← wr_seq_wl,Mor.seq_assoc,nat hb,← Mor.seq_assoc,h,
      Mor.seq_assoc,← C.F.map_seq,wr_seq_wl]
  · intro X A B
    rw [C.F.map_seq]
    exact pent hb X A B
  · intro X
    rw [C.F.map_seq, ← one hb X, ← Mor.seq_assoc (_ ◁ₐ _), tMap_seq_tMap]
    simp

end Chart
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
