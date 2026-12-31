module

import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Hit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Chart.Pass
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Link.Compartment
import OAI.NumberTheory.Langlands.AFExact

/-!
# The chart comparison respects projection
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Link

open CategoryTheory.Langlands

variable {M N : Ac} [Tensor M] [Tensor N]

private def collect (F : TFun M N) (A : M) :
    AI (F.toAF.seq (tRight (F A))) ((tRight A).seq F.toAF) :=
  ⟨fun X => F.mul X A,fun f => F.mul_nat_right f A⟩

private def par {B : Ac} {F G : AF B N} (f : AT F G) {X Y} (g : Mor X Y) :
    AT (F.seq (tRight X)) (G.seq (tRight Y)) where
  app _ := f.app _ ⊗ₐ g
  natural {_ _} u := by
    change F.map u ▷ₐ X ≫ₐ _ = _ ≫ₐ G.map u ▷ₐ Y
    rw [tMap_seq_tMap,tMap_seq_tMap,f.natural,Mor.aid_seq,Mor.seq_aid]

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {K : Ac.{0}} [Abel K] [Measured K] [Tensor K] [TensorMeasured K]
    {S : Arith} {j : TFun K S.C} {t' : CohomTape K} {l : Film j t'}
    (a : k.Link l)
    {d : Anchor} {r : Page} {w : ℝ} (C : k.Chart d r w) (D : l.Chart d r w)

open Install Chart

private def pack (X Y : H) :
    IsoA (a.G (i X) ⊗ₒ j (a.F Y)) (j (a.F (X ⊗ₒ Y))) :=
  ((a.e.app X).tensor (.refl _)).trans ((j.mul _ _).trans (j.iso (a.F.mul X Y)))

omit [Serre.Available.{0}] in
private theorem pack_eq (X Y : H) :
    ((a.G.mul (i X) (i Y)).inv ≫ₐ _ ◁ₐ (a.e.app Y).hom) ≫ₐ (a.pack X Y).hom =
      a.G.map (i.mul X Y).hom ≫ₐ (a.e.app (X ⊗ₒ Y)).hom := by
  apply (a.G.mul (i X) (i Y)).hom_epic.cancel.mp
  change _ ≫ₐ (_ ≫ₐ _) ≫ₐ ((a.e.app X).hom ▷ₐ j (a.F Y) ≫ₐ _) = _
  rw [Mor.seq_assoc _ (_ ◁ₐ _), ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq,
    ← Mor.seq_assoc]
  erw [wl_seq_wr (a.e.app X).hom (a.e.app Y).hom, ← Mor.seq_assoc (a.G.mul _ _).hom]
  exact (a.e.mul X Y).symm

variable {a C D}
    {η : a.Change C D} {P P'} (hη : a.Changes C D η)
    (hp : C.Projects P) (hp' : D.Projects P')
include hη hp hp'

private theorem hor (X Y : H) :
    (a.coeff.mul (C.F (i X)) (inc H Y)).hom ≫ₐ a.coeff.map (P.move (i X) Y).hom ≫ₐ
      (η.app _).hom ≫ₐ
      D.F.map ((a.G.mul (i X) (i Y)).inv ≫ₐ a.G (i X) ◁ₐ (a.e.app Y).hom) =
    (η.app (i X)).hom ⊗ₐ (a.localIso.app Y).hom ≫ₐ
      (P'.move (a.G (i X)) (a.F Y)).hom := by
  apply (D.F.iso (a.pack X Y)).hom_monic.cancel.mp
  have hnat : (η.app _).hom ≫ₐ D.F.map (a.G.map (i.mul X Y).hom) =
      a.coeff.map (C.F.map (i.mul X Y).hom) ≫ₐ (η.app (i (X ⊗ₒ Y))).hom :=
    (η.natural _).symm
  simp only [AF.iso_hom,Mor.seq_assoc]
  rw [← D.F.map_seq,pack_eq,D.F.map_seq,raₐ% hnat,
    ← Mor.seq_assoc (a.coeff.map _),← a.coeff.map_seq]
  have pn :
      (P'.move _ _).hom ≫ₐ D.F.map ((a.e.app X).hom ▷ₐ j (a.F Y)) =
      (D.F.map (a.e.app X).hom ▷ₐ inc K (a.F Y)) ≫ₐ (P'.move _ _).hom :=
    ((Chart.carry P' (a.F Y)).natural (a.e.app X).hom).symm
  rw [show (a.pack X Y).hom = (a.e.app X).hom ▷ₐ j (a.F Y) ≫ₐ
      (j.mul _ _).hom ≫ₐ j.map (a.F.mul X Y).hom from rfl,
    D.F.map_seq,D.F.map_seq]
  erw [raₐ% pn,
    ← Mor.seq_assoc (_ ⊗ₐ _) (_ ▷ₐ _), tMap_seq_tMap,Mor.seq_aid,
    ← Mor.seq_assoc (P'.move _ _).hom]
  refine ((over_tensor a.F a.h (C.shot X) (const Y)).seq
    (((hp X Y).map _ a.h).seq (hη (X ⊗ₒ Y)))).eq
    (((hη X).tensor (over_const a.F a.h Y)).seq
      ((hp' (a.F X) (a.F Y)).seq (D.pose (a.F.mul X Y).hom))) ?_
  intro n
  exact a.strip_assoc _ X Y

theorem Changes.compatible : P.CompatibleBase P' a.e a.localIso η.hom := by
  intro X Y
  let post := (((collect a.G (i Y)).inv.seq ((slide (a.e.app Y).hom).pre a.G.toAF)).post D.F)
  exact k.test
    (((collect a.coeff (inc H Y)).hom.pre C.F).seq
      (((Chart.carry P Y).hom.post a.coeff.toAF).seq
        ((η.hom.pre (tRight (i Y))).seq post)))
    ((par η.hom (a.localIso.app Y).hom).seq ((Chart.carry P' _).hom.pre a.G.toAF))
    (C.exact.seq (a.coeff_exact.seq (tRight_exact _)))
    ((a.exact.seq (l.right_exact _)).seq D.exact)
    (fun X => hor hη hp hp' X Y) X

end Link
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
