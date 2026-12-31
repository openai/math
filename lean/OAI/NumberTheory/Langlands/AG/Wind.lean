module

public import OAI.NumberTheory.Langlands.AG.Pennon.Action
public import OAI.NumberTheory.Langlands.QCProd
public import OAI.NumberTheory.Langlands.AG.EStamp
public import OAI.NumberTheory.Langlands.AG.QC.Line.Seal

/-!
# Action data over fixed QC
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

variable {G : GD X}

open Pennon

abbrev Pennon.eflag (M : EQC G) : ELine (action M).gd :=
  ⟨esheet M,(flag M.val).isLine⟩

def BoatSeal (L : ELine G) (s : L.sheaf.val.Sec)
    (hs : ∀ ⦃A⦄ {x y : X A} {a} (e : G.Edge a x y), L.sheaf.act e (s.eval x) = s.eval y) :
    EStamp G where
  L := L.dual
  e := ⟨(L.val.toSeal s).e,fun e t => by
    erw [QC.Line.toSeal_eval,← hs e]; exact EQC.happ_act L.bund (EQC.unit _) e t _⟩

/-- Dependent packaging allowing definally exact EQC.val. -/
structure Wind (G : GD X) (M : QC X) where
  act {A : CommAlgCat.{0} k} {x y : X A} {a} (e : G.Edge a x y) : M.obj x →ₗ[A] M.obj y
  valid : ∃ N, ELine.raw N = (⟨M,@act⟩ : ELine.Raw G)

abbrev EQC.wind (M : EQC G) : Wind G M.val := ⟨M.act,M,rfl⟩

variable {M : QC X}

abbrev Wind.eqc (w : Wind G M) : EQC G := ELine.realize _ w.valid

abbrev Wind.pull (w : Wind G M) {H : GD Y} {f : Y ⟶ X} (m : H.Map G f) :
    Wind H ((QC.pull f).obj M) := ((EQC.pull m).obj w.eqc).wind

abbrev EQC.withOne (N : EQC G) : EQC G where
  val := QC.prod N.val (QC.unit _)
  act e := (N.act e).prodMap LinearMap.id
  act_bij e := (LinearEquiv.prodCongr (N.actEquiv e) (.refl ..)).bijective
  act_act e i j t _ := Prod.ext (N.act_act e i j t _) rfl
  map_act φ e i a b c _ := Prod.ext (N.map_act φ e i a b c _) rfl

end OAI.NumberTheory.Langlands.AG
