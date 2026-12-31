module

public import OAI.NumberTheory.Langlands.AG.Pennon.Stream
public import OAI.NumberTheory.Langlands.AG.Pennon.Classify
public import OAI.NumberTheory.Langlands.AG.EQC.Dual
public import OAI.NumberTheory.Langlands.AG.EStamp.StampOps

/-!
# Equivariant entry into a pennon space
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

open GD Pennon
variable {G : GD X} {K : GD Y} {f : Y ⟶ X} {M : EQC G} {m : K.Map G f} {L : ELine K}

structure PennonPass (M : EQC G) (m : K.Map G f) (L : ELine K) where
  v : L.dual.sheaf ⟶ (EQC.pull m).obj M
  split : QC.SplitIncl v.hom

namespace PennonPass

variable (S : PennonPass M m L)

abbrev beam := classify L.dual.val S.split

lemma turn (a : K.arr A) :
    (action M).act (m.arr.app a) (S.beam.app (K.src.app a)) (m.src a) =
      S.beam.app (K.tgt.app a) := by
  let e : K.Edge a _ _ := ⟨rfl,rfl⟩
  rw [act_eq M _ (e.push m)]
  refine congrArg (Sigma.mk _) (Subline.unique _ ?_)
  rintro _ ⟨⟨_,u,rfl⟩,rfl⟩
  exact ⟨_,S.v.app_act e u⟩

def play : K.Map (action M).gd S.beam where
  arr := pb.lift m.arr (K.src ≫ S.beam) (hom_ext fun _ a => m.src a)
  src _ := rfl
  tgt := S.turn
  comp _ _ _ := Subtype.ext (Prod.ext (m.comp ..) (congrArg S.beam.app (K.src_comp ..)))

abbrev tarp := (eflag M).pull S.play

set_option backward.isDefEq.respectTransparency.types false in
def note : L.dual.sheaf ≅ S.tarp.sheaf :=
  let i := asIso (classifies L.dual.val S.split)
  EQC.mkIso i fun e u => Subtype.ext (S.v.app_act e u)

def back : S.tarp.dual.sheaf ≅ L.sheaf :=
  (EQC.dualIso L.dual.bund S.tarp.bund S.note).symm ≪≫ (EQC.bidualIso L.bund).symm

variable {d : M.val.Sec} (hd : ∀ ⦃A⦄ {x y : X A} {a} (e : G.Edge a x y),
  M.act e (d.eval x) = d.eval y)

lemma same (D : EStamp K) (S : PennonPass M m D.L)
    (e : ∀ ⦃A⦄ (x : Y A), S.v.hom.app x (D.stamp.sec.eval x) = d.eval (f.app x))
    (h : Fills d S.beam) :
    (eStamp S.play h hd).Same D := by
  refine ⟨S.back,?_⟩
  let b := EQC.bidualIso D.L.bund
  have eb {A} (x : Y A) u : (b.inv ≫ D.e).hom.app x u =
      QC.happ u (D.stamp.sec.eval x) := by
    have l (t) : (b.inv ≫ D.e).hom.app x (b.hom.hom.app x t) =
        QC.happ (b.hom.hom.app x t) (D.stamp.sec.eval x) := by
      change (b.hom ≫ b.inv ≫ D.e).hom.app x t = _
      rw [b.hom_inv_id_assoc]; rfl
    have e' : b.hom.hom.app x (b.inv.hom.app x u) = u := by
      change (b.inv ≫ b.hom).hom.app x u = _; rw [b.inv_hom_id]; rfl
    rw [← e']; exact l _
  apply EQC.hom_ext
  refine QC.hom_ext fun _ x t => (eb x ((EQC.dualIso D.L.dual.bund S.tarp.bund S.note).inv.hom.app x t)).trans ?_
  change QC.happ t (S.note.hom.hom.app x (D.stamp.sec.eval x)) =
    QC.happ t (h.stream.eval x)
  exact congrArg _ (Subtype.ext (e x))

end OAI.NumberTheory.Langlands.AG.PennonPass
