module

public import OAI.NumberTheory.Langlands.AG.EQCFrob
public import OAI.NumberTheory.Langlands.AG.EQCPic
public import OAI.NumberTheory.Langlands.AG.QC.Line

/-!
# Absolute Frobenius on equivariant lines
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k]
variable {X Y : Space k} {G : GD X} {H : GD Y}


variable {A : CommAlgCat.{0} k} {x y : X A} {a : G.arr A}

section

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p]

lemma EQC.toFrobPull_act (M : EQC G) (h : G.Edge a x y) (v : M.val.obj x) :
    M.val.toFrobPull p y (M.act h v) =
      ((EQC.frobPull p G).obj M).act h (M.val.toFrobPull p x v) :=
  M.map_act (relFrobAlg p A) h (h.map _) rfl rfl rfl v

end

namespace ELine

variable (L : ELine G)

lemma purePower_act (h : G.Edge a x y) (n : ℕ) (v : L.sheaf.val.obj x) :
    L.val.purePower n (L.sheaf.act h v) = (L.pow n).sheaf.act h (L.val.purePower n v) := by
  induction n with
  | zero => rw [QC.Line.purePower, QC.Line.purePower]; rfl
  | succ n ih =>
    cases n with
    | zero => rw [QC.Line.purePower, QC.Line.purePower]; rfl
    | succ n => rw [QC.Line.purePower, QC.Line.purePower, ih]; rfl

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p]

def frobPowerIso : (L.frobPull p).sheaf ≅ (L.pow p).sheaf :=
  EQC.mkIso (L.val.frobPowerIso p) (by
    intro A x y a h v
    let t : _ →ₛₗ[pfrob A p] (L.frobPull p).sheaf.val.obj x := L.sheaf.val.toFrobPull p x
    have ht : IsBC t := L.sheaf.val.isBC_toFrobPull p x
    induction v using ht.inductionOn with
    | mem v =>
      change (L.val.frobPowerMap p).app y (((EQC.frobPull p G).obj L.sheaf).act h
        (L.sheaf.val.toFrobPull p x v)) = (L.pow p).sheaf.act h
          ((L.val.frobPowerMap p).app x (L.sheaf.val.toFrobPull p x v))
      rw [← EQC.toFrobPull_act, L.val.frobPowerMap_apply, L.val.frobPowerMap_apply,
        L.purePower_act]
    | add _ _ ih jh => rw [map_add, QC.Hom.app_add, QC.Hom.app_add, map_add, ih, jh]
    | smul _ _ ih => rw [map_smul, QC.Hom.app_smul, QC.Hom.app_smul, map_smul, ih])

lemma cls_frobPull : (L.frobPull p).cls = p • L.cls := by
  rw [ELine.cls_eq (L.frobPowerIso p), cls_pow, natCast_zsmul]

end ELine

end OAI.NumberTheory.Langlands.AG
