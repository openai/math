module

public import OAI.NumberTheory.Langlands.AG.Coin
public import OAI.NumberTheory.Langlands.AG.EQCPic
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-! # Character lines and determinants of matrix cocycles -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {f : Y ⟶ X} {A B : CommAlgCat.{0} k}
  {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

namespace GD.Coin.Lift

lemma isIso_hom_of_bijective {c : Coin G ι} {d : Coin G ι'} (m : Lift c d)
    (h : ∀ ⦃A : CommAlgCat.{0} k⦄ (x : X A), Function.Bijective (m.mat x).mulVec) : IsIso m.hom := by
  have : IsIso m.hom.hom := QC.isIso_of_app_bijective _ h
  let e : c.eqc ≅ d.eqc := EQC.mkIso (asIso m.hom.hom) m.hom.app_act
  change IsIso e.hom
  infer_instance

lemma isIso_hom {c d : Coin G ι} (m : Lift c d)
    (h : ∀ ⦃A : CommAlgCat.{0} k⦄ (x : X A), IsUnit (m.mat x)) : IsIso m.hom :=
  m.isIso_hom_of_bijective (by intro _ x; exact bijective_mulVec (h x))

end GD.Coin.Lift

namespace GD

/-- Fiber character (invertible function on arrows satisfying the cocycle law). -/
structure Char (G : GD X) where
  fn {A : CommAlgCat.{0} k} (g : G.arr A) : A
  map {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (g : G.arr A) :
    φ.hom (fn g) = fn (G.arr.map φ g)
  comp {A : CommAlgCat.{0} k} (g h : G.arr A) (e) :
    fn (G.comp g h e) = fn h * fn g
  unit {A : CommAlgCat.{0} k} (g : G.arr A) : IsUnit (fn g)

namespace Char

variable (c d : G.Char)

def pull (u : Map H G f) : H.Char where
  fn g := c.fn (u.arr.app g)
  map _ _ := by rw [c.map, ← Space.Hom.naturality]
  comp _ _ _ := by rw [u.comp, c.comp]
  unit _ := c.unit _

@[instance_reducible] def eqc : EQC G where
  val := QC.unit X
  act {_ _ _ g} _ := LinearMap.mulLeft _ (c.fn g)
  act_bij _ := IsUnit.isUnit_iff_mulLeft_bijective.mp (c.unit _)
  act_act _ _ _ e _ := by rw [← e, c.comp]; exact (mul_assoc ..).symm
  map_act φ _ _ _ _ e _ := by rw [← e, ← c.map]; exact map_mul φ.hom _ _

@[instance_reducible] def line : ELine G :=
  ⟨c.eqc, QC.unit_isLine X⟩

lemma pull_line (u : Map H G f) : (c.pull u).line = c.line.pull u := rfl

lemma cls_eq (w : ∀ {A : CommAlgCat.{0} k}, X A → A)
    (hm : ∀ {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (x : X A), φ.hom (w x) = w (X.map φ x))
    (ha : ∀ {A} (g : G.arr A), w (G.tgt.app g) * c.fn g = d.fn g * w (G.src.app g))
    (hu : ∀ {A} (x : X A), IsUnit (w x)) :
    c.line.cls = d.line.cls := by
  let r : c.eqc.val ⟶ d.eqc.val := QC.Hom.mk' (fun x => LinearMap.mulLeft _ (w x)) (by
    rintro A B x y φ rfl
    rw [← hm]; exact fun _ => (map_mul φ.hom _ _).symm)

  have : IsIso r := QC.isIso_of_app_bijective _ (by
    intro A x
    change Function.Bijective (fun v : A => w x * v)
    exact IsUnit.isUnit_iff_mulLeft_bijective.mp (hu x))
  refine ELine.cls_eq (EQC.mkIso (asIso r) ?_)
  intro A x y g h v
  change w y * (c.fn g * v) = d.fn g * (w x * v)
  rw [← h.src, ← h.tgt, ← mul_assoc, ha, mul_assoc]

lemma cls_add (u : G.Char) (h : ∀ {A} (g : G.arr A), u.fn g = c.fn g * d.fn g) :
    u.line.cls = c.line.cls + d.line.cls := by
  change _ = (c.line.mul d.line).cls
  refine (ELine.cls_eq (EQC.mkIso (QC.tensorLid (QC.unit X)) ?_)).symm
  intro A x y g e v
  induction v using QC.tensor_induction with
  | zero => simp
  | add _ _ p q => simp [p,q]
  | tmul v w =>
      change A at v w
      change (c.fn g * v) * (d.fn g * w) = u.fn g * (v * w)
      rw [h, mul_mul_mul_comm]

lemma cls_zero (h : ∀ {A} (g : G.arr A), c.fn g = 1) : c.line.cls = 0 := by
  have hc := cls_add c c c (fun _ => by rw [h, mul_one])
  exact add_left_cancel (hc.symm.trans (add_zero _).symm)

lemma ext {c d : G.Char} (h : ∀ {A} (g : G.arr A), c.fn g = d.fn g) : c = d := by
  cases c; cases d; congr; exact funext fun _ => funext h

end Char

namespace Coin

def det (c : Coin G ι) : G.Char where
  fn g := (c.mat g).det
  map φ g := by
    rw [← c.map]; exact φ.hom.toRingHom.map_det (c.mat g)
  comp _ _ _ := by rw [c.comp, Matrix.det_mul]
  unit g := (c.unit _).map Matrix.detMonoidHom

@[instance_reducible] def line (c : Coin G ι) := c.det.line

lemma pull_line (c : Coin G ι) (u : Map H G f) : (c.pull u).line = c.line.pull u := rfl

lemma Lift.cls_eq {c d : Coin G ι} (m : Lift c d)
    (h : ∀ ⦃A : CommAlgCat.{0} k⦄ (x : X A), IsUnit (m.mat x)) :
    c.line.cls = d.line.cls :=
  Char.cls_eq c.det d.det (fun x => (m.mat x).det)
    (fun φ x => by rw [← m.map]; exact φ.hom.toRingHom.map_det _)
    (fun g => by simpa only [Matrix.det_mul] using! congrArg Matrix.det (m.act g))
    (fun x => (h x).map Matrix.detMonoidHom)

end Coin
end GD
end OAI.NumberTheory.Langlands.AG
