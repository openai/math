module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.GroupSpace
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Pic

/-!
# Divisor data on a single elliptic curve

`L.HasDiv d a` means the Picard class prescribed by degree and sum
of divisor points. Used even when a divisor itself isn't specified.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG.Line
open Space CategoryTheory

variable {E : Curve} {F : Type} [Field F] [E.Smooth F]

def HasDiv (L : Line (E.X F)) (d : ℤ) (a : E.Point F) : Prop :=
  L.pic = (d - 1) • (E.theta F).pic +
    (translate (-(E.points F a))).pic (E.theta F).pic

namespace HasDiv

variable {L M : Line (E.X F)} {d e : ℤ} {a b : E.Point F}

lemma pic_eq (h : L.HasDiv d a) (h' : M.HasDiv d a) : L.pic = M.pic :=
  Eq.trans h h'.symm

lemma of_pic_eq (h : L.HasDiv d a) (e : L.pic = M.pic) : M.HasDiv d a :=
  e.symm.trans h

lemma zero_iff : L.HasDiv d 0 ↔ L.pic = d • (E.theta F).pic := by
  unfold HasDiv
  rw [map_zero, neg_zero, translate_zero, id_pic, sub_smul, one_smul, sub_add_cancel]

lemma translate_theta_neg (a : E.Point F) :
    ((E.theta F).pull (translate (-(E.points F a)))).HasDiv 1 a := by
  simp [HasDiv]

lemma translate_theta (a : E.Point F) :
    ((E.theta F).pull (translate (E.points F a))).HasDiv 1 (-a) := by
  simpa using translate_theta_neg (-a)

lemma theta : (E.theta F).HasDiv 1 0 :=
  zero_iff.mpr (one_smul ℤ _).symm

lemma nsmul_theta (n : ℕ) : (n • E.theta F).HasDiv n 0 := by
  simp [zero_iff]

lemma zsmul_theta (d : ℤ) : (d • E.theta F).HasDiv d 0 := by
  simp [zero_iff]

lemma zero : (0 : Line (E.X F)).HasDiv 0 0 := by
  simp [zero_iff]

lemma base (h : L.HasDiv d a) {F' : Type} [Field F'] [E.Smooth F'] (φ : F →+* F') :
    HasDiv (L.base φ) d (E.map φ a) := by
  unfold HasDiv at h ⊢
  have g := congrArg ((E.X F).extendPic φ) h
  rw [map_add, map_zsmul, extendPic_pull, base_translate,
    Hom.base_neg, Curve.base_points] at g
  exact g

end HasDiv
end OAI.NumberTheory.BSD.RADCOM.AG.Line
