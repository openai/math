module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Probe
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Pic
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Shear
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Realizes

/-! Shear identity for realizations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

open scoped Matrix

variable [Fintype I]

section Transpose

variable [Fintype J] [CubeLaw]

lemma family_transpose (L : Line (mp I)) (A : Matrix J I ℤ) :
    (family (aff 0 A) L).pic =
      ((family (𝟙 _) L).pull (Hom.prod (𝟙 _) (aff 0 Aᵀ))).pic := by
  rw [family, family, Line.pull_add, pull_Psum, map_add, map_add, pic_Psum_aff]
  rfl

variable {m : Type} [Fintype m] [DecidableEq m] [(mp I).Admissible]

lemma realizes_transpose {L : Line (mp I)} {U : Bundle (mp I) m} {i : ℕ}
    (h : U.Realizes (family (𝟙 _) L) i) (A : Matrix J I ℤ) :
    (U.pull (aff 0 Aᵀ)).Realizes (family (aff 0 A) L) i :=
  (h.pull _).of_pic (family_transpose L A).symm

end Transpose

namespace IsMat

def shiftCost (L : Line (mp I)) (y z : X ⟶ mp I) : Line X :=
  -(L.pull z + Psum z y)

def shiftVar (z : X ⟶ mp I) : (mp I).prod X ⟶ mp I :=
  fst _ _ + (snd _ _ ≫ z)

omit [Fintype I] in
lemma vary_shiftVar (z : X ⟶ mp I) {S : Type} [CommRing S] (q : FiberPt X S) :
    q.vary (shiftVar z) = translate (q.post z).y := rfl

section

variable [CubeLaw] {L : Line (mp I)} {B} (h : IsMat L B)
variable (y z : X ⟶ mp I)
include h

lemma shift_pic {P : Line X} (hp : (shiftCost L y z).pic = P.pic) :
    let F := family (𝟙 _) L
    (F.pull (Hom.prod (𝟙 _) (y + (z ≫ aff 0 B)))).pic =
      (((F.pull (Hom.prod (𝟙 _) y)).pull ((shiftVar z).pair (snd _ _))) +
        P.pull (snd _ _)).pic := by
  let x := fst (mp I) X
  let p := snd (mp I) X
  let F := family (𝟙 _) L
  change (F.pull (x.pair (p ≫ (y + (z ≫ aff 0 B))))).pic =
    (F.pull ((shiftVar z).pair (p ≫ y)) + P.pull p).pic
  unfold F
  rw [pull_family, pull_family, Category.comp_id, Category.comp_id,
    Hom.comp_add, ← Category.assoc, map_add, map_add, map_add,
    Line.pic_pull P, ← hp, ← Line.pic_pull, shiftCost, Line.pull_neg, Line.pull_add, pull_Psum,
    ← Line.pull_comp, map_neg, map_add, shiftVar, pic_Psum_add_right,
    pic_Psum_add_left, h.pic_pull_add']
  unfold x p
  abel

/-- Shear the parameter in the family. -/
lemma shear_map {m : Type} [Fintype m] [DecidableEq m] [(mp I).Admissible]
    {U : Bundle (mp I) m} {i : ℕ} (hu : U.Realizes (family (𝟙 _) L) i)
    {P : Line X} (hp : (shiftCost L y z).pic = P.pic) :
    ∃ f ∈ (U.pull (y + (z ≫ aff 0 B))).hom ((U.pull y).twist P), IsUnit f :=
  let k := (hu.pull y).vary (shiftVar z) (fun q => by
    rw [vary_shiftVar]
    exact (show IsIso (translateIso (q.post z).y).hom from inferInstance))
  (hu.pull _).compare ((k.twist P).of_pic (h.shift_pic y z hp).symm)

lemma shiftCost_shape (w : I → ℤ) (r : X ⟶ M) :
    ∃ P : Line X, ∀ n : ℤ,
      (shiftCost L y (n • (r ≫ path 0 w))).pic =
        (n • P - (n^2 * qval B w) • theta.pull r).pic := by
  obtain ⟨b,hb⟩ := (h.pull_path 0 w).exists_pic
  refine ⟨-(C11EC.P (tor b) r + Psum (r ≫ path 0 w) y), fun n => ?_⟩
  rw [shiftCost, map_neg, map_add, pic_Psum_zsmul_left, ← (additive_path w).zsmul_comp,
    Line.pull_comp, Line.pic_pull, hb, map_add, map_zsmul,
    ← Line.pic_pull, ← Line.pic_pull, pull_P, comp_tor, Category.comp_id,
    pic_P_zsmul_right, pic_theta_zsmul, ← mul_smul, mul_comm (qval B w),
    map_sub, map_zsmul, map_neg, map_add, smul_neg, smul_add, map_zsmul]
  abel

end

end IsMat

omit [Fintype I] in
lemma path_smul_eq (w : I → ℤ) (n : ℤ) :
    path 0 (n • w) = n • path 0 w := by
  refine axes_ext fun i => ?_
  simp only [path_axis, (additive_axis _).zsmul_comp, Pi.zero_apply, Pi.smul_apply,
    smul_eq_mul, stepM_mul, mul_smul]

variable [DecidableEq I]

lemma mulVec_adj (B : Matrix I I ℤ) (z : I → ℤ) :
    B *ᵥ (B.adjugate *ᵥ z) = B.det • z := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma path_adj_aff (B : Matrix I I ℤ) (z : I → ℤ) :
    path 0 (B.adjugate *ᵥ z) ≫ aff 0 B = B.det • path 0 z := by
  rw [path_aff, mulVec_adj, affT_zero, path_smul_eq]

lemma qval_mulVec_adj (B : Matrix I I ℤ) (z : I → ℤ) :
    qval B (B.adjugate *ᵥ z) = B.det * qval B.adjugate z := by
  rw [qval, mulVec_adj, dotProduct_smul, dotProduct_comm, smul_eq_mul, qval]

lemma IsMat.shear [CubeLaw] [surf.Admissible]
    {L : Line surf} {B} (h : IsMat L B)
    {m : Type} [Fintype m] [DecidableEq m] {U : Bundle surf m} {i : ℕ}
    (hu : U.Realizes (family (𝟙 _) L) i) :
    Shear B U := by
  intro z
  obtain ⟨P,hp⟩ := h.shiftCost_shape (fst surf M) (B.adjugate *ᵥ z) (snd _ _)
  refine ⟨P, fun n => ?_⟩
  have k := h.shear_map _ _ hu (hp n)
  rw [qval_mulVec_adj, ← mul_assoc, (additive_aff B).zsmul_comp, Category.assoc,
    path_adj_aff, Hom.comp_zsmul, ← mul_smul] at k
  exact k

end OAI.NumberTheory.BSD.RADCOM.C11EC
