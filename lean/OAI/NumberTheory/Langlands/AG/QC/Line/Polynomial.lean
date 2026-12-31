module

public import OAI.NumberTheory.Langlands.AG.QC.Line.PowSec
public import OAI.NumberTheory.Langlands.AG.SpaceBase
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Polynomial evaluation on line sections

A homogeneous polynomial of degree `n`, evaluated on sections of `L`,
gives a section of `L.pow n`. We construct it directly via frame
coefficients.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC.Line

open MvPolynomial

variable {ι : Type*}

lemma eval_scale {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    (p : MvPolynomial ι R) (hp : p.IsHomogeneous n)
    (f : R →+* S) (v : ι → S) (a : S) :
    eval₂ f (fun i => a * v i) p = a ^ n * eval₂ f v p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp hd)
  have h' : ∑ i ∈ d.support, d i = n := h
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h']
  rw [mul_left_comm]

variable {k : Type} [CommRing k] {X Y : Space k} {R A B : CommAlgCat.{0} k}
  {x : X A} {n : ℕ}

lemma eval_tower_map (p : MvPolynomial ι R) (f : R ⟶ A) (φ : A ⟶ B) (v : ι → A) :
    aevalTower (f ≫ φ).hom (fun i => φ (v i)) p = φ (aevalTower f.hom v p) :=
  (eval₂_comp_left φ.hom.toRingHom f.hom.toRingHom v p).symm

section Over

variable (L : Line X) (f : X ⟶ Spec R) (s : ι → L.sheaf.Sec)

/-- Homogeneous polynomial with coefficients in the base of a family. -/
def evalPolyOver (p : MvPolynomial ι R) (hp : p.IsHomogeneous n) :
    (L.pow n).sheaf.Sec :=
  L.ofHomogeneous n
    (fun {_} {x} e => aevalTower (f.app x).hom (fun i => e.coeff ((s i).eval x)) p)
    (by
      intro A B x y φ h e
      have h' : f.app y = f.app x ≫ φ := h ▸ f.naturality φ x
      simp only [h', Frame.coeff_eval_map]
      exact eval_tower_map ..)
    (by
      intro A x e a
      simp only [Frame.coeff_scale]
      rw [zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      exact eval_scale p hp (f.app x).hom.toRingHom _ _)

variable {L} in
lemma Frame.coeff_evalPolyOver (e : L.Frame x)
    (p : MvPolynomial ι R) (hp : p.IsHomogeneous n) :
    (e.pow n).coeff ((L.evalPolyOver f s p hp).eval x) =
      aevalTower (f.app x).hom (fun i => e.coeff ((s i).eval x)) p := by
  rw [evalPolyOver, coeff_ofHomogeneous]

set_option backward.isDefEq.respectTransparency.types false in
/-- Linear over `k`. -/
def evalPolyOverLinear (n : ℕ) :
    homogeneousSubmodule ι R n →ₗ[k] (L.pow n).sheaf.Sec where
  toFun p := L.evalPolyOver f s _ p.property
  map_add' p q := by
    apply pow_sec_ext
    intros
    simp [Frame.coeff_evalPolyOver]
  map_smul' a p := by
    apply pow_sec_ext
    intros
    simp only [Frame.coeff_evalPolyOver,
      RingHom.id_apply, Sec.eval_smul, Frame.coeff_smul]
    rw [show ((a • p).val) = a • p.val from rfl, map_smul]
    exact Algebra.smul_def _ _

@[simp] lemma evalPolyOverLinear_apply (p : homogeneousSubmodule ι R n) :
    L.evalPolyOverLinear f s n p = L.evalPolyOver f s _ p.property := rfl

lemma pull_evalPolyOver (g : Y ⟶ X) (p : MvPolynomial ι R) (hp : p.IsHomogeneous n) :
    (L.evalPolyOver f s p hp).pull g =
      (L.pull g).evalPolyOver (g ≫ f) (fun i => (s i).pull g) p hp := by
  symm
  apply pow_sec_ext
  intro B y e
  erw [Frame.coeff_evalPolyOver]
  let d : L.Frame (g.app y) := ⟨e.coeffL⟩
  exact (d.coeff_evalPolyOver f s p hp).symm

lemma map_powIso_evalPolyOver (M : Line X) (g : L.sheaf ≅ M.sheaf)
    (p : MvPolynomial ι R) (hp : p.IsHomogeneous n) :
    (L.evalPolyOver f s p hp).map (L.powIso M g n).hom =
      M.evalPolyOver f (fun i => (s i).map g.hom) p hp := by
  apply L.sec_ext_frame
  intro B y e
  let d : M.Frame y := e.transport g
  have h : e.To d g.hom := Frame.To.transport ..
  apply (d.pow n).coeff_injective
  rw [Sec.eval_map, (h.pow n).coeff, e.coeff_evalPolyOver, d.coeff_evalPolyOver]
  simp only [Sec.eval_map, h.coeff]

lemma evalPolyOver_mul {m : ℕ} {p q : MvPolynomial ι R}
    (hp : p.IsHomogeneous m) (hq : q.IsHomogeneous n) :
    L.evalPolyOver f s _ (hp.mul hq) =
      ((L.evalPolyOver f s p hp).tensor (L.evalPolyOver f s q hq)).map
        (L.powAddIso' m n (m + n : ℕ) (Nat.cast_add ..).symm).hom := by
  apply pow_sec_ext
  intro B y e
  rw [Sec.eval_map, e.coeff_powAddIso'_hom, Sec.eval_tensor, Frame.coeff_mul]
  simp only [Frame.coeff_evalPolyOver, map_mul]

lemma evalPolyOver_X (i : ι) :
    L.evalPolyOver f s _ (isHomogeneous_X _ i) = s i := by
  apply pow_sec_ext
  intros
  rw [Frame.coeff_evalPolyOver, aevalTower_X]
  rfl

end Over

section

variable (L : Line X) (s : ι → L.sheaf.Sec)

/-- Evaluation of a homogeneous polynomial on line sections. -/
def evalPoly (p : MvPolynomial ι k) (hp : p.IsHomogeneous n) :
    (L.pow n).sheaf.Sec :=
  L.evalPolyOver (Space.toPt _ ≫ (Space.ptIso k).hom) s p hp

variable {L} in
lemma Frame.coeff_evalPoly (e : L.Frame x)
    (p : MvPolynomial ι k) (hp : p.IsHomogeneous n) :
    (e.pow n).coeff ((L.evalPoly s p hp).eval x) =
      aeval (fun i => e.coeff ((s i).eval x)) p := by
  rw [evalPoly, Frame.coeff_evalPolyOver]
  rfl

/-- Linear form of homogeneous evaluation. -/
def evalPolyLinear (n : ℕ) :
    homogeneousSubmodule ι k n →ₗ[k] (L.pow n).sheaf.Sec :=
  L.evalPolyOverLinear (Space.toPt _ ≫ (Space.ptIso k).hom) s n

@[simp] lemma evalPolyLinear_apply (p : homogeneousSubmodule ι k n) :
    L.evalPolyLinear s n p = L.evalPoly s _ p.property := rfl

lemma pull_evalPoly (f : Y ⟶ X) (p : MvPolynomial ι k) (hp : p.IsHomogeneous n) :
    (L.evalPoly s p hp).pull f =
      (L.pull f).evalPoly (fun i => (s i).pull f) p hp :=
  L.pull_evalPolyOver (Space.toPt _ ≫ (Space.ptIso k).hom) s f p hp

lemma map_powIso_evalPoly (M : Line X) (g : L.sheaf ≅ M.sheaf)
    (p : MvPolynomial ι k) (hp : p.IsHomogeneous n) :
    (L.evalPoly s p hp).map (L.powIso M g n).hom =
      M.evalPoly (fun i => (s i).map g.hom) p hp :=
  L.map_powIso_evalPolyOver (Space.toPt _ ≫ (Space.ptIso k).hom) s M g p hp

lemma evalPoly_mul {m : ℕ} {p q : MvPolynomial ι k}
    (hp : p.IsHomogeneous m) (hq : q.IsHomogeneous n) :
    L.evalPoly s _ (hp.mul hq) =
      ((L.evalPoly s p hp).tensor (L.evalPoly s q hq)).map
        (L.powAddIso' m n (m + n : ℕ) (Nat.cast_add ..).symm).hom :=
  L.evalPolyOver_mul (Space.toPt _ ≫ (Space.ptIso k).hom) s hp hq

lemma evalPoly_X (i : ι) :
    L.evalPoly s _ (isHomogeneous_X _ i) = s i :=
  L.evalPolyOver_X (Space.toPt _ ≫ (Space.ptIso k).hom) s i

end

end QC.Line
end OAI.NumberTheory.Langlands.AG
