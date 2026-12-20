module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Dense
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Space
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.AG.DenseSpec
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Basis
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.ChartDense
import Mathlib.RingTheory.SimpleModule.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Kummer

/-!
# Density on the elliptic curve

Over a local ring, any set of global points with infinitely many distinct
reductions is dense. On the residue fiber this follows by the norm of a
polynomial function. Then lift full rank evaluation.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG CategoryTheory AG.Space IsLocalRing

variable {A B : Type} [CommRing A] [CommRing B]

private theorem lift_rank [IsLocalRing A] {ι : Type} [Fintype ι] {J : Type*}
    (x : J → ι → A)
    (hx : ∀ c : ι → ResidueField A,
      (∀ j, ∑ i, c i * residue A (x j i) = 0) → ∀ i, c i = 0)
    (φ : A →+* B) (b : ι → B) (hb : ∀ j, ∑ i, b i * φ (x j i) = 0)
    (i : ι) : b i = 0 := by
  classical
  let := φ.toAlgebra
  let f : (ι → A) →ₗ[A] B :=
    { toFun := fun v => ∑ i, b i * φ (v i)
      map_add' := by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a v
        change _ = φ a * _
        rw [Finset.mul_sum]; simp only [Pi.smul_apply, smul_eq_mul, map_mul]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm .. }
  rcases IsCoatomic.eq_top_or_exists_le_coatom f.ker with h | ⟨M,hM,hle⟩
  · have e := DFunLike.congr_fun (LinearMap.ker_eq_top.mp h) (Pi.single i 1)
    simpa [f, Pi.single_apply, apply_ite φ] using e
  obtain ⟨I,hI,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp
    (isSimpleModule_iff_isCoatom.mpr hM)
  obtain rfl := eq_maximalIdeal hI
  let g : (ι → A) →ₗ[A] ResidueField A := e.toLinearMap.comp M.mkQ
  let c := fun i => g (Pi.single i 1)
  have hg (v : ι → A) : g v = ∑ i, c i * residue A (v i) := by
    conv => lhs; rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Pi.single i (v i) = v i • (Pi.single i (1 : A) : ι → A) by
        ext; simp [Pi.single_apply],
      map_smul, Algebra.smul_def, mul_comm]
    rfl
  have hc : ∀ i, c i = 0 := by
    refine hx _ fun j => ?_
    rw [← hg]
    have : M.mkQ (x j) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (hle (hb j))
    change e (M.mkQ (x j)) = 0
    rw [this, map_zero]
  obtain ⟨v,hv⟩ := (show Function.Surjective g from
    e.surjective.comp M.mkQ_surjective) 1
  rw [hg] at hv
  simp [hc] at hv

variable {E : Curve} {J : Type*} {F : Type} [Field F]

namespace Coord

open Polynomial in
private theorem detect {x y : J → F} (h : ∀ i, E.On (x i) (y i))
    (hx : (Set.range x).Infinite) (a : E.Coord F)
    (ha : ∀ i, lift F (x i) (y i) (h i) a = 0) :
    a = 0 := by
  have hn : QuadraticAlgebra.norm a = 0 := by
    refine eq_zero_of_infinite_isRoot _ (hx.mono ?_)
    rintro _ ⟨i,rfl⟩
    let f := lift F (x i) (y i) (h i)
    have eq : evalRingHom (x i) = f.toRingHom.comp (Double.incl _) :=
      Polynomial.ringHom_ext (fun r => by simp [Double.incl_C])
        ((eval_X (x := x i)).trans (lift_X _ _ (h i)).symm)
    change evalRingHom (x i) _ = 0
    rw [eq]
    change lift F (x i) (y i) (h i) (algebraMap F[X] (E.Coord F) _) = 0
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star, map_mul, ha, zero_mul]
  have : IsDomain (E.Coord F) := by
    apply Double.domain_poly
    rw [show (E.cubicPoly F).natDegree = 3 by unfold cubicPoly; compute_degree!]
    decide
  have he := QuadraticAlgebra.algebraMap_norm_eq_mul_star a
  rw [hn, map_zero, eq_comm, mul_eq_zero, star_eq_zero, or_self] at he
  exact he

private theorem lin_indep {n : ℕ} (c : Pole n → F)
    (h : ∑ p : Pole n, c p • monomial E F p = 0) (p : Pole n) : c p = 0 := by
  have he := congrArg (coeff p) h
  have hm (q : Pole n) : coeff p (monomial E F q) = if p = q then 1 else 0 := by
    simp only [coeff_monomial p.ne_one q.ne_one, Pole.ext_iff]
  simpa [hm] using he

private theorem detect_base [IsLocalRing A] {x y : J → A} (h : ∀ i, E.On (x i) (y i))
    (hx : (Set.range fun i => residue A (x i)).Infinite) (φ : A →+* B) (a : E.Coord B)
    (ha : ∀ i, lift B (φ (x i)) (φ (y i)) (Proj.on_map φ _ _ (h i)) a = 0) :
    a = 0 := by
  obtain ⟨n,_,hn⟩ := exists_bound a 0
  let row := fun i (p : Pole n) => x i ^ xp p * y i ^ yp p
  have hz : ∀ p : Pole n, coeff p a = 0 := by
    refine lift_rank row ?_ φ _ ?_
    · intro c hc
      refine lin_indep c (detect (fun i => Proj.on_map _ _ _ (h i)) hx _ ?_)
      intro i
      simpa [monomial_eq, row] using hc i
    · intro i
      have he := ha i
      rw [expansion hn] at he
      simpa [monomial_eq, row] using he
  simpa [hz] using expansion hn

end Coord

variable [IsLocalRing A]

private theorem finite_fiber (x : F) : Set.Finite
    {P : E.Proj F | ∃ y h, P = Proj.affine x y h} := by
  by_cases hex : ∃ y, E.On x y
  · obtain ⟨y,hy⟩ := hex
    have hn : E.On x (-y) := by simpa [On] using hy
    refine ((Set.finite_singleton (Proj.affine x y hy)).insert
      (Proj.affine x (-y) hn)).subset ?_
    rintro _ ⟨y',hy',rfl⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show y'^2 = y^2 from
      Eq.trans hy' (Eq.symm hy)) with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · refine Set.finite_empty.subset ?_
    rintro _ ⟨y,hy,rfl⟩
    exact (hex ⟨_,hy⟩).elim

private theorem value_map [IsLocalRing B] (φ : A →+* B) (p : pt A ⟶ E.X A) :
    value (X := E.X B) (p.base φ) = Proj.map φ (value p) :=
  p.natural_one (R := LR.self A) (S := (LR.self B).restrict φ)
    (Algebra.ofId A _) ()

/-- Infinitely many points after reduction imply universal density. -/
theorem dense_of_residue {T : Set (pt A ⟶ E.X A)}
    (h : ((fun p => Proj.map (residue A) (value p)) '' T).Infinite) :
    (E.X A).Dense T := by
  let P : (pt A ⟶ E.X A) → E.Proj A := value
  let J := {p // p ∈ T ∧ IsUnit (P p).z}
  let x : J → A := fun p => (P p.val).x
  let y : J → A := fun p => (P p.val).y
  have hon (i) : E.On (x i) (y i) := (P i.val).on i.property.2
  have he (i) : Proj.affine (x i) (y i) (hon i) = P i.val :=
    (P i.val).affine_xy i.property.2
  have hx : (Set.range fun i => residue A (x i)).Infinite := by
    intro hf
    apply h
    refine ((hf.biUnion (t := fun x => {Q : E.Proj (ResidueField A) |
      ∃ y h, Q = Proj.affine x y h}) fun x _ => finite_fiber x).insert 0).subset ?_
    rintro _ ⟨p,hp,rfl⟩
    by_cases hu : IsUnit (P p).z
    · let i : J := ⟨p, hp, hu⟩
      right
      apply Set.mem_biUnion (Set.mem_range_self i)
      have hi : Proj.map (residue A) (value p) =
          Proj.map (residue A) (Proj.affine (x i) (y i) (hon i)) :=
        congrArg _ (he i).symm
      rw [Proj.map_affine] at hi
      exact ⟨_,_,hi⟩
    · left
      have hz : residue A (P p).z = 0 := (residue_eq_zero_iff _).mpr hu
      rw [Proj.map_z] at hz
      simpa using hz
  intro B _ _ φ Z hZ ht Q
  change (E.X B).Sub at Z
  refine of_chart hZ (fun f => Spec.of_scalar (hZ.pull (E.chart B)) ?_ f) Q
  intro a ha
  refine Coord.detect_base hon hx φ a fun i => ha (LR.self B) _ ?_
  rw [Sub.pull_apply, chart_lift]
  have ht' : Z (value (X := E.X B) (i.val.base φ)) := ht i.val i.property.1
  rw [value_map] at ht'
  change Z (R := LR.self B) (Proj.map φ (P i.val)) at ht'
  rw [← he i, Proj.map_affine] at ht'
  exact ht'

theorem dense_of_infinite {T : Set (pt F ⟶ E.X F)} (h : T.Infinite) :
    (E.X F).Dense T :=
  dense_of_residue (h.image (fun _ _ _ _ e =>
    value_injective (Proj.map_injective (residue F).injective e)))

end OAI.NumberTheory.BSD.RADCOM.Curve
