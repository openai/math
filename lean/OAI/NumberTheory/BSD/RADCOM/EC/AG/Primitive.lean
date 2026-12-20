module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.AffineBundle
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Lagrange

/-! # Split tests on affines; primitive-value criterion for triviality -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open Space

variable {B m n p : Type} [CommRing B] [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

namespace Spec

variable (A : Type) [CommRing A] [Algebra A B]

lemma map_coord_mem (a : Matrix m n B) :
    a.map (coord A B) ∈ (Bundle.free _ n).hom (Bundle.free _ m) :=
  Bundle.mem_free_free.mpr fun _ _ => coord_mem A _

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma map_coord_injective : Function.Injective (fun a : Matrix m n B => a.map (coord A B)) :=
  fun _ _ h => Matrix.ext fun i j => coord_injective A B (Matrix.ext_iff.mpr h i j)

lemma splitMono_coord_iff (a : Matrix m n B) :
    Mat.SplitMono (a.map (coord A B)) ↔ Mat.SplitMono a := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  obtain ⟨g,hg,k⟩ := Bundle.exists_left_inverse (IsAffine.spec ..) (map_coord_mem A a) h
  refine ⟨g.map coeff, map_coord_injective A ?_⟩
  dsimp only
  rw [Matrix.map_mul, map_coeff_coord _ (Bundle.mem_free_free.mp hg), k, Mat.map_one]

lemma splitEpi_coord_iff (a : Matrix m n B) :
    Mat.SplitEpi (a.map (coord A B)) ↔ Mat.SplitEpi a :=
  ⟨fun h => ((splitMono_coord_iff A a.transpose).mp h.transpose).transpose, fun h => h.map _⟩

lemma split_coord_iff (a : Matrix n m B) (b : Matrix p n B) :
    Mat.Split (a.map (coord A B)) (b.map (coord A B)) ↔ Mat.Split a b := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  refine Mat.split_iff.mpr ⟨map_coord_injective A ?_, (splitMono_coord_iff A a).mp h.mono,
    (splitEpi_coord_iff A b).mp h.epi, fun _ => ?_⟩
  · dsimp only; rw [Matrix.map_mul, h.zero, Mat.map_zero]
  · have := (coord_injective A B).nontrivial
    exact h.card

end Spec

namespace Bundle

variable {A : Type} [CommRing A] {X : Space A}

/-- Finite collection of frame pairs, compositions scalar and generating. -/
lemma finite_pair (a : X.IsAffine) (V : Bundle X m) :
    ∃ (n : ℕ) (d : Fin n → X.Reg) (f g : Fin n → Matrix m m X.Fn),
      Ideal.span (Set.range d) = ⊤ ∧
        (∀ i, f i ∈ (free X m).hom V) ∧ (∀ i, g i ∈ V.hom (free X m)) ∧
        ∀ i, f i * g i = (d i).val • (1 : Matrix m m X.Fn) := by
  let s := {d : X.Reg | ∃ f ∈ (free X m).hom V, ∃ g ∈ V.hom (free X m),
    f * g = d.val • (1 : Matrix m m X.Fn)}
  have h : Ideal.span s = ⊤ := by
    by_contra hh
    obtain ⟨P,hP,k⟩ := Ideal.exists_le_maximal _ hh
    obtain ⟨d,hd,e⟩ := V.pair_at a P
    exact hd (k (Ideal.subset_span (show d ∈ s from e)))
  obtain ⟨t,ht,k⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).mp h)
  let e := (Fintype.equivFin (↥t)).symm
  let d := fun i => (e i).val
  have hd (i) : d i ∈ s := ht (e i).property
  choose f hf g hg he using hd
  refine ⟨_,d,f,g,?_,hf,hg,he⟩
  apply (Ideal.eq_top_iff_one _).mpr
  apply Ideal.span_mono _ k
  intro x hx
  exact ⟨e.symm ⟨x,hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

end Bundle

namespace Primitive

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Every polynomial whose values generate the unit ideal takes a unit value. -/
def Good (R : Type*) [CommRing R] : Prop :=
  ∀ p : Polynomial R,
    (∀ P : Ideal R, P.IsMaximal → ∃ x, p.eval x ∉ P) → ∃ x, IsUnit (p.eval x)

lemma good_of_primitive
    (h : ∀ p : Polynomial R,
      Ideal.span (Set.range p.coeff) = ⊤ → ∃ x, IsUnit (p.eval x)) : Good R := by
  intro p hp
  apply h
  by_contra hh
  obtain ⟨P,hP,k⟩ := Ideal.exists_le_maximal _ hh
  obtain ⟨x,hx⟩ := hp P hP
  apply hx
  rw [Polynomial.eval_eq_sum_range]
  exact P.sum_mem (fun i _ => Ideal.mul_mem_right _ P (k (Ideal.subset_span ⟨i,rfl⟩)))

lemma Good.equiv (h : Good R) (e : R ≃+* S) : Good S := by
  intro p hp
  let q := p.map e.symm.toRingHom
  have eq (x) : q.eval (e.symm x) = e.symm (p.eval x) :=
    (Polynomial.eval_map ..).trans (Polynomial.eval₂_at_apply _ _)
  have k (P : Ideal R) (_ : P.IsMaximal) : ∃ x, q.eval x ∉ P := by
    obtain ⟨x,hx⟩ := hp (P.comap e.symm) (Ideal.comap_isMaximal_of_surjective _ e.symm.surjective)
    exact ⟨e.symm x, by rw [eq]; exact hx⟩
  obtain ⟨x,hx⟩ := h q k
  obtain ⟨x,rfl⟩ := e.symm.surjective x
  rw [eq] at hx
  exact ⟨x, by simpa using hx.map e⟩

variable (A : Type) [Field A] [Infinite A]

private lemma interpolation [Algebra A R] (k : ℕ) :
    ∃ (x : Fin k → R) (L : Fin k → Polynomial R),
      ∀ i j, (L i).eval (x j) = if i = j then 1 else 0 := by
  let v := fun i : Fin k => Infinite.natEmbedding A i.val
  have hv : Function.Injective v := fun _ _ h =>
    Fin.ext ((Infinite.natEmbedding A).injective h)
  let e := algebraMap A R
  refine ⟨e ∘ v, fun i => (Lagrange.basis Finset.univ v i).map e, ?_⟩
  intro i j
  rw [Function.comp_apply, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  split
  · subst j
    rw [Lagrange.eval_basis_self hv.injOn (Finset.mem_univ _), map_one]
  · rw [Lagrange.eval_basis_of_ne ‹_› (Finset.mem_univ _), map_zero]

end Primitive

section

variable {A : Type} [CommRing A] {X : Space A} {k : ℕ}

open Bundle

private lemma exists_poly (V : Bundle X m)
    (f g : Fin k → Matrix m m X.Fn)
    (hf : ∀ i, f i ∈ (free X m).hom V)
    (hg : ∀ i, g i ∈ V.hom (free X m))
    (L : Fin k → Polynomial X.Reg) :
    ∃ p : Polynomial X.Reg, ∀ t : X.Reg,
      (p.eval t).val = ((∑ i, (L i).eval t • f i) * (∑ i, (L i).eval t • g i)).det := by
  let c (i j : Fin k) (r s : m) : X.Reg :=
    ⟨(g i * f j) r s, mem_free_free.mp (Bundle.mul_mem (hg i) (hf j)) r s⟩
  let M : Matrix m m (Polynomial X.Reg) := Matrix.of fun r s =>
    ∑ i, ∑ j, L i * (L j * Polynomial.C (c i j r s))
  refine ⟨M.det, fun t => ?_⟩
  let φ := X.Reg.val.toRingHom.comp (Polynomial.evalRingHom t)
  have e : φ M.det = (M.map φ).det := φ.map_det M
  have hc (u) : φ (Polynomial.C u) = u.val := congrArg Subtype.val (Polynomial.eval_C (x := t))
  rw [Matrix.det_mul, mul_comm, ← Matrix.det_mul]
  refine e.trans (congrArg Matrix.det ?_)
  rw [Matrix.sum_mul]
  simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  ext r s : 2
  simp only [M, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, hc, Matrix.sum_apply]
  rfl

end

lemma Space.IsAffine.ff_of_good {A : Type} [Field A] [Infinite A] {X : Space A}
    (a : X.IsAffine) (h : Primitive.Good X.Reg) : X.FF := by
  intro m _ _ V
  obtain ⟨k,d,f,g,hd,hf,hg,e⟩ := V.finite_pair a
  obtain ⟨x,L,hL⟩ := Primitive.interpolation (R := X.Reg) A k
  obtain ⟨p,hp⟩ := exists_poly V f g hf hg L
  have hv (j) : p.eval (x j) = d j ^ Fintype.card m := by
    apply Subtype.ext
    rw [hp]
    simp [hL, ite_smul, e]
  have k' (P : Ideal X.Reg) (hP : P.IsMaximal) : ∃ y, p.eval y ∉ P := by
    by_contra! z
    apply hP.ne_top
    apply top_unique
    rw [← hd, Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    exact hP.isPrime.mem_of_pow_mem _ (hv j ▸ z (x j))
  obtain ⟨t,ht⟩ := h p k'
  let F := ∑ i, (L i).eval t • f i
  let G := ∑ i, (L i).eval t • g i
  have u : IsUnit (F * G) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← hp]
    exact ht.map X.Reg.val
  exact ⟨F, Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hf i)),
    (Mat.SplitEpi.of_unit u).of_mul.unit⟩

lemma Spec.ff_of_primitive (A : Type) [Field A] [Infinite A] [Algebra A B]
    (h : ∀ p : Polynomial B,
      Ideal.span (Set.range p.coeff) = ⊤ → ∃ x, IsUnit (p.eval x)) :
    (Spec A B).FF :=
  (IsAffine.spec A B).ff_of_good
    ((Primitive.good_of_primitive h).equiv (Spec.regEquiv A B).toRingEquiv)

end OAI.NumberTheory.BSD.RADCOM.AG
