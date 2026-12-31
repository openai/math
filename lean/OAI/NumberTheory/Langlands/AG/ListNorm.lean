module
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

public import OAI.NumberTheory.Langlands.AG.PolyBound
import OAI.NumberTheory.Langlands.AG.Ops
import OAI.NumberTheory.Langlands.AG.IntegralClosedLift
import OAI.NumberTheory.Langlands.AG.Affine

/-! # List descent across integral extensions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open Polynomial

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}
  {A : ValEnv k} {φ : R ⟶ S}

set_option backward.isDefEq.respectTransparency.types false in
lemma ValEnv.liftIntegral [IsAlgClosed A.K] (hi : φ.hom.toRingHom.IsIntegral)
    (x : R ⟶ A.R) (compat : ∀ a, φ.hom a = 0 → x.hom a = 0) :
    ∃ y, φ ≫ y = x := by
  refine IntegralMap.vClosed_lift ((integralMap_spec φ).mpr hi) (VClosed.of_frac A.K) x ?_
  let := φ.hom.toRingHom.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hi⟩
  obtain ⟨q, -, _, hq⟩ := (primeMap x ⊥).asIdeal.exists_ideal_over_prime_of_isIntegral
    (⊥ : Ideal S) compat
  refine ⟨(ptSpec S).symm ⟨q, inferInstance⟩, (ptSpec R).injective ?_⟩
  rw [ptSpec_ptMap, ptSpec_point, Homeomorph.apply_symm_apply]
  exact PrimeSpectrum.ext hq

lemma ValEnv.liftIntegralInj [IsAlgClosed A.K] (hi : φ.hom.toRingHom.IsIntegral)
    (hinj : Function.Injective φ.hom) (x : R ⟶ A.R) :
    ∃ y, φ ≫ y = x :=
  liftIntegral hi x (fun _ h => by rw [(map_eq_zero_iff _ hinj).mp h, map_zero])

variable [IsDomain R] [IsDomain S] [IsIntegrallyClosed R]

lemma liftPoly (hi : φ.hom.toRingHom.IsIntegral)
    (hinj : Function.Injective φ.hom) (s : S) :
    ∃ p : Polynomial R, p.Monic ∧ ∀ (A : ValEnv k) [IsAlgClosed A.K] (x : R ⟶ A.R) b,
      (p.map x.hom.toRingHom).eval b = 0 ↔ ∃ y : S ⟶ A.R, φ ≫ y = x ∧ y.hom s = b := by
  let := φ.hom.toRingHom.toAlgebra
  have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have hs : IsIntegral R s := hi s
  refine ⟨minpoly R s, minpoly.monic hs, ?_⟩
  intro A hA x b
  constructor
  · rw [eval_map]
    intro he
    let T := CommAlgCat.of k (Polynomial R)
    let e (D : CommAlgCat.{0} k) (a : R ⟶ D) (t : D) : T ⟶ D :=
      CommAlgCat.ofHom (show Polynomial R →ₐ[k] D from
        { eval₂RingHom a.hom.toRingHom t with
          commutes' := fun u => (eval₂_C ..).trans (a.hom.commutes u) })
    have ec (D a t) (r : R) : (e D a t).hom (C r) = a.hom r := eval₂_C ..
    have ex (D a t) : (e D a t).hom X = t := eval₂_X ..
    have h : (e S φ s).hom.toRingHom.IsIntegral := by
      apply RingHom.IsIntegral.tower_top (show R →+* T from C)
      exact (RingHom.ext (ec S φ s) : (e S φ s).hom.toRingHom.comp (show R →+* T from C) = φ.hom.toRingHom).symm ▸ hi
    have compat (p : Polynomial R) (hp : (e S φ s).hom p = 0) :
        (e _ x b).hom p = 0 := by
      obtain ⟨q, rfl⟩ := minpoly.isIntegrallyClosed_dvd hs (show aeval s p = 0 from hp)
      have z : (e _ x b).hom (minpoly R s) = 0 := he
      exact (map_mul (e _ x b).hom _ _).trans (by rw [z, zero_mul])
    obtain ⟨y, hy⟩ := ValEnv.liftIntegral h (e _ x b) compat
    have hv (p) : y.hom ((e S φ s).hom p) = (e _ x b).hom p :=
      ConcreteCategory.congr_hom hy p
    refine ⟨y, ?_, (congrArg y.hom (ex S φ s).symm).trans ((hv X).trans (ex _ x b))⟩
    ext r
    exact (congrArg y.hom (ec S φ s r).symm).trans ((hv _).trans (ec _ x b r))
  · rintro ⟨y, rfl, rfl⟩
    change ((minpoly R s).map (y.hom.toRingHom.comp (algebraMap R S))).eval
      (y.hom.toRingHom s) = _
    rw [← Polynomial.map_map, eval_map, eval₂_at_apply, eval_map]
    exact (congrArg y.hom.toRingHom (minpoly.aeval R s)).trans (map_zero _)

namespace VHeight

lemma MinVal.of_ext {B : ValEnv k} {ι : Type} {g : ι → A.R} {r : ℝ} (e : A.Ext B)
    (h : MinVal B (fun i => e.r (g i)) r) : MinVal A g r := by
  obtain ⟨h, i, hi, eq⟩ := h
  have hg : g i ≠ 0 := fun a => hi (by dsimp only; rw [a]; exact map_zero e.r.hom)
  exact ⟨fun j hj => (h j (e.ne_r hj)).trans_eq (e.val_r hj),
    i, hg, eq.trans (e.val_r hg)⟩

variable {G : GD (Spec R)} {t : Parameter G} {h : VHeight t}

omit [IsDomain R] [IsIntegrallyClosed R] in
private lemma byList_test (hr : Regular h) (N : ℕ) {ι : Type} [Finite ι] (g : ι → R)
    (test : ∀ (A : ValEnv k) [IsAlgClosed A.K] (x : R ⟶ A.R) hx,
      MinVal A (fun i => x.hom (g i)) (N * h A ⟨x, hx⟩)) :
    ByList (N • h) := by
  refine ⟨ι, inferInstance, fun i => ⟨fun y => y.hom (g i), by rintro A B y _ _ rfl; rfl⟩, ?_⟩
  intro A x hx
  obtain ⟨B, ⟨e⟩, _⟩ := A.extend_algClosed
  have hy : t.val ((Spec R).map e.r x) ≠ 0 := by rw [← t.map]; exact e.ne_r hx
  change MinVal _ _ (N • h A _)
  rw [nsmul_eq_mul, hr.ext e x hx hy]
  exact MinVal.of_ext e (test B _ hy)

private lemma commonWeight {ι : Type} [Finite ι] (n : ι → ℕ) :
    ∃ (N : ℕ) (e : ∀ i, Fin (n i) → ℕ),
      0 < N ∧ ∀ i j, (n i - j.val) * e i j = N := by
  cases nonempty_fintype (Σ i, Fin (n i))
  let g (ij : Σ i, Fin (n i)) := n ij.1 - ij.2.val
  let N := ∏ ij, g ij
  refine ⟨N, fun i j => N / g ⟨i, j⟩,
    Finset.prod_pos (fun ij _ => Nat.sub_pos_of_lt ij.2.isLt), fun i j =>
      Nat.mul_div_cancel' (Finset.dvd_prod_of_mem g (Finset.mem_univ (⟨i, j⟩ : Σ i, Fin (n i))))⟩

lemma norm_list (hi : φ.hom.toRingHom.IsIntegral)
    (hinj : Function.Injective φ.hom)
    (hr : Regular h) (b : ByList (h.over (Spec.map φ))) :
    ∃ N : ℕ, 0 < N ∧ ByList (N • h) := by
  obtain ⟨ι, _, s, bs⟩ := b
  let f (i : ι) : S := (s i).eval (𝟙 S)
  choose p m hp using fun i => liftPoly hi hinj (f i)
  let n (i : ι) := (p i).natDegree
  obtain ⟨N, e, pos, he⟩ := commonWeight n
  let g (ij : Σ i, Fin (n i)) := (p ij.1).coeff ij.2 ^ e ij.1 ij.2
  refine ⟨N, pos, byList_test hr N g ?_⟩
  intro A hA x hx
  have mv (y : S ⟶ A.R) (hy : φ ≫ y = x) :
      MinVal A (fun i => y.hom (f i)) (h A ⟨x, hx⟩) := by
    subst x
    have eq (i) : y.hom (f i) = (s i).eval y :=
      (s i).naturality (x := 𝟙 S) y (Category.id_comp _)
    simp_rw [eq]
    exact bs A y hx
  obtain ⟨y, hy⟩ := ValEnv.liftIntegralInj hi hinj x
  obtain ⟨i, hne, eq⟩ := (mv y hy).2
  let q (i) := (p i).map x.hom.toRingHom
  have eqc (ij : Σ i, Fin (n i)) :
      x.hom (g ij) = (q ij.1).coeff ij.2 ^ e ij.1 ij.2 := by
    simp [q, g]
  simp_rw [eqc]
  refine ValEnv.minVal_coeff q n (fun j => (m j).natDegree_map _)
    (fun j => (m j).map _) ⟨hne, eq.symm⟩ ?_ ⟨i, (hp i A x _).mpr ⟨y, hy, rfl⟩⟩ e N he
  intro j a ha
  obtain ⟨z, hz, rfl⟩ := (hp j A x _).mp ha
  exact (mv z hz).1 j

lemma listed_norm (hi : φ.hom.toRingHom.IsIntegral)
    (hinj : Function.Injective φ.hom)
    (hr : Regular h) (b : Listed (h.over (Spec.map φ))) :
    Listed h := by
  obtain ⟨n, m, hn, b⟩ := b
  have hr' : Regular (n • h + m • scalar t) :=
    hr.all₂ (regular_scalar t) (fun x y => n • x + m • y) (by simp)
  obtain ⟨N, hN, l⟩ := norm_list hi hinj hr' b
  rw [smul_add, ← mul_smul, ← mul_smul] at l
  exact ⟨_, _, Nat.mul_pos hN hn, l⟩

end VHeight

end OAI.NumberTheory.Langlands.AG
