module

public import OAI.NumberTheory.Langlands.AG.BComplex.TensorCart
import Mathlib.RingTheory.Flat.Basic

/-!
# Complex-level lemmas for weak-perfect projection

The homology of a perfect complex tensored with a module.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG


namespace Projection
open BComplex Function

variable {R S : Type} [CommRing R] [CommRing S]
variable {σ : R →+* S} {i : ℤ}

private lemma middle {A B C : BComplex R}
    {f : A.Hom B} {g : B.Hom C} (mono : Injective f.m)
    (exact : Exact f.m g.m) (epi : Surjective g.m) :
    Exact (f.H i) (g.H i) := by
  intro v
  constructor
  · obtain ⟨x, hx, rfl⟩ := exists_cl v
    intro h
    rw [Map.H_cl] at h
    obtain ⟨z, -, hz⟩ := cl_eq_zero' h (i-1) (by omega)
    obtain ⟨w, rfl⟩ := epi z
    obtain ⟨a, ha⟩ := (exact (x - B.d w)).mp (by rw [map_sub, ← g.d_m, hz, sub_self])
    have : A.d a = 0 :=
      mono (by rw [← f.d_m, ha, map_sub, hx.d, d_d, sub_self, map_zero])
    have : A.Cy i (A.p i a) :=
      ⟨by simp [Deg], by simpa [this] using (A.p_d (i+1) a).symm⟩
    refine ⟨cl _ this, ?_⟩
    symm
    rw [Map.H_cl, cl_eq, ← f.p_m, ha, map_sub, hx.deg.eq, p_d]
    exact ⟨_, (sub_sub_cancel _ _).symm⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨x, hx, rfl⟩ := exists_cl a
    rw [Map.H_cl, Map.H_cl]
    exact (cl_congr (exact.apply_apply_eq_zero x)).trans cl_zero

private lemma left {A B C : BComplex R}
    {f : A.Hom B} {g : B.Hom C} (mono : Injective f.m)
    (exact : Exact f.m g.m) (epi : Surjective g.m)
    (surj : Surjective (g.H (i-1))) : Injective (f.H i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  obtain ⟨x, hx, rfl⟩ := exists_cl a
  rw [Map.H_cl] at h
  obtain ⟨b, hb, e⟩ := cl_eq_zero' h (i-1) (by omega)
  have c : C.Cy (i-1) (g.m b) :=
    ⟨hb.map g, by rw [g.d_m, e, exact.apply_apply_eq_zero]⟩
  obtain ⟨a, ea⟩ := surj (cl _ c)
  obtain ⟨y, hy, rfl⟩ := exists_cl a
  obtain ⟨z, hz⟩ := cl_eq.mp ((Map.H_cl g hy).symm.trans ea)
  obtain ⟨w, rfl⟩ := epi z
  obtain ⟨a, ha⟩ := (exact (b - y + B.d w)).mp
    (by rw [map_add, map_sub, ← g.d_m, hz, sub_add_sub_cancel, sub_self])
  exact cl_eq_zero.mpr ⟨a, mono (by rw [← f.d_m, ha, map_add, map_sub, hy.d, d_d,
    add_zero, sub_zero, e])⟩

abbrev tor (P : BComplex R) (M : ModuleCat.{0} R) (i : ℤ) :=
  (P.tensor (single M 0)).H i

variable {P : BComplex R} {Q : BComplex S}
variable {M N O : ModuleCat.{0} R} {M' N' : ModuleCat.{0} S}

def cross (i : ℤ) (f : Map σ P Q) (a : M →ₛₗ[σ] M') :
    tor P M i →ₛₗ[σ] tor Q M' i :=
  (f.tensor (singleMap a 0)).H i

abbrev run (i : ℤ) (P : BComplex R) (a : M →ₗ[R] N) := cross i P.id a

lemma run_cross (f : Map σ P Q) (a : M →ₛₗ[σ] M') (b : M' →ₗ[S] N') (x) :
    run i Q b (cross i f a x) = cross i f (b.comp a) x := by
  rw [run, cross, cross, ← comp_H, tensor_comp]
  rfl

lemma cross_run (a : M →ₗ[R] N) (f : Map σ P Q) (b : N →ₛₗ[σ] M') (x) :
    cross i f b (run i P a x) = cross i f (b.comp a) x := by
  rw [cross, run, cross, ← comp_H, tensor_comp]
  rfl

lemma run_run (a : M →ₗ[R] N) (b : N →ₗ[R] O) (x) :
    run i P b (run i P a x) = run i P (b.comp a) x := cross_run ..

lemma run_id (x : tor P M i) : run i P (LinearMap.id (M := M)) x = x := by
  simpa only [← tensor_id] using! id_H x

lemma cross_bijective (i : ℤ) {f : Map σ P Q} (hf : f.IsCart)
    {a : M →ₛₗ[σ] M'} (ha : Bijective a) : Bijective (cross i f a) :=
  hf.qi_tensor (singleMap a 0) ha i

lemma run_exact (hp : P.IsPerf) {a : M →ₗ[R] N} {b : N →ₗ[R] O}
    (mono : Injective a) (exact : Exact a b) (epi : Surjective b) (i : ℤ) :
    Exact (run i P a) (run i P b) ∧
      (Surjective (run (i-1) P b) → Injective (run i P a)) := by
  have := hp.projective
  have m := Module.Flat.lTensor_preserves_injective_linearMap (M := P.M) a mono
  have h := Module.Flat.lTensor_exact P.M exact
  have e := LinearMap.lTensor_surjective P.M epi
  exact ⟨middle m h e, left m h e⟩

lemma tor_bound (P : BComplex R) :
    ∃ l : ℤ, ∀ i < l, ∀ M, Subsingleton (tor P M i) := by
  obtain ⟨l, u, h⟩ := P.bound
  refine ⟨l, fun i hi M => ?_⟩
  suffices v : (P.tensor (single M 0)).Vanish i from
    ⟨fun x y => (v x).trans (v y).symm⟩
  apply vanishes
  change ∀ x, P.tensorP (single M 0) i x = 0
  intro x
  induction x using tensorInd P (single M 0) with
  | mem n x y hx =>
    rw [tensorP_tmul _ _ _ hx]
    by_cases e : n < l
    · simp [hx.eq.symm.trans (h n (.inl e) x)]
    · have : (single M 0).p (i - n) y = 0 := by
        simp [single, show i - n ≠ 0 by omega]
      rw [this, TensorProduct.tmul_zero]
  | add => simp [*]

lemma run_add (a b : M →ₗ[R] N) (x : tor P M i) :
    run i P (a+b) x = run i P a x + run i P b x := by
  obtain ⟨x, hx, rfl⟩ := exists_cl x
  simp only [run, cross, Map.H_cl]
  suffices ∀ {A : BComplex R} {p q r : A.M} (hp : A.Cy i p)
      (hq : A.Cy i q) (hr : A.Cy i r), p = q + r → cl p hp = cl q hq + cl r hr by
    apply this
    exact LinearMap.congr_fun (LinearMap.lTensor_add P.M a b) x
  rintro A p q r hp hq hr rfl
  exact map_add (A.cls i) ⟨q, hq⟩ ⟨r, hr⟩

lemma run_smul (a : M →ₗ[R] N) (r : R) (x : tor P M i) :
    run i P (r • a) x = r • run i P a x := by
  obtain ⟨x, hx, rfl⟩ := exists_cl x
  simp only [run, cross, Map.H_cl]
  suffices ∀ {A : BComplex R} {p q : A.M} (hp : A.Cy i p)
      (hq : A.Cy i q), p = r • q → cl p hp = r • cl q hq by
    apply this
    exact LinearMap.congr_fun (LinearMap.lTensor_smul P.M r a) x
  rintro A p q hp hq rfl
  exact map_smul (A.cls i) r ⟨q, hq⟩

end Projection
end OAI.NumberTheory.Langlands.AG
