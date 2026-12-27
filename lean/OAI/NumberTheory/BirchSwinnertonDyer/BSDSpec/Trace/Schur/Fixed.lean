module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CyclicInertia
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.Flat.Basic

/-!
Invariants for normal subgroups.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD.Common Function
open scoped RepNotation TensorProduct

variable {G : Type} [Group G] (I : Subgroup G) [I.Normal] (V : Rho G)

abbrev liftN : G →* Subgroup.normalizer (I : Set G) :=
  (MonoidHom.id G).codRestrict _ (by
    intro x; rw [Subgroup.normalizer_eq_top]; trivial)

/-- Fixed representation of a normal subgroup. -/
abbrev fixed : Rho G :=
  Rho.of ((inertiaRep V.ρ I).comp (liftN I))

omit [I.Normal] in
lemma mem_fixed (x : V) : x ∈ inertiaSpace V.ρ I ↔ ∀ i ∈ I, V.ρ i x = x := mem_inertiaSpace ..

def ιfixed : (fixed I V).ρ →ᵣ V.ρ :=
  .ofLinearMap (inertiaSpace V.ρ I).subtype (fun _ _ => rfl)

lemma fixed_ker : I ≤ (fixed I V).ρ.ker := by
  intro i hi
  rw [MonoidHom.mem_ker]
  apply LinearMap.ext; intro x; apply Subtype.ext
  exact (mem_fixed I V _).mp x.property i hi

lemma trivial_action {U : Rho G} {i : G} (h : i ∈ U.ρ.ker) (x : U) :
    U.ρ i x = x := by rw [MonoidHom.mem_ker.mp h]; rfl

lemma roots_fixed_mul {g h : G} (he : g⁻¹ * h ∈ I) :
    (fixed I V).roots g = (fixed I V).roots h := by
  have hi := MonoidHom.mem_ker.mp (fixed_ker I V he)
  unfold Rho.roots
  conv => rhs; rw [← mul_inv_cancel_left g h, map_mul, hi, mul_one]

lemma fixed_unique (U : Rho G)
    (f : U →ₗ[ℂ] V) (hc : ∀ g x, f (U.ρ g x) = V.ρ g (f x)) (hi : Injective f)
    (hk : ∀ i ∈ I, ∀ x, U.ρ i x = x)
    (hs : ∀ y, (∀ i ∈ I, V.ρ i y = y) → ∃ x, f x = y) :
    (fixed I V).Iso U := by
  let t : U →ₗ[ℂ] inertiaSpace V.ρ I := f.codRestrict _ fun x => (mem_fixed I V _).mpr
    (fun i a => by rw [← hc, hk i a])
  have hb : Bijective t := by
    refine ⟨fun x y h => hi (congrArg Subtype.val h), ?_⟩
    intro y
    obtain ⟨x,h⟩ := hs y ((mem_fixed I V _).mp y.property)
    exact ⟨x,Subtype.ext h⟩
  exact Rho.Iso.symm ⟨.ofLinearEquiv (.ofBijective t hb) (fun g x => Subtype.ext (hc g x))⟩

lemma fixed_self (hk : I ≤ V.ρ.ker) : (fixed I V).Iso V :=
  fixed_unique I V V .id (fun _ _ => rfl) (fun _ _ h => h)
    (fun _ hi => trivial_action (hk hi)) (fun y _ => ⟨y,rfl⟩)

lemma fixed_iso {U V : Rho G} (h : V.Iso U) :
    (fixed I V).Iso (fixed I U) := by
  obtain ⟨e⟩ := h.symm
  apply fixed_unique I V (fixed I U) (e.toLinearEquiv.toLinearMap ∘ₗ (inertiaSpace U.ρ I).subtype)
    (fun g x => e.comm g (x : U))
    (fun _ _ h => Subtype.ext (e.toLinearEquiv.injective h))
    (fun _ hi => trivial_action (fixed_ker I U hi))
  intro y hy
  obtain ⟨x,rfl⟩ := e.toLinearEquiv.surjective y
  exact ⟨⟨x,(mem_fixed I U _).mpr fun i hi =>
    e.toLinearEquiv.injective ((e.comm i x).trans (hy i hi))⟩,rfl⟩

lemma fixed_pull {H : Type} [Group H] (J : Subgroup H) [J.Normal] (f : H →* G)
    (h : J.map f = I) :
    (fixed J (V.pull f)).Iso ((fixed I V).pull f) := by
  apply fixed_unique _ _ _ (inertiaSpace V.ρ I).subtype
    (fun _ _ => rfl) Subtype.val_injective
  · intro j hj
    exact trivial_action (fixed_ker I V (h.le ⟨_,hj,rfl⟩))
  · exact fun y hy => ⟨⟨y,(mem_fixed I V _).mpr fun i hi => by
      obtain ⟨j,hj,rfl⟩ := h.ge hi; exact hy j hj⟩, rfl⟩

lemma fixed_twist (χ : G →* ℂ) (h : I ≤ χ.ker) :
    (fixed I (V.twist χ)).Iso ((fixed I V).twist χ) := by
  apply fixed_unique _ _ _ (inertiaSpace V.ρ I).subtype
    (fun _ _ => rfl) Subtype.val_injective
  · exact fun _ hi => trivial_action
      ((fixed I V).le_ker_twist χ ⟨fixed_ker I V hi, h hi⟩)
  · intro y hy
    refine ⟨⟨y,(mem_fixed I V _).mpr fun i hi => ?_⟩,rfl⟩
    simpa [Rho.rho_twist, MonoidHom.mem_ker.mp (h hi)] using hy i hi

lemma fixed_fixed (J : Subgroup G) [J.Normal] (h : J ≤ I) :
    (fixed I V).Iso (fixed I (fixed J V)) := by
  apply fixed_unique _ _ _ ((inertiaSpace V.ρ J).subtype ∘ₗ
    (inertiaSpace (fixed J V).ρ I).subtype) (fun _ _ => rfl)
    (fun _ _ h => Subtype.ext (Subtype.ext h))
    (fun _ hi => trivial_action (fixed_ker _ _ hi))
  intro y hy
  exact ⟨⟨⟨y,(mem_fixed J V _).mpr fun j hj => hy j (h hj)⟩,
    (mem_fixed I (fixed J V) _).mpr fun i hi => Subtype.ext (hy i hi)⟩,rfl⟩

lemma fixed_grow (J : Subgroup G) [J.Normal] (h : I ≤ J)
    (h' : ∀ y, (∀ i ∈ I, V.ρ i y = y) → ∀ j ∈ J, V.ρ j y = y) :
    (fixed I V).Iso (fixed J V) :=
  fixed_unique _ _ _ (inertiaSpace V.ρ J).subtype (fun _ _ => rfl) Subtype.val_injective
    (fun _ hi => trivial_action (fixed_ker J V (h hi)))
    (fun y hy => ⟨⟨y,(mem_fixed J V _).mpr (h' y hy)⟩,rfl⟩)

section Slice
variable {X Y : Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

private def slice (a : Y →ₗ[ℂ] ℂ) : X ⊗[ℂ] Y →ₗ[ℂ] X :=
  (TensorProduct.rid ℂ X).toLinearMap ∘ₗ a.lTensor X

open TensorProduct

private lemma slice_act (a : Y →ₗ[ℂ] ℂ) (A : Module.End ℂ X) (z : X ⊗[ℂ] Y) :
    A (slice a z) = slice a (map A .id z) := by
  induction z with
  | add => simp_all only [map_add]
  | tmul => simp [slice]

private lemma slice_id {n : ℕ} (b : Module.Basis (Fin n) ℂ Y) (z : X ⊗[ℂ] Y) :
    ∑ i, slice (b.coord i) z ⊗ₜ[ℂ] b i = z := by
  induction z with
  | add => simp_all only [map_add, add_tmul, Finset.sum_add_distrib]
  | tmul x y =>
    simp [slice]
    simp_rw [smul_tmul, ← tmul_sum, b.sum_repr]

end Slice

lemma fixed_tensor (τ : Rho G) (hk : I ≤ τ.ρ.ker) :
    (fixed I (V.tprod τ)).Iso ((fixed I V).tprod τ) := by
  apply fixed_unique _ _ _ ((inertiaSpace V.ρ I).subtype.rTensor τ)
  · intro g y
    induction y using _root_.TensorProduct.inductionOn with
    | add => simp_all only [map_add]
    | tmul x y =>
      change ((inertiaSpace V.ρ I).subtype.rTensor τ)
        (TensorProduct.map ((fixed I V).ρ g) (τ.ρ g) (x ⊗ₜ[ℂ] y)) =
        TensorProduct.map (V.ρ g) (τ.ρ g) _
      rw [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        TensorProduct.map_tmul]
      rfl
  · exact Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  · exact fun _ hi => trivial_action
      ((fixed I V).le_ker_tprod τ ⟨fixed_ker I V hi, hk hi⟩)
  · intro z hz
    have hv (a : τ →ₗ[ℂ] ℂ) : slice a z ∈ inertiaSpace V.ρ I := by
      refine (mem_fixed _ _ _).mpr fun i hi => ?_
      have he : τ.ρ i = .id := hk hi
      rw [slice_act, ← he]
      exact congrArg (slice a) (hz i hi)
    let b := Module.finBasis ℂ τ
    refine ⟨∑ i, (⟨_, hv (b.coord i)⟩ : inertiaSpace V.ρ I) ⊗ₜ[ℂ] b i, ?_⟩
    simp only [map_sum, LinearMap.rTensor_tmul]
    exact slice_id b z

open Module.End

lemma roots_subset {U V : Rho G} (f : U.ρ →ᵣ V.ρ) (hi : Injective f) (g : G) :
    U.roots g ⊆ V.roots g := by
  intro z
  rw [Rho.roots, Rho.roots, Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← hasEigenvalue_iff_isRoot_charpoly, ← hasEigenvalue_iff_isRoot_charpoly]
  intro h
  obtain ⟨x,hx⟩ := h.exists_hasEigenvector
  have hy : HasEigenvector (V.ρ g) z (f x) :=
    ⟨mem_eigenspace_iff.mpr (by rw [← f.comm, mem_eigenspace_iff.mp hx.1,
      map_smul]), fun h => hx.2 (hi (h.trans (map_zero f).symm))⟩
  exact hasEigenvalue_of_hasEigenvector hy

lemma roots_fixed_subset (g : G) : (fixed I V).roots g ⊆ V.roots g :=
  roots_subset (ιfixed I V) Subtype.val_injective g

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
