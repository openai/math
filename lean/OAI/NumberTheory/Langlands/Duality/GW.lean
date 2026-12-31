module

public import OAI.NumberTheory.Langlands.Duality.Compact
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Abstract Greenberg–Wiles calculation

An exact-annihilator dimension chase using the compact cocycle identity.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open GroupTheory.Langlands.GC (Loc)
open Function Module

section

variable {k X Y : Type} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

theorem orthogonal_bound [FiniteDimensional k Y]
    (b : X →ₗ[k] Y →ₗ[k] k) (hb : Injective b)
    (A : Submodule k X) (B : Submodule k Y)
    (h : ∀ x ∈ A, ∀ y ∈ B, b x y = 0) :
    finrank k A + finrank k B ≤ finrank k Y := by
  rw [add_comm, ← Subspace.finrank_add_finrank_dualAnnihilator_eq B]
  let f : A →ₗ[k] B.dualAnnihilator :=
    (b.comp A.subtype).codRestrict _ fun x => (Submodule.mem_dualAnnihilator _).mpr (h _ x.prop)
  have hi : Injective f := fun _ _ he => Subtype.ext (hb (congrArg Subtype.val he))
  exact Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective hi) _

private theorem comap_dim [FiniteDimensional k X]
    (f : X →ₗ[k] Y) (B : Submodule k Y) :
    finrank k (B.comap f) + finrank k f.range =
      finrank k (f.range ⊓ B : Submodule k Y) + finrank k X := by
  have h := (f.domRestrict (B.comap f)).finrank_range_add_finrank_ker
  have hh : f.ker ≤ B.comap f := by
    intro x hx
    change f x = 0 at hx
    exact (show f x ∈ B from hx.symm ▸ B.zero_mem)
  rw [LinearMap.ker_domRestrict, LinearMap.range_domRestrict, Submodule.map_comap_eq,
      (Submodule.comapSubtypeEquivOfLe hh).finrank_eq] at h
  rw [← h, add_assoc, add_comm _ (finrank k f.range), f.finrank_range_add_finrank_ker]

private theorem intersection_dim [FiniteDimensional k X] [FiniteDimensional k Y]
    (b : X →ₗ[k] Y →ₗ[k] k) (hb : Injective b)
    (A L : Submodule k X) (B M : Submodule k Y)
    (ha : ∀ x ∈ A, ∀ y ∈ B, b x y = 0)
    (hl : ∀ x ∈ L, ∀ y ∈ M, b x y = 0)
    (ad : finrank k A + finrank k B = finrank k Y)
    (ld : finrank k L + finrank k M = finrank k Y) :
    finrank k (A ⊓ L : Submodule k X) + finrank k Y =
      finrank k A + finrank k L + finrank k (B ⊓ M : Submodule k Y) := by

  have h₁ := orthogonal_bound b hb (A ⊓ L) (B ⊔ M) (by
    intro x hx y hy
    obtain ⟨y₁,hy₁,y₂,hy₂,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add, ha _ hx.1 _ hy₁, hl _ hx.2 _ hy₂, add_zero])
  have h₂ := orthogonal_bound b hb (A ⊔ L) (B ⊓ M) (by
    intro x hx y hy
    obtain ⟨x₁,hx₁,x₂,hx₂,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, LinearMap.add_apply, ha _ hx₁ _ hy.1, hl _ hx₂ _ hy.2, add_zero])
  have := A.finrank_sup_add_finrank_inf_eq L
  have := B.finrank_sup_add_finrank_inf_eq M
  omega

private theorem gw_dim
    {G H : Type} [AddCommGroup G] [Module k G] [AddCommGroup H] [Module k H]
    [FiniteDimensional k X] [FiniteDimensional k Y]
    [FiniteDimensional k G] [FiniteDimensional k H]
    (f : G →ₗ[k] X) (g : H →ₗ[k] Y)
    (a b s t : ℕ) (L : Submodule k X) (M : Submodule k Y)
    (e : X →ₗ[k] Y →ₗ[k] k) (he : Injective e)
    (hXY : finrank k G + finrank k g.range + b = finrank k H + t + a)
    (hYX : finrank k H + finrank k f.range + a = finrank k G + s + b)
    (bal : finrank k Y = s + t)
    (ho : ∀ x y, e (f x) (g y) = 0)
    (hl : ∀ x ∈ L, ∀ y ∈ M, e x y = 0)
    (ld : finrank k L + finrank k M = finrank k Y) :
    (finrank k (L.comap f) : ℤ) - a - ((finrank k (M.comap g) : ℤ) - b) =
      (finrank k L : ℤ) - s := by
  have := intersection_dim e he f.range L g.range M
    (by rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩; exact ho x y)
    hl (by omega) ld
  have := comap_dim f L
  have := comap_dim g M
  omega

variable {ι : Type} [Fintype ι]
variable {A B : ι → Type}
variable [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
variable [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)]

private theorem dim_pi [∀ i, FiniteDimensional k (A i)]
    (L : (i : ι) → Submodule k (A i)) :
    finrank k (Submodule.pi Set.univ L) = ∑ i, finrank k (L i) := by
  let e : (Submodule.pi Set.univ L) ≃ₗ[k] ((i : ι) → L i) := {
    toFun x i := ⟨x.val i,x.prop i (Set.mem_univ _)⟩
    invFun y := ⟨fun i => (y i).val, fun i _ => (y i).prop⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  rw [e.finrank_eq, finrank_pi_fintype]

private theorem pair_pi
    (e : (i : ι) → (A i →ₗ[k] B i →ₗ[k] k)) (he : ∀ i, Injective (e i)) :
    ∃ p : ((i : ι) → A i) →ₗ[k] ((i : ι) → B i) →ₗ[k] k,
      Injective p ∧ ∀ x y, p x y = ∑ i, e i (x i) (y i) := by
  classical
  refine ⟨LinearMap.mk₂ k (fun x y => ∑ i, e i (x i) (y i))
    (by simp [Finset.sum_add_distrib]) (by simp [Finset.mul_sum])
    (by simp [Finset.sum_add_distrib]) (by simp [Finset.mul_sum]), ?_, fun _ _ => rfl⟩

  rw [injective_iff_map_eq_zero]
  intro x hx
  funext i
  change x i = 0
  apply he i
  rw [map_zero]
  ext y
  have h : ∑ j, e j (x j) (Pi.single i y j) = 0 :=
    LinearMap.congr_fun hx (Pi.single i y)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]),
    Pi.single_eq_same] at h
  exact h

end

variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] (S : Loc G)
variable (X Y : FRep ℚ_[p] G)

abbrev Family := (v : S.I) → Submodule ℚ_[p] (atSite S X v).H1

def sel (L : Family S X) : Submodule ℚ_[p] X.H1 :=
  (Submodule.pi Set.univ L).comap (locOne S X)

theorem mem_sel (L : Family S X) (x) :
    x ∈ sel S X L ↔ ∀ v, locOne S X x v ∈ L v :=
  ⟨fun h v => h v (Set.mem_univ _), fun h v _ => h v⟩

variable [Fintype S.I]
variable [FiniteDimensional ℚ_[p] X.Z1] [FiniteDimensional ℚ_[p] Y.Z1]

private theorem rank_calc
    (hX : X.IsContinuous) (hY : Y.IsContinuous)
    (dim : X.dim = Y.dim)
    (raw_eq : finrank ℚ_[p] X.Z1 = finrank ℚ_[p] (raw S Y)) :
    finrank ℚ_[p] X.H1 + finrank ℚ_[p] (locOne S Y).range + Y.h0 =
      finrank ℚ_[p] Y.H1 + (∑ v, (atSite S Y v).h0) + X.h0 := by
  have := dim_Z1 hX
  have := dim_Z1 hY
  have := dim_raw S Y
  omega

variable [∀ v, FiniteDimensional ℚ_[p] (atSite S X v).H1]
variable [∀ v, FiniteDimensional ℚ_[p] (atSite S Y v).H1]

/-- Abstract Greenberg–Wiles identity under compact Euler and local pairing hypotheses. -/
theorem gw
    (hX : X.IsContinuous) (hY : Y.IsContinuous)
    (dim : X.dim = Y.dim)
    (rawX : finrank ℚ_[p] X.Z1 = finrank ℚ_[p] (raw S Y))
    (rawY : finrank ℚ_[p] Y.Z1 = finrank ℚ_[p] (raw S X))
    (bal : (∑ v, finrank ℚ_[p] (atSite S Y v).H1) =
      (∑ v, (atSite S X v).h0) + (∑ v, (atSite S Y v).h0))
    (e : (v : S.I) →
      (atSite S X v).H1 →ₗ[ℚ_[p]] (atSite S Y v).H1 →ₗ[ℚ_[p]] ℚ_[p])
    (he : ∀ v, Injective (e v))
    (ort : ∀ x y, ∑ v, e v (locOne S X x v) (locOne S Y y v) = 0)
    (L : Family S X) (M : Family S Y)
    (loc : ∀ v, ∀ x ∈ L v, ∀ y ∈ M v, e v x y = 0)
    (dimLoc : ∀ v, finrank ℚ_[p] (L v) + finrank ℚ_[p] (M v) =
      finrank ℚ_[p] (atSite S Y v).H1) :
    (finrank ℚ_[p] (sel S X L) : ℤ) - X.h0 -
      ((finrank ℚ_[p] (sel S Y M) : ℤ) - Y.h0) =
      ∑ v, ((finrank ℚ_[p] (L v) : ℤ) - (atSite S X v).h0) := by
  obtain ⟨b,hb,h⟩ := pair_pi e he

  have := FiniteDimensional.of_surjective _ X.mkH1_surjective
  have := FiniteDimensional.of_surjective _ Y.mkH1_surjective
  rw [sel, sel, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, ← dim_pi L]
  refine gw_dim _ _ _ _ _ _ _ _ b hb
    (rank_calc S X Y hX hY dim rawX)
    (rank_calc S Y X hY hX dim.symm rawY)
    ?_ (fun x y => (h ..).trans (ort x y)) ?_ ?_
  · rw [finrank_pi_fintype, bal]
  · intro x hx y hy
    rw [h]
    exact Finset.sum_eq_zero fun v _ =>
      loc v _ (hx v (Set.mem_univ _)) _ (hy v (Set.mem_univ _))
  · rw [dim_pi, dim_pi, ← Finset.sum_add_distrib, finrank_pi_fintype]
    exact Finset.sum_congr rfl fun _ _ => dimLoc _

end OAI.NumberTheory.Langlands.Duality
