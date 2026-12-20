module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.CornerCodes.Local
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Reading a corner of a pushed module

At a site we expect a quotient of the stalk by t^l to map bijectively to
the corner. Passing to the small square means further killing x and t.
This is the channel by which we'll read the expansion.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier

open Coding

variable {k R : Type} [Field k] [CommRing R]

structure Channel (σ : k ≃+* k) (l P : ℕ) (s : Spot k R)
    (M : Type) [AddCommGroup M] [Module R M] (A : Corner k) where
  read : M →+ A.J
  surj : Function.Surjective read
  ker (v) (h : read v = 0) : ∃ w, s.t ^ l • w = v
  scalar (c : k) (v) : read (s.α c • v) = σ c • read v
  mon (a b : ℕ) (v) : read ((s.x ^ a * s.t ^ b) • v) = A.mon (a*P) (b*P) (read v)

namespace Channel

variable {σ : k ≃+* k} {l P : ℕ} {s : Spot k R}
    {M : Type} [AddCommGroup M] [Module R M] {A : Corner k}

open IsLocalRing

section
variable [IsLocalRing R] (C : Channel σ l P s M A)
  (hx : ¬IsUnit s.x) (ht : ¬IsUnit s.t) (hl : 0 < l)
include hx ht hl

lemma tail (v : M) (h : A.square P (C.read v) = 0) :
    v ∈ maximalIdeal R • (⊤ : Submodule R M) := by
  have h1 := (Submodule.Quotient.mk_eq_zero (A.tail P)).mp h
  obtain ⟨_, ⟨x,rfl⟩, _, ⟨t,rfl⟩, e⟩ := Submodule.mem_sup.mp h1
  obtain ⟨x,rfl⟩ := C.surj x
  obtain ⟨t,rfl⟩ := C.surj t
  have hv : C.read (v - (s.x • x + s.t • t)) = 0 := by
    have a := C.mon 1 0 x
    have b := C.mon 0 1 t
    simp [Corner.mon] at a b
    rw [map_sub, map_add, a,b,e, sub_self]
  obtain ⟨w, hw⟩ := C.ker _ hv
  rw [sub_eq_iff_eq_add.mp hw.symm]
  exact add_mem
    (Submodule.smul_mem_smul ((maximalIdeal R).pow_mem_of_mem ht _ hl) trivial)
    (add_mem (Submodule.smul_mem_smul hx trivial) (Submodule.smul_mem_smul ht trivial))

lemma span [Module.Finite R M] {I V : Type} [Fintype I] [AddCommGroup V] [Module k V]
    (g : I → M) (b : Module.Basis I k V)
    (f : V →ₗ[k] A.J)
    (hf : Function.Surjective (A.square P ∘ₗ f))
    (hg : ∀ i, C.read (g i) = f (b i)) :
    Submodule.span R (Set.range g) = ⊤ := by
  apply top_unique
  apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (maximalIdeal_le_jacobson _)
  intro v _
  obtain ⟨z,hz⟩ := hf (A.square P (C.read v))
  let w := ∑ i, s.α (σ.symm (b.repr z i)) • g i
  have hw : C.read w = f z := calc
    _ = ∑ i, b.repr z i • f (b i) := by simp [w,C.scalar,hg]
    _ = _ := by simp only [← f.map_smul, ← map_sum, b.sum_repr]
  refine Submodule.mem_sup.mpr ⟨w, Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)),
    v-w, C.tail hx ht hl _ ?_, add_sub_cancel ..⟩
  rw [map_sub, hw, map_sub, ← hz, LinearMap.comp_apply, sub_self]

end

variable {S N : Type} [CommRing S] [AddCommGroup N] [Module S N] {φ : R →+* S}

/-- Channel from a bijective stalk map. -/
def make (P l : ℕ) (σ : k ≃+* k) (s : Spot k R) (u : Spot k S)
    (f : M →ₛₗ[φ] N) (hf : Function.Bijective f)
    (hx : φ s.x = u.x ^ P) (ht : φ s.t = u.t ^ P)
    (he : ∀ c, φ (s.α c) = u.α (σ c)) :
    Channel σ l P s M (u.corner (l * P) N) where
  read := (u.proj _ _).toAddMonoidHom.comp f.toAddMonoidHom
  surj := (u.surj_proj _ _).comp hf.2
  ker v h := by
    obtain ⟨w, hw⟩ := (u.proj_zero _ _ (f v)).mp h
    obtain ⟨w,rfl⟩ := hf.2 w
    exact ⟨w, hf.1 (by rw [f.map_smulₛₗ, map_pow, ht, ← pow_mul, Nat.mul_comm, hw])⟩
  scalar c v := by
    change u.proj _ _ (f _) = _
    rw [f.map_smulₛₗ, he]
    rfl
  mon a b v := by
    change u.proj _ _ (f _) = (u.corner _ _).mon _ _ (u.proj _ _ (f v))
    rw [f.map_smulₛₗ, map_mul, map_pow, map_pow, hx, ht, u.mon_proj,
      ← pow_mul, ← pow_mul, Nat.mul_comm P a, Nat.mul_comm P b]

end Channel
end OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier
