module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.TwDefs
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Critical interpolation predicate

We test explicit reciprocity under all evaluations of the ring
through a finite free ℤp-algebra making the twist character finite.

Here and below cochains in the predicate are arbitrary; in applications
they are continuous cocycles. Scalars b are for denominator clearance.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6.Patch Filter Topology
open Nat (Primes)

variable {R : Type} [CommRing R] [TopologicalSpace R]

/-- Critical point. -/
inductive Test (p : Primes) [Algebra ℤ_[p] R] (χ : Γ →* R)
    (j : Warp p) : (R →+* ℂ) → Prop
| mk {O : Type} [CommRing O] [TopologicalSpace O] [Algebra ℤ_[p] O] [T2Space O]
    [IsModuleTopology ℤ_[p] O] [Module.Finite ℤ_[p] O] [Module.Free ℤ_[p] O]
    (φ : R →ₐ[ℤ_[p]] O) (hc : Continuous φ)
    (hf : (Set.range (φ ∘ χ)).Finite)
    (ψ : O →+* ℂ) (he : ∀ x : ℤ_[p], ψ (algebraMap ℤ_[p] O x) = j.base x) :
    Test p χ j (ψ.comp φ.toRingHom)

/-- All critical points satisfy explicit reciprocity. -/
def Crit (E : EC ℚ) (y : E.cofShape → ℤ) (p : Primes) [Algebra ℤ_[p] R]
    (χ : Γ →* R) (S : Finset Primes) (b : ℤ_[p]) (z : Γ → E.cofShape → R) : Prop :=
  ∀ (j : Warp p) (f : R →+* ℂ), Test p χ j f →
    E.Pass y j (fun g => f (χ g)) (rinse f z)
      (j.base b * E.twS S (fun q => f (χ (ratPlace q).arithFrob)))

variable {p : Primes} [Algebra ℤ_[p] R] {χ : Γ →* R}
variable {j : Warp p} {f : R →+* ℂ}
variable {A : Type} [CommRing A] [TopologicalSpace A] [Algebra ℤ_[p] A]

lemma Test.comm (h : Test p χ j f) (x : ℤ_[p]) :
    f (algebraMap _ _ x) = j.base x := by
  cases h with
  | mk φ _ _ ψ he =>
    change ψ (φ _) = _
    exact (congrArg ψ (φ.commutes x)).trans (he x)

lemma Test.pre {g : A →+* ℂ} (u : R →ₐ[ℤ_[p]] A) (hu : Continuous u)
    (h : Test p (pushC u.toRingHom χ) j g) :
    Test p χ j (g.comp u.toRingHom) := by
  cases h with
  | mk φ hc hf ψ he => exact Test.mk (φ.comp u) (hc.comp hu) hf ψ he

lemma Test.finite (h : Test p χ j f) :
    (Set.range (f ∘ χ)).Finite := by
  cases h with
  | mk φ _ hf ψ _ => simpa only [← Set.range_comp] using! hf.image ψ

lemma Test.norm_le (h : Test p χ j f) (g : Γ) : ‖f (χ g)‖ ≤ 1 := by
  by_contra! h'
  obtain ⟨b, hb⟩ := (h.finite.image norm).bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b h'
  rw [← norm_pow, ← map_pow, ← map_pow] at hn
  exact hn.not_ge (hb ⟨_, ⟨_, rfl⟩, rfl⟩)

lemma Test.near (h : Test p χ j f) (hc : Continuous χ) :
    (fun g => f (χ g)) =ᶠ[𝓝 1] 1 := by
  cases h with
  | mk φ hc' hf ψ _ =>
    have h1 := (hf.sdiff (t := {1})).isClosed.isOpen_compl.preimage (hc'.comp hc)
    filter_upwards [h1.mem_nhds (x := 1) (by simp)] with g hg
    have hx : φ (χ g) = 1 := by
      by_contra hn
      exact hg ⟨⟨g,rfl⟩, hn⟩
    exact (congrArg ψ hx).trans (map_one _)

variable {E : EC ℚ} {y : E.cofShape → ℤ} {S : Finset Primes} {a b : ℤ_[p]}
variable {z w : Γ → E.cofShape → R}

lemma Crit.pass (h : E.Crit y p χ S b z) (j : Warp p)
    [T2Space A] [IsModuleTopology ℤ_[p] A] [Module.Finite ℤ_[p] A] [Module.Free ℤ_[p] A]
    (φ : R →ₐ[ℤ_[p]] A) (hc : Continuous φ) (hf : (Set.range (φ ∘ χ)).Finite)
    (ψ : A →+* ℂ) (he : ∀ x : ℤ_[p], ψ (algebraMap ℤ_[p] A x) = j.base x) :
    E.Pass y j (fun g => ψ (φ (χ g))) (fun g i => ψ (φ (z g i)))
      (j.base b * E.twS S (fun q => ψ (φ (χ (ratPlace q).arithFrob)))) :=
  h j _ (Test.mk φ hc hf ψ he)

lemma Crit.map (h : E.Crit y p χ S b z) (u : R →ₐ[ℤ_[p]] A) (hu : Continuous u) :
    E.Crit y p (pushC u.toRingHom χ) S b (rinse u z) :=
  fun j _ hf => h j _ (hf.pre u hu)

lemma Crit.zero : E.Crit y p χ S 0 0 := by
  intro j f hf
  rw [rinse_zero, PadicInt.coe_zero, map_zero, zero_mul]
  exact Pass.zero

lemma Crit.add (h : E.Crit y p χ S a z) (h' : E.Crit y p χ S b w) :
    E.Crit y p χ S (a + b) (z + w) := by
  intro j f hf
  rw [rinse_add, PadicInt.coe_add, map_add, add_mul]
  exact (h j f hf).add (h' j f hf)

lemma Crit.neg (h : E.Crit y p χ S a z) :
    E.Crit y p χ S (-a) (-z) := by
  intro j f hf
  rw [rinse_neg, PadicInt.coe_neg, map_neg, neg_mul]
  exact (h j f hf).neg

lemma Crit.sub (h : E.Crit y p χ S a z) (h' : E.Crit y p χ S b w) :
    E.Crit y p χ S (a - b) (z - w) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

lemma Crit.scale (h : E.Crit y p χ S b z) (a : ℤ_[p]) :
    E.Crit y p χ S (a * b) (algebraMap _ R a • z) := by
  intro j f hf
  rw [rinse_smul, hf.comm, PadicInt.coe_mul, map_mul, mul_assoc]
  exact (h j f hf).smul _

lemma Crit.unscale (h : E.Crit y p χ S (a * b) (algebraMap _ R a • z)) (ha : a ≠ 0) :
    E.Crit y p χ S b z := by
  intro j f hf
  have hn : j.base a ≠ 0 := by simpa
  have hs := (h j f hf).smul (j.base a)⁻¹
  rwa [rinse_smul, hf.comm, PadicInt.coe_mul, map_mul, mul_assoc, inv_mul_cancel_left₀ hn,
    inv_smul_smul₀ hn] at hs

lemma Crit.change_zero {T : Finset Primes} (h : E.Crit y p χ S 0 z) :
    E.Crit y p χ T 0 z := by
  intro j f hf
  simpa using h j f hf

lemma Crit.of_difference (h : E.Crit y p χ S b z) (h' : E.Crit y p χ S b w) :
    E.Crit y p χ S 0 (z - w) := by simpa using h.sub h'

lemma Crit.of_post (hc : Continuous χ) (x : E.cofShape → R) :
    E.Crit y p χ S 0 (post (E.gear p χ) x) := by
  intro j f hf
  rw [PadicInt.coe_zero, map_zero, zero_mul, rinse_post]
  convert Pass.coboundary (j := j) (y := y) (hf.near hc) (f ∘ x) using 1
  funext g
  rw [post, act_eq, pushM_apply, gear_apply, ← Matrix.smul_mulVec]
  congr 2
  ext i k
  simp [hf.comm]

lemma Crit.coin (h : E.Crit y p χ S b z) (hc : Continuous χ)
    (hw : Coin (E.gear p χ) z w) : E.Crit y p χ S b w := by
  obtain ⟨x, rfl⟩ := hw.symm
  simpa only [add_zero] using h.add (Crit.of_post hc x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
