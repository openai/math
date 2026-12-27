module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


open Common

variable (p : Nat.Primes)

def q : ℕ := if p.val = 2 then 4 else p.val

lemma dvd_q : p.val ∣ q p := by unfold q; split; simp_all; rfl

lemma exists_gamma : ∃ g : Gp p, chiQp p g = 1 + q p := by
  have hu : IsUnit (1 + q p : ℤ_[p]) := by
    by_contra hn
    change _ ∈ IsLocalRing.maximalIdeal ℤ_[p] at hn
    obtain ⟨t,hq⟩ := dvd_q p
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, hq] at hn
    simp at hn
  obtain ⟨g, -, hg⟩ := cyc_surjective_localInertia p hu.unit
  exact ⟨g, by rw [chiQp_apply,hg, IsUnit.unit_spec,map_add,map_one,map_natCast]⟩

def gamma := (exists_gamma p).choose

lemma chi_gamma : chiQp p (gamma p) = 1 + q p := (exists_gamma p).choose_spec


lemma g_dense {X : Type*} [TopologicalSpace X] [T2Space X] [Group X]
    (f : Gp p →* X) (hf : Continuous f) (hs : Function.Surjective f)
    {U : Set X} (hU : Dense U) : Dense (f ⁻¹' U) := by
  intro g
  have h : U ⊆ f '' closure (f ⁻¹' U) := by
    intro x hx
    obtain ⟨g,rfl⟩ := hs x
    exact ⟨g, subset_closure hx, rfl⟩
  obtain ⟨j,hj,he⟩ := closure_minimal h (hf.isClosedMap _ isClosed_closure) (hU (f g))
  rw [← show (g * j⁻¹) * j = g by group]
  exact Set.MapsTo.closure (f := fun k => (g * j⁻¹) * k)
    (by intro k hk; simpa [he] using hk)
    (by fun_prop) hj

lemma chiNat_dense : Dense {g : Gp p | ∃ k : ℕ, chiQp p g = k} := by
  refine (g_dense p (cyc ℚ_[p] p) (cyc_continuous ..) ?_
    (Dense.preimage PadicInt.denseRange_natCast Units.isOpenEmbedding_val.isOpenMap)).mono ?_
  · intro x
    obtain ⟨g,-,e⟩ := cyc_surjective_localInertia p x
    exact ⟨g,e⟩
  · rintro g ⟨n,hn⟩
    exact ⟨n,by rw [chiQp_apply,← hn,map_natCast]⟩

def H : Subgroup (Gp p) := (chiQp p).ker

def tame : ℕ := if p.val = 2 then 2 else p.val - 1

lemma tame_pos : 0 < tame p := by have := p.2.two_le; unfold tame; split <;> omega

def H' : Subgroup (Gp p) := ((powMonoidHom (tame p)).comp (chiQp p)).ker

variable {p}

lemma mem_H (g : Gp p) : g ∈ H p ↔ chiQp p g = 1 := Iff.rfl

lemma mem_H' (g : Gp p) : g ∈ H' p ↔ chiQp p g ^ tame p = 1 := Iff.rfl

variable (p)

lemma sub_H' : H p ≤ H' p := by
  intro g h
  rw [mem_H] at h
  rw [mem_H', h, one_pow]

instance : (H p).Normal := MonoidHom.normal_ker _
instance : (H' p).Normal := MonoidHom.normal_ker _

lemma finite_H'_image : (chiQp p '' (H' p:Set (Gp p))).Finite := by
  open Polynomial in
  refine (_root_.Polynomial.finite_setOfPred_isRoot (X_pow_sub_C_ne_zero (tame_pos p) (1:ℚ_[p]))).subset ?_
  rintro _ ⟨g,h,rfl⟩
  simpa [Polynomial.IsRoot, sub_eq_zero] using (mem_H' g).mp h

instance : IsClosed (H' p : Set (Gp p)) :=
  isClosed_eq ((continuous_chiQp p).pow _) continuous_const

structure PowerLog where
  exp : Gp p → ℤ_[p]
  cont : Continuous exp
  mul (g h) : exp (g * h) = exp g + exp h
  gamma_eq : exp (gamma p) = 1
  zero_iff (g) : exp g = 0 ↔ g ∈ H' p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
