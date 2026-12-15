module

public import OAI.NumberTheory.Beal.Gauss.Core

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {A K ν X : Type} [Field A] [Field K]
    {i : K →+* A}

private theorem pow_opp (m n : ℕ) (h : m ≠ n) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ m = -(z ^ n) := by
  wlog h' : n < m generalizing m n
  · obtain ⟨z,hz,e⟩ := this n m h.symm ((le_of_not_gt h').lt_of_ne h)
    exact ⟨_,hz,by rw [e, neg_neg]⟩
  have hn : 0 < m - n := by omega
  obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hn
  refine ⟨z, ?_, ?_⟩
  · apply (pow_left_inj₀ (norm_nonneg z) zero_le_one hn.ne').mp
    rw [← norm_pow, e]; simp
  · rw [← Nat.sub_add_cancel h'.le, pow_add, e, neg_one_mul]

private theorem mon_opp (d e : ν →₀ ℕ) (h : d ≠ e) :
    ∃ g : ν → ℂ, (∀ j, ‖g j‖ = 1) ∧ mon d g = -mon e g := by
  classical
  have : ∃ j, d j ≠ e j := by
    by_contra! hg
    exact h (Finsupp.ext hg)
  obtain ⟨j,hj⟩ := this
  obtain ⟨z,hz,p⟩ := pow_opp _ _ hj
  let g (x : ν) := if x = j then z else 1
  refine ⟨g, fun x => by unfold g; split <;> simp [hz], ?_⟩
  have val (m : ν →₀ ℕ) : mon m g = z ^ m j := by
    rw [mon, Finsupp.prod, Finset.prod_eq_single j]
    · simp [g]
    · intro x _ hx; simp [g, hx]
    · intro h; simp only [Finsupp.mem_support_iff, not_not] at h; simp [h]
  rw [val, val, p]

private theorem cauchy_aux [Fintype X]
    (r : ν → ℝ) (d : ν →₀ ℕ) (s : Finset (ν →₀ ℕ)) (hd : d ∈ s)
    (C : ℝ) (a : (ν →₀ ℕ) → X → ℂ)
    (h : ∀ z : ν → ℂ, (∀ j, ‖z j‖ = Real.exp (r j)) →
      ∑ x, ‖∑ e ∈ s, mon e z * a e x‖ ≤ C) :
    Real.exp (wt d r) * ∑ x, ‖a d x‖ ≤ C := by
  classical
  induction s using Finset.strongInductionOn generalizing a C with
  | _ s ih =>
  by_cases hs : ∃ e ∈ s, e ≠ d
  · obtain ⟨e,he,hed⟩ := hs
    obtain ⟨g,hg,hge⟩ := mon_opp _ _ hed
    let b (m : ν →₀ ℕ) (x : X) := (mon d g + mon m g) * a m x
    have ng : ‖mon d g‖ = 1 := by simp [mon, Finsupp.prod, norm_prod, hg]
    have nb (x) : ‖b d x‖ = 2 * ‖a d x‖ := by
      unfold b; rw [← two_mul, norm_mul, norm_mul, ng]; norm_num
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    rw [mul_left_comm 2, Finset.mul_sum]
    simp_rw [← nb]
    refine ih _ (Finset.erase_ssubset he) (Finset.mem_erase.mpr ⟨hed.symm,hd⟩) _ _ ?_
    intro z hz
    have hz' (j) : ‖(g*z) j‖ = Real.exp (r j) := by simp [hg, hz]
    rw [two_mul]
    apply le_trans _ (add_le_add (h z hz) (h _ hz'))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have calc1 :
        ∑ m ∈ s.erase e, mon m z * b m x =
          mon d g * ∑ m ∈ s, mon m z * a m x + ∑ m ∈ s, mon m (g*z) * a m x := by
      rw [Finset.sum_erase_eq_sub he, show b e x = 0 by simp [b, hge], mul_zero, sub_zero,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [mon_mul]; dsimp only [b]; ring
    rw [calc1]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul, ng, one_mul])
  · push Not at hs
    have : s = {d} := by ext; simp; exact ⟨hs _, by rintro rfl; exact hd⟩
    subst s
    let z : ν → ℂ := fun j => Real.exp (r j)
    have hz (j) : ‖z j‖ = Real.exp (r j) := by simp [z]
    have nz : ‖mon d z‖ = Real.exp (wt d r) := mon_radius (f := normHom) (x := z) hz d
    simpa [norm_mul, nz, Finset.mul_sum] using h z hz

variable [Fintype X]

def anorm (σ : A →+* ℂ) (z : ν → ℂ) (P : X → MvPolynomial ν A) :=
  ∑ x, ‖MvPolynomial.eval₂Hom σ z (P x)‖

theorem anorm_nonneg (σ : A →+* ℂ) (z : ν → ℂ) (P : X → MvPolynomial ν A) :
    0 ≤ anorm σ z P := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem anorm_tpi {J : Type} [Fintype J] [DecidableEq J] (σ : A →+* ℂ)
    (z : ν → ℂ) (P : J → X → MvPolynomial ν A) :
    anorm σ z (tpi P) = ∏ j, anorm σ z (P j) := by
  unfold anorm
  rw [Fintype.prod_sum]
  simp [tpi, norm_prod]

theorem anorm_tpow (σ : A →+* ℂ) (z : ν → ℂ) (P : X → MvPolynomial ν A) (n : ℕ) :
    anorm σ z (tpow P n) = anorm σ z P ^ n := by
  simp [tpow, anorm_tpi]

/-- Archimedean hypothesis on a polynomial tensor. -/
def PolyArch (i : K →+* A) (P : X → MvPolynomial ν A)
    (r : (K →+* ℂ) → ν → ℝ) (M : (K →+* ℂ) → ℝ) :=
  ∀ σ z, (∀ j, ‖z j‖ = Real.exp (r (σ.comp i) j)) →
    anorm σ z P ≤ Real.exp (M (σ.comp i))

variable {P : X → MvPolynomial ν A} {r : (K →+* ℂ) → ν → ℝ} {M : (K →+* ℂ) → ℝ}

theorem PolyArch.pow (h : PolyArch i P r M) (n : ℕ) :
    PolyArch i (tpow P n) r (fun σ => n * M σ) := by
  intro σ z hz
  rw [anorm_tpow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (anorm_nonneg ..) (h σ z hz) n

theorem PolyArch.cauchy (h : PolyArch i P r M) (d : ν →₀ ℕ) :
    Arch i (coeff P d) (fun σ => M σ - wt d (r σ)) := by
  classical
  intro σ
  rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _)]
  let s := insert d (Finset.univ.biUnion fun x => (P x).support)
  have hs (x) : (P x).support ⊆ s := fun _ hx => Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hx⟩)
  apply cauchy_aux _ d s (Finset.mem_insert_self ..) _ (fun e x => σ (coeff P e x))
  intro z hz
  apply le_trans _ (h σ z hz)
  refine Finset.sum_le_sum fun x _ => le_of_eq ?_
  rw [expand (hs x), ← Finset.sum_attach s]
  rfl

end OAI.NumberTheory.Beal.Gauss
