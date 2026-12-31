module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Defs

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : ℕ → Type} [∀ k, AddCommGroup (Y k)] [∀ k, Module E.R (Y k)]

/-- Family indexed by stage k and positive integer amplitude a.
Depth pricing polynomial in 2^k. Additive discrepancy bound independent of a,
despite amplitude scaling. -/
def Flies (A : ProLattice E X) (B : ∀ k : ℕ, ProLattice E (Y k))
    (f : ∀ k : ℕ, ℕ → X →ₗ[E.R] Y k) : Prop :=
  ∃ C : ℕ, ∀ (k : ℕ) (H : ℝ), 2 ≤ H → ∀ a : ℕ, 0 < a →
    A.Bound (B k) (f k a) (a * (2^k * H)^C) (1/H) ∧
      ∀ l : ℕ, 0 < l →
        A.Bound (B k) (f k (l*a) - l • f k a) (l * (2^k * H)^C) (1/H)

variable {A : ProLattice E X} {B : ∀ k : ℕ, ProLattice E (Y k)}

lemma flies_of_bounds {f : ∀ k : ℕ, ℕ → X →ₗ[E.R] Y k}
    (C : ℕ) (h : ∀ (k : ℕ) (H : ℝ), 2 ≤ H → ∀ a : ℕ, 0 < a →
      A.Bound (B k) (f k a) (a * (2^k * H)^C) ((2*2^k)^C/H) ∧
        ∀ l : ℕ, 0 < l →
          A.Bound (B k) (f k (l*a) - l • f k a) (l * (2^k * H)^C) ((2*2^k)^C/H)) :
    Flies A B f := by
  refine ⟨(C+1)*C, fun k H hH a ha => ?_⟩
  have hp : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hs : 1 ≤ ((2:ℝ)*2^k)^C := one_le_pow₀ (by linarith)
  let t := (2*2^k)^C*H
  have ht : 2 ≤ t := hH.trans (le_mul_of_one_le_left (by linarith) hs)
  have eq : (2*2^k)^C / t = 1/H := by dsimp [t]; field_simp
  obtain ⟨f1,f2⟩ := h k t ht a ha
  rw [eq] at f1 f2
  have le : (2^k*t)^C ≤ (2^k*H)^((C+1)*C) := by
    rw [pow_mul, pow_succ]
    apply pow_le_pow_left₀ (by positivity)
    rw [show 2^k*t = (2^k*2)^C*(2^k*H) by dsimp [t]; rw [mul_comm 2]; ring]
    gcongr
  have raise (l : ℕ) (hl : 0 < l) {g : X →ₗ[E.R] Y k}
      (u : A.Bound (B k) g (l * (2^k*t)^C) (1/H)) :
      A.Bound (B k) g (l * (2^k*H)^((C+1)*C)) (1/H) := by
    intro r hr
    apply le_trans (E.h_mono le_rfl ?_) (u r hr)
    refine Set.preimage_mono ((B k).mono ?_ (by gcongr))
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hl)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hp (by linarith)))) hr
  exact ⟨raise a ha f1, fun l hl => raise l hl (f2 l hl)⟩

lemma flies_zero : Flies A B (fun _ _ => 0) := by
  refine ⟨0, fun k H _ a ha => ?_⟩
  have u (l : ℕ) (hl : 0 < l) : A.Bound (B k) 0 l (1/H) := by
    intro r hr
    rw [(A.stable hr).h_subset]
    · exact zero_le
    · exact fun _ _ => (B k).zero_mem
        (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hl) hr)
  simp only [pow_zero, mul_one, smul_zero, sub_zero]
  exact ⟨u a ha, u⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
