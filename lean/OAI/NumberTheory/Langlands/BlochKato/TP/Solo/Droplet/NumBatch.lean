module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Droplet.NumBarrel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Droplet.NumFinite
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Mink

/-! # Preparing certificate matrices along the frame -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo
variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

set_option autoImplicit false

namespace Droplet

open Scale Filter

variable {p : ℕ} [Fact p.Prime]
variable {Pack Mode : Type} [Fintype Mode]
variable [DecidableEq Pack] [DecidableEq Mode]
variable {η : Matrix Pack Mode ℝ} {π : Matrix Mode Pack ℤ_[p]}

section

variable {A : Type} [Fintype A] [DecidableEq A]
variable (η π)

structure Specs (C : ℕ) (j : A → Pack)
    (n : ℕ) (T : Matrix A A ℤ) (U : Matrix A Mode ℤ_[p]) : Prop where
  nz : T.det ≠ 0
  size (i k) : |(T i k : ℝ)| ≤ bin p n
  face (i k) :
    |(T.map (Int.cast : ℤ → ℝ) * η.submatrix j id) i k| ≤ dropSize p n ^ C
  residue : washes j π n T U

end

theorem prepare (k : Mink η π) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (j : A → Pack)
      (C : ℕ) (T : ℕ → Matrix A A ℤ) (U : ℕ → Matrix A Mode ℤ_[p]),
      (∃ B : Matrix Mode A ℝ, B * η.submatrix j id = 1) ∧ ∀ᶠ n in uf.f, Specs η π C j n (T n) (U n) := by
  obtain ⟨A, _, _, j, hL, C, -, h⟩ := k
  have b : ∀ᶠ n in uf.f, ∃ T U, Specs η π C j n T U := by
    filter_upwards [tendsto_drop (p := p) h, drop_capacity (p := p) C, drop_bin (p := p)]
      with n hn hc he
    obtain ⟨T, ht, hs, hf, U, hw⟩ := hn _ hc
    refine ⟨T, U, ht, fun i k => (hs i k).trans ((div_le_iff₀ (drop_pos _)).mpr ?_), hf, hw⟩
    rw [mul_comm, he, level, Nat.cast_pow]
  let s := {n | ∃ T U, Specs η π C j n T U}
  choose! T U ht using (fun (n) (hn : n ∈ s) => show ∃ _ _, _ from hn)
  exact ⟨A, _, _, j, C, T, U, hL, b.mono ht⟩

end Droplet
end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
