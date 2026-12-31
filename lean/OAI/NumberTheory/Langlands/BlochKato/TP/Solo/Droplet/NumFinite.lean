module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.VialBasic
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Droplet.NumAction

/-! # Applying the residue relation -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo
variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

set_option autoImplicit false

namespace Droplet

open Scale Filter

variable {p : ℕ} [Fact p.Prime]
variable {A : Type} [Fintype A]
variable {Pack Mode : Type} [Fintype Pack] [Fintype Mode]
variable [DecidableEq Pack]

abbrev pour {S : Type} {I J : Type}
    (T : ℕ → Matrix I J S) : Matrix I J (ℕ → S) := Matrix.of (fun i j n => T n i j)

def washes (j : A → Pack) (π : Matrix Mode Pack ℤ_[p])
    (n : ℕ) (T : Matrix A A ℤ) (U : Matrix A Mode ℤ_[p]) : Prop :=
  ∀ i k, (p : ℤ_[p]) ^ height p n ∣
    (T.map (Int.cast : ℤ → ℤ_[p]) * (1 : Matrix Pack Pack ℤ_[p]).submatrix j id) i k -
      (U * π) i k

variable {R P X : Type} [Ring R] [AddCommGroup P] [Module R P]
  [AddCommGroup X] [Module R X]
  {pair : P → X → Prop} {x : raindrop →+* Module.End R X}
  {y : (ℕ → ℤ_[p]) →+* Module.End R P}

lemma finite_kill (h : Vial pair x y) {j : A → Pack} {π : Matrix Mode Pack ℤ_[p]}
    {T : ℕ → Matrix A A ℤ} {U : ℕ → Matrix A Mode ℤ_[p]}
    (hw : ∀ᶠ n in uf.f, washes j π n (T n) (U n)) (a : Pack → P)
    (hk : ∀ i, ∑ j, y (fun _ => π i j) (a j) = 0) :
    ∀ i, ∑ k, y (fun n => ↑(T n i k)) (a (j k)) = 0 := by
  let t := pour (fun n => (T n).map (Int.cast : ℤ → ℤ_[p]))
  let b := pour (fun _ => π)
  have hb : play y b a = 0 := funext hk
  suffices play y t (a ∘ j) = 0 from fun i => congr_fun this i
  rw [← play_sel y, ← play_mul, play_congr y (B := pour U * b) ?_, play_mul, hb, play_zero]
  intro i k
  apply h.trunc
  filter_upwards [hw] with n hn
  simpa [t, b, Matrix.mul_apply, pour, Matrix.one_apply, ite_apply] using hn i k

end Droplet
end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
