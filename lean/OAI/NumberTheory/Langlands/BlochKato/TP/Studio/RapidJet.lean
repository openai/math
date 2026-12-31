module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rapid

/-!
# Differentiating rapid functions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℝ → E} {w : ℝ → ℝ} {C : ℝ} {j k : ℕ}

/-- Jet tower convention via pointwise derivatives. -/
def ChainJet (g : ℕ → ℝ → E) : Prop :=
  ∀ k x, HasDerivAt (g k) (g (k+1) x) x

theorem chainJet_iteratedDeriv (hf : ContDiff ℝ ∞ f) :
    ChainJet (fun k => iteratedDeriv k f) := by
  intro k x
  dsimp only
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (show (k : ℕ∞) < ⊤ by simp)) x).hasDerivAt

variable {g : ℕ → ℝ → E}

theorem ChainJet.iter (h : ChainJet g) (k : ℕ) :
    iteratedDeriv k (g 0) = g k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    exact (h k x).deriv

theorem ChainJet.smooth (h : ChainJet g) : ContDiff ℝ ∞ (g 0) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro k _
  rw [h.iter]
  exact fun x => (h k x).differentiableAt

theorem ChainJet.tail (h : ChainJet g) (k : ℕ) : ChainJet (fun i => g (k+i)) :=
  fun _ => h _

theorem ChainJet.bound (h : ChainJet g)
    (hb : ∀ k ≤ j, ∀ x, exp (w x) * ‖g k x‖ ≤ C) :
    JetBound w j (g 0) C :=
  ⟨h.smooth, fun hk => by rw [h.iter]; exact hb _ hk⟩

theorem JetBound.derivative (h : JetBound w (k+j) f C) :
    JetBound w j (iteratedDeriv k f) C :=
  ((chainJet_iteratedDeriv h.smooth).tail k).bound fun _ hi => h.est (Nat.add_le_add_left hi k)

theorem JetBound.deriv (h : JetBound w (j+1) f C) :
    JetBound w j (deriv f) C := by
  rw [Nat.add_comm] at h
  simpa using h.derivative

theorem Rapid.derivative (h : Rapid w f) (k : ℕ) : Rapid w (iteratedDeriv k f) :=
  fun j => ⟨_, (h.bound (k+j)).derivative⟩

theorem Rapid.deriv (h : Rapid w f) : Rapid w (deriv f) :=
  fun j => ⟨_, (h.bound (j+1)).deriv⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
