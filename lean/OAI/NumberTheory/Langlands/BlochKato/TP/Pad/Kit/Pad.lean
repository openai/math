module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Kit
public import Mathlib.Algebra.Order.Module.Basic

/-!
# Padding and slope shift
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable {A : Chart P} {w : Widths} (K : Kit A w)

namespace Kit

def tilt (n : ℕ) (s : Cost P) : Local P n := K.H n + restrict n s

def pad (n : ℕ) (d : Cost P) (ε : ℝ) : Local P n := restrict n d + ε • K.D n

variable {n : ℕ}

theorem tilt_zero : K.tilt n 0 = K.H n := by rw [tilt, restrict_zero, add_zero]

theorem pad_zero (d : Cost P) : K.pad n d 0 = restrict n d := by rw [pad, zero_smul, add_zero]

theorem pad_add (c d : Cost P) (ε δ : ℝ) :
    K.pad n (c + d) (ε + δ) = K.pad n c ε + K.pad n d δ := by
  rw [pad, restrict_add, add_smul, add_add_add_comm]; rfl

theorem pad_affine (s d : Cost P) (ε r : ℝ) :
    r • restrict n s + K.pad n d ε = K.pad n (r • s + d) ε := by
  rw [pad, pad, restrict_add, restrict_smul, add_assoc]

variable [IsOrderedAddMonoid P]

theorem pad_mono {c d : Cost P} (h : c ≤ d) (ε : ℝ) :
    K.pad n c ε ≤ K.pad n d ε := add_le_add (restrict_mono n h) le_rfl

theorem pad_inf (c d : Cost P) (ε : ℝ) :
    K.pad n (c ⊓ d) ε = K.pad n c ε ⊓ K.pad n d ε := by
  rw [pad, restrict_inf, inf_add]; rfl

variable [PosSMulMono ℝ P]

theorem pad_mono' (d : Cost P) {ε δ : ℝ} (h : ε ≤ δ) :
    K.pad n d ε ≤ K.pad n d δ :=
  add_le_add le_rfl (smul_le_smul_of_nonneg_right h (K.nonneg n))

theorem le_pad (d : Cost P) {ε : ℝ} (h : 0 ≤ ε) : restrict n d ≤ K.pad n d ε :=
  K.pad_zero d ▸ K.pad_mono' d h

theorem absorb (c : Cost P) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n d, K.pad n (d + δ • c) (ε/2) ≤ K.pad n d ε := by
  obtain ⟨t, ht, hb⟩ := K.bound c
  have hδ := div_pos (half_pos hε) ht
  refine ⟨_, hδ, fun n d => ?_⟩
  rw [pad, restrict_add, restrict_smul, add_assoc, pad]
  refine add_le_add le_rfl ((add_le_add (smul_le_smul_of_nonneg_left (hb n) hδ.le) le_rfl).trans ?_)
  rw [smul_smul, div_mul_cancel₀ _ ht.ne', ← add_smul, add_halves]

end Kit

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
