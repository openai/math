module
public import OAI.NumberTheory.BSD.C05.Var.Border.Spot
import OAI.NumberTheory.BSD.C04.Herm.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Geometry of spectator comparisons

Endpoints X = target and Y = X + jump = source.
Rows "dst" and "src" given by parameters p=(v,L), N.
Assumptions: L positive, both endpoints good, N sufficiently large (fee).
Conclusions:
* source fee positive;
* target invisible multiplier is source's times L/N;
* target visible width is source's plus the final-axis increment 1/N.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

open Matrix

variable {ι κ : Bool → Type} {b : Bool}

namespace DWidth

/-- Spectator-axis increment. -/
def tick (ι : Bool → Type) (b : Bool) (r : ℝ) : DWidth (DPlus ι b) :=
  single b (r • Herm.outer (plusCol 0))

private theorem balance_block {α β : Type}
    (A : Herm α ℝ) (p : α → ℝ) {N d : ℝ} (hd : 0 < d) (hN : d < N) :
    (A.pad (.inl : α ↪ α ⊕ β)) + (N - d)⁻¹ • Herm.outer (plusCol p) =
      ((A - d⁻¹ • Herm.outer p).pad .inl +
        (N / d * (N - d))⁻¹ • Herm.outer (plusCol ((N/d) • p))) +
      N⁻¹ • Herm.outer (plusCol 0) := by
  have hn := hd.trans hN
  have hm := sub_pos.mpr hN
  rw [Herm.pad_inl, Herm.pad_inl]
  ext (i|i) (j|j) <;> simp [Herm.block, vecMulVec_apply] <;> field_simp <;> ring

theorem balance (A : DWidth ι) (p : ι b → ℝ) {N d : ℝ} (hd : 0 < d) (hN : d < N) :
    A.advance b p (N - d) =
      (A - single b (d⁻¹ • Herm.outer p)).advance b ((N/d) • p) (N / d * (N - d))
      + tick ι b N⁻¹ := by
  funext i
  rw [Pi.add_apply, tick]
  by_cases hi : i = b
  · subst i
    rw [advance_self, advance_self, single_same, Pi.sub_apply, single_same]
    exact balance_block _ _ hd hN
  · rw [advance_of_ne _ _ _ _ hi, advance_of_ne _ _ _ _ hi, Pi.sub_apply, single_ne hi,
      single_ne hi, sub_zero, add_zero]

end DWidth

namespace Plot

open Resolvent

namespace Spoke

variable (p : Spoke κ b) (N : ℝ)

def dst : Spoke κ b := (p.1, N - p.2)

def src : Spoke κ b := ((N/p.2) • p.1, N^2 / p.2 - N)

open Classical in
/-- Single with classical decidability (to match `Paint.probe`). -/
def ink {α : Type} {σ : α → Type} (i : α) (A : Herm (σ i) ℝ) :
    (j : α) → Herm (σ j) ℝ := Pi.single i A

def jump : DWidth κ := p.2⁻¹ • ink b (Herm.outer p.1)

theorem ink_eq (A : Herm (κ b) ℝ) :
    ink b A = DWidth.single b A := by
  unfold ink DWidth.single
  congr 1
  exact Subsingleton.elim ..

theorem jump_eq :
    p.jump = DWidth.single b (p.2⁻¹ • Herm.outer p.1) := by
  rw [jump, ink_eq, DWidth.single_smul]

theorem jump_self : p.jump b = p.2⁻¹ • Herm.outer p.1 := by rw [jump_eq, DWidth.single_same]
theorem jump_ne {i} (hi : i ≠ b) : p.jump i = 0 := by rw [jump_eq, DWidth.single_ne hi]

theorem jump_flat (h : p.1 = 0) : p.jump = 0 := by
  have hz : Herm.outer p.1 = 0 := Herm.mat_injective (by simp [h])
  rw [jump_eq, hz, smul_zero, DWidth.single_zero]

variable [∀ b, Fintype (κ b)]

theorem sweep_dst (X : DWidth κ) (a : κ b → ℝ) :
    (dst (p.1 - (X b).mat *ᵥ a, p.2 + a ⬝ᵥ (X b).mat *ᵥ a) N).sweep X a = p.dst N := by
  simp [dst, sweep, quad, ← sub_sub]

theorem sweep_src (Y : DWidth κ) (z : κ b → ℝ)
    (hz : (Y b).mat *ᵥ z = p.2⁻¹ • p.1) (L : ℝ)
    (hL : L⁻¹ = p.2⁻¹ - z ⬝ᵥ (Y b).mat *ᵥ z) :
    (src (0, L) N).sweep Y (N • z) = p.src N := by
  simp only [src, sweep, smul_zero, zero_add]
  congr 1
  · rw [mulVec_smul, hz, smul_smul, div_eq_mul_inv]
  · rw [quad, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      div_eq_mul_inv, hL]
    ring

end Spoke

namespace Lot

variable [∀ b, Fintype (κ b)] {P : Plot κ}
variable (s : P.Lot) (X : DWidth κ) (p : Spoke κ b) (N : ℝ)

/-- Geometry assumptions for comparison. -/
structure Can : Prop where
  pos : 0 < p.2
  dst : P.Good X
  src : P.Good (X + p.jump)
  fee : 0 < s.fee X (p.dst N)

/-- Threshold for N in a comparison. -/
def threshold : ℝ := p.2 + q (s.B b).D (X b) p.1

theorem dst_fee : s.fee X (p.dst N) = N - s.threshold X p := by
  rw [threshold, ← sub_sub]; rfl

theorem dst_fee_pos : 0 < s.fee X (p.dst N) ↔ s.threshold X p < N := by
  rw [dst_fee, sub_pos]

variable {s X p N}

theorem can_flat (h : P.Good X) (hv : p.1 = 0) (hp : 0 < p.2) (hn : p.2 < N) :
    s.Can X p N :=
  ⟨hp, h, by rwa [p.jump_flat hv, add_zero],
   by rwa [dst_fee_pos, threshold, hv, q_zero, add_zero]⟩

namespace Can

variable (h : s.Can X p N)
include h

private theorem ok : Ok (s.B b).D (X b) := s.good h.dst b

private theorem ok' : Ok (s.B b).D (X b + p.2⁻¹ • Herm.outer p.1) := by
  rw [← p.jump_self]
  exact s.good h.src b

theorem threshold_pos : 0 < s.threshold X p :=
  h.ok.raise_pos _ h.pos h.ok'

theorem threshold_lt : s.threshold X p < N := (dst_fee_pos ..).mp h.fee

theorem n_pos : 0 < N := h.threshold_pos.trans h.threshold_lt

private theorem jac :
    (s.spot (X + p.jump)).μ * p.2 = (s.spot X).μ * s.threshold X p := by
  simp only [spot, mul_assoc]
  congr 1
  apply Border.jac_change b
  · rw [Pi.add_apply, p.jump_self]
    exact h.ok.raise_j _ h.pos
  · intro i hi
    rw [Pi.add_apply, p.jump_ne hi, add_zero]

private theorem shade :
    (s.spot (X + p.jump)).A = (s.spot X).A - DWidth.single b
      ((s.threshold X p)⁻¹ • Herm.outer ((s.B b).strand (X b) p.1)) := by
  funext i
  simp only [spot, Border.shade, Pi.add_apply, Pi.sub_apply]
  by_cases hi : i = b
  · subst i
    rw [p.jump_self, DWidth.single_same]
    exact Cell.shade_raise h.ok _ h.pos h.ok'
  · rw [p.jump_ne hi, add_zero, DWidth.single_ne hi, sub_zero]

private theorem strand :
    (s.B b).strand ((X + p.jump) b) (p.src N).1 =
      (N / s.threshold X p) • (s.B b).strand (X b) p.1 := by
  simp only [Spoke.src, Pi.add_apply]
  rw [p.jump_self, Cell.strand_smul, Cell.strand_raise h.ok _ h.pos h.ok',
    smul_smul, ← threshold, ← mul_div_assoc, div_mul_cancel₀ _ h.pos.ne']

private theorem src_fee :
    s.fee (X + p.jump) (p.src N) =
      N / s.threshold X p * s.fee X (p.dst N) := by
  rw [dst_fee]
  simp only [Lot.fee, Spoke.src, Pi.add_apply]
  rw [p.jump_self, q_smul, h.ok.q_raise _ h.pos h.ok', ← threshold]
  have hp := h.pos
  have hd := h.threshold_pos
  field_simp
  rw [threshold]
  ring

theorem fee' : 0 < s.fee (X + p.jump) (p.src N) := by
  rw [h.src_fee]
  exact mul_pos (div_pos h.n_pos h.threshold_pos) h.fee

theorem width :
    (s.wing X (p.dst N)).A =
      (s.wing (X + p.jump) (p.src N)).A + DWidth.tick s.ax b N⁻¹ := by
  simp only [wing, Spot.advance]
  rw [h.shade, h.strand, h.src_fee, dst_fee]
  exact DWidth.balance _ _ h.threshold_pos h.threshold_lt

theorem ratio :
    (s.wing X (p.dst N)).μ * N = p.2 * (s.wing (X + p.jump) (p.src N)).μ := by
  simp only [wing, Spot.advance, h.src_fee]
  rw [← mul_assoc p.2, mul_comm p.2, h.jac]
  have hd := h.threshold_pos
  field_simp

end Can
end Lot
end Plot
end OAI.NumberTheory.BSD.C05
