module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HN
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Line
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Pure slope pitch and twisting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

theorem Bundle.call_eq [Coherent R] (A : R.Bundle) (t : ℝ) :
    R.call t A.obj = A.dPlus t := by
  rw [A.call_eq_profit,A.dPlus_eq_profit]

theorem Bundle.tiltSup_call [Coherent R] (A : R.Bundle) (t : ℝ) :
    A.tiltSup [] t = R.call t A.obj := by
  rw [A.tiltSup_nil,A.call_eq]

/-- Pure slope. -/
structure Pitch (t : ℝ) (X : R.C) : Prop where
  ge : SlopeGE t X
  le : SlopeLE t X

namespace Pitch

variable {s t : ℝ} {X Y : R.C}

theorem isBundle (h : Pitch t X) : IsBundle X := h.le.isBundle

theorem iso (h : Pitch t X) (e : IsoA X Y) : Pitch t Y :=
  ⟨h.ge.iso e,h.le.iso e⟩

theorem net (h : Pitch t X) : R.net t X = 0 := le_antisymm h.le.net_nonpos h.ge.net_nonneg

theorem deg (h : Pitch t X) : R.deg X = t * R.rk X :=
  sub_eq_zero.mp h.net

theorem line [IsBundle X] (e : IsoA (R.η X) (tUnit R.G)) : Pitch (R.deg X) X :=
  ⟨slopeGE_line e,slopeLE_line e⟩

theorem net_tensor (h : Pitch t Y) (s : ℝ) (X : R.C) :
    R.net (s+t) (X ⊗ₒ Y) = R.net s X * R.rk Y := by
  have := h.isBundle
  unfold Arith.net
  rw [deg_tensor_right,h.deg,rk_tensor]
  ring

variable [Compatible R]

theorem tensor (h : Pitch s X) (k : Pitch t Y) : Pitch (s+t) (X ⊗ₒ Y) :=
  ⟨h.ge.tensor k.ge,h.le.tensor k.le⟩

theorem call_tensor (h : Pitch t Y) (s : ℝ) (X : R.C) :
    R.call (s+t) (X ⊗ₒ Y) = R.call s X * R.rk Y := by
  have := h.isBundle
  have h₁ := (R.trunc_ge s X).tensor h.ge
  have h₂ := (R.trunc_lt s X).le.tensor h.le
  exact (R.call_exact (R.exact_right Y (R.trunc s X).short) h₁).trans
    ((congrArg₂ (· + ·) (((R.call_eq_net_iff ..).mpr h₁).trans (h.net_tensor ..))
      ((R.call_eq_zero_iff ..).mpr h₂)).trans (add_zero _))

end Pitch

theorem pitch_nObj [Coherent R] (a : R.N) : Pitch 0 (R.nObj a) := by
  obtain ⟨h,k⟩ := (R.ofN a).neutral_iff_bounds.mp (R.neutral_ofN a)
  exact ⟨h,k⟩

theorem rk_nObj (a : R.N) : R.rk (R.nObj a) = len R.N a :=
  (R.ofN a).rank_eq_rk.symm

theorem call_nObj [Compatible R] (s : ℝ) (X : R.C) (a : R.N) :
    R.call s (X ⊗ₒ R.nObj a) = R.call s X * len R.N a := by
  simpa [rk_nObj] using (pitch_nObj a).call_tensor s X

namespace Radix

variable (r : R.Radix)

theorem rk_l (t : ℝ) : R.rk (r.l t) = 1 := r.v.rk_line t

theorem deg_l (t : ℝ) : R.deg (r.l t) = t := by simp [l]

theorem pitch (t : ℝ) : Pitch t (r.l t) := by
  have h := Pitch.line (r.v.lineBundle t).iso
  change Pitch (R.deg (r.l t)) (r.l t) at h
  rwa [r.deg_l] at h

theorem rk_l_tensor (t : ℝ) (X : R.C) : R.rk (r.l t ⊗ₒ X) = R.rk X := by
  rw [rk_tensor,rk_l,one_mul]

theorem call_l [Compatible R] (s t : ℝ) (X : R.C) :
    R.call s (r.l t ⊗ₒ X) = R.call (s-t) X := by
  rw [R.call_iso s (tBraid ..)]
  simpa [rk_l] using (r.pitch t).call_tensor (s-t) X

theorem net_l (s t : ℝ) (X : R.C) :
    R.net s (r.l t ⊗ₒ X) = R.net (s-t) X := by
  rw [R.net_iso s (tBraid ..)]
  simpa [rk_l] using (r.pitch t).net_tensor (s-t) X

/-- Pure width slot. -/
abbrev slot (t : ℝ) : AF R.N R.C :=
  R.nObj.seq (tLeft (r.l t))

variable (t : ℝ)

theorem rk_slot (a : R.N) : R.rk (r.slot t a) = len R.N a :=
  (r.rk_l_tensor ..).trans (rk_nObj a)

variable [Compatible R]

theorem pitch_slot (a : R.N) : Pitch t (r.slot t a) := by
  simpa only [add_zero] using! (r.pitch t).tensor (pitch_nObj a)

theorem deg_slot (a : R.N) : R.deg (r.slot t a) = len R.N a * t := by
  rw [(pitch_slot ..).deg,rk_slot,mul_comm]

theorem call_slot (a : R.N) (h : 0 ≤ t) :
    R.call 0 (r.slot t a) = len R.N a * t := by
  rw [(R.call_eq_net_iff ..).mpr ((pitch_slot ..).ge.anti h)]
  rw [net,zero_mul,sub_zero,deg_slot]

theorem slot_presentation {T : R.C} {a : R.N}
    {i : Mor (R.nObj a) (r.slot t a)} {q : Mor (r.slot t a) T} (h : ShortExactA i q) :
    R.deg T = len R.N a * t := by
  rw [← r.deg_slot t a, R.deg_exact h,(pitch_nObj _).deg,zero_mul,zero_add]

variable {r t}

theorem Sheet.slot_mass {T : R.C} (s : r.Sheet t T) :
    R.deg T = len R.N s.V * t :=
  slot_presentation r t s.seq

end Radix
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
