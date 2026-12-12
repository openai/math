module

import all OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Stencil
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Stencil
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.BoundedCost

/-!
# Absolute stencils

Clone of VolumeComparison.Skip.Stencil.available with explicit budget.

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice CAT PeriodBounds Filter _root_.Topology
open VolumeComparison Stencil
open Nonstandard

namespace Screen

attribute [local instance] clipTail

def gears (D : ℕ) (ε : ℝ) := ⌈((D:ℝ)+1)/ε⌉₊

def span (D : ℕ) (N ε : ℝ) := ⌈toll N (1 / gears D ε)⌉₊

def volume (D : ℕ) (N ε : ℝ) : ℕ :=
  let j := gears D ε
  let d := 1 / (j:ℝ)
  let w := span D N ε
  let n := (w+w)*j
  let m := ⌈(w:ℝ) + D * (n*d)⌉₊
  w + m + 3 * ((2*n+1)*2+2) ^ D

@[fun_prop] theorem gears_ok : Budgeted fun p : ℕ × ℝ => gears p.1 p.2 := by
  fun_prop (disch := positivity) [gears]

@[fun_prop] theorem span_ok : Budgeted fun p : ℕ × ℝ × ℝ => span p.1 p.2.1 p.2.2 := by
  fun_prop (disch := positivity) [span, toll]

@[fun_prop] theorem volume_ok : Budgeted fun p : ℕ × ℝ × ℝ => volume p.1 p.2.1 p.2.2 := by
  fun_prop (disch := positivity) [volume]

theorem resources (D : ℕ) {N ε : ℝ} (hn : 0 ≤ N) (he : 0 < ε) :
    ∃ r, Guarantees.{1,1} D N ε (volume D N ε) (span D N ε) r := by
  let j := gears D ε
  have jle : (D+1)/ε ≤ (j:ℝ) := Nat.le_ceil _
  have jpos := lt_of_lt_of_le (by positivity) jle
  let d := 1 / (j:ℝ)
  have hd : 0 < d := one_div_pos.mpr jpos
  have hd' : ((D:ℝ)+1)*d ≤ ε := by
    rwa [show d = 1/(j:ℝ) from rfl, ← mul_div_assoc, mul_one, div_le_iff₀ jpos,
      mul_comm ε, ← div_le_iff₀ he]
  have dle : d ≤ ε := le_trans (le_mul_of_one_le_left hd.le
    (le_add_of_nonneg_left (by positivity))) hd'
  let w := span D N ε
  have hw : toll N d ≤ w := Nat.le_ceil _
  let n := (w+w)*j
  have hn' : (n:ℝ)*d = (w:ℝ)+w := by
    unfold n d
    rw [Nat.cast_mul, Nat.cast_add, mul_assoc, mul_one_div_cancel jpos.ne', mul_one]
  let m := ⌈(w:ℝ) + D * (n*d)⌉₊
  have hm : (w:ℝ) + D * (n*d) ≤ m := Nat.le_ceil _
  let s := 3 * ((2*n+1)*2+2) ^ D
  let M := w + m + s
  change ∃ r, Guarantees D N ε M w r
  refine ⟨⟨n,d,hd,dle,hn'⟩,
    by exact_mod_cast (toll_one hn hd).trans hw, by unfold M; omega, ?_, ?_⟩
  · intro R hR W _ _ _ _ _ a b h
    rw [← tail_fee _ _ (by positivity)]
    exact toll_bound hn hd hR h (by gcongr)
  intro ι α R hR o x hx
  have w0 : 0 ≤ (w:ℝ)*R := by positivity
  have d0 : 0 ≤ d*R := by positivity
  refine ⟨?_, (marks_clippedMesh o n w0 d0 x).mono ?_,
    guard_clippedMesh o n w0 x, fun P => use_clippedMesh o _ _ _ x, ?_⟩
  · refine (size_clippedMesh ..).trans (le_trans (b := s) ?_ (by unfold M; omega))
    unfold s
    gcongr
  · rw [← mul_assoc (n:ℝ), ← mul_assoc, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ hR.le
    exact le_trans (by gcongr) (hm.trans (by exact_mod_cast (by unfold M; omega : m ≤ M)))
  intro U W _ _ _ _ _ f hf
  refine (error_clippedMesh U f o n w0 d0 (by linear_combination - R * hn') x (hf.imp ?_)).trans ?_
  · intro a ha
    rw [← tail_fee _ _ w0]
    exact toll_bound hn hd hR ha (by gcongr)
  · calc
      _ ≤ d*R + D*(d*R) := by gcongr
      _ ≤ ε*R := by linear_combination R * hd'

end Screen
end OAI.AlgebraicGeometry.ZilberPink.Lengths
