module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip.ClipTile
public import OAI.NumberTheory.Langlands.Cloud.CloudScalar
import OAI.NumberTheory.Langlands.Reach
import OAI.NumberTheory.Langlands.Length.Sec
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Locker depths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip

open scoped Ac
open Filter
open scoped Topology

variable (A : Cloud) [QLinear A.C] [Wires.ExtensionKit.{0,0}] [A.Central]
  (e : {x : ℝ // 0 < x}) (X : A.armor.B.N)

set_option quotPrecheck false in
local notation "Y" => (A.armor.eye e).eval X

set_option quotPrecheck false in
local notation "barr" d:max => ((A.scalar e d).app Y)

theorem bar_preserves (d : ℝ) (s : Sb Y) : (barr d).push s ≤ s := by
  have h : s.incl ≫ₐ barr d = (A.scalar e d).app _ ≫ₐ s.incl :=
    (A.scalar e d).natural s.incl
  rw [← s.range_incl, ← Mor.range_seq, h]
  exact Mor.range_seq_le ..

theorem bar_pair (d c : ℝ) (hc : 0 < c) (hd : 0 ≤ d) (h : c + d ≤ e) :
    (barr (c+d)).range ≤ (barr d).range ∧
    (barr d).pull (barr (c+d)).range = (barr c).range := by
  have hc' : c ≤ e := by linarith
  have ker : (barr d).ker ≤ (barr c).range := by
    rw [← A.ker_scalar (d := ⟨c,hc⟩) hc' X]
    have nz : 0 ≤ (e : ℝ) - c - d := by linarith
    change _ ≤ (barr (e-c)).ker
    rw [show (e : ℝ) - c = d + ((e : ℝ) - c - d) by ring]
    rw [A.scalar_add _ hd nz]
    exact Mor.ker_le_seq ..
  rw [A.scalar_add _ hc.le hd]
  refine ⟨Mor.range_seq_le .., ?_⟩
  rw [Mor.range_seq, Mor.pull_push, sup_eq_left.mpr ker]

theorem bar_room (t : Tile Y) (a b x y : ℚ)
    (d : ℚ → ℝ)
    (shift : ∀ z, t.shift z = barr (d z))
    (zero : d 0 = 0)
    (pos : 0 < d (y - x)) (left : 0 ≤ d (b - y))
    (sum : d (y - x) + d (b - y) = d (b - x))
    (width : d (b - x) ≤ e) :
    t.Room a b x y := by
  obtain ⟨low, eq⟩ := bar_pair A e X _ _ pos left (sum.le.trans width)
  rw [sum] at low eq
  constructor
  · rw [Tile.deep, shift, zero, A.scalar_nonpos _ le_rfl]
    exact Mor.aid_push _
  · simp only [Tile.deep, shift, Mor.push_top]
    exact low
  · simp only [Tile.deep, shift, Mor.push_top]
    exact eq
  · rw [shift]
    exact bar_preserves ..

variable {e} {d : {x : ℝ // 0 < x}} (h : d ≤ e)

omit [A.Central] in
theorem broad_rk {Z} (s : Sb Z) :
    rk ((A.broaden h).sub s) * (e : ℝ) = rk s * (d : ℝ) := by
  have n := A.broaden_len h s.obj
  rw [div_mul_eq_mul_div, div_eq_iff d.prop.ne'] at n
  rw [mul_comm]
  change _ * (len _).rk ((A.broaden h).map s.incl) = _
  rw [Length.rk_monic _ (A.broaden_exact h s.short).monic]
  exact n

set_option quotPrecheck false in
local notation "YD" => (A.armor.eye d).eval X

theorem gap_screen {S T : Sb Y} {s t : Sb YD}
    (hs : (A.reduce h X).push S = (A.broaden h).sub s)
    (ht : (A.reduce h X).push T = (A.broaden h).sub t) :
    gap S (T ⊔ (barr d).push ⊤) * (e : ℝ) = gap s t * (d : ℝ) := by
  rw [Mor.push_top, ← A.ker_reduce h X, ← Mor.pull_push, ← Mor.gap_gc, hs, ht,
    gap, ← (A.broaden_exact h).sub_inf, sub_mul, broad_rk, broad_rk]
  exact (sub_mul ..).symm

omit [A.Central] in
theorem reduces_top :
    (A.reduce h X).push ⊤ = (A.broaden h).sub ⊤ := by
  rw [Mor.push_top, (A.reduce_epic h X).range, AF.sub_top]

end OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip

/-!

# Locker cost of an active arrow

On increasing width, normalized cost can only increase. Use the length profile
of the cokernel.
-/

namespace OAI.NumberTheory.Langlands.Cloud
open LatticeModifications Depths
open scoped Ac

variable (A : Cloud) [QLinear A.C] [Wires.ExtensionKit.{0,0}]
  {X Y : A.armor.B.N} {d e : {x : ℝ // 0 < x}}

theorem armor_rk_cost_rise (h : d ≤ e) (f : A.armor.B.Arr X Y) :
    (len _).rk ((A.armor.eye d).map f) ≤ (len _).rk ((A.armor.eye e).map f) := by
  let g : A.W.Mat (A.R.stored.orig X) (A.R.stored.orig Y) := f
  have eq (t : {x : ℝ // 0 < x}) :
      (len _).rk ((A.armor.eye t).map f) = A.W.crk t g / t := by
    refine (Aperture.sb_eq (C := A.C) (d := t) ((A.armor.eye t).map f).range).trans ?_
    rw [(Aperture.exact A.C t).sub_range]
    rfl
  rw [eq, eq]
  have := A.W.balanced
  let Q := (A.W.coeff g e).range.quot
  have key := (len A.C).sec_anti_right Q le_rfl d.prop (b := (e : ℝ)) h
  simp only [Q, Length.sec, Length.h_zero, sub_zero] at key
  rw [A.W.h_coker g le_rfl, A.W.h_coker g h, max_eq_left d.prop.le, max_eq_left e.prop.le,
    sub_div, sub_div, mul_div_cancel_left₀ _ d.prop.ne', mul_div_cancel_left₀ _ e.prop.ne',
    sub_le_sub_iff_left] at key
  exact key

end OAI.NumberTheory.Langlands.Cloud
