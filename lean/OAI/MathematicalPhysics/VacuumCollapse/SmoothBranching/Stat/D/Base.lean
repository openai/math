module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.MGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Sharp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Halo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Phase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra

/-!
# Cylinder statistics: background and scales

Assumptions on the macro data needed widely; more specific assumptions
for the propagation, rendering solve, etc. are made separately. Here we
require the fields and derivatives to be bounded even with the sharp
constants, and to satisfy the basic coordinate nondegeneracies. The
actual statistical wave algorithms will work uniformly over such a family.
See V.D0.

This file also includes some elementary size comparisons used in many
parts of the construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

def LightCost (b : Budget) (F : Hy Launch) (A : Hy ℝ) : Prop :=
  ∀ k : ℕ, F ≲g[b, Gas.phaseGauge 1 k] A

structure Background (d : Hy Core) : Prop where
  g : CNice sharp 1 1 d.g
  stress : CNice sharp 1 1 d.stress
  block : CNice sharp 1 1 d.block
  launch : LightCost sharp d.launch 1
  metric ⦃x : Hy (V 4)⦄ : Ev (x ≠ 0) → Halo 2 {a | Sliced (EAlg.mat a)} (d.g x)
  blockPos ⦃x : Hy (V 4)⦄ : Ev (x ≠ 0) → Halo 2 {a | Block.Pos a} (d.block x)
  good : Ev (Cyl.Good d.g)
  pos : Ev (BlockField.Pos d.block)

structure Regime [Freq] (K : Hy (Set Core)) (P : Hy ℕ) : Prop where
  size : Ev ((Real.log N)^2 ≤ P ∧ P ≤ (Real.log N)^4)
  loops ⦃d : Hy Core⦄ : Ev (d ∈ K) → Ev (Loops P d)
  background ⦃d : Hy Core⦄ : Ev (d ∈ K) → Background d

/-- Any upper dyadic input cutoff in the prescribed interval (the choice in
the closing argument can depend on how many derivatives we need). -/
def SlotCut [Freq] (δ : ℝ) (B : Hy ℝ) : Prop := Ev (N ≤ B ∧ B ≤ topFreq N δ)

variable [Freq] {K : Hy (Set Core)} {P : Hy ℕ}

namespace Regime

theorem log_le (h : Regime K P) : Ev (Real.log N ≤ P) := by
  filter_upwards [h.size, Freq.huge.log.one_lt] with _ size hl
  exact (le_self_pow₀ hl.le (by decide : 2 ≠ 0)).trans size.1

theorem huge (h : Regime K P) : Huge 0 ↑P :=
  Freq.huge.log.mono h.log_le

theorem huge₂ [Later] (h : Regime K P) : Huge 2 ↑P :=
  Later.huge.log.mono h.log_le

theorem small (h : Regime K P) : ↑P ≐ₛ 1 := by
  have : Real.log N ≲ₛ 1 := Freq.huge.log_subpow
  fgrow [this, h.size, h.huge.one_lt]

end Regime

namespace Nudge

variable {d d' d'' : Hy Core}

theorem of_eq (h : Ev (d = d')) : Nudge d d' := by
  constructor <;> exact Fuzz.of_eq (h.mono fun h => by rw [h])

theorem refl (d : Hy Core) : Nudge d d := of_eq (.of_forall rfl)

theorem symm (h : Nudge d d') : Nudge d' d :=
  ⟨h.g.symm, h.launch.symm, h.stress.symm, h.block.symm⟩

theorem trans (h : Nudge d d') (hh : Nudge d' d'') : Nudge d d'' :=
  ⟨h.g.trans hh.g, h.launch.trans hh.launch, h.stress.trans hh.stress, h.block.trans hh.block⟩

end Nudge

namespace LightCost

omit [Freq]
variable {b b' : Budget} {F F' : Hy Launch} {A A' : Hy ℝ}

theorem mono (h : LightCost b F A) (hb : b ≤ b') : LightCost b' F A :=
  fun k => (h k).mono hb

theorem congr (h : LightCost b F A) (he : Ev (F = F')) : LightCost b F' A :=
  fun k => (h k).congr he

theorem trans (h : LightCost b F A) (ha : A ≲[b] A') : LightCost b F A' :=
  fun k => (h k).trans ha

theorem zero : LightCost b 0 A := fun _ => Gas.phaseGauge_valid.evValid.zero

theorem neg (h : LightCost b F A) : LightCost b (-F) A :=
  fun k => Gas.phaseGauge_valid.evValid.neg (h k)

theorem add (h : LightCost b F A) (h' : LightCost b F' A) : LightCost b (F + F') A :=
  fun k => Gas.phaseGauge_valid.evValid.add (h k) (h' k)

theorem sub (h : LightCost b F A) (h' : LightCost b F' A) : LightCost b (F - F') A :=
  fun k => Gas.phaseGauge_valid.evValid.sub (h k) (h' k)

theorem smul {a : Hy ℝ} (h : LightCost b F A) (ha : a ≲[b] A') : LightCost b (a • F) (A' * A) :=
  fun k => Gas.phaseGauge_valid.evValid.smul ha (h k)

theorem scroll (h : LightCost b F A) (j : Hy ℤ) : LightCost b (Render.scroll j F) A :=
  fun k => (h k).map (.of_forall fun _ H => Gas.PhaseBall.scroll H j)

end LightCost

/-! ## Scale comparisons -/

variable {ag δ a b : ℝ}

theorem freq_lt (h : a < b) : N ^ a ≺ₛ N ^ b :=
  (Freq.huge.rpow_lt_rpow (.const _) (.const _)).mpr (.of_forall h)

theorem freq_le (h : a ≤ b) : N ^ a ≲ₛ N ^ b :=
  (Freq.huge.rpow_le_rpow (.const _) (.const _)).mpr (.of_forall h)

theorem freq_large (h : 0 < a) : 1 ≺ₛ N ^ a :=
  Freq.huge.one_strict_rpow (.const _) (.of_forall h)

theorem freq_high (h : 0 < a) (h' : a ≤ 10) : High (N ^ a) :=
  ⟨Freq.huge.rpow_pos _, freq_large h, (freq_le h').trans (by fgrow [Freq.huge.pos])⟩

theorem freq_tame (a : ℝ) : Tame (N ^ a) := Freq.huge.same_poly_rpow (.const a)

/-- Hints suitable for growth comparisons with symbolic `ag`. -/
theorem GoodAg.powers (h : GoodAg ag) : 1 ≺ₛ N ^ ag ∧ N ^ ag ≺ₛ N ^ gap :=
  ⟨freq_large h.1, freq_lt h.2⟩

/-- Hints suitable for growth comparisons with symbolic `δ`. -/
theorem GoodDelta.powers (h : GoodDelta ag δ) :
    1 ≺ₛ N ^ δ ∧ N ^ δ ≺ₛ N ^ (ag / 1000000000) :=
  ⟨freq_large h.1, freq_lt h.2⟩

/-- A convenient hint to `dgrow`. -/
theorem freq_hints : Ev (0 < N) ∧ 1 ≺ₛ N :=
  ⟨Freq.huge.pos, Freq.large⟩

meta section
open Lean Elab

/-- Like `fgrow` (growth comparisons), unfolding also some of the D scale conventions
(see implementation for list) and optionally user definitions.
Adds hints for min/max; many may be expensive. -/
scoped syntax &"dgrow" "[" term,* "]" (&" unfolding " "[" ident,* "]")? : tactic

elab_rules : tactic
| `(tactic| dgrow [$hs,*] $[unfolding [$ids,*]]?) =>
  let ns := #[``theta, ``gap, ``sExp, ``dExp, ``knee, ``radius, ``topFreq, ``SlotCut]
  MGrow.run `dgrow ns hs.getElems (ids.map (·.getElems) |>.getD #[])

end

theorem GoodAg.high (h : GoodAg ag) : High (N ^ ag) :=
  freq_high h.1 (h.2.le.trans (by norm_num [gap]))

theorem knee_high : High (knee N) := freq_high (by norm_num [gap]) (by norm_num [gap])

theorem radius_pos (δ : ℝ) : Ev (0 < radius N δ) := Freq.huge.rpow_pos _

theorem radius_tame (δ : ℝ) : Tame (radius N δ) := freq_tame _

namespace SlotCut

variable {B : Hy ℝ}

theorem top (hd : 0 ≤ δ) : SlotCut δ (topFreq N δ) :=
  Freq.huge.one_lt.mono fun h =>
    ⟨le_trans (Real.rpow_one N).ge
      (Real.rpow_le_rpow_of_exponent_le h.le (le_add_of_nonneg_right (by positivity))), le_rfl⟩

theorem pos (h : SlotCut δ B) : Ev (0 < B) := by
  filter_upwards [h, Freq.huge.pos] with _ h hp using hp.trans_le h.1

theorem lower (h : SlotCut δ B) : N ≲ₛ B := by
  dgrow [h, Freq.huge.pos]

theorem high (h : SlotCut δ B) (ha : GoodAg ag) (hd : GoodDelta ag δ) : High B :=
  ⟨h.pos, by dgrow [freq_hints, h], by dgrow [freq_hints, h, ha.powers, hd.powers]⟩

end SlotCut

omit [Freq] in
theorem one_le_dyFreq (i : ℕ) : 1 ≤ dyFreq i := one_le_pow₀ (by norm_num)

omit [Freq] in
theorem dyFreq_pos (i : ℕ) : 0 < dyFreq i := zero_lt_one.trans_le (one_le_dyFreq i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
