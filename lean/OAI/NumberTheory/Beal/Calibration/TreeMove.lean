module

public import OAI.NumberTheory.Beal.Calibration.TreeFrame
public import OAI.NumberTheory.Beal.Calibration.MoveBounds
public import OAI.NumberTheory.Beal.Calibration.State

/-!
# One-letter frames

How to turn an action with its volume certificate (`Act.Vol`) into
a frame, with optional markers. See `TreeFrame.lean` for context.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Tree

open Real NumberField
open scoped BigOperators Classical Kronecker

variable {K : Type} [Field K] [NumberField K]

open Spectral Filter
variable {m : ℕ}

/-- Width increment: X packets expand twice, Z packets once. -/
def inc : Letter m → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)

/-- Corresponding increment of output scale. -/
def shift (D : ℕ) (i : Letter m) : ℝ := 2 * (inc i * log D)

theorem shift_eq (D : ℕ) (i : Letter m) :
    shift D i = 4 * log D + Act.logScale (-2 * log D) i := by
  cases i <;> simp only [shift, inc, Act.logScale, Sum.elim_inl, Sum.elim_inr] <;>
    push_cast <;> ring

/-- A move producing a sound frame. One may ask for marker
credit at increment `t` if the X rows of the inverse matrix
only involve rows tapped to at least that increment.
-/
structure Move (s : Input K) (D : ℕ) where
  act : Act K s.m
  vol : act.Vol (-2 * log D)
  mark : Bool
  t : ℝ
  unit : IsUnit act.mat
  cover : mark = true → ∀ i j, act.mat⁻¹ (.inl i) j ≠ 0 → t ≤ act.h j

namespace Move

variable {s : Input K} {D : ℕ}
variable (a : Move s D) (b : Band)

def active (τ : Gal(K/ℚ)) : Finset (Letter s.m) :=
  if a.mark then {.inl (.inl (s.slot τ))} else ∅

/-- One-letter frame. Each rebate uses just one active position
(and none, if markers are off). -/
def frame : Frame K (Letter s.m) Gal(K/ℚ) where
  mat := a.act.mat
  h := a.act.h
  scale := shift D
  len σ i := 4 * log D + a.vol.len σ i
  lo := a.vol.lo
  rank := a.vol.rank
  reb τ :=
    { slot := ⟨τ,b⟩
      active := a.active τ
      f := fun _ => a.t
      F := a.act.mat⁻¹
      C := 1
      D := 1 }

theorem sound : (a.frame b).Sound where
  unit := a.unit
  diag := a.vol.diag
  tri := a.vol.tri
  total := by
    intro σ
    simp only [frame, shift_eq, Finset.sum_add_distrib, a.vol.total]
  rebate := by
    intro τ
    simp only [frame]
    constructor <;> dsimp
    · exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp a.unit)
    · exact one_mul _
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply]
    · intro i hi
      by_cases h : a.mark
      · simp [active, h] at hi
        subst i; apply a.cover h
      · simp [active, h] at hi
  norm_sq := by
    intro σ i
    simp only [frame, shift_eq, mul_add, exp_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (a.vol.norm_sq σ i) (exp_pos _).le)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem slots (i : Letter s.m) :
    (a.frame b).slots i = if a.mark then currentSlots s b i else 0 := by
  by_cases h : a.mark
  · simp only [Frame.slots, frame, active, h, ite_true, Finset.mem_singleton, currentSlots]
    rw [← Finset.sum_filter]
    refine Eq.trans ?_ (Multiset.sum_map_singleton _)
    rw [Multiset.map_map]
    rfl
  · simp [Frame.slots, frame, active, h]

section Galois
variable [IsGalois ℚ K]

theorem count :
    (∑ i, ((a.frame b).slots i).card) =
      if a.mark then Module.finrank ℚ K else 0 := by
  simp only [Frame.card_slots]
  rw [Finset.sum_comm]
  have : Fintype.card Gal(K/ℚ) = Module.finrank ℚ K :=
    (Nat.card_eq_fintype_card.symm.trans (IsGalois.card_aut_eq_finrank _ _))
  by_cases h : a.mark <;> simp [frame, active, h, this]

theorem sum_row (top : ℝ) :
    (∑ i, (a.frame b).row top i) =
      Module.finrank ℚ K * (4 * log D) * (∑ i, a.act.h i) + a.vol.pred
        + (if a.mark then 2 * b.len * (top - a.t) * Module.finrank ℚ K else 0) := by
  simp only [Frame.row, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum, Act.Vol.pred, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [frame, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Embeddings.card]
    ring
  · change (∑ i, ∑ j, if i ∈ ((a.frame b).reb j).active then
        2 * b.len * (top - a.t) else 0) = _
    simp only [Frame.active_const, ← Finset.mul_sum, ← Nat.cast_sum, a.count]
    split <;> simp

theorem sum_slope :
    (∑ i, (a.frame b).slope i) =
      Module.finrank ℚ K * (∑ i : Letter s.m, shift D i)
        - (if a.mark then 2 * b.len * Module.finrank ℚ K else 0) := by
  rw [← Fintype.card_mul_expect, Frame.mean_slope _ (a.sound b) b.len (fun _ => rfl),
    mul_sub, mul_left_comm _ (Module.finrank ℚ K : ℝ), mul_left_comm _ (2 * b.len)]
  simp only [Fintype.card_mul_expect, ← Nat.cast_sum, a.count]
  simp [frame, mul_ite]

end Galois

/-- Size invariant for appending a move. -/
structure Small (g : Rate) : Prop where
  h (i) : |a.act.h i| ≤ g.r 1
  len (σ i) : |4 * log D + a.vol.len σ i| ≤ g.r 1
  rebate : |a.t| ≤ g.r 1

theorem small_eventually : ∀ᶠ g in atTop, a.Small g := by
  filter_upwards [eventually_all.mpr (fun i => Rate.big_r |a.act.h i|),
    eventually_all.mpr (fun σ => eventually_all.mpr (fun i =>
      Rate.big_r |4 * log D + a.vol.len σ i|)), Rate.big_r |a.t|] with g h l r
  exact ⟨h,l,r⟩

/-- Idle move. -/
def idle (s : Input K) (D : ℕ) : Move s D where
  act := .idle
  vol := Act.idleVol _
  mark := false
  t := 0
  unit := Act.idle_unit
  cover := by simp

/-- Negative (opposite) move. -/
def neg {U t : ℝ} {T : Trans s} (v : (Act.neg s U t T).Vol (-2 * log D)) :
    Move s D where
  act := .neg s U t T
  vol := v
  mark := false
  t := 0
  unit := Act.neg_unit ..
  cover := by simp

/-- Pure move, including markers. -/
def pure {U t : ℝ} (htu : t ≤ U) (v : (Act.pure s U t).Vol (-2 * log D)) :
    Move s D where
  act := .pure s U t
  vol := v
  mark := true
  t := t
  unit := Act.pure_unit ..
  cover := by
    rintro _ i ((j|j)|j) h
    · exact htu
    · exact le_rfl
    · exfalso; apply h
      have hh := congrArg (fun M => M (Sum.inl i) (Sum.inr j))
        (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (Act.pure_unit s U t)))
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Act.pure, Act.xOnly, Matrix.one_apply] using hh

/-- Mixed move. Uses the coarse rebate floor 0. -/
def mix {U t : ℝ} {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K}
    (ht : 0 ≤ t - (s.flag v).w / 2) (htu : t + (s.flag v).w / 2 ≤ U)
    (V : (Act.mix s U t v).Vol (-2 * log D)) : Move s D where
  act := .mix s U t v
  vol := V
  mark := true
  t := 0
  unit := Act.mix_unit ..
  cover := fun _ _ j _ => (Act.mix_h_mem s v ht htu j).1

end Move

end OAI.NumberTheory.Beal.Calibration.Tree
