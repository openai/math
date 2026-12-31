module

public import OAI.Geometry.Langlands.EF.Assembly.Outer
public import OAI.Geometry.Langlands.EF.UniversalAPI
import OAI.Geometry.Langlands.EF.Assembly.Outer.Cheap
import OAI.Tactic.Langlands.Grows
import OAI.Tactic.Langlands.Evas

/-!
# Outer router estimates
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly.Outer

open Filter

private def X (s : Scale) := s.e / (src s * s.Q)

private def shape (s : Scale) (m k y : ℕ) : Shape :=
  ⟨s, m, k, X s, y⟩

private theorem count (d : Shape) : d.count = d.k * 2 * d.x + d.y := by
  simp [Shape.count, Shape.Index, Shape.Axis]

variable (k L m : ℕ) (hl : 100 ≤ L)

include hl

attribute [local grows_unfold] shape X src slots G bus Shape.span Shape.busWidth
  Shape.raw Shape.limit universalVolume calls rows cheapCost

private theorem read : ∀ᶠ n in atTop,
    let s : Scale := ⟨L, n⟩
    X s * (slots s * s.Q) = s.r + s.r / s.T := by
  evas n =>
    intro s
    rw [slots, add_mul, mul_add]
    exact congrArg₂ (· + ·) (by evprove => grows [hl]) (by evprove => grows [hl])

private theorem choose_shape : ∀ᶠ n in atTop,
    let s : Scale := ⟨L, n⟩
    ∀ (α : Type) [Bits α], width α ≤ s.tiny 3 / s.H → s.T^20 ∣ width α →
    ∃ y ≤ 2 * X s, Sized (shape s m k y) α := by
  evas n =>
    intro s α _ hw ht
    let d := shape s m k 0
    have aw : d.span ∣ width α := dvd_trans (by evprove => grows [hl]) ht
    have bw : d.span ∣ d.busWidth := by evprove => grows [hl]
    have bs : 2 * d.busWidth ≤ s.e / s.H := by evprove => grows [hl]
    have ws : width α ≤ s.e / s.H := hw.trans (by evprove => grows [hl])
    obtain ⟨y, hy⟩ := dvd_add aw (dvd_mul_of_dvd_right bw 2)
    have ax : X s * d.span = s.e / s.H := by evprove => grows [hl]
    have yb : y ≤ 2 * X s := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < d.span by evprove => grows [hl])
      rw [mul_assoc, ax, two_mul, mul_comm y, ← hy]
      exact Nat.add_le_add ws bs
    refine ⟨y, yb, ?_, ?_, ax, ?_, ?_, ?_⟩

    · change d.span * s.H = src s * s.Q
      evprove => grows [hl]
    · change d.busWidth * s.H = bus s m * s.Q
      evprove => grows [hl]
    · rw [mul_comm]
      exact hy.symm
    · change X s * (slots s * s.Q) = s.r + s.r / s.T
      evuse read L hl
    · rw [count]
      change (k * 2 * X s + y) * slots s ≤ G s
      refine (Nat.mul_le_mul_right _ (Nat.add_le_add_left yb _)).trans ?_
      evprove => grows [hl]

private theorem funded : ∀ᶠ n in atTop,
    let s : Scale := ⟨L, n⟩
    ∀ y ≤ 2 * X s, Funded (shape s m k y) := by
  evas n =>
    intro s y hy
    constructor
    · revert y; evprove => grows [hl]
    · simp [Shape.Box, Shape.Strip, Shape.Demand, Shape.Reply, Chunk]
      revert y; evprove => grows [hl]
    · revert y; evprove => grows [hl]
    · simp [Shape.Work, Shape.Programs, Prog, Shape.Demand, count, Setting]
      revert y; evprove => grows [hl]
    · simp [Shape.Programs, Prog, count]
      revert y; evprove => grows [hl]

private theorem fits : ∀ᶠ n in atTop,
    let s : Scale := ⟨L, n⟩
    ∀ y ≤ 2 * X s, Fits (shape s m k y) := by
  evas n =>
    intro s y hy
    constructor
    · rw [count]
      change (k * 2 * X s + y) * (src s * s.Q) ≤ (k * 2 + 2) * s.e
      refine (Nat.mul_le_mul_right _ (Nat.add_le_add_left hy _)).trans ?_
      have e : X s * (src s * s.Q) = s.e := by evprove => grows [hl]
      rw [← add_mul, mul_assoc, e]
    · simp [Shape.Aux, Prog, Shape.Reply, Chunk, Shape.Axis, Shape.Spill]
      revert y; evprove => grows [hl]
    · simp [Shape.Seed, Shape.Cable, Shape.Guess, Workers, Shape.Axis, Shape.Spill]
      revert y; evprove => grows [hl]

omit hl

private theorem cost : ∀ᶠ n in atTop,
    let s : Scale := ⟨L, n⟩
    ∀ y, cheapCost s ≤ (shape s m k y).raw * s.H := by
  simp only [cheapCost, rows, calls, Scale.Core, Nat.card_fin]
  grows

public theorem prove (u : UniversalTheorem) : Claim := by
  intro k L m hk hl
  filter_upwards [choose_shape k L m hl, funded k L m hl, fits k L m hl, cost k L m]
    with n cg fd ft co α _ hw ht p e run tag
  obtain ⟨y,h,sz⟩ := cg α hw ht
  exact router u sz (fd y h) (ft y h) (cheap (co y)) tag

end OAI.Geometry.Langlands.EF.Assembly.Outer
