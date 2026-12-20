module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Advance
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Start
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.End

/-!
# Iteration of the advance lemma
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

variable {c : Scale}

/-- Parameters after `i` advances -/
structure Track (i : ℕ) (l : Level c) : Prop where
  d : l.dBits = c.S + (c.S - i) * (⌜10000⌝ * c.M - 1)
  t : l.tBits ≤ i * c.S ^ 2
  G : l.GBits = ⌜140⌝ * c.S + ⌜100⌝ * i

lemma first (c : Scale) :
    ∃ l : Level c, Track 0 l ∧ l.d = c.h ∧ l.t = 1 := by
  have suffix : ⌜10000⌝ * c.dp = c.S + (c.S - 0) * (⌜10000⌝ * c.M - 1) := by
    have h : 1 ≤ ⌜10000⌝ * c.M := by oom
    rw [c.dp_eq, ← mul_assoc, mul_comm, Nat.sub_zero, ← mul_one_add, Nat.add_sub_of_le h]
  exact ⟨{
    d := c.h
    t := 1
    G := c.s ^ ⌜140⌝
    d_low := by oom
    d_top := le_rfl
    t_top := by oom
    G_low := le_rfl
    G_top := by oom
    dBits := ⌜10000⌝ * c.dp
    tBits := 0
    GBits := ⌜140⌝ * c.S + ⌜100⌝ * 0
    d_pow := by oom
    t_pow := rfl
    G_pow := by oom
  }, ⟨suffix, Nat.zero_le _, rfl⟩, rfl, rfl⟩

lemma nextStage (layout : Layout c) {i : ℕ} {l : Level c} (h : i < c.S) (at_i : Track i l) :
    ∃ s : Stage c, s.src = l ∧ s.layout = layout ∧ Track (i + 1) s.dst := by
  let Q := layout.factor * radixExtra * l.G
  let side := 1 + (layout.bits + ⌜20⌝ + l.GBits)
  have side_eq : 2 * Q = 2 ^ side := by oom
  let cb := side * c.k
  have cells_eq : 2 ^ cb = (2 * Q) ^ c.k := by rw [side_eq, ← pow_mul]
  have side_le : side ≤ ⌜512⌝ * c.S := by oom [side_eq]
  let db := c.S + (c.S - (i + 1)) * (⌜10000⌝ * c.M - 1)
  have d_eq : l.dBits = db + (⌜10000⌝ * c.M - 1) := by
    rw [at_i.d, show c.S - i = (c.S - (i + 1)) + 1 by omega, add_one_mul, ← add_assoc]
  let Gb := ⌜140⌝ * c.S + ⌜100⌝ * (i + 1)
  let fb := ⌜400000⌝ * c.R0
  let tb := fb + cb + l.tBits
  have t : tb ≤ (i + 1) * c.S ^ 2 := by
    rw [add_one_mul, add_comm]
    exact Nat.add_le_add (by oom) at_i.t
  have td : tb + c.dH ≤ c.dT := by oom
  let dst : Level c := {
    d := 2 ^ db
    G := 2 ^ Gb
    t := 2 ^ tb
    d_low := by oom
    d_top := by oom [d_eq, l.d_pow]
    G_low := by oom
    G_top := by oom
    t_top := by oom [td]
    dBits := db
    tBits := tb
    GBits := Gb
    d_pow := rfl
    t_pow := rfl
    G_pow := rfl
  }
  exact ⟨{
    src := l
    dst
    layout
    Q
    Q_eq := rfl
    cells := 2 ^ cb
    cells_eq
    cellsBits := cb
    cells_pow := rfl
    stride := by dsimp [dst]; oom [d_eq]
    merger := by dsimp [dst]; oom
    growth := by dsimp [dst]; oom [at_i.G]
  }, rfl, rfl, ⟨rfl, t, rfl⟩⟩

lemma last {l : Level c} (h : Track c.S l) : l.d = c.s := by
  rw [l.d_pow, h.d, Nat.sub_self, zero_mul, add_zero, c.s_eq]

/-- For `Speed`, it suffices to advance arbitrary representations.
Loop for `S` stages, with parameters along `Track` (in particular
the merging doesn't run out of ticks). Discards are combined once
at the end; `Near` loses just one bit per stage. -/
theorem iterate (layout : Layout c)
    (step : ∀ π (s : Stage c), s.layout = layout → Advance π s) :
    c.Speed := by
  intro π w tag
  let z := c.r ^ 5 * c.E
  have loop (i : ℕ) (hi : i ≤ c.S) :
      ∃ (l : Level c) (r : Rep l) (d : Fin i → Tape c → ℚ), Track i l ∧
      (∀ j, Saving π (savingBits c) (savingGap c) (d j)) ∧
      ∀ x, Near (z + (c.S - i)) (∏ t, w (x t)) (r.eval x + ∑ j, d j x) := by
    induction i with
    | zero =>
      obtain ⟨l, track, dl, tl⟩ := first c
      obtain ⟨r, hr⟩ := start w tag l dl tl
      refine ⟨l, r, fun _ _ => 0, track, fun _ => Saving.zero, fun x => ?_⟩
      rw [hr, Finset.sum_const_zero, add_zero]
    | succ i ih =>
      obtain ⟨l, r, d, track, save, near⟩ := ih (by omega)
      obtain ⟨s, rfl, e, track'⟩ := nextStage layout hi track
      obtain ⟨r', a, sa, ha⟩ := step π s e r
      refine ⟨_, r', Fin.cons a d, track', ?_, fun x => ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => exact sa
        | succ t => rw [Fin.cons_succ]; exact save t
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← add_assoc]
        exact (near x).trans ((ha x).add_right _) (lt_min (by omega) (by oom))
  obtain ⟨l, r, d, track, save, near⟩ := loop _ le_rfl
  have s := Saving.sum (b := c.E * c.s ^ ⌜400⌝) (reserve := c.speedSave)
    save (by oom) (by oom)
  refine ⟨End.fast r (last track), fun x => ∑ j, d j x, fun x => ?_, s.bound, s.price⟩
  rw [End.exact_eval]
  exact (near x).mono (by oom)

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
