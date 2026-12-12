module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Threshold
import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Existence
import all OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitDisplacement

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

omit [Nonempty Arena] in
theorem rig_w : ∀ᵂ M, rig.width = 1/2 := by
  eventually M => transfer; simpa using rig_width

open Tuning

private theorem fast : ∀ᵂ M, ∀ [BandRules M] {e n W}, Cert e n W →
    Huge (engineK e) → ∀ {i : Ix} [Finite i.E] (x : Files (engineArena e) rig i),
    (∀ v, ∃ j, cellAt W j = x v) → x.stack.Speed (sExp (rate * engineK e)) := by
  eventually M =>
  intro _ e n W c hk i _ x h
  choose j hj using h
  let d := Finset.univ.sup (fun v => depth (j v).1 (j v).2)
  have cover (v : i.E) : ∃ p q, span p q ≤ d ∧ cell W p q = x v := by
    have g := ‡span_eq (j v).1 (j v).2
    exact ⟨_,_,g.le.trans (Nat.cast_le.mpr (Finset.le_sup
      (f := fun v => depth (j v).1 (j v).2) (Finset.mem_univ v))),hj v⟩
  have big : (i.card:★ ℝ)^2 * 16^d < sExp (engineK e) :=
    (((standard_iff_limited.mp i.standard).pow 2).mul ((Limited.ofNat 16).pow d)).lt hk.exp
  transfer [c,cover,big]
  obtain ⟨y,ell,rfl⟩ := c
  choose p q dep eq using cover
  rw [← funext eq]
  refine Vec.OrbitBound_mono
    (Tuning.orbit.choose_spec _ _ _ ell _ (fun v => (p v,q v)) _ dep) ?_
  rw [rate, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm, Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa using big.le

theorem launch : ∀ᵂ M, ∀ [BandRules M] {e n W}, Cert e n W →
    Huge (engineK e) → Huge n →
    ∃ b : Base e, b.W = W := by
  eventually M =>
  intro _ e n W c hk hn
  have ha : PadModel.Fit (engineArena e) := by transfer; exact ⟨inferInstance,⟨inferInstance⟩⟩
  have data (p q : ★ ℤ) : (cell W p q).Viable ∧ (cell W p q).GridParameters 50 := by
    transfer [c]
    obtain ⟨_,h,rfl⟩ := c
    exact ⟨h.good .., by simpa [wave] using h.dial p q⟩
  have w := ‡rig_w
  have g : rig.Good := by
    have tw : rig.width + rig.width = 1 := by rw [w]; norm_num
    have a := congrArg trim tw
    rw [map_add, trim_one] at a
    exact ⟨by linarith, Limited.one.of_le (by rw [w]; norm_num) (by rw [w]; norm_num)⟩
  have : PadModel.Kit M := by have h := ‡PadModel.Kit.event; exact h
  obtain ⟨o⟩ := PadModel.exists_orbital hk ha g (data 0 0).1
  have sound (i : ℤ × ℤ) : ∃ X : o.Orb Unit, o.Sound (cellAt W i) X :=
    o.sound_for Unit (data ..).1
  choose N rep using sound
  obtain ⟨right,low⟩ := ‡xlimits c hk hn
  refine ⟨{
    toPadCalculus := o
    W := W
    node := N
    sound := rep
    stepH := ?_
    dials := fun i => (data ..).2
    rightX := right
    lowX := fun le wt => low _ _ _ _ le.1 le.2 wt
    speed := fun x => ‡fast c hk x
    n := n
    large := hn
    cert := c
  },rfl⟩
  intro p q
  dsimp only [cellAt]
  push_cast
  exact ‡cheap c hk hn p q

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
