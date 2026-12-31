module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FirstVariation.WeightsForForwardStability
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Ascent
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Paying for the wave response in the single-angle apertures

* `center`: costs of the leading frames and states (including the final
  slot without seed).
* `forward`: variation through the whole flight.
* `trial`: given a crossing at the final slot, propagate back through all
  prefinal slots and build the trial used for forward stability (Paper III RF).

The return estimates use a gauge with label-time weights.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer Set
open scoped FastCol Matrix Matrix.Norms.Elementwise
set_option autoImplicit false

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {w : World I}

local notation "g" => Gauge.norm w.Sym
variable {t : FirstVariation.Rise}
local notation "a" => A.amp (D := w.box) t

theorem World.OK.amp_anti (hw : w.OK) {f q} (hf : (a).B f q) (i) :
    (a).B (w.anti i f) q := by
  rw [A.amp_eq_gauge _ i] at hf ⊢
  exact hw.window_anti hf _

namespace Flight

variable {s : Score w J} {probe : I}

namespace Solo

variable [p : Params] (hs : Solo s probe)
include hs

theorem amp_da (ht : A.GoodWeight w.box t) {f q} (hf : (a).B f q) (k) :
    (a).B (w.daAngle k f) (entry + q) :=
  FirstVariation.amp_product.mul ((A.norm_const _).le.trans (hs.da k))
    ((Gauge.B.amp_da hf ht k).mono (by rw [hs.ok.world.box_b, add_zero]))

/-- Ready to estimate the frozen linearization. -/
theorem admissible [Separated p] (i) (ht : A.GoodWeight w.box t) :
    FirstVariation.Admissible (s.cell i) g a centerFee (p.B 824) := by
  have c := (hs.cost i).raise (show _ ≤ centerFee by separate)
  refine ⟨hs.ok.cellGood c, ?_, by separate⟩
  rw [A.amp_eq_gauge _ probe, ← A.probe_zero probe]
  exact hs.ok.moduleGood c (ht.window le_rfl) probe

end Solo
end Flight

/-!
## One-slot fares for actual wave responses
-/

namespace Flight
open Matrix FirstVariation
variable {b : Flight w J} {s : Score w J} {probe : I}

namespace Ready

variable [p : Params] [Separated p] (h : b.Ready s probe)
include h

variable {i : Slot J} {N : ℝ}

/-- Recover pressure by estimating the pack with pressure zero. -/
private theorem pressure {φ x y z} (zero : (s.cell i).frozen.pack x y z φ = 0)
    (fee : (a).state.B ((s.cell i).frozen.pack x y z 0) N) :
    (a).B φ (N + entry) := by
  have f : (s.cell i).FastHom a entry := by
    rw [A.amp_eq_gauge _ probe]
    exact h.solo.ok.fastHom_window (h.solo.dual i) _ probe
  exact Cell.FastHom.potential f (h.solo.ok.laws i) (by separate) fee (zero ▸ (a).state.zero)

section

omit [Separated p]

theorem cof (hf : (g).defo.B (b.F i.castSucc) N) :
    (g).mat3.B (b.cup i).cof (N + N) :=
  (plain_product.adjugate (h.eq ▸ hf.1)).transpose

theorem L (hf : (g).defo.B (b.F i.castSucc) N) (l : entry ≤ N) :
    (g).mat3.B (b.cup i).L (5 * N) :=
  (plain_product.mmul (plain_product.mmul (h.cof hf).transpose (h.ticket.P i))
    (h.cof hf)).mono (by tiny_linarith only [l])

theorem link_child : (s.cell i).fChild (b.F i.castSucc) (b.v i) = b.F i.succ :=
  (h.path.child h.solo.ok i).symm

end

-- Keep the large cell expressions packed during defeq.
attribute [local irreducible] Cell.pack Cell.fc Cell.linFc Cell.fChild Cell.linChild SingleAngleGeometry.undo

theorem step_fee (l : entry ≤ N) (ceil : N ≤ centerFee) (hf : (g).defo.B (b.F i.castSucc) N) :
    (g).defo.B (b.F i.succ) (1000 * N) ∧
    (g).state.B (b.X i) (1000 * N) := by
  have vel : (g).vec.B (b.v i) (6 * N) := by
    rw [Flight.v, SingleAngleGeometry.v, SingleAngleGeometry.instant (h.path.zero i)]
    exact (plain_product.mulVec (h.L hf l) (h.ticket.m i)).mono (by lintrop [l])
  have F := hf.mono (show N ≤ 6 * N by lintrop [l])
  have E := ((h.solo.ok.cellGood (h.solo.cost i)).mono
    (show _ ≤ 6 * N by lintrop [l])).estimates (by lintrop [ceil])
  have cost : (g).ins.B (b.F i.castSucc, 0, b.m i, b.v i, 0) (6 * N) :=
    ⟨F, (g).mat3.zero, (h.ticket.m i).mono (by lintrop [l]), vel, (g).zero⟩
  have fee := E.still_bound cost
  rw [← h.link_child]
  refine ⟨fee.1.mono (by lintrop [l]), vel.mono (by lintrop [l]), ?_⟩
  rw [← A.amp_zero] at fee ⊢
  exact (h.pressure h.fits.zero fee.2.2).mono (by lintrop [l])

/-- Center fare after n slots. -/
abbrev spread (n : ℕ) := 1000 ^ n * entry

omit [Scale] h in
theorem floor (n : ℕ) : entry ≤ spread n :=
  le_mul_of_one_le_left (by lintrop []) (one_le_pow₀ (by norm_num))

omit [Separated p] in
theorem length (j : Node J) : j.val ≤ 41 :=
  (Nat.le_of_lt_succ j.isLt).trans (Nat.succ_le_succ h.solo.short)

theorem roof (j : Node J) : spread j ≤ centerFee :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (h.length j))
    (by lintrop [])).trans (by separate)

theorem F_fee (j) : (g).defo.B (b.F j) (spread j.val) := by
  induction j using Fin.induction with
  | zero => simpa [spread] using h.root.bound
  | succ i ih =>
    rw [spread, Fin.val_succ, pow_succ', mul_assoc]
    exact (h.step_fee (floor _) (h.roof _) ih).1

theorem center : b.CenterFacts s probe where
  child _ := h.link_child
  zero _ := h.fits.zero
  F := h.F
  X _ := h.X
  F_quiet j := DPred.mono (h.F j) fun _ => h.solo.indep
  X_quiet _ := SPred.mono h.X fun _ => h.solo.indep
  det := h.det
  F_le j := (h.F_fee j).mono (h.roof j)
  X_le i := (h.step_fee (floor _) (h.roof _) (h.F_fee i.castSucc)).2.mono (by
    simpa [spread, pow_succ', mul_assoc] using h.roof i.succ)

theorem L_fee : (g).mat3.B (b.cup i).L (5 * centerFee) :=
  h.L (h.center.F_le _) (by lintrop [])

/-- Price a linear equation solving in a weighted gauge.
The velocity is assumed separately priced. -/
theorem linear_fee (ht : A.GoodWeight w.box t)
    {D T X}
    (zero : (s.cell i).lin (b.F i.castSucc) (b.v i) D T 0 X = 0)
    (hD : (a).defo.B D N)
    (hT : (a).mat3.B T N)
    (hv : (a).vec.B X.1 (N + 20 * centerFee)) :
    (a).state.B X (N + 200 * centerFee) ∧
    (a).defo.B ((s.cell i).linChild (b.F i.castSucc) (b.v i) D X.1) (N + 200 * centerFee) ∧
    (a).mat3.B ((s.cell i).linStress (b.F i.castSucc) (b.v i) D T X.1) (N + 200 * centerFee) := by

  have base : Center g (b.F i.castSucc, 0, 0, b.v i, 0) centerFee :=
    ⟨rfl, h.center.F_le _, (g).mat3.zero, (g).vec.zero, (h.center.X_le i).1, (g).zero⟩
  have cost : (a).ins.B (D, T, 0, X.1, 0) (N + 20 * centerFee) :=
    ⟨hD.mono (by lintrop []), hT.mono (by lintrop []), (a).vec.zero, hv, (a).zero⟩
  have fee := (h.solo.admissible i ht).bound base cost
  rw [linear, LayerSplice.lin] at fee
  dsimp only at fee
  have paid := h.pressure zero fee.2.2
  exact ⟨⟨hv.mono (by lintrop []), paid.mono (by lintrop [])⟩,
    fee.1.mono (by lintrop []), fee.2.1.mono (by lintrop [])⟩

/-!
## Early and late waves, with fares
-/

variable {D : DifferentialLayer.Defo w.Sym} {σ : ℝ}

/-- The outgoing budget after one slot. -/
abbrev more (q : ℝ) := q + 200 * centerFee

theorem forward_fee (d : b.Varies s i.castSucc D) (v : (g).defo.B D σ) :
    (g).state.B (b.variation s i D) (more σ) ∧ (g).defo.B (b.step s i D) (more σ) := by
  have f := h.center.F_le i.castSucc
  have e : (g).mat3.B (Cell.linGram (b.F i.castSucc) D) (σ + centerFee) :=
    (plain_product.mmul v.1.transpose f.1).add
      ((plain_product.mmul f.1.transpose v.1).mono (add_comm ..).le)
  have vel : (g).vec.B (b.variation s i D).1 (σ + 20 * centerFee) := by
    rw [h.vel d, SingleAngleGeometry.bend, SingleAngleGeometry.instant (h.path.zero i), ← h.eq]
    exact (plain_product.mulVec h.L_fee (plain_product.mulVec e (h.center.X_le i).1).neg).mono
      (by lintrop [])
  have fee := h.linear_fee (N := σ) (t := 0) (A.goodWeight_const ..) (h.control d).2
  rw [A.amp_zero] at fee
  obtain ⟨x, y, _⟩ := fee v (g).mat3.zero vel
  exact ⟨x, y⟩

theorem return_fee (ht : A.GoodWeight w.box t) {T}
    (pT : DifferentialLayer.MPred (s.stack.pref i.succ) T) (v : (a).mat3.B T σ) :
    (a).state.B (b.respond s i T) (more σ) ∧ (a).mat3.B (b.send s i T) (more σ) := by
  have f := h.center.F_le i.castSucc
  have k := plain_product.mulVec (h.cof f) (h.ticket.k i)
  rw [h.eq] at f
  have m₀ := amp_product.mulVec f.1.transpose (amp_product.symm.mulVec v k)
  have e : (a).vec.B ((b.cup i).echo T) (σ + 19 * centerFee) := by
    rw [SingleAngleGeometry.echo, SingleAngleGeometry.instant (h.path.zero i)]
    exact (amp_product.mulVec h.L_fee (fun j => Gauge.B.amp_prim (m₀ j) ht)).mono (by lintrop [])
  have vel : (a).vec.B (b.respond s i T).1 (σ + 20 * centerFee) := by
    rw [h.respond_vel pT]
    exact Gauge.B.neg (fun j => (h.solo.amp_da ht (e j) _).mono (by lintrop []))
  obtain ⟨_, eqn, send⟩ := h.respond_step pT
  obtain ⟨x, _, y⟩ := h.linear_fee ht eqn (a).defo.zero v vel
  rw [send] at y
  exact ⟨x, y⟩

/-- Budget including n steps. -/
abbrev plus (s n : ℝ) := s + n * (200 * centerFee)

omit [Scale] h [Separated p] in
theorem next {n : ℕ} (s : ℝ) (i : Fin n) : plus s i.succ.val = more (plus s i.castSucc.val) := by
  simp [plus, more, add_mul, add_assoc]

theorem ceiling (s : ℝ) (j : Node J) : plus s j.val ≤ plus s 41 :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast h.length j) (by lintrop []))

theorem outward (d : b.Varies s 0 D) (v : (g).defo.B D σ) {q : ℝ}
    (l : plus σ 41 ≤ q) :
    EarlyOK probe s.stack b.frame q (b.early s D) := by
  have dv := h.varies d
  have fee (j) : (g).defo.B ((b.early s D).F j) (plus σ j.val) := by
    induction j using Fin.induction with
    | zero => simpa [early_zero, plus]
    | succ i ih =>
      rw [early_step, next]
      exact (h.forward_fee (dv _) ih).2
  have roof (j : Node J) : plus σ j.val ≤ q :=
    (h.ceiling σ j).trans l
  exact ⟨fun i => (b.early_step ..).symm, fun i => (h.control (dv _)).2,
    fun j => (fee j).mono (roof j),
    fun i => (h.forward_fee (dv _) (fee _)).1.mono (by simpa only [next] using roof i.succ),
    (h.early d).F_quiet _, (h.early d).X_quiet _⟩

theorem inward (ht : A.GoodWeight w.box t) {X T}
    (tail : DifferentialLayer.MPred (s.stack.pref (Fin.last J).castSucc) T)
    (last : LastFee probe X T t σ) :
    LateOK probe s.stack b.frame t (σ + fee) (b.late s X T) := by
  let l := b.late s X T
  let cost (j : Slot J) := plus (σ + lateFee) j.rev.val
  let A' := A.amp (D := w.box) (after t)
  have dec (j : Fin J) : cost j.castSucc = more (cost j.succ) := by
    simp only [cost, Fin.rev_castSucc, Fin.rev_succ, next]
  have step (j : Fin J) := h.return_fee ht.after (i := j.castSucc) (σ := cost j.succ)
    (h.late_S X tail j.succ)
  have solve (j : Fin J) := h.respond_step (i := j.castSucc) (h.late_S X tail j.succ)
  have paid (j) : A'.state.B ((l).X j) (cost j) ∧ A'.mat3.B ((l).S j) (cost j) := by
    unfold l
    induction j using Fin.reverseInduction with
    | last =>
      rw [X_last, S_last]
      simpa [cost, plus] using And.intro last.X_le last.S_le
    | cast j ih =>
      rw [X_return, S_return, dec]
      exact step j ih.2

  have roof (j) : cost j ≤ σ + fee :=
    (h.ceiling _ j.rev.castSucc).trans (by lintrop [])
  refine ⟨fun j => ?_, fun j => ?_, fun j => (paid j).1.mono (roof j),
    fun j => (paid j).2.mono (roof j), ?_⟩
  · rw [X_return]; exact (solve j).2.1
  · rw [X_return, S_return]; exact (solve j).2.2
  · rw [X_last]; exact last.quiet

theorem forward {dF σ} (d : b.Varies s 0 dF) (v : (g).defo.B dF (σ + driveFee)) :
    EarlyOK probe s.stack b.frame (σ + earlyFee) (b.early s dF) :=
  h.outward d v (by lintrop [])

theorem trial {dF lX lS k rise seed pulse f σ}
    (d : b.Varies s 0 dF) (v : (g).defo.B dF (σ + driveFee))
    (tail : DifferentialLayer.MPred (s.stack.pref (Fin.last J).castSucc) lS)
    (ht : A.GoodWeight w.box rise) (last : LastFee probe lX lS rise σ)
    (cross :
      let e := b.early s dF
      let i := Fin.last J
      Crossing probe (s.cell i) k rise (s.stack.ei i.castSucc)
        (b.F i.castSucc) (b.v i) seed pulse (e.F i.castSucc) (e.X i).1 f lX lS (σ + fee)) :
    Trial probe s.stack b.frame k rise seed pulse
      (b.early s dF) f (b.late s lX lS) σ := by
  refine ⟨h.outward d v (by lintrop []), h.inward ht tail last, ?_⟩
  rw [X_last, S_last]
  exact cross

end Ready
end Flight
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
