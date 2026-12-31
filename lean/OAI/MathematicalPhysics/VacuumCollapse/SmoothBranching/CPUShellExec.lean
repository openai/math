module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabCuspAlign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD

/-!
# Feasibility of chart and LC transformations

Used both for the cusp transport and for the annual geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Param Feas WJ SmoothBranching.Frame Ultra.Frame Cusp
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace Feas.Comp

variable {W : Work}

section
variable {P : Plan} {I : Type} [Fintype I]

lemma lc_w {l : Var (LC I ℝ)} (h : Comp P W l) : Comp P W l.w :=
  h.fst.entry 0 1

variable [DecidableEq I]

lemma lc_R {l : Var (LC I ℝ)} {r : Var Rates}
    (h : Comp P W l) (g : Comp P W r)
    (mix : ∀ [Point], Active W → 1 ≲[P.poly] l.w) :
    Comp P W (l.R r) := by
  have dr : Comp P W r.drift :=
    one.sub (((g.snd.fst.app 0).add (g.snd.fst.app 1)).div_two)
  have i : Comp P W (2 * l.w)⁻¹ :=
    (ofNat.mul h.lc_w).inv fun a => (mix a).trans (.of_abs_le
      (.of_forall (by
        intro _
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), two_mul]
        exact le_add_of_nonneg_left (abs_nonneg _))))
  exact ((g.fst.smul mat_one).sub (i.smul (h.snd.fst.app 1))).sub (dr.smul mat_one)

lemma lc_push {l : Var (LC I ℝ)} {f : Var (Jet2 (V 4))}
    (h : Comp P W l) (g : Comp P W f) : Comp P W (l.push f) := by
  refine prod ?_ (prod (pi_fixed ?_) h.snd.snd)
  · have j : Comp P W f.1.jac :=
      matrix_fixed fun _ _ => (g.fst.snd.app _).app _
    exact (j.mat_mul h.fst).mat_mul (matrix_fixed fun _ _ => j.entry _ _)
  · intro k
    have b : Comp P W (boxJet l.a f.2) :=
      sum_univ (fun i => ∑ j, l.a i j • f.2 i j) fun i =>
        sum_univ (fun j => l.a i j • f.2 i j) fun j =>
          (h.fst.entry i j).smul ((g.snd.app i).app j)
    exact (sum_univ (fun i => f.1.2 i k • l.b i) fun i =>
      ((g.fst.snd.app i).app k).smul (h.snd.fst.app i)).add
      ((b.app k).smul mat_one)

end

section
variable {P : Plan}

lemma tx_chart {n : ℕ} {t : Var ℝ} {x : Var (V n)}
    (h : Comp P W t) (g : Comp P W x) : Comp P W (tx t x) := by
  refine pi_fixed ?_
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i => exact g.app i

lemma sp_chart {n : ℕ} {x : Var (V (n+1))}
    (h : Comp P W x) : Comp P W (sp x) :=
  pi_fixed fun i => h.app i.succ

lemma wave2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Coords E] [CoordSpace E] (f : Var (V 4 → E)) (x : Var (V 4))
    (jet : ∀ [Point], Active W → ∀ y : Hy (V 4), ‖y‖ ≺[Budget.level P.stage] 1 →
      JetAt P.poly 3 1 f (x + y))
    (sample : ∀ y : Var (V 4), Comp P W y →
      (∀ [Point], Active W → ‖y‖ ≺[Budget.level P.stage] 1) →
      Comp P W (f (x + y))) :
    Comp P W (j2 f x) := by
  have h (l : List (Fin 4)) (hl : l.length ≤ 2) : Comp P W (pds l f x) :=
    pds_std f (.const l)
      (fun a y d => (jet a y d).of_le (.of_forall (Nat.succ_le_succ hl))) sample
  exact prod (prod (h [] (by simp)) (pi_fixed fun i => h [i] (by simp)))
    (pi_fixed fun i => pi_fixed fun j => h [i, j] (by simp))

end

end Feas.Comp

open Ultra.Budget (level)

namespace Ultra.VWarm
open scoped Ultra.Grow

variable {k : ℕ}

lemma of_limit {E : Hy Type} [∀ [UIdx], NormedAddCommGroup E]
    [∀ [UIdx], NormedSpace ℝ E] [∀ [UIdx], ProperSpace E] {x : Family E}
    (s : Std k (vShape E)) (b : ‖x‖ ≲[level k] 1) :
    VWarm k (fun _ => True) x := by
  obtain ⟨r, sr, _, h⟩ := Budget.bound_level_iff.mp b
  refine (of_compact (P := fun x => x ∈ Metric.closedBall 0 r)
    (s.map₂ sr fun e r => vPTag (fun x : e.ty => x ∈ Metric.closedBall 0 r))
    (.of_forall (fun [_] => isCompact_closedBall (0:E) r)) ?_).mono
    (.of_forall (fun _ _ => trivial))
  simpa only [Metric.mem_closedBall, dist_zero_right, abs_one, mul_one, abs_norm] using h

lemma lower {x : Hy ℝ} (h : VWarm k (fun z => z ≠ 0) x) :
    1 ≲[level k] x := by
  have b := h.limited (f := fun z => z⁻¹) (Std.const (vFTag (fun z : ℝ => z⁻¹)))
    (.of_forall fun _ p => continuousAt_inv₀ p)
  have e : Ev (x ≠ 0) := h.ev (Q := fun z => z ≠ 0) (Std.const (vPTag (fun z : ℝ => z ≠ 0)))
    (.of_forall fun _ p => isOpen_ne.mem_nhds p)
  ugrow [b, e]

end Ultra.VWarm

open CPU

namespace Feas.Comp
open SmoothBranching.Extensions

variable {a : Hy ℕ}

lemma slot_inv [Session] [Frame.SlotExecAPI] {p : Precision} {W : Work}
    {s : Vars (Slot a)} {x : Var (V 3)} (sa : Std ReaderLvl a)
    (h : Comp (plan p) W s) (g : Comp (plan p) W x)
    (warm : ∀ [Point], Active W → VWarm YY Slot.OK s) :
    Comp (plan p) W (s.inv x) := by
  have sy : Std YY a := sa.mono (by decide)
  refine (Frame.comp_slot sa h).inv g (fun b => Budget.Bound.mono ?_ (level_le_sub.trans p.sub_le))
    (fun b => Budget.Bound.mono ?_ (level_le_sub.trans p.sub_le))
  · exact VWarm.lower ((warm b).image (f := Slot.c) (sy.map fun n => vFTag (Slot.c (a := n)))
      (.of_forall fun _ h => ⟨h.c_pos.ne', (Slot.contDiff_c (k := 0)).continuous.continuousAt⟩))
  · exact VWarm.lower ((warm b).image (f := fun s : Slot a => s.A.det)
      (sy.map fun n => vFTag (fun s : Slot n => s.A.det))
      (.of_forall fun _ h => ⟨h.det_ne, (Slot.contDiff_A (k := 0)).continuous.matrix_det.continuousAt⟩))

private theorem cd_path {d : ℕ} {k : WithTop ℕ∞} {y : Shot d × V 4} :
    ContDiffAt ℝ k (fun p : Shot d × V 4 => p.1.path (p.2 0)) y := by
  have h : ContDiffAt ℝ k (fun p : Shot d × V 4 => p.2 0) y :=
    contDiffAt_pi.mp contDiffAt_snd _
  exact (contDiffAt_fst.fst.add (h.smul contDiffAt_fst.snd.fst)).add
    (((h.pow 2).div_const _).smul contDiffAt_fst.snd.snd)

private theorem pull_jet
    {F : Family (Shot a)} {x : Hy (V 3)} {y : Hy (V 4)} (s : Std YY a)
    (warm : VWarm YY (fun z : Shot a => z.1.OK) F)
    (b : ‖x‖ ≲[level YY] 1) (h : ‖y‖ ≺[level YY] 1) :
    let z : Hy (V 4) := tx 0 (F.1.X x) + y
    VWarm YY Slot.OK (F.path (z 0)) ∧ JetAt (level YY) 3 1 (unchart F.path) z := by
  intro z
  have wx : VWarm YY (fun _ => True) x := .of_limit (.const _) b
  have w : VWarm YY (fun p : Shot a × V 4 => (p.1.path (p.2 0)).OK) (F, z) := by
    refine ((warm.prodMk wx).image (f := fun p : Shot a × V 3 =>
        (p.1, tx 0 (p.1.1.X p.2)))
      (s.map fun d => vFTag (fun p : Shot d × V 3 => (p.1, tx 0 (p.1.1.X p.2))))
      ?_).perturb ?_
    · refine .of_forall fun _ e => ⟨?_, ContDiffAt.continuousAt (n := 0)
        (contDiffAt_fst.prodMk (contDiffAt_const.tx (Slot.cd_X contDiffAt_fst.fst contDiffAt_snd)))⟩
      simpa [Shot.path] using e.1
    · simpa [Prod.norm_def, z] using h
  constructor
  · exact w.image (f := fun p : Shot a × V 4 => p.1.path (p.2 0))
      (s.map fun d => vFTag (fun p : Shot d × V 4 => p.1.path (p.2 0)))
      (.of_forall fun _ e => ⟨e, (cd_path (k := 0)).continuousAt⟩)
  · have j := w.vJet (f := fun p : Shot a × V 4 => unchart p.1.path p.2)
      (s.map fun d => vFTag (fun p : Shot d × V 4 => unchart p.1.path p.2))
      (.const 3)
      (.of_forall fun _ e => (contDiffAt_pi.mp contDiffAt_snd 0).tx
        (Slot.cd_inv cd_path contDiffAt_snd.sp e))
    have bz : ‖z‖ ≲[level YY] 1 := Budget.Bound.trans
      (.of_abs_le (.of_forall (fun [_] => by
        rw [abs_norm, abs_norm]; exact norm_snd_le (F, z)))) w.lim
    exact ((VJet.const warm.lim |>.prodMk (JetAt.id bz).vJet).comp_left j (.const _)).jetAt

lemma shot_pull [Session] [SlotExecAPI] {p : Precision} {W : Work}
    {F : Vars (Shot a)} {x : Var (V 3)} (s : Std ReaderLvl a)
    (h : Comp (plan p) W F) (g : Comp (plan p) W x)
    (warm : ∀ [Point], Active W → VWarm YY (fun z : Shot a => z.1.OK) F)
    (b : ∀ [Point], Active W → ‖x‖ ≲[level YY] 1) :
    Comp (plan p) W (F.pull x) := by
  have sy : Std YY a := s.mono (by decide)
  have le : level YY ≤ level (plan p).stage := Budget.level_mono YY_le_TicketLvl
  refine wave2 (unchart F.path) (tx 0 (F.1.X x)) ?_ ?_
  · exact fun e y d => (pull_jet sy (warm e) (b e)
      (fun f => d (f.mono le))).2.mono_budget (level_le_sub.trans p.sub_le)
  · intro y c d
    let z : Var (V 4) := tx 0 (F.1.X x) + y
    have cz : Comp (plan p) W z := (zero.tx_chart ((comp_slot s h.fst).X g)).add c
    have ct := cz.app 0
    have cs : Comp (plan p) W (F.path (z 0)) :=
      (h.fst.add (ct.smul h.snd.fst)).add ((ct.pow 2).div_two.smul h.snd.snd)
    exact ct.tx_chart (slot_inv s cs cz.sp_chart fun e =>
      (pull_jet sy (warm e) (b e) (fun f => d e (f.mono le))).1)

end Feas.Comp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
