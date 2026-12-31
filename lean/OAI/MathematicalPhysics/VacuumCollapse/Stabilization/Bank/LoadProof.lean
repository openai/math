module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank.LoadAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.FiniteOrderConvergence
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank.FoldTimeLemmas
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank

open Stabilization

/-! # Building the east-field extension -/

set_option autoImplicit false

open SmoothBranching SmoothBranching.Extensions
open Stabilization.Branching

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff
open SmoothBranching.Stab Stabilization.Branching.Stab

private lemma pos : 0 < edge := rflip_pos (by norm_num)

private lemma small : edge < 1 / 2 := by norm_num [edge, rflip]

private lemma mem {x : V 4} : x ∈ eastWindow ↔ rad (sp x) ≤ edge :=
  le_radF_iff (by norm_num) (by norm_num)

private lemma deep {x : V 4} : 0 ≤ depth x ↔ x ∈ eastWindow := by
  rw [depth, sub_nonneg, div_le_one pos, mem]

private lemma sample_depth (x : V 4) : sample x (depth x) = x := by
  unfold sample depth
  rw [sub_sub_cancel, mul_div_cancel₀ _ pos.ne']
  by_cases hx : sp x = 0
  · simpa only [hx, smul_zero] using tx_sp x
  rw [div_self (rad_pos_iff.mpr hx).ne', one_smul, tx_sp]

private lemma sample_mem {x : V 4} {t : ℝ} (ht : t ∈ Seeley.touch (depth x)) :
    sample x t ∈ eastWindow := by
  rcases le_or_gt 0 (depth x) with h|h
  · rw [Seeley.touch_nonneg h, mem_singleton_iff] at ht
    rw [ht, sample_depth]
    exact deep.mp h
  · have hr : 0 < rad (sp x) :=
      pos.trans (lt_of_not_ge (fun he => h.not_ge (deep.mpr (mem.mpr he))))
    have ht' := (Seeley.touch_bounds h ht).2.1
    have m : 0 ≤ 1 - t := by linarith
    rw [mem, sample, sp_tx, rad_smul,
      abs_of_nonneg (div_nonneg (mul_nonneg pos.le m) hr.le), div_mul_cancel₀ _ hr.ne']
    exact mul_le_of_le_one_right pos.le (sub_le_self _ (Seeley.nonneg_of_mem ht))

section

variable {E : Type} [AddCommGroup E] [Module ℝ E]

private lemma prolong_mem (f : V 4 → E) {x} (hx : x ∈ eastWindow) : prolong f x = f x := by
  rw [prolong, Seeley.line, ite_eq_left (deep.mpr hx), Function.comp_apply, sample_depth]

private lemma prolong_far (f : V 4 → E) {x : V 4} (hx : 1/4 < ‖sp x‖) : prolong f x = 0 := by
  refine Seeley.extend_far (p := (x,depth x)) (f := fun p => f (sample p.1 p.2)) ?_
  change 1 - rad (sp x) / edge < _
  rw [sub_lt_comm, lt_div_iff₀ pos]
  exact lt_trans (by norm_num [edge, rflip]) (hx.trans_le (norm_le_rad _))

end

private lemma sp_cd {n : ℕ∞ω} : ContDiff ℝ n (sp : V 4 → V 3) :=
  (txCLE 3).symm.contDiff.snd

section

variable [Seeley.Theory] {E X ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter ι} {f : ι → X → V 4 → E} {f₀ : X → V 4 → E} {x : X} {n : ℕ}
  (ht : ∀ y ∈ eastWindow, TendsCAt n l
    (fun i z => f i z.1 z.2) (fun z => f₀ z.1 z.2) (x,y))

include ht

private lemma prolong_plot (y : V 4) :
    TendsCAt n l (fun i z => prolong (f i z.1) z.2)
      (fun z => prolong (f₀ z.1) z.2) (x,y) := by
  by_cases h : sp y = 0
  · have c := continuous_rad.comp (sp_cd (n := n)).continuous
    have hy : rad (sp y) < edge := by rw [h, rad_zero]; exact pos
    have ev : ∀ᶠ z in 𝓝 (x,y), z.2 ∈ eastWindow :=
      (c.comp continuous_snd).continuousAt.eventually (ge_mem_nhds hy) |>.mono fun _ => mem.mpr
    exact (ht y (mem.mpr hy.le)).congr
      ((tendsto_snd.eventually ev).mono fun _ hm => (prolong_mem _ hm).symm)
      (ev.mono fun _ hm => (prolong_mem _ hm).symm)
  have hr := (contDiffAt_rad (k := n) h).comp y sp_cd.contDiffAt
  have d : ContDiffAt ℝ n depth y := contDiffAt_const.sub (hr.div_const _)
  have s (r : ℝ) : ContDiffAt ℝ n (fun p => (p.1.1, sample p.1.2 p.2)) ((x,y),r) := by
    have yy := (contDiffAt_fst (𝕜 := ℝ) (n := n) (p := ((x,y),r))).snd
    have rr := hr.comp ((x,y),r) yy
    have b := ((contDiff_apply ℝ ℝ 0).contDiffAt.comp _ yy).prodMk
      ((((contDiffAt_const (c := edge)).mul ((contDiffAt_const (c := (1:ℝ))).sub contDiffAt_snd)).div
        rr (rad_pos_iff.mpr h).ne').smul (sp_cd.contDiffAt.comp _ yy))
    exact contDiffAt_fst.fst.prodMk ((txCLE 3).contDiff.contDiffAt.comp _ b)
  have ext := Seeley.tendsCAt_extend_nat (z := depth y) fun t hm =>
    (s t).tendsCAt.andThen (ht _ (sample_mem hm))
  exact (contDiffAt_id.prodMk (d.comp (x,y) contDiffAt_snd)).tendsCAt.andThen ext

open SmoothBranching.PDE

private lemma plot (P : ℝ) (y : V 4) :
    TendsCAt n l (fun i z => (load P (f i z.1)).uncurry z.2)
      (fun z => (load P (f₀ z.1)).uncurry z.2) (x,y) := by
  simp only [load, Ground.uncurry_curry, Function.comp_apply]
  by_cases h : ‖sp (reduce4 y)‖ < 1/2
  · obtain ⟨m,e⟩ := exists_reduce4 y
    rw [e] at h
    have c : ContDiffAt ℝ n reduce4 y :=
      (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq (reduce4_eventuallyEq h)
    refine (contDiffAt_fst.prodMk (c.comp (x,y) contDiffAt_snd)).tendsCAt.andThen
      (prolong_plot (f := fun i x => foldTime P (f i x))
        (f₀ := fun x => foldTime P (f₀ x)) ?_ _)
    intro z hz
    exact foldTime_plot P fun t e => ht _ (mem.mpr (by rw [e]; exact mem.mp hz))
  · have c : Continuous (fun t => ‖sp (reduce4 t)‖) := by
      simp only [sp_reduce4]
      exact continuous_norm_reduce.comp (sp_cd (n := n)).continuous
    have ev : ∀ᶠ z in 𝓝 (x,y), 1/4 < ‖sp (reduce4 z.2)‖ :=
      (c.comp continuous_snd).continuousAt.eventually
        (lt_mem_nhds (lt_of_lt_of_le (by norm_num) (not_lt.mp h)))
    exact (contDiffAt_const (c := (0:E))).tendsCAt.congr
      ((tendsto_snd.eventually ev).mono fun _ h => (prolong_far _ h).symm)
      (ev.mono fun _ h => (prolong_far _ h).symm)

end

open SmoothBranching.PDE

private lemma prolong_periodic {E : Type} [AddCommGroup E] [Module ℝ E] {P : ℝ}
    {f : V 4 → E} (hf : Function.Periodic f (tx P 0)) (t) (x : V 3) :
    prolong f (reduce4 (tx (t+P) x)) = prolong f (reduce4 (tx t x)) := by
  simp only [reduce4, prolong, depth, tx_zero, sp_tx]
  apply Seeley.line_congr
  intro z _
  simp only [Function.comp_apply, sample, tx_zero, sp_tx]
  have e (v : V 3) : tx (t+P) v = tx t v + tx P 0 := by
    funext i; cases i using Fin.cases <;> simp
  rw [e, hf]

public theorem makeLoadAPI [Seeley.Theory] : LoadAPI where
  load_per P f t _ x n := by
    change prolong _ (reduce4 (tx t (x + latt n))) = prolong _ (reduce4 (tx t _))
    rw [tx_add_latt, reduce4_add_latt4]
  load_periodic hp f t := funext (prolong_periodic (periodic_foldTime hp f) t)
  load_congr {_} _ _ P {_ _} h := by
    funext t x
    apply Seeley.line_congr
    intro z hz
    exact foldTime_congr _ fun y e => h (mem.mpr (by rw [e]; exact mem.mp (sample_mem hz)))
  load_agree hf x hx := by
    have r := (norm_le_rad _).trans_lt ((mem.mp hx).trans_lt small)
    rw [load, Ground.uncurry_curry, foldTime_eq hf, Function.comp_apply,
      reduce4_eq r, prolong_mem _ hx]
  load_indep hp hq := by rw [load, load, foldTime_eq hp, foldTime_eq hq]
  load_add P f g := by
    funext t x
    rw [load, map_add]
    let y := reduce4 (tx t x)
    exact Seeley.extend_add (fun z => foldTime P f (sample z.1 z.2))
      (fun z => foldTime P g (sample z.1 z.2)) (y,depth y)
  load_smul P c f := by
    funext t x
    rw [load, map_smul]
    let y := reduce4 (tx t x)
    exact Seeley.extend_map (c • LinearMap.id) (fun z => foldTime P f (sample z.1 z.2)) (y,depth y)
  load_plot _ ht := plot ht _
  load_tends {E} _ _ {ι l f f₀ n P} _ ht y _ :=
    (contDiffAt_const.prodMk contDiffAt_id).tendsCAt.andThen
      (plot (x := (0:ℝ)) (f := fun i _ => f i) (f₀ := fun _ => f₀)
        (fun z hz => contDiffAt_snd.tendsCAt.andThen (ht z hz)) P y)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Bank.makeLoadAPI

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank
