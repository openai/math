module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.PlateKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Panel
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenLaunch

-- to unpack

/-!
# Calibrating the slots of a screen

From the one-mode analysis `PlateKit`, calibrate **actual** emission
to all orders.

* Construction: `Palette` (Canvas, calibration step, final branch, ...).
* Here: `Wide.contraction`, `Wide.raw_calib` make the calibration work
  robustly on the whole target family; then `branch_priced` for symbol
  estimates, `Ready.nominal` for targeting.
* See also `Response` for first-variation behavior including the
  sharp and sensing tests, `Broadcast` for assembled programs and waves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

noncomputable section

open scoped BdRewrite Dominance Est EvRW Price

open Ep (K l)
open Packet PS
open scoped Matrix Matrix.Norms.Elementwise
open scoped Accelerate EstAuto MatrixEst

variable {c : Tint} {p : ℋ (Canvas c)} {m : PlotKind}

/-! ## Summation over slots -/

theorem mem_zero (a : Aim) : 0 ∈ a.slots := by
  unfold Aim.slots
  split <;> simp

theorem mem_one (a : Aim) : 1 ∈ a.slots := by
  unfold Aim.slots
  split <;> simp

theorem mem_castSucc (a : Aim) (j : Fin 2) : j.castSucc ∈ a.slots := by
  fin_cases j
  · exact mem_zero _
  · exact mem_one _

section
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] {s : ℋ (Finset ι)}

public theorem bd_slots {a : ℝ} {f : ℋ (ι → E)}
    (h : ∀ j, Ev (j ∈ s) → K.Bd a (f j)) :
    K.Bd a (∑ j ∈ s, f j) := by
  obtain ⟨_, he⟩ := Ev.exists_const s
  evrw [he] at h
  evrw [he]
  exact .sum _ fun j hj => h j (.all hj)

public theorem negl_slots {f : ℋ (ι → E)} (h : ∀ j, Ev (j ∈ s) → K.Negl (f j)) :
    K.Negl (∑ j ∈ s, f j) :=
  fun a => bd_slots fun j hj => h j hj a

variable [NormedSpace ℝ E]

public theorem plot_slots {f : ℋ (ι → ℝ → E)} (h : ∀ j, Ev (j ∈ s) → K.Plot m (f j)) :
    K.Plot m (fun t => ∑ j ∈ s, f j t) := by
  obtain ⟨_, he⟩ := Ev.exists_const s
  evrw [he] at h
  evrw [he]
  exact .sum _ fun j hj => h j (.all hj)

public theorem sym_slots {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axes X κ]
    {d a : ℝ} {x : ℋ X} {f : ℋ (ι → X → E)}
    (h : ∀ j, Ev (j ∈ s) → K.Sym d a (f j) x) :
    K.Sym d a (fun y => ∑ j ∈ s, f j y) x := by
  obtain ⟨_, he⟩ := Ev.exists_const s
  evrw [he] at h
  evrw [he]
  exact Gauge.Sym.sum _ fun j hj => h j (.all hj)

end

public theorem phys_sum {ι : Type} (s : Finset ι) (f : ι → BIndex → ℂ) :
    physical (∑ j ∈ s, f j) = ∑ j ∈ s, physical (f j) := by
  ext
  simp only [physical, Finset.sum_apply]

theorem phys_negl {u v : ℋ (BIndex → ℂ)} (h : K.Negl (u-v)) :
    K.Negl (physical u - physical v) :=
  fun a => .pi fun j => (h a).coord (.y j)

/-! ## Unit payloads -/

theorem pad_castSucc (b : Duo) (j : Fin 2) (x : X 3) :
    pad b j.castSucc x = b x j :=
  Fin.snoc_castSucc _ _ _

public theorem pad_last (b : Duo) (x : X 3) : pad b (Fin.last 2) x = 1 :=
  Fin.snoc_last _ _

variable {b b' : ℋ Duo} [Epoch]

theorem UnitInk.pad_unit (hb : UnitInk c b) (j : ℋ (Fin 3)) :
    UnitInk c (pad b j) := by
  intro x
  obtain ⟨j, hj⟩ := Ev.exists_const j
  evrw [hj]
  cases j using Fin.lastCases with
  | last =>
    change K.Sym _ _ (fun y => pad b (Fin.last 2) y) _
    simp only [pad_last]
    est
  | cast j =>
    change K.Sym _ _ (fun y => pad b j.castSucc y) _
    simp only [pad_castSucc]
    est [hb x]

theorem InkPath.pad_path {b : ℋ (ℝ → Duo)} (hb : InkPath c m b) (j : ℋ (Fin 3)) :
    InkPath c m (fun t => pad (b t) j) where
  unit t ht := (hb.unit _ ht).pad_unit _
  plot x := by
    obtain ⟨j, hj⟩ := Ev.exists_const j
    evrw [hj]
    cases j using Fin.lastCases with
    | last =>
      simp only [pad_last]
      est
    | cast j =>
      simp only [pad_castSucc]
      est [hb.plot x]

/-- Upgrade size knowing the cap already, by the plot test. -/
theorem unit_ink {a : ℝ}
    (h : ∀ y : ℋ (X 3), K.Sym c.h a b y)
    (h' : ∀ y : ℋ (X 3), K.Bd 0 (b y)) :
    UnitInk c b :=
  fun _ => K.sym_of_plot (fun y _ => h y) (fun y _ => h' y)
    (fun _ _ _ => K.plot_shift (fun y _ => h y))

/-- Given two payloads close at value level, join by a line extrapolated to
the unit scale. Its direction is normalized by a power; to keep it in the
disk, renew its size *with cap*. -/
theorem UnitInk.path (hb : UnitInk c b) (hb' : UnitInk c b')
    {a : ℝ} (h : ∀ x : ℋ (X 3), K.Bd a (b x - b' x)) :
    ∃ B : ℋ (ℝ → Duo), InkPath c .arc B ∧ Ev (B 0 = b') ∧ Ev (B (K.val ^ a) = b) := by
  let D : ℋ Duo := (K.val ^ a)⁻¹ • (b - b')
  have hd : UnitInk c D := by
    refine unit_ink (a := -a) (fun y => ?_) (fun y => ?_)
    · change K.Sym _ _ (fun x => (K.val ^ a)⁻¹ • (b x - b' x)) _
      est [hb y, hb' y]
    · change K.Bd _ ((K.val ^ a)⁻¹ • (b y - b' y))
      est
  refine ⟨fun t => b' + t • D, ⟨?_, ?_⟩, Ev.all (by intro; simp only [zero_smul, add_zero]), ?_⟩
  · intro t ht x
    change K.Sym _ _ (fun x => b' x + t • D x) x
    est [hb' x, hd x, ht.bd]
  · intro x
    change K.Plot _ (fun t => b' x + t • D x)
    est [(hb' x).kval, (hd x).kval]
  · refine Ev.all ?_
    intro
    dsimp only [D]
    rw [smul_inv_smul₀ (Real.rpow_pos_of_pos K.pos a).ne', add_sub_cancel]

/-! ## Principal matrix -/

omit [Epoch] in
public theorem target_bd (p : ℋ (Canvas c)) (r : ℋ (Fin 2)) :
    K.Bd 0 (p.target.col r) := by
  obtain ⟨_, hr⟩ := Ev.exists_const r
  obtain ⟨_, ht⟩ := Ev.exists_const p.aim.trip
  unfold Canvas.target
  evrw [hr, ht]
  est

/-- Leading contribution of the fixed third payload. -/
def Canvas.last [Cur] (p : Canvas c) : Pair :=
  if p.aim.trip then (p.seat 2).M else 0

theorem mix [Cur] (p : Canvas c) (b : Duo) (x : X 3) :
    ∑ j ∈ p.aim.slots, pad b j x • (p.seat j).M = p.mixer *ᵥ b x + p.last := by
  have h : p.mixer *ᵥ b x =
      pad b 0 x • (p.seat 0).M + pad b 1 x • (p.seat 1).M := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Canvas.mixer, Matrix.of_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show pad b 0 x = b x 0 from pad_castSucc b 0 x,
      show pad b 1 x = b x 1 from pad_castSucc b 1 x]
    rw [mul_comm _ (b x 0), mul_comm _ (b x 1)]
    rfl
  rw [h]
  unfold Aim.slots Canvas.last
  split
  · rw [Fin.sum_univ_three, show pad b 2 x = 1 from pad_last .., one_smul]
  · simp

/-- Gain used to prescribe the convergence rate. -/
@[price_unfold, expose] public def gain : ℝ := 0.05 * l

public theorem gain_pos : 0 < gain :=
  mul_pos (by norm_num) (Epoch.tiny_pos _)

section
variable [PlateKit]

namespace Ready

variable (hp : Ready p)
include hp

theorem mixer_bd : K.Bd 0 p.mixer := by
  unfold Canvas.mixer
  have h (j : Fin 2) := PlateKit.column (hp.seat (.all (mem_castSucc _ j)))
  est

theorem mixer_det : K.Mag 0 p.mixer.det := by
  simp only [Matrix.det_fin_two]
  exact PlateKit.det hp (.all (mem_zero _)) (.all (mem_one _)) (by decide)

theorem mixer_inv : K.Bd 0 p.mixer⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  have entry (i j : Fin 2) : K.Bd 0 (p.mixer i j) := (hp.mixer_bd.el_at _).coord _
  est [hp.mixer_det.lo]

end Ready

/-! ## Combined output -/

variable {k : ℋ (X 3)}
variable {v : ℋ Low} {x : ℋ (X 3)} {κ : ℋ (ℝ → X 3)}

theorem ModePrice.good {d : ℝ} (hv : ModePrice c @v d) : Low.Good v := by
  cases hv with
  | nominal => exact PlateKit.scene_good c
  | general hv => exact hv

theorem Wide.combine_sym (hk : Wide p k) (hb : UnitInk c b)
    {d : ℝ} (hv : ModePrice c v d) (i : ℋ ℤ) (hx : Here x) :
    K.Sym c.h d (p.combine k b v i) x := by
  unfold Canvas.combine
  refine sym_slots fun j hj => ?_
  exact (PlateKit.mode (hk.seat hj) hk (hb.pad_unit _)).sym hv i hx

theorem Tune.combine_plot (hk : Tune p m κ) {b : ℋ (ℝ → Duo)} (hb : InkPath c m b)
    (hv : Low.Good v) (i : ℋ ℤ) (hx : Here x) :
    K.Plot m (fun t => p.combine (κ t) (b t) v i x) := by
  unfold Canvas.combine
  refine plot_slots fun j hj => ?_
  exact PlateKit.tune (hk.base.seat hj) hk (hb.pad_path _) hv i hx

theorem Wide.principal (hk : Wide p k) (hb : UnitInk c b)
    (i : ℋ ℤ) (hx : Near p x) :
    K.Bd (-gain) (physical (p.combine k b (scene c) i x) -
      (p.mixer *ᵥ b x + p.last)) := by
  simp only [Canvas.combine, phys_sum, ← mix, ← Finset.sum_sub_distrib]
  exact bd_slots fun j hj =>
    ((PlateKit.mode (hk.seat hj) hk (hb.pad_unit _)).principal i hx).mono (by price only [gain_pos])

/-! ## Picard estimates -/

omit [Epoch] [PlateKit] in
set_option backward.isDefEq.respectTransparency.types false in
theorem sym_mulVec {A : ℋ (Matrix (Fin 2) (Fin 2) ℂ)} {d a : ℝ}
    (hA : K.Bd 0 A) (hb : K.Sym d a b x) :
    K.Sym d a (fun y => A *ᵥ b y) x := by
  change K.Sym d a (fun y i => ∑ j, A i j * b y j) x
  est [show ∀ i j, K.Bd 0 (A i j) from fun i j => (hA.el_at _).coord _]

omit [Epoch] [PlateKit] in
theorem plot_mulVec {A : ℋ (Matrix (Fin 2) (Fin 2) ℂ)} {f : ℋ (ℝ → Pair)}
    (hA : K.Bd 0 A) (hf : K.Plot m f) :
    K.Plot m (fun t => A *ᵥ f t) := by
  change K.Plot m (fun t i => ∑ j, A i j * f t j)
  est [show ∀ i j, K.Bd 0 (A i j) from fun i j => (hA.el_at _).coord _]

/-- Principal proxy for the updated payload. Crucially independent
of the current payload. -/
def Canvas.proxy [Cur] (p : Canvas c) (r : Fin 2) (x : X 3) : Pair :=
  mask c.h p.aim.z x • (p.mixer⁻¹ *ᵥ (p.target.col r - p.last))

omit [Epoch] [PlateKit] in
theorem rearrange (a b c d : Pair) :
    d - (a - b) - (d - c) = -(a - (b + c)) := by abel

theorem Wide.proxy (hk : Wide p k) (hb : UnitInk c b)
    (r : ℋ (Fin 2)) (x : ℋ (X 3)) :
    K.Bd (-gain) (p.step k r b x - p.proxy r x) := by
  unfold Canvas.step Canvas.proxy
  by_cases hx : Near p x
  · simp only [← smul_sub, ← Matrix.mulVec_sub, rearrange]
    est [(mask_cap c.h p.aim.z x).kval, hk.mixer_inv, hk.principal hb 0 hx]
  · evrw [mask_zero hx]
    simp only [zero_smul, sub_self]
    exact .zero

variable [Ladder] [Ep.PrismWindow]

theorem Wide.step_unit (hk : Wide p k) (hb : UnitInk c b) (r : ℋ (Fin 2)) :
    UnitInk c (p.step k r b) := by
  intro x
  unfold Canvas.step
  by_cases hx : Near p x
  · refine ((mask_cap c.h p.aim.z x).ksmul (sym_mulVec (a := 0) hk.mixer_inv ?_)).kmono
      (zero_add _).le
    unfold physical
    est [hk.combine_sym hb .nominal 0 (hx.here hk.toReady),
      Gauge.Sym.kconst (d := c.h) (x := x) (target_bd p r), sym_mulVec hk.mixer_bd (hb x)]
  · have hz : K.Sym c.h 0 (fun _ => (0 : Pair)) x := by est
    apply hz.congr
    evt [mask_germ hx] with h
    filter_upwards [h] with y hy
    rw [hy, zero_smul]

theorem Tune.step (hk : Tune p m κ) {b : ℋ (ℝ → Duo)} (hb : InkPath c m b)
    (r : ℋ (Fin 2)) :
    InkPath c m (fun t => p.step (κ t) r (b t)) where
  unit t ht := (hk.wide _ ht).step_unit (hb.unit _ ht) r
  plot x := by
    unfold Canvas.step
    by_cases hx : Near p x
    · refine (Scale.Plot.const_bd (mask_cap c.h p.aim.z x).kval).smul
        (plot_mulVec hk.base.mixer_inv ?_)
      unfold physical
      est [hk.combine_plot hb (PlateKit.scene_good c) 0 (hx.here hk.base.toReady),
        target_bd p r, plot_mulVec hk.base.mixer_bd (hb.plot x)]
    · evrw [mask_zero hx]
      simp only [zero_smul]
      est

/-- The gain for differences: the update has small oscillation on each
payload arc (comparison with the zero-order proxy), so it is Lipschitz
in powers with small constant. -/
theorem Wide.contraction (hk : Wide p k) (r : ℋ (Fin 2))
    (hb : UnitInk c b) (hb' : UnitInk c b')
    {a : ℝ} (ha : a ≤ 0) (h : ∀ x : ℋ (X 3), K.Bd a (b x - b' x)) (x : ℋ (X 3)) :
    K.Bd (a - gain) (p.step k r b x - p.step k r b' x) := by
  obtain ⟨B, hB, h₀, h₁⟩ := hb.path hb' h
  have proxy : K.Bd 0 (p.proxy r x) := by
    exact ((hk.step_unit hb r x).kval.sub ((hk.proxy hb r x).mono (by price))).congr
      (.all (sub_sub_cancel ..))
  have plot : K.Plot .arc (fun t => p.step k r (B t) x - p.proxy r x) :=
    ((hk.tune.step hB r).plot x).sub (.const_bd proxy)
  have bd : K.Bd a (K.val ^ a) := by est
  have lip := plot.lip (a := a) (s := K.val ^ a) (t := 0)
    (fun _ ht => hk.proxy (hB.unit _ ht) r x) (bd.mono ha)
    Scale.Bd.zero (by simpa only [sub_zero])
  simp only [sub_sub_sub_cancel_right] at lip
  evrw [h₀, h₁] at lip
  exact lip.mono (by price)

/-! ## Iteration in powers -/

omit [PlateKit] [Ladder] [Ep.PrismWindow] in
theorem Canvas.stage_succ [Cur] (p : Canvas c) (k : X 3) (r : Fin 2) (n : ℕ) :
    p.stage k r (n+1) = p.step k r (p.stage k r n) :=
  Function.iterate_succ_apply' _ _ _

omit [PlateKit] [Ladder] [Ep.PrismWindow] in
theorem fast (a : ℝ) : ∃ n : ℕ, 0 - gain * n ≤ a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a / gain)
  exact ⟨n, by linarith only [(div_lt_iff₀' gain_pos).mp hn]⟩

theorem Tune.stage (hk : Tune p m κ) (r : ℋ (Fin 2)) (n : ℕ) :
    InkPath c m (fun t => p.stage (κ t) r n) := by
  induction n with
  | zero =>
    change InkPath c m (fun _ => fun _ => (0 : Pair))
    exact ⟨fun _ _ _ => by est, fun _ => by est⟩
  | succ n ih =>
    simp only [Canvas.stage_succ]
    exact hk.step ih r

namespace Wide

variable (h : Wide p k) (r : ℋ (Fin 2))
include h

theorem stage_unit (n : ℕ) : UnitInk c (p.stage k r n) :=
  (h.tune.stage r n).unit _ .one

theorem stage_close (n : ℕ) (x : ℋ (X 3)) :
    K.Bd (0 - gain * n) (p.stage k r (n+1) x - p.stage k r n x) := by
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero, mul_zero, sub_self]
    exact (h.stage_unit r _ x).kval.sub (h.stage_unit r _ x).kval
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← sub_sub]
    simpa only [Canvas.stage_succ] using h.contraction r
      (h.stage_unit r (n+1)) (h.stage_unit r n) (by price) ih x

theorem rate (n : ℕ) (x : ℋ (X 3)) :
    K.Bd (0 - gain * n) (p.limit k r x - p.stage k r n x) :=
  K.iterLim_linear (f := fun j => p.stage k r j x) (d := gain)
    0 (by price) (fun n => h.stage_close r n x) n

/-- Recon preserves the cap carried by the finite stages. -/
theorem recon (x : ℋ (X 3)) :
    K.Sym c.h 0 (p.fixed k r) x ∧
      K.Negl (p.fixed k r x - p.limit k r x) := by
  have hd : c.h < 10000 := by price only [gaps c]
  apply K.recon_of_approx hd hd
  intro a
  obtain ⟨n, hn⟩ := fast a
  exact ⟨_, fun y _ => ⟨h.stage_unit r n y, (h.rate r n y).mono hn⟩⟩

theorem fixed_unit : UnitInk c (p.fixed k r) :=
  fun x => (h.recon r x).1

theorem fixed_rate (n : ℕ) (x : ℋ (X 3)) :
    K.Bd (0 - gain * n) (p.fixed k r x - p.stage k r n x) :=
  (((h.recon r x).2 _).add (h.rate r n x)).congr (Ev.all (sub_add_sub_cancel _ _ _))

theorem fixed_eq (x : ℋ (X 3)) :
    K.Negl (p.fixed k r x - p.step k r (p.fixed k r) x) := by
  intro a
  obtain ⟨n, hn⟩ := fast a
  have h₁ := h.fixed_rate r (n + 1) x
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← sub_sub] at h₁
  have h₂ := h.contraction r (h.fixed_unit r) (h.stage_unit r n) (by price) (h.fixed_rate r n) x
  simp only [Canvas.stage_succ] at h₁
  exact ((h₁.sub h₂).mono (by price)).congr (Ev.all (sub_sub_sub_cancel_right _ _ _))

end Wide

/-- Plot preservation for calibration payloads: approximate by finite stages. -/
theorem Tune.fixed (hk : Tune p m κ) (r : ℋ (Fin 2)) :
    InkPath c m (fun t => p.fixed (κ t) r) where
  unit _ ht := (hk.wide _ ht).fixed_unit r
  plot x := by
    apply Scale.Plot.of_approx
    intro a
    obtain ⟨n, hn⟩ := fast a
    refine ⟨_, (hk.stage r n).plot x, fun t ht => ?_⟩
    exact ((hk.wide _ ht).fixed_rate r n x).mono hn

public theorem payload_unit {q : ℋ (Seat c)} (hk : Wide q.page k) (r : ℋ (Fin 2)) :
    UnitInk c (q.payload k r) :=
  (hk.fixed_unit r).pad_unit _

/-! ## Calibration -/

omit [Epoch] [PlateKit] [Ladder] [Ep.PrismWindow] in
theorem calibration_alg (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M.det ≠ 0)
    (y t b : Pair) : y - t = M *ᵥ (b - M⁻¹ *ᵥ (t - (y - M *ᵥ b))) := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec]
  abel

/-- Calibration works at epoch zero: on the plateau the fixed point relation
boils down to the desired column identity. -/
theorem Wide.raw_calib (hk : Wide p k) (r : ℋ (Fin 2)) (hx : Plateau p x) :
    K.Negl (physical (p.raw (scene c) 0 r (x, k)) - p.target.col r) := by
  have hfb := hk.fixed_eq r x
  unfold Canvas.step at hfb
  evrw [mask_one hx] at hfb
  simp only [one_smul] at hfb
  intro a
  refine ((hk.mixer_bd.el_mulVec (hfb a)).mono (zero_add _).le).congr ?_
  evt [hk.mixer_det.lo.ne_zero] with h
  exact (calibration_alg _ h _ _ _).symm

/-! ## Symbol reconstruction: plot criterion -/

theorem Wide.raw_sym (hk : Wide p k) {d : ℝ} (hv : ModePrice c v d)
    (i : ℋ ℤ) (r : ℋ (Fin 2)) (hx : Here x) :
    K.Sym c.h d (fun y => p.raw v i r (y, k)) x :=
  hk.combine_sym (hk.fixed_unit r) hv i hx

theorem Tune.raw_plot (hk : Tune p m κ) (hv : Low.Good v)
    (i : ℋ ℤ) (r : ℋ (Fin 2)) (hx : Here x) :
    K.Plot m (fun t => p.raw v i r (x, κ t)) :=
  hk.combine_plot (hk.fixed r) hv i hx

variable {z : ℋ Z3}

theorem Region.raw_arc (hz : Region p z) {d : ℝ} (hv : ModePrice c v d)
    (i : ℋ ℤ) (r : ℋ (Fin 2)) {u : ℋ Z3} (hu : K.FineBox c.cap u) :
    K.Plot .arc (fun t => p.raw v i r (z + t • u)) := by
  have hk := hz.2.tune_shift (box_snd hu)
  have hu₁ := box_fst hu
  refine plot_eval (fun t x => p.raw v i r (x, z.2 + t • u.2)) z.1
    (z := fun t => z.1 + t • u.1) ?_ ?_
    (fun t ht y hy => (hk.wide _ ht).raw_sym hv i r (hz.here.shift_fine hy))
    (fun y hy => hk.raw_plot hv.good i r (hz.here.shift_fine hy))
  · exact (Scale.Plot.const_bd hz.here).add ((K.plot_id _).smul (.const_bd hu₁.bd))
  · intro t ht
    simpa only [add_sub_cancel_left] using hu₁.smul ht.bd

end

/-! ## Symbol reconstruction: tools -/

variable {z : ℋ Z3}

section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Epoch] in
public theorem bd_cols {a : ℝ} {A : ℋ (Matrix ι κ ℂ)}
    (h : ∀ j, K.Bd a (A.col j)) : K.Bd a A :=
  show K.Bd a (fun i j => A i j) from
    .pi (fun i => .pi fun j => (h j).coord i)

omit [Epoch] in
public theorem negl_cols {A : ℋ (Matrix ι κ ℂ)}
    (h : ∀ j, K.Negl (A.col j)) : K.Negl A :=
  fun a => bd_cols fun j => h j a

theorem asym_cols {a : ℝ} {A : ℋ (Z3 → Matrix ι κ ℂ)}
    (h : ∀ j, K.ASym c.cap a (fun y => (A y).col j) z) :
    K.ASym c.cap a A z := by
  change K.ASym _ _ (fun y i j => (A y).col j i) _
  est

omit [Epoch] in
theorem plot_cols {A : ℋ (ℝ → Matrix ι κ ℂ)}
    (h : ∀ j, K.Plot m (fun t => (A t).col j)) :
    K.Plot m A := by
  change K.Plot m (fun t i j => (A t).col j i)
  est

end

/-- Tighten a rough symbol bound using a better value bound. -/
public theorem renew_cap [Ladder] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a a' : ℝ} {f : ℋ (Z3 → F)}
    (h : ∀ y : ℋ Z3, K.FineBox c.cap (y - z) → K.ASym c.cap a f y)
    (h' : ∀ y : ℋ Z3, K.FineBox c.cap (y - z) → K.Bd a' (f y)) :
    K.ASym c.cap a' f z :=
  K.asym_of_plot (d₀ := 10000)
    (fun y hy => (h y hy).cost (fun i => by dominance only [cap_small c i]))
    h' fun _ _ hy hv => K.plot_shift_box
      (fun _ h₁ => h _ (by simpa only [sub_add_sub_cancel] using h₁.add hy)) hv

public theorem Pane.radial [Ladder] [Ep.PrismWindow]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℝ} {f : ℋ (Z3 → F)}
    (hf : Pane p a f) (hp : Ready p)
    (hz : ∀ t : ℋ ℝ, K.PlotDom .laur t → Aim.Zone p.aim c (z.1, t • z.2)) :
    K.Plot .laur (fun t => f (z.1, t • z.2)) :=
  hf.plot (tune_radial (fun t ht => (hp.zone (hz t ht)).2)) (hp.zone (hz 1 .one)).here

open Ep (RefTime tplDrive)

/-! ## Unpacking the implementation -/

namespace Ready

theorem unpack [Cur] (p : Canvas c) (h : p.aim.tint = c) :
    p.aim.branch = p.branch ∧ p.aim.disp = p.disp ∧
    p.aim.spot = (fun s j => (p.seat j).spot s) := by
  cases p
  dsimp only at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

variable (hp : Ready p)
include hp

theorem branch_eq : Ev (p.aim.branch = p.branch) :=
  hp.tint.mono fun h => (unpack _ h).1

public theorem disp_eq : Ev (p.aim.disp = p.disp) :=
  hp.tint.mono fun h => (unpack _ h).2.1

public theorem spot_eq : Ev (p.aim.spot = fun s j => (p.seat j).spot s) :=
  hp.tint.mono fun h => (unpack _ h).2.2

end Ready

variable [Ladder] [Ep.PrismWindow] [PlateKit]

/-! ## Estimates for the branch -/

variable {v : ℋ Low}

public theorem Seated.payload_mode {q : ℋ (Seat c)} (hq : Seated q)
    {k : ℋ (X 3)} (hk : Wide q.page k) (r : ℋ (Fin 2)) :
    Mode q k (q.payload k r) :=
  PlateKit.mode hq hk (payload_unit hk r)

public theorem Wide.mode {k : ℋ (X 3)} (hk : Wide p k) {j : ℋ (Fin 3)} (hj : Ev (j ∈ p.aim.slots))
    (r : ℋ (Fin 2)) :
    Mode (p.seat j) k ((p.seat j).payload k r) :=
  (hk.seat hj).payload_mode hk r

/-- The branch is a good slice symbol; value comparison with raw columns. -/
public structure BranchEst (p : ℋ (Canvas c)) (v : ℋ Low) (i : ℋ ℤ) (d : ℝ) : Prop where
  pane : Pane p d (p.aim.branch v i)
  raw {z : ℋ Z3} (hz : Region p z) (r : ℋ (Fin 2)) :
    K.Negl ((p.aim.branch v i z).col r - p.raw v i r z)

/-- Smooth the combined raw symbol jointly: the value bound is immediate from
`Wide.raw_sym`, but we also need the plot test for **joint** variation (`Region.raw_arc`,
from spatial cap combined with frequency plots). The smoothed symbol still
preserves frequency plots by negligible value change. -/
public theorem branch_priced (p : ℋ (Canvas c)) {d : ℝ} (hv : ModePrice c v d) (i : ℋ ℤ) :
    BranchEst p v i d := by
  have recon {z : ℋ Z3} (hz : Region p z) (r : ℋ (Fin 2)) :
      K.ASym c.cap d (fun y => (p.aim.branch v i y).col r) z ∧
      K.Negl ((p.aim.branch v i z).col r - p.raw v i r z) := by
    evrw [hz.2.branch_eq]
    refine K.recon_of_plot_box (f := p.raw v i r) (cap_small c) ?_
      (fun _ _ hy => (hz.shift hy).raw_arc hv i r)
    intro y hy
    have g := hz.shift hy
    exact (g.2.raw_sym hv i r g.here).kval
  refine ⟨⟨fun hz => asym_cols fun r => (recon hz r).1, ?_⟩, fun hz r => (recon hz r).2⟩
  intro _ κ hk x hx
  refine plot_cols fun r => (hk.raw_plot hv.good i r hx).congr_negl fun t ht => ?_
  exact (recon (z := (x, κ t)) ⟨hx, hk.wide t ht⟩ r).2.symm

public theorem branch_est (p : ℋ (Canvas c)) (hv : Low.Good v) (i : ℋ ℤ) :
    BranchEst p v i 1060 := by
  by_cases h : c = .act
  · have g := branch_priced p (.general hv 1000 le_rfl (.inl ⟨h, hv.drive⟩)) i
    norm_num at g
    exact g
  · have g := branch_priced p (.general hv 0 (by norm_num) (.inr ⟨h, rfl⟩)) i
    exact ⟨g.pane.mono (by norm_num), g.raw⟩

namespace Region

variable (hz : Region p z)
include hz

public theorem branch_plot {v : ℋ (ℝ → Low)}
    (hv : ∀ t : ℋ ℝ, K.Bd 0 t → Low.Good (v t))
    (plot : Low.Plots .arc v) (i : ℋ ℤ) :
    K.Plot .arc (fun t => p.aim.branch (v t) i z) := by
  refine plot_cols fun r => ?_
  suffices h : K.Plot .arc (fun t => p.raw (v t) i r z) from
    h.congr_negl fun t ht => ((branch_est p (hv t ht) i).raw hz r).symm
  unfold Canvas.raw Canvas.combine
  refine plot_slots fun j hj => ?_
  exact ((hz.2.mode hj r).plot hv plot i).2 _ hz.here

theorem raw_sync {v v' : ℋ Low} (hv : Low.Good v) (hv' : Low.Good v')
    {τ : RefTime} (lf : τ.Agrees Ep.lfView v.lf v'.lf)
    (drive : c = .act → LowDrive.Sync τ v.drive v'.drive)
    {i : ℋ ℤ} (hi : τ.has (Ep.mark i)) (r : ℋ (Fin 2)) :
    K.Negl (p.raw v i r z - p.raw v' (i + τ.epochs) r z) := by
  simp only [Canvas.raw, Canvas.combine, ← Finset.sum_sub_distrib]
  refine negl_slots fun j hj => ?_
  exact ((hz.2.mode hj r).sync hv hv' lf drive hi).2 _ hz.here

public theorem sync {v v' : ℋ Low} (hv : Low.Good v) (hv' : Low.Good v')
    {τ : RefTime} (lf : τ.Agrees Ep.lfView v.lf v'.lf)
    (drive : c = .act → LowDrive.Sync τ v.drive v'.drive)
    {i : ℋ ℤ} (hi : τ.has (Ep.mark i)) :
    K.Negl (p.aim.branch v i z - p.aim.branch v' (i + τ.epochs) z) :=
  negl_cols fun r => ((branch_est p hv i).raw hz r).trans <|
    (hz.raw_sync hv hv' lf drive hi r).trans ((branch_est p hv' _).raw hz r).symm

end Region

/-! ## Hitting the target -/

/-- Calibration works at any epoch: use sync of raw columns. -/
public theorem Plateau.raw_calib {x k : ℋ (X 3)} (hx : Plateau p x) (hk : Wide p k)
    (i : ℋ ℤ) (r : ℋ (Fin 2)) :
    K.Negl (physical (p.raw (scene c) i r (x, k)) - p.target.col r) := by
  have hz : Region p (x, k) := hk.region hx.near
  refine Scale.Negl.trans (phys_negl ?_) (hk.raw_calib r hx)
  have hv := PlateKit.scene_good c
  have hi : RefTime.has ⟨false, i⟩ (Ep.mark 0) := fun h => by cases h
  have he := hz.raw_sync hv hv (fun _ _ _ => Scale.Negl.refl) (by
    intro hc j _ n _
    subst c
    exact fun _ => Scale.Negl.refl) hi r
  simpa only [zero_add] using he.symm

/-- Contribution of one seat to the reconstructed slice symbol. -/
@[expose] public def Seat.piece [Cur] (q : Seat c) (v : Low) (i : ℤ)
    (r : Fin 2) (z : Z3) : BIndex → ℂ :=
  q.out z.2 (q.payload z.2 r) v i z.1

/-- For any choice of output rows, expand a branch column by seats. -/
public theorem Region.by_seat (hz : Region p z) {ι : Type} [Fintype ι] (rows : ι → BIndex)
    (hv : Low.Good v) (i : ℋ ℤ) (r : ℋ (Fin 2)) :
    K.Negl (((p.aim.branch v i z).submatrix rows id).col r -
      ∑ j ∈ p.aim.slots, (p.seat j).piece v i r z ∘ rows) := by
  intro a
  refine Scale.Bd.pi fun l => ?_
  have h := ((branch_est p hv i).raw hz r a).coord (rows l)
  simp only [Pi.sub_apply, Canvas.raw, Canvas.combine, Finset.sum_apply] at h ⊢
  exact h

public theorem Ready.nominal (hp : Ready p) (i : ℋ ℤ) : Aim.Nominal p.aim c (scene c) i where
  physical hz := by
    obtain ⟨hx, hk⟩ := hp.core hz
    have hz := hk.region hx.near
    exact negl_cols fun r => (phys_negl ((branch_priced p .nominal i).raw hz r)).trans
      (hx.raw_calib hk i r)
  constraint hz := by
    have hz := hp.zone hz
    refine bd_cols fun r => ?_
    unfold Aim.con
    bdrew [hz.by_seat .c (PlateKit.scene_good c) i r] only
    exact bd_slots fun j hj => (hz.2.mode hj r).con i hz.here

/-! ## Actuator-template transfer -/

public theorem transfer {p : ℋ (Canvas .act)} (hv : Low.Good v) (i : ℋ ℤ)
    {r : ℋ ℝ} (hr : K.Bd 500 r) (a : ℝ) (ha : 0 ≤ a)
    (close : ∀ j : ℋ Spout, Ev (∃ k ∈ p.aim.slots, p.aim.loom k = .late j) →
      K.Pays a (v.drive j i - r • tplDrive j i))
    (hz : Region p z) :
    K.ASym Tint.act.cap (60 - a)
      (p.aim.branch v i - r • p.aim.branch (v.lf, tplDrive) i) z := by
  have hv' : Low.Good (v.lf, tplDrive) := ⟨hv.lf, (PlateKit.scene_good .act).drive⟩
  have u := branch_est p hv i
  have w := branch_est p hv' i
  refine renew_cap (a := 1560) (fun y hy => ?_) (fun y hy => ?_)
  · change K.ASym _ _ (fun y => p.aim.branch v i y - r • p.aim.branch _ i y) _
    est [u.pane.sym (hz.shift hy), w.pane.sym (hz.shift hy)]
  · have hy := hz.shift hy
    refine bd_cols fun s => ?_
    change K.Bd _ ((p.aim.branch v i y).col s -
      r • (p.aim.branch (v.lf, tplDrive) i y).col s)
    bdrew [u.raw hy s, w.raw hy s] only [hr]
    simp only [Canvas.raw, Canvas.combine, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine bd_slots fun j hj => ?_
    exact (hy.2.mode hj s).transfer rfl hv i hr a ha close hy.here

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
