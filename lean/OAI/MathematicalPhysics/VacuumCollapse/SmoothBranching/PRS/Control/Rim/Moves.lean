module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.Layers
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.PrismAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.Plateau
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlOpticLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPlot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Tail
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Fiber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.PRSControlTables

/-!
# Launch iteration: local steps, preservation, blending

We enact the seam improvements for sampled moves. Also give
initialization, special steps, and grid mixing for the launch law.
The analytic estimates are available on a regular history (`Spool`);
we only use the full leading form (`Form`) for the order-two step.

We then give an ordinary choice for the mean-move samples from the
actuated house solve, and thus the `Player`; see `Spool.rise`. The same
solve will supply small rebase corrections on the focal regions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg Filter Optic Stab.Laser Stab.Laser.GlobalK Ultra WJ
open Render (rj1)
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Fiber.Quick

sb_fix_matrix

local notation "X4" => V 4

open Fiber House.Brick

section

/-! ## Saturation -/

lemma plateau_charge {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Theater) (a : Hy ℝ) : Plateau (Charge (E := E) w a) := by
  apply Plateau.countable
  intro k
  apply Plateau.ex
  exact (Plateau.ev (fun z : (X4 → E) × ℝ => cdGauge k z.1 z.2)).and
    (Plateau.sub_bound w.scale (fun z : (X4 → E) × ℝ => z.2) (fun _ => a))

attribute [mk_iff rate_iff] Rate

lemma plateau_rate (w : Theater) (r : Ask) (n : ℕ) :
    Plateau fun z : Hy (Film × Duo Film) => Rate w r n z.1 z.2 := by
  simp only [rate_iff]
  refine Plateau.and (Plateau.countable fun i => Plateau.all ?_)
    (Plateau.and (Plateau.countable fun i => Plateau.all (Plateau.all ?_)) ?_)
  · refine Plateau.ev_imp (fun z : (Film × Duo Film) × X4 => z.2 ∈ r.cue.brim) ?_
    exact Plateau.sub_bound w.scale (fun z : (Film × Duo Film) × X4 =>
      ‖rj1 (still (play w.site r.cue w.site.K⁻¹ z.1.1 (z.1.2 i))) z.2‖)
      (fun _ => w.scale.a ^ n)
  · refine Plateau.ev_imp (fun z : ((Film × Duo Film) × X4) × ℝ => z.1.2 ∈ r.cue.brim) ?_
    exact Plateau.sub_bound w.scale (fun z : ((Film × Duo Film) × X4) × ℝ =>
      ‖play w.site r.cue w.site.K⁻¹ z.1.1.1 (z.1.1.2 i) (z.1.2, z.2)‖)
      (fun _ => w.scale.a ^ n)
  · apply Plateau.countable
    intro i
    exact (plateau_charge w (w.scale.a ^ evenUp n)).pull
      fun z : Film × Duo Film => ghost w.settle r.cue z.1 (z.2 i)

/-! ## Initialization -/

lemma still_zero : still 0 = 0 :=
  funext fun _ => circleMean_zero

lemma ok_zero (w : Theater) (r : Ask) (n m : ℕ) (bg : Hist Film) : OK w r n m bg 0 where
  slow _ _ _ := by
    simp only [Pi.zero_apply, show (fun _ : ℝ => (0 : Film)) = 0 from rfl,
      coeff_zero, still_zero, rj1_zero]
    exact .of_forall (fun _ _ _ => trivial)
  full _ _ _ := by
    simp only [Pi.zero_apply, show (fun _ : ℝ => (0 : Film)) = 0 from rfl, coeff_zero]
    exact .of_forall (fun _ _ _ _ => trivial)
  sensor i k := by
    simp only [Pi.zero_apply, ghost, play_zero, still_zero, map_zero, sub_zero]
    exact EvValid.zero (.of_forall (cdGauge_valid k))

variable {w : Theater} {r : Ask} {Γ : Hy WaveFn} {bg : Hist Film}
  {u v : Hist (Duo Film)} {n k d : ℕ}

namespace Booth

variable (hw : Booth w)
include hw

lemma form (hr : UnitTwist r) (h : Form w r Γ bg v) :
    Spool w r bg v :=
  ⟨hw, hr, h.back_shift, h.u_shift⟩

lemma sample (h : Wave w .run 1 (fun _ => Γ)) :
    Ev (Sample w.site (Film.wave Γ)) :=
  hw.row_sample (h.spin (by decide)) false

lemma start [Bank.API] [Sense] (h : Wave w .run 1 (fun _ => Γ))
    (hl : Ev (∀ x ∈ Ask.run.cue.brim, ∀ θ,
      lorenz (w.site.mint.g x) (rj1 w.site.carrier x).2 *ᵥ Γ (x,θ) = 0)) :
    OK w .run 2 2 0 (kick Γ) := by
  have g : Spool w .run 0 (kick Γ) := ⟨hw, unit_run, .zero, .kick h⟩
  have e := (hw.access.and ((hw.sample h).and (hl.and (g.steady false 1)))).mono
    fun ⟨a, s, l, t⟩ => flash_start a (by decide) s l t w.scale.a
  exact g.ok (fun _ k hk => e.mono fun r => r.1 k hk)
    (fun _ k hk => e.mono fun r => r.2.1 k hk)
    (g.paid_iff.mp fun _ => Charge.zero.congr (e.mono fun r => r.2.2.symm))

end Booth

/-! ## Automatic steps -/

namespace Spool

variable (h : Spool w r bg v) [Bank.API]
include h

lemma odd (hn : Odd n) (ok : OK w r n n bg v) :
    OK w r (n+1) n bg v := by
  refine h.ok ?_ ok.full ?_
  · intro i k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl|he
    · exact h.mean ok i hl
    subst k
    exact (h.access.and (h.steady i n)).mono fun ⟨a, s⟩ => s.meanSeam_odd (D := w.settle) a hn
  · have e : evenUp (n+1) = evenUp n := by unfold evenUp; rcases hn with ⟨_, rfl⟩; omega
    unfold Sensor
    rw [e]
    exact ok.sensor

lemma two (g : Form w r Γ bg v) (ok : OK w r 3 2 bg v) :
    OK w r 3 3 bg v := by
  refine h.ok (fun i _ => h.mean ok i) ?_ ok.sensor
  intro i k hk
  by_cases hc : r.linear
  · have o := offset ((g.active hc).weaken (n := 3) (by split <;> decide)) i
    filter_upwards [h.access, h.loaded_back, h.loaded_ch i, o] with _ a b t o
    exact full_zero (D := w.settle) a r.cue b t o hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl|rfl
  · exact full ok i hl
  filter_upwards [h.access, h.sample g.amplitude, h.loaded_back, h.loaded_ch i,
    offset (g.start hc) i, blank (g.start hc) i, h.mean ok i hk] with _ a s b t o l m
  exact full_two (D := w.settle) (c := r.cue) a hc s b t o l m

end Spool

/-! ## Sampled moves -/

lemma Advance.entry_jet {D : Settle} {c : Cue} {p : Fin (d+1) → Film}
    {bg u v : ℝ → Film} {x : X4}
    (a : Advance D c n bg u v p)
    (hu : Steady D.site c n bg u)
    (hv : Steady D.site c n bg v)
    (hx : x ∈ c.brim) (j : Fin (d+1)) :
    xJet x (entry D.site (p j).g (p j).β) =
      rj1 (entry D.site (p j).g (p j).β) x := by
  -- Differentiability of the sample contribution, by subtraction.
  apply xJet_eq
  have he := a.access.brim _ hx
  have h := a.mean j.val
  rw [pmix_node] at h
  have f := (hu.smooth j.val).sub (hv.smooth j.val)
  refine ((f.still_cd he).differentiableAt (by decide)).congr_of_eventuallyEq ?_
  filter_upwards [a.access.open_ext.eventually_mem he] with y hy
  rw [← f.mean hy, map_sub]
  change _ = meanFrame _ _ _ _ u _ y - meanFrame _ _ _ _ v _ y
  rw [h hy, Pi.add_apply, add_sub_cancel_left]

structure Step (w : Theater) (r : Ask) (n : ℕ) (bg : Hist Film)
    (u v : Hist (Duo Film)) (p : Hy (Fin (d+1) → Duo Film)) : Prop where
  old : Spool w r bg v
  new : Spool w r bg u
  adv (i : Bool) : Ev (Advance w.settle r.cue n bg (ch u i) (ch v i) (fun j => p j i))

variable [Bank.API]

lemma Spool.step (h : Spool w r bg v) (hn : 1 ≤ n)
    (p : Hy (Fin (d+1) → Duo Film)) (hp : ∀ j, Row w r n (p j)) :
    Step w r n bg (v + sweep n p) v p := by
  have g : Spool w r bg (v + sweep n p) :=
    { h with active := h.active.add ((Shift.sweep hp).weaken hn) }
  refine ⟨h, g, fun i => ?_⟩
  filter_upwards [h.access, h.loaded_back, g.loaded_ch i, h.loaded_ch i,
    eventually_all.mpr (fun j => h.row_sample (hp j) i)] with _ a b u v' hp
  exact (samples_sweep v n p i).advance a r.cue b u v' hp

lemma Spool.screen (h : Spool w r bg v)
    (hd : Ev (degree w.site r.cue n bg v ≤ d)) (i : Bool) :
    Ev (Screen w.site r.cue n bg (ch v i) d) :=
  (h.degree_fits hd).mono fun g => g.screen i

variable [Sense]

namespace Step

section

variable {p : Hy (Fin (d+1) → Duo Film)} (h : Step w r n bg u v p)
include h

lemma finish (ok : OK w r n n bg v) {k : ℕ} (hk : k ≤ n+1)
    (m : ∀ i, Ev (MeanSeam w.site r.cue n bg (ch u i)))
    (f : n < k → ∀ i, Ev (FullSeam w.site r.cue n bg (ch u i)))
    (pay : Paid w r (n+1) bg u) : OK w r (n+1) k bg u := by
  refine h.new.ok (fun i j hj => ?_) (fun i j hj => ?_) (h.new.paid_iff.mp pay)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|rfl
    · exact ((h.adv i).and (h.old.mean ok i lt)).mono fun ⟨a, b⟩ => a.lower_mean lt b
    exact m i
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (hj.trans_le hk) with lt|rfl
    · exact ((h.adv i).and (full ok i lt)).mono fun ⟨a, b⟩ => a.lower_full lt b
    exact f hj i

lemma A (he : Even n) (ok : OK w r n n bg v)
    (hd : Ev (degree w.site r.cue n bg v ≤ d))
    (t : ∀ j : Fin (d+1), TicketA w r n bg v j.val
      (fun i => (p j i).g) (fun i => (p j i).β) (fun i => (p j i).j)) :
    OK w r (n+1) n bg u := by
  refine h.finish ok (by omega) (fun i => ?_) (by omega) (fun i => ?_)
  · filter_upwards [h.adv i, h.old.screen hd i, h.new.steady i n, h.old.steady i n,
        eventually_all.mpr (fun j => (t j).closer i)] with _ a s u v g
    refine a.step_mean s (fun j x hx => ?_)
    rw [a.entry_jet u v hx, v.trace (s := w.settle.site) a.access.toClear _ (a.access.brim _ hx)]
    exact g j x hx
  · let c : Hy (Fin (d+1) → Fabric) := fun j =>
      w.scale.a ^ n • ((p j i).j - w.box.act (entry w.site (p j i).g (p j i).β))
    have g (j : Fin (d+1)) :
        Charge w (w.scale.a ^ evenUp (n+1)) (noise w r bg v i + c j) := by
      rw [show evenUp (n+1) = n+2 by unfold evenUp; rcases he with ⟨_, rfl⟩; omega]
      exact (t j).pay i
    refine (Charge.pmix (z := fun j => proxy w r (n+1) bg v i + c j) ?_).congr
      ((h.adv i).mono fun a => (a.step_predict _).symm)
    intro j
    exact ((h.old.gap i (n+1)).add (g j)).congr
      (.of_forall (by intro; rw [← add_assoc, sub_add_cancel]))

end

variable {q : Hy (Fin (d+1) → Duo WaveFn)} (h : Step w r n bg u v (fun j => spin (q j)))
include h

lemma wave (ok : OK w r (n+1) n bg v)
    (f : ∀ i, Ev (FullSeam w.site r.cue n bg (ch u i))) :
    OK w r (n+1) (n+1) bg u := by
  refine h.finish (ok.mono (by omega) le_rfl) le_rfl (fun i => ?_) (fun _ => f) (fun i => ?_)
  · filter_upwards [h.adv i, h.old.mean ok i (Nat.lt_succ_self n)] with _ a m
    exact a.keep_mean m (fun _ => entry_zero _)
  · exact (h.old.paid ok i).congr ((h.adv i).mono fun a =>
      (Advance.keep_predict (w := fun j => q j i) a _).symm)

lemma B (ok : OK w r (n+1) n bg v) (hd : Ev (degree w.site r.cue n bg v ≤ d))
    (t : ∀ j : Fin (d+1), TicketB w r n bg v j.val (q j)) :
    OK w r (n+1) (n+1) bg u := by
  refine h.wave ok (fun i => ?_)
  unfold TicketB at t
  filter_upwards [h.adv i, h.old.screen hd i, eventually_all.mpr t] with _ a s t
  refine a.step_full s (fun j x hx θ => ?_)
  rw [spin, answer_wave]
  exact t j i x hx θ

lemma C (ok : OK w r (n+1) (n+1) bg v)
    (z : ∀ j : Fin (d+1), Ev (∀ i y, y ∈ r.cue.brim → ∀ θ, q j i (y,θ) = 0)) :
    OK w r (n+1) (n+1) bg u := by
  refine h.wave (ok.mono le_rfl (by omega)) (fun i => ?_)
  filter_upwards [h.adv i, full ok i (Nat.lt_succ_self n), eventually_all.mpr z] with _ a f z
  refine a.keep_full f (fun j x hx θ => ?_)
  rw [spin, answer_wave, accent, funext (z j i x hx), deriv_const, Matrix.mulVec_zero]

end Step

omit [Sense] in
lemma Spool.waveStep (h : Spool w r bg v) (hn : 3 ≤ n)
    (q : Hy (Fin (d+1) → Duo WaveFn)) (hq : ∀ j, Wave w r n (q j)) :
    Step w r n bg (v + sweep n (fun j => spin (q j))) v (fun j => spin (q j)) :=
  h.step (by omega) _ fun j => (hq j).spin (by omega)

/-! ## Mixing -/

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {g G : Grid P} {x y : Hy (P → ℝ → Film)}
  {p : Hy P}

omit [Bank.API] [Sense] in
lemma Charge.mix {A : Hy ℝ} {z : Hy (G.Idx → Fabric)}
    (hp : ‖p‖ ≲ 1) (h : ∀ i, Charge w A (z i)) :
    Charge w A (G.mix z p) := by
  refine sum (fun i _ => (h i).smul_one (Budget.of_bound _ ?_))
  obtain ⟨C, _, hp⟩ := hp
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : P) C).exists_bound_of_continuousOn
    (G.wt_smooth i).continuous.continuousOn
  simp only [abs_norm, abs_one, mul_one] at hp
  refine ⟨max D 1, by positivity, hp.mono fun h => ?_⟩
  rw [abs_one, mul_one]
  exact (hD _ (mem_closedBall_zero_iff.mpr h)).trans (le_max_left ..)

lemma blend (yr : Ev (G.Reps y)) (hp : ‖p‖ ≲ 1)
    (s : Spool w .run 0 (twice (y p)))
    (sj : ∀ j, Spool w .run 0 (twice (y (G.node j))))
    (oj : ∀ j, OK w .run n n 0 (twice (y (G.node j))))
    (b : Ev (∀ k, k < n → Blended w.site Ask.run.cue k 0 G y p)) :
    OK w .run n n 0 (twice (y p)) := by
  refine s.ok (fun i k hk => ?_) (fun i k hk => ?_) (s.paid_iff.mp (fun i => ?_))
  · filter_upwards [b, s.access, eventually_all.mpr (fun j => (sj j).mean (oj j) i hk)]
      with _ b a m
    exact (b k hk).mean_seam (D := w.settle) a m
  · filter_upwards [b, s.access, eventually_all.mpr (fun j => full (oj j) i hk)]
      with _ b a f
    exact (b k hk).full_seam (D := w.settle) a f
  · refine (Charge.mix (G := G) (z := fun j =>
      predict w.settle Ask.run.cue n 0 (y (G.node j)) w.scale.a) hp
        (fun j => (sj j).paid (oj j) i)).congr ?_
    filter_upwards [b, s.access, yr] with _ b a yr
    exact (Blended.mix_predict a yr b w.scale.a).symm

lemma Booth.mix (hw : Booth w)
    (hn : 1 ≤ n) (hg : g.Next (n+1) G) (xr : Ev (g.Reps x))
    (xz : n = 1 → Ev (x = 0))
    (xf : 2 ≤ n → ∀ p : Hy P, ‖p‖ ≲ 1 → ∃ Γ : Hy WaveFn, Form w .run Γ 0 (twice (x p)))
    (yr : Ev (G.Reps y))
    (yf : ∀ j, ∃ Γ : Hy WaveFn, Form w .run Γ 0 (twice (y (G.node j))))
    (oj : ∀ j, OK w .run (n+1) (n+1) 0 (twice (y (G.node j))))
    (h : ∀ j, Shift w .run n (twice (y (G.node j) - x (G.node j))))
    (hp : ‖p‖ ≲ 1) (f : Form w .run Γ 0 (twice (y p))) :
    OK w .run (n+1) (n+1) 0 (twice (y p)) := by
  have s := hw.form unit_run f
  have sj (j) := hw.form unit_run (yf j).choose_spec
  refine blend yr hp s sj oj ?_
  have xj (j) : Ev (Offset 1 (x (g.node j))) := by
    by_cases e : n = 1
    · exact (xz e).mono fun e => by rw [e]; exact Offset.zero
    obtain ⟨_, f⟩ := xf (by omega) (g.node j) (Bound.const _)
    exact offset f.u_shift false
  have next : g.Next n G :=
    (Nat.mul_le_mul_right _ (Nat.le_succ (n+1))).trans hg
  filter_upwards [hw.access, xr, yr, eventually_all.mpr xj,
      eventually_all.mpr (fun j => offset (h j) false),
      eventually_all.mpr (fun j => (sj j).loaded_ch false), s.loaded_ch false]
    with _ a xr yr xj hj lj lp k hk
  exact coeff_mix a.toClear _ next hn xr yr xj hj .zero lj lp (Nat.lt_succ_iff.mp hk)

end

end

/-! ## The mean move: from the actuated solver

We do not need to change the solver seam datum to physical-coordinate
data on an accelerating profile. We only use slow data: the negative
mean constraint at the current power. The metric equation data include
a pay-off of the current ghost. This needs some regularity and symmetry
bookkeeping since our histories are not provided globally. -/

variable {w : Theater} {r : Ask}

open Set

/-! ### Collar localization

A single standard mask near all possible brims. -/

def sides : Set X4 := {x | ∀ b, x ∈ zone b 0.133}

def shade (b : Bool) : X4 → ℝ :=
  (port b).indicator fun x =>
    Real.smoothTransition (133 - 1000 * rad (sp (getAt b x)))

def mask : X4 → ℝ :=
  fun x => shade false x * shade true x

lemma cue_size (c : Cue) : c.size = 0.125 ∨ c.size = 0.130 := by
  unfold Cue.size
  split
  · right; norm_num
  · left; rfl

section

variable {x y : X4} {c : Cue} {b : Bool}

lemma sides_rad (hx : putAt b y ∈ sides) :
    rad (sp y) ∈ Icc 0.117 0.133 := by
  have h := hx (!b)
  rw [zone_other (by constructor <;> norm_num)] at h
  exact ⟨le_trans (by norm_num) h, putAt_mem_zone.mp (hx b)⟩

lemma brim_zone (hx : x ∈ c.brim) (b : Bool) :
    x ∈ zone b 0.131 := by
  obtain ⟨y, hy, rfl⟩ := hx
  change rad (sp y) = c.size at hy
  have : b = c.side ∨ b = !c.side := by cases b <;> cases c.side <;> simp
  rcases this with rfl|rfl
  · rw [putAt_mem_zone, hy]
    rcases cue_size c with h|h <;> rw [h] <;> norm_num
  · rw [zone_other (by constructor <;> norm_num), hy]
    rcases cue_size c with h|h <;> rw [h] <;> norm_num

lemma brim_subset (c : Cue) : c.brim ⊆ sides :=
  fun _ hx b => zone_mono _ (by norm_num) (brim_zone hx b)

private lemma shade_zero (hx : x ∉ zone b 0.133) : shade b x = 0 := by
  unfold shade
  by_cases h : x ∈ port b
  · have : ¬ rad (sp (getAt b x)) ≤ 0.133 := fun h' => hx (mem_zone.mpr ⟨h, h'⟩)
    rw [indicator_of_mem h]
    exact Real.smoothTransition.zero_of_nonpos (by linarith only [this])
  · exact indicator_of_notMem h _

private lemma shade_one (hx : x ∈ zone b 0.132) : shade b x = 1 := by
  obtain ⟨h, h'⟩ := mem_zone.mp hx
  rw [shade, indicator_of_mem h]
  exact Real.smoothTransition.one_of_one_le (by linarith only [h'])

lemma mask_zero (h : x ∉ sides) : mask x = 0 := by
  obtain ⟨b, hb⟩ := not_forall.mp h
  cases b <;> simp [mask, shade_zero hb]

lemma mask_off (hx : x ≠ 0) (h : x ∉ sides) :
    mask =ᶠ[𝓝 x] 0 := by
  obtain ⟨b, hb⟩ := not_forall.mp h
  filter_upwards [(isOpen_diff_zone _ _).mem_nhds ⟨hx, hb⟩]
    with _ h using mask_zero (fun g => h.2 (g b))

lemma mask_brim (hx : x ∈ c.brim) :
    mask =ᶠ[𝓝 x] 1 := by
  have e (b) := zone_nhds (s := 0.132) (brim_zone hx b) (by norm_num)
  filter_upwards [e false, e true] with _ a b
  rw [mask, shade_one a, shade_one b, one_mul]
  rfl

private lemma shade_dy (p : ℕ) (b : Bool) (x : X4) :
    shade b (dy p x) = shade b x := by
  by_cases h : x ∈ zone b 0.133
  · unfold shade
    rw [indicator_of_mem (zone_port h), indicator_of_mem (zone_port (dy_mem_zone.mpr h)),
      getAt_dy (zone_port h), sp_add, sp_tx, add_zero]
  rw [shade_zero h, shade_zero (mt dy_mem_zone.mp h)]

lemma mask_echo (p : ℕ) : Echo p mask := by
  intro x
  rw [mask, shade_dy, shade_dy]
  rfl

private lemma shade_cd (hx : x ∈ sides) (b : Bool) :
    ContDiffAt ℝ ∞ (shade b) x := by
  have hp := zone_port (hx b)
  have he : sp (getAt b x) ≠ 0 := by
    have hy : putAt b (getAt b x) ∈ sides := by rwa [putAt_getAt hp]
    intro h
    have := (sides_rad hy).1
    rw [h, rad_zero] at this
    norm_num at this
  have hr := (contDiffAt_rad (k := ∞) he).comp x
    (contDiff_sp.contDiffAt.comp x (contDiffAt_getAt hp))
  refine (Real.smoothTransition.contDiff.contDiffAt.comp x
    ((contDiffAt_const (c := 133)).sub ((contDiffAt_const (c := 1000)).mul hr))).congr_of_eventuallyEq ?_
  exact ((isOpen_port _).eventually_mem hp).mono fun _ h => indicator_of_mem h _

lemma mask_cd : IsCd ∞ mask where
  at_zero := mask_zero (fun h => zone_subset (h false) rfl)
  contDiffAt {x} hx := by
    by_cases h : x ∈ sides
    · exact (shade_cd h false).mul (shade_cd h true)
    · exact contDiffAt_const.congr_of_eventuallyEq (mask_off hx h)

end

lemma mask_charge : Charge w 1 mask := by
  intro k
  obtain ⟨C, h⟩ := (mask_echo 1).cd_mem (k := k) (by decide)
    (mask_cd.of_le (by exact_mod_cast le_top))
  exact ⟨C, .of_forall h, .const _⟩

def crop (f : Cmd) : Cmd := fun x => mask x • f x

lemma crop_zero (f : Cmd) : crop f 0 = 0 := by rw [crop, mask_cd.at_zero, zero_smul]

lemma crop_twist {s : Site} {f : Duo Cmd} {a : ℂ}
    (hs : sides ⊆ s.exterior) (h : Twist s a s.exterior f) :
    Twist s a X (fun i => crop (f i)) := by
  intro x _ i
  simp only [crop, mask_echo s.ticks x, rotate, smul_comm _ (mask x), ← smul_sub]
  by_cases e : x ∈ sides
  · exact congrArg _ (h x (hs e) i)
  · rw [mask_zero e, zero_smul, zero_smul]

lemma Cost.crop {f : Hy Cmd} {v : Hy ℝ} (h : Cost w v f)
    (hs : Ev (sides ⊆ w.site.exterior))
    {x : Hy X4} (hx : Ev (x ≠ 0)) :
    CJ w.scale.sub v (crop f) x := by
  by_cases e : Ev (x ∈ sides)
  · exact ((mask_charge.cj (.of_forall mask_cd) hx).smul
      (h _ ((hs.and e).mono fun ⟨s, e⟩ => s e))).mono
        (.of_ev_eq (.of_forall (one_mul _)))
  · exact CJ.change .zero ((hx.and (ev_not.mpr e)).mono fun ⟨hx, e⟩ =>
      (mask_off hx e).mono fun _ e => by rw [Rim.crop, e, Pi.zero_apply, zero_smul])

/-! ### Two-channel convention -/

def idx : Bool ≃ Fin 2 := finTwoEquiv.symm

def pack {E : Type*} (u : Duo E) : Fin 2 → E := fun j => u (idx.symm j)
def unpack {E : Type*} (u : Fin 2 → E) : Duo E := fun i => u (idx i)

lemma pack_idx {E : Type*} (u : Duo E) (i : Bool) : pack u (idx i) = u i :=
  congrArg _ (idx.symm_apply_apply i)

lemma repack {E : Type*} (u : Fin 2 → E) : pack (unpack u) = u :=
  funext fun j => congrArg _ (idx.apply_symm_apply j)

def unit (a : ℂ) : Circle :=
  if h : ‖a‖ = 1 then ⟨a, Metric.mem_sphere.mpr ((dist_zero_right a).trans h)⟩ else 1

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma pack_rotate (a : ℂ) (u : Duo E) (i : Bool) :
    cscale a (pack u) (idx i) = rotate a u i := by
  rw [cscale_apply, Fin.sum_univ_two]
  cases i
  · rw [rotate_false]
    change a.re • u false + (-a.im) • u true = _
    rw [neg_smul, sub_eq_add_neg]
  · rw [rotate_true]
    rfl

variable {s : Site} {a : ℂ}

lemma pack_twist (ha : ‖a‖ = 1) {f : Duo (X4 → E)}
    (h : Twist s a X f) (hz : ∀ i, f i 0 = 0) :
    Twists s.ticks (unit a) (pack f) := by
  intro j
  obtain ⟨i, rfl⟩ := idx.surjective j
  erw [pack_idx, unit, dite_eq_left ha, pack_rotate]
  funext x
  by_cases hx : x = 0
  · subst x
    change f i (dy _ 0) = _
    simp [rotate, dy, hz]
  exact h x hx i

lemma unpack_twist (ha : ‖a‖ = 1) {f : Fin 2 → X4 → E}
    (h : Twists s.ticks (unit a) f) :
    Twist s a X (unpack f) := by
  intro x _ i
  have g := h (idx i)
  erw [unit, dite_eq_left ha, ← repack f, pack_idx, pack_rotate] at g
  exact congrFun g x

end

/-! ### Global fields -/

structure Pass (r : Ask) : Prop where
  twist : UnitTwist r
  off : ¬r.pin

lemma run : Pass .run := ⟨unit_run, by decide⟩

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma all_cd {f : Hy (X4 → E)} {A : Hy ℝ}
    (hz : Ev (f 0 = 0)) (h : ∀ x : Hy X4, Ev (x ≠ 0) → CJ w.scale.sub A f x) :
    Ev (IsCd ∞ f) := by
  have d : Ev (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx => (h _ hx).cd hx
  exact (hz.and d).mono fun ⟨z, d⟩ => ⟨z, d _⟩

namespace Pass

variable (hr : Pass r) {f : Hy (Duo (X4 → E))}
include hr

lemma wide
    (ht : Ev (Twist w.site r.z X f)) (hz : Ev (∀ i, f i 0 = 0))
    (h : ∀ (i : Bool) (x : Hy X4), Ev (x ≠ 0) → CJ w.scale.sub 1 (f i) x) :
    Wide w r f where
  twist := ht
  support := .of_forall fun _ _ g => (g (by rw [Cue.shape, ite_eq_right hr.off]; trivial)).elim
  jets i _ hx := (h i _ hx).mono hr.twist.one_le
  puncture := hz

lemma cj (h : Wide w r f) (i : Bool) {x : Hy X4} (hx : Ev (x ≠ 0)) :
    CJ w.scale.sub 1 (f i) x :=
  (h.jets i _ hx).mono hr.twist.le_one

lemma cd (h : Wide w r f) (i : Bool) : Ev (IsCd ∞ (f i)) :=
  all_cd (h.puncture.mono fun g => g i) (fun _ => hr.cj h i)

lemma slow (h : Wide w r f) (i : Bool) : CdSlow w.site.K (f i) :=
  Charge.of_cj (hr.cd h i) (fun _ => hr.cj h i)

lemma tw (h : Wide w r f) : Ev (Twists w.site.ticks (unit r.z) (pack f)) :=
  (hr.twist.and (h.twist.and h.puncture)).mono fun ⟨u, t, z⟩ => pack_twist u t z

lemma pack_cd (h : Wide w r f) : Ev (∀ i, IsCd ∞ (pack f i)) :=
  eventually_all.mpr fun i => hr.cd h (idx.symm i)

lemma receive {f : Hy (Fin 2 → X4 → E)}
    (ht : Ev (Twists w.site.ticks (unit r.z) f))
    (hs : Ev (∀ i, IsCd ∞ (f i)))
    (h : ∀ i : Fin 2, CdSlow w.site.K (f i)) :
    Wide w r (unpack f) :=
  hr.wide ((hr.twist.and ht).mono fun ⟨u, t⟩ => unpack_twist u t)
    (hs.mono fun h i => (h (idx i)).at_zero)
    (fun i _ => Charge.cj (h (idx i)) (hs.mono fun s => s (idx i)))

end Pass

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma cj_div {f : Hy (X4 → E)} {x : Hy X4} {A : Hy ℝ} (hA : Ev (A ≠ 0))
    (h : CJ w.scale.sub A f x) :
    CJ w.scale.sub 1 (A⁻¹ • f) x :=
  ((JAt.const ((Budget.of_bound _ (abs_same (A⁻¹)).1))).smul h).mono
    (.of_ev_eq (hA.mono inv_mul_cancel₀))

lemma Pass.amplify (hr : Pass r) {f : Hy (Duo (X4 → E))} (h : Tape w r f)
    {A : Hy ℝ} (hA : Ev (A ≠ 0)) (hc : ∀ i : Bool, Charge w A (f i)) :
    Tape w r (A⁻¹ • f) where
  toWide := hr.wide (h.twist.mono fun t => t.smul _)
    (h.puncture.mono fun z i => by rw [Pi.smul_apply, Pi.smul_apply, z, smul_zero])
    (fun i _ hx => cj_div hA ((hc i).cj (hr.cd h.toWide i) hx))
  quiet := h.quiet.mono fun q x hx i => by
    rw [Pi.smul_apply, Pi.smul_apply, q x hx, smul_zero]

end

/-! ### Stage ingredients -/

/-- In addition to history analysis, geometry of the cutoff,
stress conversion, and the raw solver. -/
structure Stage (w : Theater) : Prop extends Booth w where
  lit : Lit w
  sides : Ev (sides ⊆ w.site.exterior)
  media : Media w.site.K w.site.ticks w.site.T w.site.g w.box
  reserve : Ev (∀ pin, w.settle.reserve pin ⊆ House.tube w.site.ticks w.box.δ)
  backEcho : Ev (Echo w.site.ticks (w.site.mint.back 0))
  backJet {x : Hy X4} : Ev (x ≠ 0) → CJ w.scale.sub 1 (w.site.mint.back 0) x
  backDet : Ev (∀ x : X4, x ≠ 0 → (w.site.mint.back 0 x).det ≠ 0)

def send (s : Site) (p : Duo Fabric) : Duo Fabric :=
  fun i x => s.mint.back 0 x *ᵥ p i x

lemma Stage.send_wide (hw : Stage w) (hr : Pass r) {p : Hy (Duo Fabric)} (h : Wide w r p) :
    Wide w r (send w.site p) := by
  refine hr.wide ?_ ?_ ?_
  · filter_upwards [hw.backEcho, h.twist] with _ e t x hx i
    simp only [send, e x, t x hx, rotate, Matrix.mulVec_sub, Matrix.mulVec_smul]
  · exact h.puncture.mono fun g i => by rw [send, g, Matrix.mulVec_zero]
  · exact fun i _ hx => ((hw.backJet hx).bilinear mulVecB (hr.cj h i hx)).mono
      (.of_ev_eq (.of_forall (one_mul _)))

section

variable {E : Type} [NormedAddCommGroup E]

def Silence (w : Theater) (f : Hy (Duo (X4 → E))) : Prop :=
  Ev (∀ i, EqOn (f i) 0 (House.tube w.site.ticks w.box.δ))

lemma Silence.sub {f g : Hy (Duo (X4 → E))} (h : Silence w f) (g' : Silence w g) :
    Silence w (f-g) :=
  (h.and g').mono fun ⟨h, g⟩ i _ hx => sub_eq_zero.mpr ((h i hx).trans (g i hx).symm)

lemma Stage.tape [NormedSpace ℝ E] (hw : Stage w)
    {f : Hy (Duo (X4 → E))} (h : Wide w r f) (q : Silence w f) :
    Tape w r f :=
  ⟨h, (hw.reserve.and q).mono fun ⟨s, q⟩ _ hx i => q i (s _ hx)⟩

end

lemma Booth.silence (hw : Booth w) (f : Hy (Duo Cmd)) :
    Silence w (fun i => w.box.act (f i)) :=
  hw.playing.mono fun p _ => p.silent _

lemma Stage.act [Sense] (hw : Stage w) (hr : Pass r) {f : Hy (Duo Cmd)}
    (ht : Ev (Twist w.site r.z w.site.exterior f))
    (hc : ∀ i : Bool, Cost w 1 (f i)) :
    Tape w r (fun i => w.box.act (f i)) :=
  hw.tape (hr.wide
    ((hw.access.and ht).mono fun ⟨a, t⟩ => a.twist t)
    (hw.playing.mono fun p _ => (p.smooth _).at_zero)
    (fun i _ => ((hc i).act hw.toBooth).cj (hw.act_cd _))) (hw.silence f)

lemma Stage.act_wide [Sense] (hw : Stage w) (hr : Pass r) {f : Hy (Duo Cmd)}
    (h : Wide w r f) :
    Tape w r (fun i => w.box.act (f i)) :=
  hw.act hr ((hw.subset.and h.twist).mono fun ⟨s, t⟩ x hx => t x (s hx))
    (fun i _ hx => hr.cj h i (hw.nz hx))

/-! ### Slow solve -/

abbrev Kit := Duo Fabric × Duo Cmd × Duo Fabric

/-- Solve mean move from metric, gauge-seed and tape-payoff specifications. -/
structure Delivery (w : Theater) (r : Ask) (p : Hy (Duo Fabric))
    (u : Hy (Duo Cmd)) (t : Hy (Duo Fabric)) (z : Hy Kit) : Prop where
  wide : Wide w r z.1
  β : Tape w r z.2.1
  j : Tape w r z.2.2
  lin : Ev (∀ i, w.site.Lin (z.1 i) (z.2.1 i) (z.2.2 i) = p i)
  seam : Ev (∀ i, EqOn (rj1 (entry w.site (z.1 i) (z.2.1 i))) (rj1 (u i)) r.cue.brim)
  pay (i : Bool) (n : ℕ) : Charge w (w.scale.a ^ n)
    (t i + (z.2.2 i - w.box.act (entry w.site (z.1 i) (z.2.1 i))))
  silence : Silence w t → Silence w z.2.1 ∧ Silence w z.2.2

private lemma lin_send {s : Site} {p : Duo Fabric} (i : Bool)
    (h : Fabric) (β : Cmd) (j : Fabric)
    (e : Render.gravLin s.g h + House.cut s.T s.g (entry s h β) + j = send s p i)
    (hz : p i 0 = 0) (hd : ∀ x : X4, x ≠ 0 → (s.mint.back 0 x).det ≠ 0) :
    s.Lin h β j = p i := by
  funext x
  unfold Site.Lin Bank.Mint.baseLin
  by_cases hx : x = 0
  · rw [hx, hz, puncture_at_zero]
  rw [puncture_eq _ hx, Pi.neg_apply, sub_neg_eq_add]
  change _ *ᵥ ((Render.gravLin s.g h + House.cut s.T s.g (entry s h β) + j) x) = _
  rw [e, send, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hd _ hx)),
    Matrix.one_mulVec]

def output (s : Settle) (t : Duo Fabric) (b : Brickwork) : Kit :=
  (unpack b.h, unpack b.v, (fun i => s.box.act (unpack b.c i)) - unpack b.tape - t)

def solve (s : Settle) (c : Cue) (a : ℂ)
    (p : Duo Fabric) (u : Duo Cmd) (t : Duo Fabric) : Kit :=
  output s t (mold s.site.K s.site.ticks s.site.T s.site.g s.box c.side c.size
    (unit a) (pack (send s.site p + t)) (pack u))

namespace Stage

variable (hw : Stage w) (hr : Pass r) [Sense]
  {p : Hy (Duo Fabric)} {u : Hy (Duo Cmd)} {t : Hy (Duo Fabric)}
include hw hr

private lemma solve_step (hp : Wide w r p) (ht : Tape w r t)
    {b : Hy Brickwork} (hb : MeetsSlow w.site.K w.site.ticks w.site.T w.site.g w.box
      r.cue.side r.cue.size (unit r.z) (pack (send w.site p + t)) (pack u) b) :
    Delivery w r p u t (output w.settle t b) := by
  have h := hb.meets
  have c := hr.receive (h.mono fun m => m.c_twists) (h.mono fun m => m.c_smooth) hb.c_slow
  have v := hr.receive (h.mono fun m => m.v_twists) (h.mono fun m => m.v_smooth) hb.v_slow
  have s (i : Fin 2) (n : ℕ) := Charge.negl (w := w) (hb.tape_negl i) n
  have tw := hr.receive (h.mono fun m => m.tape_twists) (h.mono fun m => m.tape_smooth)
    (fun i => show Charge w 1 (b.tape i) by simpa only [pow_zero] using s i 0)
  have qv : Silence w (unpack b.v) := h.mono fun m i => m.v_zero (idx i)
  have qt : Silence w (unpack b.tape) := h.mono fun m i => m.tape_zero (idx i)
  have g : Ev (∀ i, entry w.site (b.h (idx i)) (b.v (idx i)) = b.c (idx i)) :=
    h.mono fun m i => m.gauge _
  refine {
    wide := hr.receive (h.mono fun m => m.h_twists) (h.mono fun m => m.h_smooth) hb.h_slow
    β := hw.tape v qv
    j := ((hw.act_wide hr c).sub (hw.tape tw qt)).sub ht
    silence := fun z => ⟨qv, ((hw.silence _).sub qt).sub z⟩
    lin := ?_
    seam := ?_
    pay := ?_ }
  · filter_upwards [h, hp.puncture, hw.backDet, g] with _ m p0 d g i
    simp only [output, unpack, Pi.sub_apply]
    apply lin_send i _ _ _ _ (p0 i) d
    have e := m.relation (idx i)
    rw [House.Box.addCut, ← add_assoc, pack_idx, Pi.add_apply] at e
    rw [g, ← add_sub_assoc, ← add_sub_assoc]
    change _ + w.box.act _ - _ - _ = _
    rw [e, add_sub_cancel_right, add_sub_cancel_right]
  · filter_upwards [h, g] with _ m g i
    have e := m.seam (idx i)
    rw [← g, pack_idx] at e
    exact e
  · intro i n
    refine (Charge.zero.sub (s (idx i) n)).congr ?_
    filter_upwards [g] with _ g
    simp only [output, unpack, Pi.sub_apply, g]
    change _ = _ + (w.box.act _ - _ - _ - w.box.act _)
    abel

lemma deliver (hp : Wide w r p) (hu : Wide w r u) (ht : Tape w r t) :
    Delivery w r p u t (solve w.settle r.cue r.z p u t) :=
  have f := (hw.send_wide hr hp).add ht.toWide
  hw.solve_step hr hp ht (hw.media _ _ _ _ _
    ⟨cue_size _, hr.tw f, hr.tw hu, hr.pack_cd f, hr.pack_cd hu,
      fun _ => hr.slow f _, fun _ => hr.slow hu _⟩)

end Stage

/-! ### Solving the mean move -/

variable {bg : Hist Film} {u : Hist (Duo Film)} {n : ℕ}

lemma pow_one_bound (w : Theater) (n : ℕ) :
    w.scale.a ^ n ≲[w.scale.sub] 1 := by
  simpa only [pow_zero] using pow_bound w.scale (Nat.zero_le n)

lemma poly_bound (σ : Scale) {p : ℝ → ℝ} {d : ℕ} (hp : P1 d p) {ℓ : Hy ℝ}
    (hℓ : ℓ ≲[σ.sub] 1) :
    p ℓ ≲[σ.sub] 1 :=
  (Budget.of_bound _ (abs_same _).2).trans
    (((Flake.of_poly (y := (0 : Hy ℝ)) hp).sj hℓ 0).val)

lemma tape_eval (h : Shift w r n (@u)) :
    Tape w r (fun i => (u w.scale.a i).j) := by
  induction h with
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact Tape.zero
  | mono _ hp hu =>
    simp only [Pi.smul_apply, map_smul]
    exact (hu.j.smul (poly_bound _ hp (costLog _))).smul (pow_one_bound w _)
  | add _ _ hu hv =>
    simp only [Pi.add_apply, map_add]
    exact hu.add hv
  | congr _ e h =>
    exact h.congr (e.mono fun e => by simp only [e])

def seed (s : Site) (c : Cue) (n : ℕ)
    (bg : ℝ → Film) (u : ℝ → Duo Film) (ℓ : ℝ) : Duo Cmd :=
  -(fun i => crop (meanFrame s c n bg (ch u i) ℓ))

def debt (s : Settle) (c : Cue) (n : ℕ) (bg : ℝ → Film) (u : ℝ → Duo Film) :
    Duo Fabric :=
  let a := s.site.K ^ (-1 / 4 : ℝ)
  (a^n)⁻¹ • (fun i => ghost s c (bg a) (u a i))

def player : Player where
  rise s c z n bg u ℓ p :=
    solve s c z p (seed s.site c n bg u ℓ) (debt s c n bg u)
  cast := casting

namespace Spool

variable (h : Spool w r bg u) (hw : Stage w) (hr : Pass r) [Bank.API]
include h

lemma fastCoeff (i : Bool) (n : ℕ) {ℓ : Hy ℝ} (hℓ : ℓ ≲[w.scale.sub] 1) :
    FastCost w 1 (coeff w.site r.cue n bg (ch u i) ℓ) :=
  fun _ hx => h.cj_coeff hx i n hℓ

include hw hr in
lemma seed_wide (n : ℕ) (ℓ : ℝ) :
    Wide w r (seed w.site r.cue n bg u ℓ) :=
  (hr.wide ((hw.sides.and (h.rhythm_coeff n)).mono fun ⟨e, t⟩ =>
    crop_twist e (t ℓ).mean)
    (.of_forall fun _ => crop_zero _)
    (fun i _ => ((h.fastCoeff i n (.const ℓ)).xMean h.toBooth).crop hw.sides)).neg

lemma seed_trace (i : Bool) (n : ℕ) (ℓ : ℝ) :
    Ev (∀ x ∈ r.cue.brim, rj1 (still (coeff w.site r.cue n bg (ch u i) ℓ)) x +
      rj1 (seed w.site r.cue n bg u ℓ i) x = 0) := by
  filter_upwards [h.access, h.smooth i n] with _ a s x hx
  have e : seed w.site r.cue n bg u ℓ i =ᶠ[𝓝 x]
      -still (coeff w.site r.cue n bg (ch u i) ℓ) := by
    filter_upwards [mask_brim hx, a.open_ext.eventually_mem (a.brim _ hx)] with y m hy
    simp only [seed, Pi.neg_apply, crop, m, Pi.one_apply, one_smul, meanFrame, (s ℓ).mean hy]
  have d := ((s ℓ).still_cd (a.brim _ hx)).differentiableAt (by decide)
  rw [rj1_congr e, ← xJet_eq d, ← xJet_eq d.neg, map_neg, add_neg_cancel]

variable [Sense]
include hw hr

lemma noise_tape :
    Tape w r (fun i => noise w r bg u i) := by
  have t := hw.act hr (f := fun i => xMean (movie w r bg u i))
    (h.rhythm.mono fun t => (t w.scale.a w.site.K⁻¹).mean)
    (fun i => (h.movie_cost i).xMean h.toBooth)
  refine ((tape_eval h.active).sub t).congr ?_
  filter_upwards [h.access, eventually_all.mpr (fun i => (h.movie_cost i).smooth h.toBooth)]
    with _ a s
  funext i
  rw [Pi.sub_apply]
  exact congrArg (_ - ·) (a.act_eq (s i).mean)

lemma debt_tape (ok : OK w r n n bg u) :
    Tape w r (debt w.settle r.cue n bg u) :=
  hr.amplify (h.noise_tape hw hr)
    (A := w.scale.a ^ n) (w.scale.a_pos.mono fun ha => pow_ne_zero n ha.ne')
    (fun i => Charge.mono (ok.sensor i) (pow_bound _ (Nat.le_add_right ..)))

lemma rise (ok : OK w r n n bg u)
    (ℓ : ℝ) (p : Hy (Duo Fabric)) (hp : Wide w r p) :
    let z : Hy Kit := player.rise w.settle r.cue r.z n bg u ℓ p
    Wide w r z.1 ∧ Tape w r z.2.1 ∧ Tape w r z.2.2 ∧
      Ev (∀ i, w.site.Lin (z.1 i) (z.2.1 i) (z.2.2 i) = p i) ∧
      TicketA w r n bg u ℓ z.1 z.2.1 z.2.2 := by
  intro z
  have d : Delivery w r p (seed w.site r.cue n bg u ℓ) (debt w.settle r.cue n bg u) z :=
    hw.deliver hr hp (h.seed_wide hw hr n ℓ) (h.debt_tape hw hr ok)
  refine ⟨d.wide, d.β, d.j, d.lin, fun i => ?_, fun i => ?_⟩
  · filter_upwards [h.seed_trace i n ℓ, d.seam] with _ e s x hx
    rw [s i hx]
    exact e x hx
  · refine ((d.pay i (n+2)).smul_one (pow_one_bound w n)).congr ?_
    filter_upwards [w.scale.a_pos] with _ ha
    rw [smul_add]
    congr 1
    exact smul_inv_smul₀ (pow_ne_zero n ha.ne') _

end Spool

/-! ## Tiny slow solve on tiles

At rebase we need a solution to just the baseline acceleration
equation on tiles, without changing any tapes there. We apply the
same solver, scaling up its input to obtain tiny output. -/

/-- Tiles are in the interior of the protected tube. -/
def Sheltered (s : Settle) : Prop :=
  ∀ x ∈ s.site.tiles, House.tube s.site.ticks s.box.δ ∈ 𝓝 x

private lemma lin_scale (s : Site) (a : ℝ) (f : Fabric) (x : X4) :
    s.Lin (a • f) 0 0 x = a • s.Lin f 0 0 x := by
  by_cases hx : x = 0
  · simp only [Site.Lin, Bank.Mint.baseLin, hx, puncture_at_zero, smul_zero]
  simp only [Site.Lin, Bank.Mint.baseLin, puncture_eq _ hx,
    neg_zero, Pi.zero_apply, sub_zero, add_zero]
  rw [(House.lin_linear _ _).smul, (House.cut_linear _ _).smul,
    (Render.gravLin_linear _).smul, ← smul_add, Pi.smul_apply, Matrix.mulVec_smul]

private lemma lin_local (s : Site) (f : Fabric) {x : X4} {v : Cmd} {j : Fabric}
    (hv : v =ᶠ[𝓝 x] 0) (hj : j x = 0) :
    s.Lin f 0 0 x = s.Lin f v j x := by
  by_cases hx : x = 0
  · simp only [Site.Lin, Bank.Mint.baseLin, hx, puncture_at_zero]
  simp only [Site.Lin, Bank.Mint.baseLin, puncture_eq _ hx, Pi.neg_apply, hj,
    Pi.zero_apply, Pi.add_apply]
  rw [House.cut_congr .rfl .rfl (EventuallyEq.rfl.add hv)]

lemma run_echo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Hy (Duo (X4 → E))} (h : Wide w .run F) (i : Bool) :
    Ev (Echo w.site.ticks (F i)) := by
  filter_upwards [h.twist] with _ t x
  by_cases hx : x = 0
  · rw [hx, dy, smul_zero]
  simpa only [show Ask.run.z = 1 from rfl, rotate_one] using t x hx i

private def Solved (w : Theater) (f h : Hy Fabric) : Prop :=
  Ev (Echo w.site.ticks h ∧ IsCd ∞ h ∧ EqOn (w.site.Lin h 0 0) f w.site.tiles)

namespace Stage

variable (hw : Stage w) (ht : Ev (Sheltered w.settle)) {f : Hy Fabric} [Sense]
include hw ht

private lemma first (hp : Wide w .run (fun _ => f)) :
    ∃ h : Hy Fabric, Solved w f h ∧ Charge w 1 h := by
  let z : Hy Kit := solve w.settle Ask.run.cue Ask.run.z (fun _ => f) 0 0
  have d : Delivery w .run (fun _ => f) 0 0 z := hw.deliver run hp .zero .zero
  obtain ⟨q, t⟩ := d.silence (.of_forall fun _ _ _ => rfl)
  refine ⟨z.1 false, ?_, run.slow d.wide false⟩
  filter_upwards [ht, run_echo d.wide false, run.cd d.wide false, q, t, d.lin]
    with _ ht e c q t l
  refine ⟨e, c, fun x hx => Eq.trans ?_ (congrFun (l false) x)⟩
  have h := ht x hx
  exact lin_local _ _ (mem_of_superset h (fun _ hy => q false hy)) (t false (mem_of_mem_nhds h))

private lemma single (hf : Fleck w f) (n : ℕ) :
    ∃ h : Hy Fabric, Solved w f h ∧ Charge w (w.scale.a ^ n) h := by
  let a : Hy ℝ := w.scale.a ^ n
  have ha : Ev (a ≠ 0) := w.scale.a_pos.mono fun ha => pow_ne_zero n ha.ne'
  have hp : Wide w .run (fun _ => a⁻¹ • f) := by
    refine run.wide ?_ ?_ (fun _ x hx => cj_div ha (hf.2 x hx n))
    · filter_upwards [hf.1] with _ hf x _ i
      simp only [Pi.smul_apply, hf.1 x, show Ask.run.z = 1 from rfl, rotate_one]
    · filter_upwards [hf.1] with _ hf i
      rw [Pi.smul_apply, hf.2, smul_zero]
  obtain ⟨h, s, c⟩ := hw.first ht hp
  refine ⟨a • h, ?_, (c.smul (.refl a)).mono (.of_ev_eq (.of_forall (mul_one _)))⟩
  filter_upwards [s, ha] with _ s ha
  refine ⟨s.1.post (a • ·), s.2.1.const_smul _, fun x hx => ?_⟩
  rw [lin_scale, s.2.2 hx, Pi.smul_apply, smul_inv_smul₀ ha]

lemma tile (hf : Fleck w f) :
    ∃ h : Hy Fabric, Fleck w h ∧ Ev (EqOn (w.site.Lin h 0 0) f w.site.tiles) := by
  have p : Plateau (Solved w f) :=
    Plateau.ev (fun h => Echo w.site.ticks h ∧ IsCd ∞ h ∧ EqOn (w.site.Lin h 0 0) f w.site.tiles)
  obtain ⟨h, g⟩ := Plateau.diag (fun n => p.and (plateau_charge w (w.scale.a ^ n))) (fun n => by
    obtain ⟨h, s, c⟩ := hw.single ht hf n
    exact ⟨h, fun _ hm => ⟨s, c.mono (pow_bound w.scale hm)⟩⟩)
  have s := (g 0).1
  exact ⟨h, ⟨s.mono fun h => ⟨h.1, h.2.1.at_zero⟩,
    fun _ hx n => (g n).2.cj (s.mono fun h => h.2.1) hx⟩, s.mono fun h => h.2.2⟩

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim
