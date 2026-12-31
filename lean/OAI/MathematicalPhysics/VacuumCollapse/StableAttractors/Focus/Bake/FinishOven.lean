module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.FinishScore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Wide
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Mock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Oculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BookAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.UnitThrough
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Rows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Harmonic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusPlotAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.WideAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.ScrollEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Health
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTubeLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.PortsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Eval
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

/-!
# Baking a focused solution

From an atlas (via widening) to a `Mock.Prepared`.
We use:

* `M` the actual mock solution, now a single field with variation parameter;
* `S` the wide scroll, so `paper S w.ink` is a plot of canvases.
  `M` is exactly this evaluation near house points.
  (The identities are literal even though estimates are asymptotic.)
* At points in the wide corner rooms, `M` also has a literal corner expression.

At lit points, the engine theory of `Finish.Score` works.
At the rest we use the ready-coil estimates of `Corner.Eval`
(in each case the data are already coordinated between all the corner rooms
and the exterior; here it's estimates and leading terms).
We conclude that the resulting actual residuals, in particular at the vertices,
are sufficiently small for preparation, the input to the H6 corrections.

We also make available the estimates on the wide amplitudes (including
leading Taylor coefficients read off from the matching scrolls) for use
after such corrections. Everything here is common to probe, train and carve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Bake

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Set Topology

open scoped Dominance
open ER Gauge
open scoped Accelerate

/-! ## Opening amplitudes and plot equations -/

section Scroll

open Rows

variable {c : Source.Config}

/-- Scroll amplitude, in spacetime-then-angle order. -/
def aria (s : Scroll c) (e : Two) (z : Cyl) := s.V e z.2 z.1

/-- Plot evaluator. -/
def paper (s : Scroll c) (d : Codes) (e : Two) : Canvas :=
  ⟨e.1 ^ 4, Book.eval e d, (s.plot e).metric, s.phi e, aria s e⟩

variable {s : Scroll c} {x : Sp}

/-! ### Smoothness and equations of the evaluated pencil -/

private structure Valid (j : Job c) (s : Scroll c) (d : Codes) : Prop where
  ok : s.OK
  ink : Book.OK d
  metric (t) : COn ⊤ (s.metric t) j.arena

variable {j : Job c} {d : Codes} {z : Tick} {want : Prop} {S : Set Sp}

private lemma through (h : Valid j s d) (p : World.LocalPanel j x s d z want S)
    {y : Sp} (hy : y ∈ S) :
    UnitThrough z y d.P s.G s.phase.sheet s.amp
      (fun e l x => Book.eval e d x l) (fun e => (s.plot e).metric) s.phi (aria s) where
  ports l := Codes.P_through h.ink l y z
  metric l := .of_forall fun _ => h.ok.toOK.G_through l _ z
  phase := .of_forall fun _ => Book.sheet_through h.ok.phase _ _
  amplitude _ := .of_forall fun _ => h.ok.V_through _ _ _
  metric_c :=
    Book.eval_c_joint h.ok.metric contDiffAt_fst fun t =>
      (h.metric t y (p.arena hy)).comp _ contDiffAt_snd
  phase_c :=
    Book.eval_c_joint h.ok.phase contDiffAt_fst fun t =>
      (p.phase t y hy).comp _ contDiffAt_snd
  amplitude_c := h.ok.V_joint (fun t => p.amp t y hy) 0

private lemma through_zero {f : Sheet} {a : ℝ → Two → ℝ}
    (h : Through z (atPt x f) a)
    (hp : ∀ t : Tone, t.tick ≤ z → coef t f x = 0)
    (b θ : ℝ) : plotCoeff z (fun u => b * a θ u) = 0 := by
  have through : EqThrough z (atPt x f) 0 := by
    intro t ht
    rw [coef_zero]
    exact hp t ht
  exact (plotCoeff_const_smul z b (h.reg θ)).trans
    (by rw [h.zero_iff.mp through z le_rfl θ, smul_zero])

private lemma wave_zero (h : Valid j s d) (p : World.LocalPanel j x s d z want S)
    (l : IdS) (r : ℝ) {y} (hy : y ∈ S) (θ : ℝ) :
    plotCoeff z (fun e => ((paper s d e).Q r (y, θ)).wave l) = 0 := by
  simp only [Canvas.Q, Pencil.dil_wave, Pi.smul_apply, smul_eq_mul]
  exact through_zero ((through h p hy).wave l) (fun t ht => p.wave t ht l hy) _ _

private lemma eik_zero (h : Valid j s d) (p : World.LocalPanel j x s d z want S)
    (hw : want) (r : ℝ) {y} (hy : y ∈ S) (θ : ℝ) :
    plotCoeff z (fun e => ((paper s d e).Q r (y, θ)).eik) = 0 := by
  simp only [Canvas.Q, Pencil.dil_eik]
  exact through_zero (through h p hy).eik (fun t ht => p.eik t ht hw hy) _ _

/-! ### Taylor estimates and leading coefficients -/

section

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Gauge}
  {f g j : ℋ (E → F)} {x : ℋ E} {c : ℋ (ι → ℝ)} {s : ℋ ℝ}

lemma sym_j (h : P.Sym ⊤ f x c s) (e : Ev (JEq x ⊤ f g)) : P.Sym ⊤ g x c s :=
  ⟨.of_ev (e.mono fun h => h.right), fun w hw _ =>
    (h.bound w hw).congr (e.mono fun h => h.jets w hw)⟩

lemma sym_equal (h : P.Sym ⊤ f x c s) (e : Ev (f = g)) : P.Sym ⊤ g x c s :=
  h.congr (e.mono fun e => e.symm ▸ EventuallyEq.refl _ _)

lemma sym_trans (h : P.Sym ⊤ (f-g) x c s) (k : P.Sym ⊤ (g-j) x c s) :
    P.Sym ⊤ (f-j) x c s :=
  sym_equal (h.add k) (Ev.all (sub_add_sub_cancel _ _ _))

variable [Fintype ι]

lemma sym_step (h : P.Sym ⊤ (f-g) x c s) (e : Ev (JEq x ⊤ g j)) : P.Sym ⊤ (f-j) x c s := by
  refine sym_trans h (sym_j .zero ?_)
  evt [e]
  change JEq x ⊤ 0 _
  simpa using (JEq.refl e.left).sub e

lemma jet_smul {f g : E → F} {x : E}
    (e : JEq x ⊤ f g) (a : ℝ) : JEq x ⊤ (a • f) (a • g) :=
  e.post (p := fun v => a • v) (contDiffAt_const.smul contDiffAt_id)

private lemma drift {b : ℋ (Book (E → F))} {A : ℋ ℝ} (n : ℕ)
    (hok : Ev (b.OK))
    (hq : Ev (∀ j, 1 ≤ j → j ≤ n → b ⟨j, false⟩ = 0))
    (he : ∀ t : ℋ ℝ, line A t →
      P.Sym ⊤ (fun z => b.eval z.1 z.2) ((t, 0), x) (Sum.elim 1 c) 1) :
    P.Sym ⊤ (b.eval (A, 0)-b 0) x c (A^(n+1)) := by
  have h := plot_value (n+1) he
  simp only [mul_one] at h
  apply sym_equal h
  evt [hok, hq]
  funext y
  simp only [plotPart, Book.plotCoeff_eval_at hok, Finset.sum_range_succ', Pi.sub_apply]
  rw [Finset.sum_eq_zero (fun i hi => by
    rw [hq _ (Nat.succ_pos i) (Finset.mem_range.mp hi), Pi.zero_apply, smul_zero])]
  rw [zero_add, pow_zero, one_smul]
  rfl

end

/-- An amplitude coefficient written in terms of its harmonics. -/
def riff (s : Scroll c) (t : Tick) (z : Cyl) : Ten ℝ :=
  fun l => (harmonic t z.2 (atPt z.1 (s.amp l))).re

lemma riff_match {e : Tick} {g : ℤ → Sp → Ten ℂ}
    (h : ∀ t : Tone, t.tick = e → JEq x ⊤ (s.A t) (g t.k)) (θ : ℝ) :
    JEq (x, θ) ⊤ (riff s e)
      (fun z l => (∑ t ∈ e.tones, t.cis z.2 * g t.k z.1 l).re) := by
  refine JEq.pi fun l => ?_
  have ht : JEq (x, θ) ⊤ (fun z => ∑ t ∈ e.tones, t.cis z.2 * s.A t z.1 l)
      (fun z => ∑ t ∈ e.tones, t.cis z.2 * g t.k z.1 l) := by
    rw [← Finset.sum_fn, ← Finset.sum_fn]
    refine sum_induction₂ _ (fun h₁ h₂ =>
      (h₁.prodMk h₂).post (p := fun y => y.1 + y.2) (contDiffAt_fst.add contDiffAt_snd))
      (JEq.refl contDiffAt_const) ?_
    intro t ht
    have ja := (h t (Tick.mem_tones.mp ht)).pre (y := (x, θ)) contDiffAt_fst
    exact ((JEq.refl contDiffAt_snd).prodMk ja).post
      (p := fun r => t.cis r.1 * r.2 l)
      ((t.cis_c.contDiffAt.comp _ contDiffAt_fst).mul (CAt.pi_iff.mp contDiffAt_snd l))
  exact ht.post (p := Complex.re) Complex.reCLM.contDiff.contDiffAt

def Muted (s : Scroll c) (e : Tick) :=
  ∀ t : Tone, t.tick < e → s.A t = 0

private lemma part_mute (hs : s.OK) {n : ℕ} {δ : Bool} (h : Muted s ⟨n, δ⟩) (A : ℝ) :
    plotPart (Function.uncurry (aria s)) n δ A = 0 := by
  funext z
  apply Finset.sum_eq_zero
  intro i hi
  replace hi := Finset.mem_range.mp hi
  change A^i • plotCoeff _ (fun e => s.V e z.2 z.1) = _
  rw [hs.V_tc_sum, Finset.sum_eq_zero, smul_zero]
  intro t ht
  have h := h t (by
    rw [Tick.mem_tones.mp ht]
    exact lt_of_le_not_ge ⟨hi.le, le_rfl⟩ fun h => hi.not_ge h.1)
  funext l
  simp [h]

def extract (s : Scroll c) (δ : Bool) (A : ℝ) : Cyl → Ten ℝ :=
  if δ then (fun z => deriv (fun y => aria s (A, y) z) 0)
  else aria s (A, 0)

section

variable {s : ℋ (Scroll c)} {z : ℋ Cyl} {A : ℋ ℝ}
  {P : Gauge} {d : ℋ (Coord → ℝ)} {r : ℋ ℝ}

/-- Amplitude and its leading term (value or variation). -/
lemma recital (e : Tick) (hok : Ev s.OK) (hq : Ev (Muted s e))
    (ha : ∀ t : ℋ ℝ, line A t →
      P.Sym ⊤ (Function.uncurry (aria s)) ((t, 0), z) (Sum.elim 1 d) r) :
    P.Sym ⊤ (extract s e.δ A) z d (A^e.n*r) ∧
      P.Sym ⊤ (extract s e.δ A - A^e.n • riff s e) z d (A^(e.n+1)*r) := by
  obtain ⟨n, δ⟩ := e
  have h (m : ℕ) : P.Sym ⊤ (extract s δ A -
      plotPart (Function.uncurry (aria s)) m δ A) z d (A^m*r) := by
    cases δ
    · exact plot_value m ha
    · exact plot_variation m ha
  constructor
  · apply sym_equal (h n)
    evt [hok, hq]
    rw [part_mute hok hq, sub_zero]
  · apply sym_equal (h (n+1))
    evt [hok, hq]
    congr 1
    funext y
    rw [plotPart, Finset.sum_range_succ]
    change plotPart (Function.uncurry (aria s)) n δ A y +
      A^n • plotCoeff _ (fun e => s.V e y.2 y.1) = _
    rw [part_mute hok hq, hok.V_tc, Pi.zero_apply, zero_add]
    rfl

end

/-! ### Algebra helpers (for probes) -/

lemma eval_constant {F : Type} [AddCommGroup F] [Module ℝ F] {b : Book F}
    (h : ∀ z : Tick, z ≠ 0 → b z = 0) (e : Two) :
    b.eval e = b 0 := by
  rw [Book.eval_sum {0} (by simpa)]
  simp [Tick.mono]

lemma row_support {E : Type} [Zero E] {f : Rows E} (h : Rows.Finite f) :
    ∃ S : Finset Tone, ∀ t ∉ S, coef t f = 0 :=
  ⟨h.finite_support.toFinset, fun _ ht =>
    of_not_not (fun hne => ht (Set.Finite.mem_toFinset _ |>.mpr hne))⟩

lemma lin_sheet {f : Sheet} (hf : Rows.Finite f)
    (h : ∀ t : Tone, t.δ ≠ true → coef t f x = 0) (A y θ : ℝ) :
    Sheet.eval (A, y) θ f x = y * Sheet.eval (A, 1) θ f x := by
  obtain ⟨S, hS⟩ := row_support hf
  simp only [Sheet.eval_sum S hS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t.δ = true
  · simp only [Tick.mono, Tone.tick_n, Tone.tick_δ, ht, Bool.toNat_true, pow_one, mul_one]
    ring
  · simp [h t ht]

end Scroll

open Wedge
variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale}
  {pin : Bool} {b : ℝ} {u : ℋ (Harp j)} {r : ℋ Target} {w : ℋ (World j)}
  {x : ℋ Sp}

local notation "ω" => (K.val)
local notation "M" => (World.mock v K.val w)
local notation "S" => (World.wide v w)

/-! ## The evaluator built from an atlas

On lit points all hypotheses on an Engine are satisfied. We also record
opening estimates at house points.
-/

def beginning (j : Job c) (pin : Bool) : Tick := ⟨j.order, !pin⟩

/-- Inputs sufficient for the common estimates: atlas with or without pins,
a solo in the latter (probe) case. -/
structure Batch (v : j.Venue) (K : Scale) (pin : Bool) (b : ℝ) (u : ℋ (Harp j))
    (r : ℋ Target) (w : ℋ (World j)) : Prop where
  g : Ground j
  s : v.Sound
  seams : pin = true → v.Seams
  pos : 0 < j.order
  width : b ∈ Ico 0 (j.w/8)
  harp : Harp.OK j K b u
  adm : Admissible j K r
  book : World.Atlas v K pin b (beginning j pin) u r w
  solo : pin = false → Ev (World.Solo v w)

/-! ### Prices and background geometry -/

lemma soundD (hg : Ground j) : j.D.Sound := by
  obtain ⟨_, h⟩ := hg.deck.nest.sturdy
  exact h.toSound

lemma unit_rate (K : Scale) (hg : Ground j) (hx : Ev (x ∈ j.arena)) (i : Ax) :
    K.g.Dom (1 : ℋ ℝ) (j.cost x i) := by
  apply Dom.of_le
  evt [hx]
  rw [norm_one]
  exact (j.cost_mem (soundD hg) hx.2 i).1.trans (le_abs_self _)

lemma budget (K : Scale) (hg : Ground j) (hx : Ev (x ∈ j.arena)) :
    Budget K.g (j.ρ x) (j.cost x) := by
  have g := soundD hg
  refine ⟨hx.mono (fun h => (j.ρ_mem g h.2).1), Dom.of_le ?_, fun i => Dom.of_le ?_⟩
  · exact Ev.all (by intro; simpa [abs_of_nonneg (j.ρ_bound g x).1] using (j.ρ_bound g x).2)
  · evt [hx]
    have hr := (j.ρ_mem g hx.2).1
    obtain ⟨lo, hi⟩ := j.cost_mem g hx.2 i
    rw [abs_one, Real.norm_of_nonneg (mul_nonneg hr.le (zero_le_one.trans lo))]
    rwa [← le_inv_mul_iff₀ hr, mul_one]

lemma cheap (K : Scale) (hg : Ground j)
    (stay : ∃ y ∈ j.arena, Cv x y) (i : Ax) : K.g.Dom (j.cost x i) 1 := by
  obtain ⟨_, hy, h⟩ := stay
  exact j.cost_local (soundD hg) hy.2 h i

section Outer

variable [c.Ready]

lemma root_id (K : Scale) [Cur] : a K.val ^4 = K.val⁻¹ := by
  rw [a, ← Real.rpow_mul_natCast K.pos.le]; norm_num; exact Real.rpow_neg_one _

lemma unit_pair {t : ℋ ℝ} (ht : line (a ω) t) : Ev (‖(t, (0 : ℝ))‖ ≤ 1) := by
  evt [ht]
  have hpos : 0 < a ω := Real.rpow_pos_of_pos K.pos _
  have h : a ω ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos K.one_lt.le (by norm_num)
  simpa [Prod.norm_def] using ht.trans ((abs_of_pos hpos).le.trans h)

private lemma cv_a {E : Type} [NormedAddCommGroup E] {f : ℋ E} {n : ℕ}
    (hn : 0 < n) (h : K.g.Dom f (a ω ^ n)) : Cv f 0 := by
  rw [cv_zero_iff]
  unfold a at h
  dominance only [h, hn]

/-! ### Wide scroll estimates and engine hypothesis -/

namespace Batch
variable (h : Batch v K pin b u r w)
include h

omit [c.Ready] in
lemma packed : Scroll.Packed v K w.scroll :=
  h.book.packed (by linarith only [h.s.pos, h.width.2])

lemma display : World.Display v K pin b (beginning j pin) u w :=
  h.book.display h.g h.s h.seams h.width h.harp

lemma house (hx : v.Lit x) : j.House b x :=
  h.s.lit_house h.g h.width.2 hx

omit [c.Ready] in
private lemma quiet :
    Ev (∀ t, t ≤ ⟨j.order, false⟩ → t ≠ 0 → w.scroll.chord t = 0) := by
  simp only [←Finset.mem_Iic]
  refine (Ev.forall_mem_finite (Finset.finite_toSet _)).mpr fun t ht => Ev.imp_iff.mpr fun hn => ?_
  have hlt := Finset.mem_Iic.mp ht
  have hle : t ≤ beginning j pin := hlt.trans ⟨le_rfl, bot_le⟩
  exact (h.book.opening.quiet t hle (Ev.const_iff.mp hn)).mono fun q => q.1

omit [c.Ready] in
lemma metric_zero : Ev (w.scroll.metric 0 = j.base.pull) :=
  h.book.chord.mono fun e => congrArg Prod.fst e

lemma slow_drift (hx : Ev (x ∈ j.arena)) :
    K.g.Sym ⊤ (((S).plot (a ω, 0)).metric - j.base.pull) x (j.cost x) (j.drift ω) := by
  have est := drift (A := a ω) j.order (h.packed.neat.mono fun h => h.metric)
    (by
      evt [h.quiet] with g
      exact fun i h l => congrArg Prod.fst
        (g ⟨i, false⟩ ⟨l, le_rfl⟩ (fun e => (Nat.ne_of_gt h) (congrArg Tick.n e))))
    (fun _ ht => h.packed.metric_est h.g (unit_pair ht) hx)
  exact sym_equal est (h.metric_zero.mono fun he => congrArg (_ - ·) he)

private lemma slow_small (hx : Ev (x ∈ j.arena)) :
    Cv (((S).plot (a ω, 0)).metric x - j.base.pull x) 0 :=
  cv_a (Nat.succ_pos _) (h.slow_drift hx).val

private lemma depth (t : ℋ Tick) (ht : Ev ((S).Touched t)) : K.g.Dom (t.n : ℋ ℝ) 1 := by
  dominance only [h.display.depth t ht]

private lemma phi_est (hx : v.Lit x) (t : ℋ ℝ) (ht : line (a ω) t) :
    K.g.Sym ⊤ (fun z => (S).phi z.1 z.2) ((t, 0), x) (Sum.elim 1 (j.cost x)) 1 :=
  Book.eval_est (h.display.ok.mono fun h => h.phase)
    (fun z hz => h.depth z (hz.mono fun h => .inr (.inl h)))
    (h.display.phase _ hx) (unit_pair ht)

lemma amp_est (hx : j.House b x) (θ t : ℋ ℝ) (ht : line (a ω) t) :
    K.g.Sym ⊤ (Function.uncurry (aria S)) ((t, 0), x, θ)
      (Sum.elim 1 (j.fees x)) (j.ρ x ^ j.m) := by
  apply Sym.pi
  intro l
  exact Sheet.eval_est (h.display.ok.mono fun h => h.finite l)
    (fun i hi => h.depth i.tick (hi.mono fun g => .inr (.inr ⟨i, rfl,
      fun he => g (funext fun _ => congrFun (congrFun he _) l)⟩)))
    (fun i => (h.display.amp _ hx i).apply l) (unit_pair ht) θ

lemma aria_quiet (hx : j.House b x) (θ : ℋ ℝ) :
    K.g.Sym ⊤ (extract S (!pin) (a ω)) (x, θ) (j.fees x) (a ω ^ j.order * j.ρ x ^ j.m) :=
  (recital (beginning j pin) h.display.ok h.display.mute (h.amp_est hx θ)).1

lemma phase_bound (hx : j.Optic x) (i : j.Id) (n : ℋ ℤ)
    (hi : Ev (j.echo (-n) x ∈ (j.beam i).tube j.G j.w)) :
    K.g.Sym ⊤ ((S).phi (a ω, 0) - (j.beam i).phase ∘ j.echo (-n)) x (j.cost x) (j.drift ω) :=
  sym_step
    (drift j.order (h.display.ok.mono fun h => h.phase)
      (h.display.quiet.mono fun g _ h l => g _ ⟨l, bot_le⟩
        (fun e => (Nat.ne_of_gt h) (congrArg Tick.n e)))
      (h.phi_est (.inl hx)))
    ((h.display.lead _ hx i n hi).mono fun h => h.1)

lemma lead (hx : j.Optic x) (i : j.Id)
    (hi : Ev (x ∈ (j.beam i).tube j.G j.w)) :
    Ev (JEq x ⊤ ((S).phase 0) (j.beam i).phase ∧
      ∀ t : Tone, t.tick = beginning j pin → JEq x ⊤ ((S).A t) (v.strum u i t.k)) := by
  have hz : j.echo (-0) = id := funext fun _ => by simp [Job.echo_zero]
  simpa only [hz, Function.comp_id] using h.display.lead _ hx i 0
    (by simpa only [hz, id_eq] using hi)

lemma dark (hx : j.House b x) {e : ℝ} (he : b < e) (hd : Ev (x ∉ j.tubes e)) :
    Ev (∀ᶠ y in 𝓝 x, ∀ z θ, aria S z (y, θ) = 0) := by
  evt [h.display.ok, h.display.aim _ hx _ he hd] with ok aim
  exact ok.blackout aim

omit [c.Ready] in
private lemma missing (hx : v.Lit x) (ho : ¬ j.Optic x) :
    Ev (x ∉ j.tubes j.w) := by
  have ext : Ev (x ∈ v.exterior) :=
    (hx.resolve_left ho).mono fun g =>
      ⟨g.1, fun bad => g.2 (Job.boxes_mono (by linarith only [h.s.half_pos]) bad)⟩
  exact Ev.not_iff.mpr fun he =>
    ho (h.s.optic_of_exterior h.g.deck ((ext.and he).mono fun p => p))

private lemma valid : Ev (Valid j S w.ink) := by
  evt [h.display.ok, h.book.ink_ok, h.book.neat] with ok ink neat
  exact ⟨ok, ink, neat.smetric⟩

lemma engine (hx : v.Lit x) :
    Engine K (a ω) x (j.cost x) (j.ρ x) j.m (j.Optic x) (paper S w.ink) := by
  have hh := h.house hx
  refine
    { root := Ev.all (root_id K)
      budget := budget K h.g hh.1
      exponent := h.g.m_nonneg
      period := Ev.all fun _ => rfl
      ports := fun t ht =>
        Book.eval_est h.book.ink_ok
          (fun z hz => by dominance only [h.book.receipt.depth z hz])
          (fun z => (h.book.receipt.bound z x hh.1).cost (unit_rate _ h.g hh.1))
          (unit_pair ht)
      slow := fun _ ht => h.packed.metric_est h.g (unit_pair ht) hh.1
      met := TrueMet.transfer
        (h.g.deck.pull_origin (hh.1.mono fun g => g.1.1.1)).2 (h.slow_small hh.1)
      phi := h.phi_est hx
      amp := fun t ht θ => h.amp_est hh θ t ht
      wave := ?_
      eik := ?_
      mute := fun ho => h.dark hh (by linarith only [h.width.2, h.s.pos]) (h.missing hx ho) }
  · intro l z
    evt [h.valid, h.display.panel _ hx z] with g p
    obtain ⟨_, p⟩ := p
    exact ⟨_, p.thick p.mem, fun _ hy => wave_zero g p l _ hy⟩
  · intro ho z
    evt [h.valid, h.display.panel _ hx z] with g p
    obtain ⟨_, p⟩ := p
    exact ⟨_, p.thick p.mem, fun _ hy => eik_zero g p ho _ hy⟩

private lemma notebook (hx : j.House b x) :
    Ev (∀ᶠ y in 𝓝 x, ∀ z, (M).metric z y =
      (paper S w.ink (a ω, z)).wave ω 0 y) := by
  evt [h.display.house _ hx] with g
  filter_upwards [g] with y hy z
  rw [hy, Canvas.wave, add_zero, Canvas.val]
  rw [show (paper S w.ink (a ω, z)).period = ω⁻¹ from root_id K]
  rfl

end Batch

/-- Pointwise estimates needed to produce a prepared Mock.
Either wide room or Engine estimates suffice. -/
private structure Fired (j : Job c) (K : Scale) (x : ℋ Sp) (m : ℋ (Mock c)) (d : ℋ Codes) : Prop where
  small : Cv (m.metric 0 x - j.base.pull x) 0
  bound : K.g.Sym ⊤ (Function.uncurry m.metric) (0, x) (fast K (Sum.elim 1 (j.cost x))) 1
  numerator (q : ℝ) :
    K.g.Sym ⊤ (m.numerator K.val d 0) x (j.cost x) (K.val ^ q / j.ρ x ^ 100) ∧
    K.g.Sym ⊤ (fun y => deriv (fun z => m.numerator K.val d z y) 0)
      x (j.cost x) (K.val ^ q / j.ρ x ^ 100)

private lemma Batch.fired_lit (h : Batch v K pin b u r w) (hx : v.Lit x) : Fired j K x M w.ink := by
  have motor := (h.engine hx).motor
  have hh := h.house hx
  constructor
  · have sm := motor.small
    have sl := h.slow_small hh.1
    apply (show Cv ((paper S w.ink (a ω, 0)).wave ω 0 x - j.base.pull x) 0 from ?_).congr_ev
    · evt [h.notebook hh] with g
      rw [g.self_of_nhds 0]
    change Cv ((paper S w.ink (a ω, 0)).wave ω 0 x - ((S).plot (a ω, 0)).metric x) 0 at sm
    simpa using! sm.add sl
  · refine motor.coarse.congr ?_
    evt [h.notebook hh] with g
    exact (continuousAt_snd.eventually g).mono fun _ he => he _
  intro q
  have z : K.g.Sym ⊤ (Function.uncurry ((M).numerator ω w.ink)) (0, x)
      (Sum.elim 1 (j.cost x)) (ω ^ q / j.ρ x ^ 100) (first _) := by
    refine ((motor.resid q).mono
      (by dominance only [motor.budget.pos, motor.budget.bound])).congr ?_
    evt [h.notebook hh] with g
    filter_upwards [continuousAt_snd.eventually g.eventually_nhds] with y e
    exact (paper S w.ink (a ω, y.1)).resid_congr (e.mono fun _ he => he y.1)
  exact ⟨get_value z, by simpa only [Pi.one_apply, mul_one] using! get_var z⟩

end Outer

open Veil Rows Corner

/-! ### Reading the port and slow slots of a coil -/

section

variable {w : World j}

private lemma eval_bg {f : Book ScalF} (hf : f.OK) {g : Sheet} (hg : Rows.Finite g)
    {x y : Sp} (eq : ∀ t, coef t g y = coef t f.sheet x) (e : Two) :
    Sheet.eval e 0 g y = f.eval e x := by
  rw [←Book.sheet_eval hf e 0, Sheet.eval_eq hg, Sheet.eval_eq (Book.sheet_finite hf),
    show atPt y g = atPt x f.sheet from Rows.ext eq]

private lemma port_bg {i : j.Id} {n : ℤ}
    (hw : Book.OK w.ink) (fin : ∀ l, Rows.Finite (w.coil i n l))
    (k y : ℝ) (l) (x : Sp) :
    (w.coil i n).regular k y (.port l) x =
      Book.eval (a k, y) w.ink (j.here i n x) l :=
  (eval_bg (hf := hw.field l) (fin _) (fun _ => rfl) _).trans
    (Book.eval_field hw _ _ _)

private lemma met_bg {i : j.Id} {n : ℤ}
    (hw : w.scroll.metric.OK) (fin : ∀ l, Rows.Finite (w.coil i n l))
    (k y : ℝ) (l) (x : Sp) :
    (w.coil i n).regular k y (.bulk l) x =
      w.scroll.metric.eval (a k, y) (j.here i n x) l :=
  (eval_bg (hw.field l) (fin _) (fun _ => rfl) _).trans (Book.eval_field hw _ _ _)

end

private lemma echo_read {m : Mock c} {x : Sp} {n : ℤ} {w : World j} {k y} {f : TenF}
    (hx : m.metric y =ᶠ[𝓝 x] f ∘ j.echo n) :
    m.numerator k w.ink y x =
      let p := Book.eval (a k, y) w.ink x
      driven (p.input f (j.echo n x)) p.drive := by
  have jet (u) : pds u (m.metric y) x = pds u f (j.echo n x) :=
    (pds_congr u hx).trans (congrFun (pds_comp_add_right u f _) x)
  simp only [Mock.numerator, Ports.input, grad4_eq_of_jets (fun u _ => jet u),
    hes4_eq_of_jets (fun u _ => jet u), hx.self_of_nhds, Function.comp_apply]

variable [c.Ready]

-- Here the mock residual is the corner one in local coordinates;
-- echo is translation, so no matrix to pull through.

private lemma num_eq (hg : Ground j) (hs : v.Sound)
    {m : Mock c} {k : ℝ} {x : Sp} {i : j.Id} {n : ℤ} {w : World j}
    (hx : x ∈ v.wideRoom i n) (ink : Book.OK w.ink) (fin : ∀ l, Rows.Finite (w.coil i n l))
    (y : ℝ) (hm : m.metric y =ᶠ[𝓝 x] (w.coil i n).metric (v.hub i b) k y ∘ v.into i n) :
    m.numerator k w.ink y x =
      (w.coil i n).residual (v.hub i b) k y (v.into i n x) := by
  let f := (w.coil i n).metric (v.hub i b) k y ∘ (v.hub i b).ax.localize
  rw [funext (v.into_eq i n)] at hm
  rw [echo_read (f := f) (n := -n) hm]
  have hy := hs.room_full hg hx
  have lab : (v.hub i b).ax.lab (v.into i n x) = j.echo (-n) x := hs.room_lab hg i n hy
  simp only [Coil.residual, Coil.input, port_bg ink fin, hs.here_into hg i n hy, lab]
  rw [v.into_eq]
  rfl

/-! ### Solo primal value in a room -/

omit [c.Ready] in
private lemma blend_zero {c' : Coil} {h : Hub} (k θ : ℝ) {x : Sp}
    (fin : ∀ l, Rows.Finite (c' l)) (hx : x ∈ h.dom) (l : Front)
    (hz : ∀ f : Face, ∀ t : Tone, t.δ ≠ true →
      Vanishes (f.zone h) (c' (.front f l)) t) :
    c'.blend k 0 l θ x = 0 := by
  have hr : 0 ≤ rad x := Real.sqrt_nonneg _
  have hy : dilate k x ∈ h.cyl := by
    change |x 0 - h.t| + 4 * rad x < h.R at hx
    change |x 0 - h.t| < h.R
    linarith only [hx, hr]
  unfold Coil.blend
  rw [lin_sheet (fin _) (fun t ht => hz .inner t ht _ hy), zero_mul, mul_zero, zero_add]
  rcases hr.eq_or_lt with hr|hr
  · have hv : veil k x = 1 := by simp [veil, ←hr]
    rw [hv, sub_self, zero_mul]
  rw [lin_sheet (fin _) (fun t ht => hz .outer t ht x ⟨hx, hr⟩), zero_mul, mul_zero]

private lemma quiet_coil (hg : Ground j) (hs : v.Sound)
    {x : Sp} {i : j.Id} {n : ℤ} {w : World j}
    (hx : x ∈ v.wideRoom i n) (fin : ∀ l, Rows.Finite (w.coil i n l))
    (ok : w.scroll.metric.OK) (solo : World.Solo v w) (b k : ℝ) :
    (w.coil i n).metric (v.hub i b) k 0 (v.into i n x) = w.scroll.metric 0 x := by
  have hy := hs.room_full hg hx
  funext l
  rw [Coil.metric, met_bg ok fin, hs.here_into hg i n hy,
    eval_constant (b := w.scroll.metric) (fun t ht => congrArg Prod.fst (solo.quiet t ht).1),
    blend_zero _ _ fin hy _ (fun f t _ => solo.sing i n f l t),
    blend_zero _ _ fin hy _ (fun f t ht => solo.amp i n f l t (fun h => ht h.1))]
  simp

/-! ### Estimates at a room -/

lemma fits_uniform {E F ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ]
    {x : ℋ E} {f : ℋ (E → F)} (h : K.g.Fits ⊤ f x 1 1) :
    K.g.Fits ⊤ f x (fun _ => ω) (fun _ => ω) := by
  refine ⟨h.uc, fun l i hl hlen _ => ?_⟩
  have hd := h.bound l i hl hlen
  simp only [Pi.one_def, List.map_const', List.prod_replicate] at hd ⊢
  dominance only [hd, List.length_pos_iff.mpr hl]

namespace Batch

lemma hub (h : Batch v K pin b u r w) (i : j.Id) : (v.hub i b).Good :=
  h.s.hub_good h.g.deck ⟨h.width.1, by linarith only [h.width.2, h.s.pos]⟩ i

section

variable {i : j.Id} {n : ℋ ℤ} (h : Batch v K pin b u r w) (hx : Ev (x ∈ v.wideRoom i n))
include h hx

lemma dom : Ev (v.into i n x ∈ (v.hub i b).dom) :=
  hx.mono fun hx => h.s.room_full h.g hx

lemma fit : K.g.Fits ⊤ (v.into i n) x 1 1 :=
  (h.s.into_est h.g i n x (h.dom hx)).of_ordinary.drift.fits_one

private lemma fitBoth : K.g.Fits ⊤ (fun z : ℝ × Sp => (z.1, v.into i n z.2)) (0, x) 1 1 := by
  have e : (Sum.elim 1 1 : Unit ⊕ Ax → ℝ) = 1 := Sum.elim_const_const 1
  rw [← e]
  exact Fits.fst_proj.prodMk ((h.fit hx).comp (f := Prod.snd) (x := ((0 : ℝ), x)) Fits.snd_proj)

omit [c.Ready] in
lemma near : Ev (∀ᶠ p in 𝓝 x, p ∈ v.wideRoom i n) :=
  hx.mono fun h' => (h.s.open_room h.g _ _).mem_nhds h'

lemma easy : Ev (j.cost x = 1 ∧ j.ρ x = 1) :=
  hx.mono fun hx => h.s.roomFull_easy h.g _ _ _ (h.s.room_full h.g hx)

lemma room_metric :
    Ev (∀ᶠ p in 𝓝 x, ∀ y, (M).metric y p =
      (w.coil i n).metric (v.hub i b) ω y (v.into i n p)) := by
  evt [h.near hx, h.display.room] with e m
  exact e.mono fun _ hp y => m _ _ y hp

lemma room_regular (l) :
    Ev ((w.coil i n).regular ω 0 (.bulk l) (v.into i n x) =
      w.scroll.metric.eval (a ω, 0) x l) := by
  evt [hx, h.book.neat, (h.book.ready i n).finite] with hx neat fin
  rw [met_bg neat.metric fin, h.s.here_into h.g i n (h.s.room_full h.g hx)]

private lemma room_numerator :
    Ev (∀ᶠ p in 𝓝 x, ∀ y, (M).numerator ω w.ink y p =
      (w.coil i n).residual (v.hub i b) ω y (v.into i n p)) := by
  evt [h.near hx, h.room_metric hx, h.book.ink_ok, (h.book.ready i n).finite] with e m ink fin
  filter_upwards [e, m.eventually_nhds] with p hp eq y
  exact num_eq h.g h.s hp ink fin y (eq.mono fun _ g => g y)

private lemma crude :
    K.g.Sym ⊤ (Function.uncurry (M).metric) (0, x) (fast K (Sum.elim 1 (j.cost x))) 1 := by
  have est := (h.book.ready i n).crude (h.hub i) _ (h.dom hx)
  have est := est.comp (x := ((0 : ℝ), x)) (f := fun z => (z.1, v.into i n z.2))
    (fits_uniform (h.fitBoth hx))
  apply (est.cost _).congr
  · evt [h.room_metric hx] with e
    exact (continuousAt_snd.eventually e).mono fun _ he => he _
  · intro l
    apply Dom.refl.congr_right
    evt [h.easy hx] with e
    cases l <;> simp [fast, e.1]

/-- In the probe case, primal is exactly base here too. -/
lemma room_quiet (hp : pin = false) : Ev ((M).metric 0 x = j.base.pull x) := by
  evt [hx, h.room_metric hx, (h.book.ready i n).finite, h.book.neat, h.solo hp, h.metric_zero]
    with hx m fin neat solo met
  rw [m.self_of_nhds 0, quiet_coil h.g h.s hx fin neat.metric solo, met]

lemma room_base :
    Ev (∀ᶠ p in 𝓝 x, (v.hub i b).g ((v.hub i b).ax.lab (v.into i n p)) = j.base.pull p) := by
  evt [h.near hx] with e
  filter_upwards [e] with p hp
  exact (congrArg j.base.pull (h.s.room_lab h.g i n (h.s.room_full h.g hp))).trans
    (StableAttractors.Cyl.Periodic.int_mul h.g.deck.pull_periodic _ _)

private lemma room_small : Cv ((M).metric 0 x - j.base.pull x) 0 := by
  cases pin
  · exact cv_const.congr_ev ((h.room_quiet hx rfl).mono fun he => (sub_eq_zero.mpr he).symm)
  · have ld := (h.book.ready i n).leading (h.hub i) h.pos
      (h.book.opening.tip i) (h.book.opening.starts i n) _ (h.dom hx)
    have lim := cv_a (K := K) h.pos ld.1.val
    refine lim.congr_ev ?_
    evt [h.room_metric hx, h.room_base hx] with m e
    rw [m.self_of_nhds 0, ←e.self_of_nhds]
    rfl

private lemma fired_room : Fired j K x M w.ink := by
  refine ⟨h.room_small hx, h.crude hx, fun q => ?_⟩
  have err := (h.book.ready i n).error (h.hub i) _ (h.dom hx) q
  have hx0 : Ev (x ∈ j.arena) := hx.mono fun e => h.s.room_subset h.g _ _ e
  have ht : K.g.Dom (ω^q) (ω^q / j.ρ x ^100) := by
    apply Dom.refl.congr_right
    evt [h.easy hx] with e
    simp [e.2]
  constructor
  · exact (((err.1.comp (h.fit hx)).cost (unit_rate K h.g hx0)).mono ht).congr
      ((h.room_numerator hx).mono fun m => m.mono fun _ g => g 0)
  · exact (((err.2.comp (h.fit hx)).cost (unit_rate K h.g hx0)).mono ht).congr
      ((h.room_numerator hx).mono fun m => m.mono fun _ g =>
        congrArg (fun f => deriv f 0) (funext g))

end

/-! ## Preparation -/

section Bake

variable (h : Batch v K pin b u r w)
include h

private lemma fired (hx : Ev (x ∈ j.arena)) : Fired j K x M w.ink := by
  by_cases hl : v.Lit x
  · exact h.fired_lit hl
  obtain ⟨_, _, hr⟩ := h.s.room_of_not_lit h.g hx hl
  exact h.fired_room hr

lemma basic : Mock.Basic v K pin M where
  packed := h.packed
  smooth := h.display.smooth
  exterior := h.display.exterior
  small _ hx := (h.fired hx).small
  bound _ hx := (h.fired hx).bound
  rhythm := h.book.rhythm
  periodic := h.display.periodic
  past := h.display.past

/-- Input for H6. The numerator estimate is used via the FIR bridge (`baked`). -/
lemma prepared : Mock.Prepared v K pin u r M where
  toBasic := h.basic
  baked := h.basic.baked h.g h.s h.adm h.book.receipt fun _ hx => (h.fired hx).numerator
  trench z := (h.book.runs z).dug.now
  inc t := ((h.book.runs t.tick).incident t rfl).now
  quiet z hz ne := h.quiet.mono fun e => e z hz ne
  carve ho := Ev.forall_iff.mpr fun z => (h.book.safe z).chord.carve ho

lemma settings (x : ℋ Sp) :
    K.g.Sym ⊤ (labSet ((M).play j ω 0) - labSet j.base) x 1 (j.drift ω) := by
  apply h.basic.drift h.g h.s _ _ x
  · evt [h.quiet] with e
    intro z hz le ne
    have zero := e z ⟨le, hz.le⟩ ne
    exact ⟨congrArg (fun z => z.2.1) zero, fun x _ => congrFun (congrArg Prod.fst zero) x⟩
  · evt [h.display.mute, h.display.amp_ext] with mute eq
    intro i hi lt x hx
    have lt : i.tick < beginning j pin :=
      lt_of_le_not_ge ⟨lt.le, show i.δ ≤ _ from hi ▸ bot_le⟩ (fun h => lt.not_ge h.1)
    exact (eq i hx).symm.trans (congrFun (mute i lt) x)

end Bake
end Batch

omit [c.Ready] in
lemma admiss : Admissible j K Target.zero :=
  ⟨Ev.all (fun _ _ => contDiffAt_const (c := 0)), fun _ => Sym.zero,
   Ev.all (fun _ _ => rfl), 1, zero_lt_one, Ev.all (fun _ _ => rfl)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Bake
