module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law.JetSym
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Tilt
public import Mathlib.Data.Set.Finite.List
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.March
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Halo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Short.Overtones
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Packing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Local statistics on a tape

Freeze the *actual solution slot* to two derivatives (indeed, to
any fixed order). The correction to the leading wave contributes
a slowly varying offset. We use interpolation from the estimate
of values to avoid having to directly predict solution derivatives.
Then we extend this and the covariance prediction to a power window,
so that short-line averaging can be applied.

Query the solution with a bank of sensors. One tape measures jets on
two short parallel runs. The sensors record means, mixed second moments
and higher moments.

The tapes can be prepared with just a polynomial mesh and the system
and slot, before knowing anything about the solution, local target
covariance, etc. If one has the readings (i.e., the Sample conditions
on the sensors), then the previous two approximations, and dispersion
to control reading costs, will give statistics on **all** runs:
centered moments of order one are small; centered moments of order two
are close to the static local prediction; higher moments are truly bounded.
Here we work on sufficiently short runs (`ShortLaw`); subdivision
comes later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow

open SmoothBranching.Ultra SmoothBranching.Micro SmoothBranching.Stat SmoothBranching.Stat.Rf Set
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

variable [Freq] {I J : Type} [Fintype I] [Fintype J] {ι : Indices}

section

open SmoothBranching.Stat.Rf.Freeze SmoothBranching.Ultra.March SmoothBranching.Billing

/-! ## Scaled jets -/
section

public abbrev cost [UIdx] (d : Word) : ℝ := N * N⁻¹ ^ d.length

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

public abbrev Tilt (a : Hy ℝ) (f : Hy (X → E)) (x : Hy X) :=
  TiltAt subpow a (fun _ => N) f x

@[expose] public def scaled [UIdx] (f : X → E) (d : Word) (x : X) : E :=
  cost d • pds d f x

variable {a : Hy ℝ} {f : Hy (X → E)} {x : Hy X}

public lemma via_zoom
    (h : AllJetAt subpow a (fun y => f (x + N⁻¹ • y)) 0) : Tilt a f x :=
  TiltAt.of_zoom (Freq.huge.pos.mono fun hz _ => hz.ne') h

public lemma scaled_tilt (h : Tilt a f x) (d : Word) : Tilt (N * a) (scaled f d) x := by
  apply ((h.pds d).const_smul (.refl (cost d))).mono
  simp only [List.map_const', List.prod_replicate, cost, inv_pow]
  ugrow [Freq.huge.pos]

lemma tilt_diff (h : Tilt a f x) : Ev (DifferentiableAt ℝ f x) :=
  (h.cd 1).mono fun hx => hx.differentiableAt (by simp)

omit [Freq] in
public lemma cost_sum {κ : Type} {s : Finset κ} {g : Hy (κ → ℝ)} {b : Budget}
    {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] {w : Hy ℝ}
    (h : ∀ i ∈ s, R (g i) w) : R (∑ i ∈ s, g i) w := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact GRel.zero
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    exact GRel.add h.1 (ih h.2)

lemma tilt_fd (h : Tilt a f x) : ‖fderiv ℝ f x‖ ≲ₛ a * N := by
  apply (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_fderiv_le_sum_pd f x))).trans
  apply cost_sum
  exact fun p _ => (h.pd p).val

lemma tilt_move (h : ∀ x : Hy X, Tilt 1 f x)
    {x y : Hy X} (he : ‖x - y‖ ≺ₛ N⁻¹) : ‖f x - f y‖ ≺ₛ 1 := by
  obtain ⟨z, _, hz⟩ := segment_speed (x := y) (y := x) fun z _ => tilt_diff (h z)
  vgrow [hz, tilt_fd (h z), he]

end

/-- One-sided interpolation at a scaled boundary. -/
lemma boundary {f v w : Hy (ℝ → ℂ)} {r : Hy ℝ} (hr : r ≐ₛ N⁻¹)
    (hf : Route 0 r f (fun t => N • v t)) (hv : Route 0 r v (fun t => N • w t))
    (a : ∀ t : Hy ℝ, Stop 0 r t → ‖f t‖ ≺ₛ 1)
    (b : ∀ t : Hy ℝ, Stop 0 r t → ‖w t‖ ≲ₛ 1) :
    ‖v 0‖ ≺ₛ 1 := by
  obtain ⟨c, hc, hp, ha⟩ := subpow.uniform_little (fun t => t ∈ uIcc 0 r)
    (fun t => ‖f t‖) (fun _ => 1) (fun t ht => .inr (a t ht))
  have e : ∀ t : Hy ℝ, Stop 0 r t → ‖f t‖ ≲ₛ c := by
    intro t ht
    ugrow [(ha.and ht).mono fun h => h.1 t h.2]
  let d : Hy ℝ := √c * r
  have hd : Stop 0 r d := by
    have he : Ev (√c ≤ 1) := by ugrow [hc, hp]
    filter_upwards [he] with _ h
    simpa [d] using (convex_uIcc (𝕜 := ℝ) (0 : ℝ) r) left_mem_uIcc right_mem_uIcc
      (sub_nonneg.mpr h) (Real.sqrt_nonneg c) (sub_add_cancel ..)
  have hy : Route 0 d (fun t => t • (N • v 0)) (fun _ => N • v 0) := by
    intro t _
    exact .of_forall (by intro; simpa using (hasDerivAt_id' t).smul_const (N • v 0))
  obtain ⟨t, ht, h⟩ := ((hf.first hd).sub hy).speed
  obtain ⟨s, hs, g⟩ := ((hv.first hd).first ht).speed
  simp only [zero_smul, sub_zero, ← smul_sub] at h
  simp only [sub_zero] at g
  have speed : ‖v t - v 0‖ ≲ₛ d * N := by
    have hl := length ht
    simp only [sub_zero] at hl
    vgrow [hl, g, b s (stop_part stop_left hd (stop_part stop_left ht hs))]
  have dd : d * N ≐ₛ √c := by unfold d; ugrow [hr, Freq.huge.pos]
  vgrow! [h, speed, e d hd, e 0 stop_left, dd, hc, hp]

/-! ## Slot readout -/

@[expose] public def Keys (J : Type) := {d : Word // d.length ≤ 2} × J

public instance : Fintype (Keys J) := by
  letI : Fintype {d : Word // d.length ≤ 2} := (List.finite_length_le _ _).fintype
  unfold Keys
  infer_instance

public abbrev Keys.d {J : Type} (i : Keys J) : Word := i.1.val

/-- Data of a run, including choice of width. -/
public structure Data (I J : Type) [Fintype I] [Fintype J] (ι : Indices) (P : Paint) where
  s : Hy (Sys I ι)
  S : Hy (Slot I J)
  rig : Rig P s S
  Q : Hy (Query I)
  q : Hy (Spectrum I)
  u : Hy (ℝ → FSeq 3 I)
  A : Hy (ℝ → FSeq 3 I)
  A' : Hy (ℝ → FSeq 3 I)
  run : Run s S q Q u A A'
  U : Set (V 3)
  isOpen : IsOpen U
  win : Window s q U
  m : Hy ℕ
  width : Width m
  keeps (t : Hy ℝ) : Ev (t ∈ band) → Keeps m (A t)
  smooth (x : Hy X) : Tilt N⁻¹ (slot S u) x

variable {P : Paint}

namespace Data

variable (c : Data I J ι P)

@[expose] public def part [UIdx] (d : Word) (j : J) (x : X) : ℝ :=
  scaled (slot c.S c.u) d x j

public abbrev read [UIdx] (i : Keys J) : X → ℝ := c.part i.d i.2

@[expose] public def bias [UIdx] (d : Word) (j : J) (x : X) : ℝ :=
  if d = [] then c.S.watch N (-1) j c.u x - c.S.watch N (-1) j c.A x else 0

public abbrev offset [UIdx] (i : Keys J) : X → ℝ := c.bias i.d i.2

public def pred [UIdx] (i j : Keys J) (x v : X) : ℂ :=
  K c.s c.S c.m c.win.a i.d j.d i.2 j.2 x (sp v)

abbrev listen [UIdx] (i : Keys J) : X → X → FSeq 3 I :=
  row c.s c.S c.m i.d i.2

lemma nice (d : Word) (x : Hy X) : Tilt 1 (scaled (slot c.S c.u) d) x :=
  (scaled_tilt (c.smooth x) d).mono (by ugrow [])

lemma part_tilt (d : Word) (j : J) (x : Hy X) : Tilt 1 (c.part d j) x :=
  (c.nice d x).map (ContinuousLinearMap.proj j)

public lemma soft_part (d : Word) (j : J) (x : Hy X) : c.part d j x ≲ₛ 1 := by
  ugrow [(c.part_tilt d j x).val]

public lemma soft_read (i : Keys J) (x : Hy X) : c.read i x ≲ₛ 1 := c.soft_part i.d i.2 x

public lemma cont_read (i : Keys J) : Ev (Continuous (c.read i)) :=
  (ev_forall.mpr (fun x => tilt_diff (c.part_tilt i.d i.2 x))).mono fun h =>
    continuous_iff_continuousAt.mpr fun x => (h x).continuousAt

lemma read_move (i : Keys J) {x y : Hy X} (he : ‖x - y‖ ≺ₛ N⁻¹) :
    c.read i x - c.read i y ≺ₛ 1 := by
  ugrow [tilt_move (c.part_tilt i.d i.2) he]

lemma part_nil [UIdx] (j : J) (x : X) :
    c.part [] j x = c.S.watch N (-1) j c.u x := by
  simp only [part, scaled, cost, List.length_nil, pow_zero, mul_one,
    Slot.watch_def, neg_neg, Real.rpow_one]
  rfl

def shift (y : X) (p : Fin 4) (t : ℝ) := y + t • (Pi.single p 1 : X)

lemma part_deriv (d : Word) (j : J) (y : Hy X) (p : Fin 4) (t : Hy ℝ) :
    Ev (HasDerivAt (fun t => c.part d j (shift y p t)) (N • c.part (p :: d) j (shift y p t)) t) := by
  filter_upwards [tilt_diff (c.nice d (shift y p t)), Freq.huge.pos] with _ hd hn
  suffices HasDerivAt (fun t => scaled (slot c.S c.u) d (shift y p t))
      (N • scaled (slot c.S c.u) (p :: d) (shift y p t)) t from
    hasDerivAt_pi.mp this j
  have hv : HasDerivAt (shift y p) (Pi.single p 1) t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (Pi.single p 1)).const_add y
  refine (hd.hasFDerivAt.comp_hasDerivAt t hv).congr_deriv ?_
  change pd p (scaled (slot c.S c.u) d) (shift y p t) = _
  unfold scaled
  rw [pd_fun_const_smul, pds_cons, smul_smul]
  congr 1
  unfold cost
  rw [List.length_cons, pow_succ]
  field_simp

lemma bias_move (d : Word) (j : J) {x y : Hy X}
    (hx : Ev (x 0 ∈ band)) (hy : Ev (y 0 ∈ band)) (he : ‖x - y‖ ≺ₛ 1) :
    c.bias d j x - c.bias d j y ≺ₛ 1 := by
  by_cases h : d = []
  · simp only [bias, ite_eq_left h]
    exact c.run.slow j x y hx hy he
  · simp only [bias, ite_eq_right h, sub_zero]
    ugrow []

lemma offset_move (i : Keys J) {x y : Hy X}
    (hx : Ev (x 0 ∈ band)) (hy : Ev (y 0 ∈ band)) (he : ‖x - y‖ ≺ₛ 1) :
    c.offset i x - c.offset i y ≺ₛ 1 :=
  c.bias_move i.d i.2 hx hy he

/-! ## Freeze from x to y at soft lags -/

structure Reach (x y : Hy X) : Prop where
  start : Ev (x 0 ∈ band)
  time : Ev (y 0 ∈ band)
  forward : Ev (x 0 ≤ y 0)
  length : lag x y ≲ₛ N⁻¹
  size : ‖x - y‖ ≲ₛ tolerance

section
variable {x y : Hy X} (hy : Reach x y)
include hy

lemma Reach.pos : Ev (0 ≤ lag x y) := hy.forward.mono fun h => sub_nonneg.mpr h

lemma Reach.space : ‖sp y - sp x‖ ≲ₛ tolerance := by
  change ‖sp (y - x)‖ ≲ₛ tolerance
  exact .norm_of_le (.of_forall (norm_sp_le (y - x))) hy.size.norm_gap_symm

lemma Reach.sep : ‖(y 0, sp y) - site x‖ ≲ₛ tolerance := by
  change ‖(lag x y, sp y - sp x)‖ ≲ₛ tolerance
  vgrow [hy.space, hy.length, slack]

/-- Can always move by at least half a wavelength on one side. -/
lemma Reach.room (hx : Ev (x 0 ≤ 1 - N⁻¹)) (p : Fin 4) :
    ∃ r : Hy ℝ, r ≐ₛ N⁻¹ ∧ ∀ t : Hy ℝ, Stop 0 r t → Reach x (shift y p t) := by
  let r : Hy ℝ := if y 0 ≤ 1 - N⁻¹ / 2 then N⁻¹ / 2 else -(N⁻¹ / 2)
  have hr : r ≐ₛ N⁻¹ := by
    have e : Ev (|r| = |N⁻¹ / 2|) := .of_forall (by intro; unfold r; split <;> simp)
    ugrow [e]
  refine ⟨r, hr, ?_⟩
  intro t ht
  have h : Ev ((shift y p t) 0 ∈ Icc (x 0) 1) := by
    filter_upwards [hx, hy.time, hy.forward, ht, pace.1] with _ hx hy hf ht hn
    rcases hy with ⟨_, hy⟩
    simp only [shift, Pi.add_apply, Pi.smul_apply]
    by_cases hp : 0 = p
    · simp only [← hp, Pi.single_eq_same, smul_eq_mul, mul_one]
      unfold r at ht
      split at ht <;> rename_i hr
      · rw [uIcc_of_le (by positivity)] at ht
        exact ⟨hf.trans (le_add_of_nonneg_right ht.1),
          le_sub_iff_add_le.mp (hr.trans (sub_le_sub_left ht.2 _))⟩
      · rw [uIcc_of_ge (neg_nonpos.mpr (by positivity))] at ht
        refine ⟨hx.trans ?_, (add_le_of_nonpos_right ht.2).trans hy⟩
        rw [← add_halves N⁻¹, ← sub_sub]
        exact add_le_add (not_le.mp hr).le ht.1
    · simp only [Pi.single_eq_of_ne hp, smul_zero, add_zero]
      exact ⟨hf, hy⟩
  have hl := March.length ht
  simp only [sub_zero] at hl
  have e : ‖t • (Pi.single p 1 : X)‖ ≲ₛ N⁻¹ := by vgrow [hl, hr]
  refine ⟨hy.start, (hy.start.and h).mono fun a => ⟨le_trans a.1.1 a.2.1, a.2.2⟩,
    h.mono fun a => a.1, ?_, ?_⟩
  · unfold shift lag
    simp only [Pi.add_apply, add_sub_right_comm]
    vgrow [show y 0 - x 0 ≲ₛ N⁻¹ from hy.length, e]
  · simp only [shift, ← sub_sub]
    vgrow [hy.size, e, slack]

end

variable {x y : Hy X}

/-- First approximation error. -/
def err [UIdx] (x : X) (d : Word) (j : J) (y : X) : ℂ :=
  ↑(c.part d j y - c.bias d j x) - pair (row c.s c.S c.m d j x y) (c.A (x 0))

lemma real_watch (j : J) (hy : Ev (y 0 ∈ band)) :
    Ev ((c.S.watch N (-1) j c.A y : ℂ) = N • c.S.read (y 0) (c.A (y 0)) (sp y) j) := by
  filter_upwards [hy, c.run.wave.real, c.rig.slot.real] with _ hy hr hs
  have e : star (c.S.read (y 0) (c.A (y 0))) = c.S.read (y 0) (c.A (y 0)) := by
    rw [Slot.read, ← vsynth_vflipConj, hs, hr _ hy]
  rw [Slot.watch_def, neg_neg, Real.rpow_one, Slot.atPt, Complex.ofReal_mul, Complex.real_smul]
  congr 1
  exact Complex.conj_eq_iff_re.mp (congrFun (congrFun e _) _)

variable [Later]

lemma route_err (x y : Hy X) (d : Word) (j : J) (p : Fin 4) (r : Hy ℝ) :
    Route 0 r (fun t => c.err x d j (shift y p t))
      (fun t => N • c.err x (p :: d) j (shift y p t)) := by
  intro t _
  filter_upwards [c.rig.tuning c.width, c.part_deriv d j y p t] with _ h a
  have b := h.pair_deriv c.S d j x y (c.A (x 0)) p t
  unfold err
  rw [smul_sub]
  apply HasDerivAt.sub _ b
  rw [show c.bias (p :: d) j x = 0 from ite_eq_right (by simp), sub_zero, Complex.real_smul,
    ← Complex.ofReal_mul]
  exact (a.sub_const _).ofReal_comp

variable [QTAPI]

lemma soft_pair (d : Word) (j : J) (hy : Reach x y) :
    ‖pair (row c.s c.S c.m d j x y) (c.A (x 0))‖ ≲ₛ 1 :=
  c.rig.pair_soft c.width d j hy.length hy.pos (c.run.wave.wave _ hy.start)

lemma soft_cons (d : Word) (j : J) (p : Fin 4) (hy : Reach x y) :
    ‖c.err x (p :: d) j y‖ ≲ₛ 1 := by
  simp only [err, bias, List.cons_ne_nil, ↓reduceIte, sub_zero]
  vgrow [c.soft_pair (p :: d) j hy, c.soft_part (p :: d) j y]

variable [P.Law]

lemma first (j : J) (hy : Reach x y) : ‖c.err x [] j y‖ ≺ₛ 1 := by
  have hl : Freeze.Line c.s c.A c.A' :=
    ⟨c.run.wave.deriv, c.run.wave.wave, c.run.wave.diff⟩
  have h := hit c.rig.sys c.rig.slot (.inl rfl) c.width hl (c.keeps _ hy.time)
    hy.start hy.time hy.forward hy.length hy.sep j
  have b := c.bias_move [] j hy.start hy.time (by ugrow [hy.size, slack])
  have e : Ev (c.err x [] j y =
      N • (c.S.read (y 0) (c.A (y 0)) (sp y) j -
        vsynth (play c.s c.S N c.m (site x) (y 0 - x 0) (c.A (x 0))) (sp y) j)
      - ↑(c.bias [] j x - c.bias [] j y)) := by
    filter_upwards [c.rig.tuning c.width, c.real_watch j hy.time] with _ ht hw
    rw [err, ht.eval, part_nil, smul_sub, ← hw]
    simp only [bias, lag, ite_true, Complex.ofReal_sub]
    abel
  simp only [Real.rpow_neg_one] at h
  vgrow [h, b, e, slack]

lemma approx (d : Word) (j : J) (hx : Ev (x 0 ≤ 1 - N⁻¹)) (hy : Reach x y) :
    ‖c.err x d j y‖ ≺ₛ 1 := by
  induction d generalizing y with
  | nil => exact c.first j hy
  | cons p d ih =>
    obtain ⟨r, hr, h⟩ := hy.room hx p
    have a := boundary hr (c.route_err x y d j p r)
      (c.route_err x y (p :: d) j p r)
      (fun t ht => ih (h t ht)) (fun t ht => c.soft_cons _ _ _ (h t ht))
    simpa only [shift, zero_smul, add_zero] using a

lemma soft_bias (d : Word) (j : J) (hx : Ev (x 0 ∈ band)) : c.bias d j x ≲ₛ 1 := by
  by_cases hd : d = []
  · subst d
    have h : Reach x x :=
      ⟨hx, hx, .of_forall le_rfl, by unfold lag; simp only [sub_self]; ugrow [],
        by simp only [sub_self, norm_zero]; ugrow []⟩
    have a := c.first j h
    unfold err at a
    vgrow! [a, c.soft_part [] j x, c.soft_pair [] j h]
  · simp only [bias, ite_eq_right hd]
    ugrow []

public lemma soft_offset (i : Keys J) (hx : Ev (x 0 ∈ band)) : c.offset i x ≲ₛ 1 :=
  c.soft_bias i.d i.2 hx

end Data

public lemma Rig.tilt_slot [P.Law] {s : Hy (Sys I ι)} {S : Hy (Slot I J)}
    {u : Hy (ℝ → FSeq 3 I)} (h : Rig P s S) (hu : RegularSolution s u) (x : Hy X) :
    Tilt N⁻¹ (Law.slot S u) x := by
  have a : AllJetAt subpow 1 site 0 :=
    (AllJetAt.id (by simp only [norm_zero]; ugrow [])).map (txCLE 3).symm.toContinuousLinearMap
  have b := hu.jet le_rfl h.slot.smooth (site x)
  simp only [Real.rpow_neg_one] at b
  apply via_zoom
  exact AllJetAt.pi fun j => ((a.comp_left b).apply j).map Complex.reCLM

/-! ## Extend both predictions to a power window

Crucially this happens before restriction to short segments. The
estimates need only be uniform *after* choosing the patch covariance,
while the sensors can be prescribed independently.
-/

/-- Point y accessible by freezing at x. -/
structure Access [UIdx] (U : Set (V 3)) (ρ : ℝ) (x y : X) : Prop where
  start : x 0 ∈ band
  room : x 0 ≤ 1 - N⁻¹
  stop : y ∈ plank U
  forward : x 0 ≤ y 0
  time : lag x y ≤ ρ
  size : ‖x - y‖ ≤ tolerance

structure Radius (c : Data I J ι P) (ρ : Hy ℝ) : Prop where
  pos : Ev (0 < ρ)
  lower : N⁻¹ ≺ₛ ρ
  upper : ρ ≺ₛ tolerance
  first {x y : Hy X} : Ev (Access c.U ρ x y) → ∀ i : Keys J,
    ‖↑(c.read i y - c.offset i x) - pair (c.listen i x y) (c.A (x 0))‖ ≺ₛ 1
  second {x y z : Hy X} : Ev (Access c.U ρ x y) → Ev (Access c.U ρ x z) →
    Ev (y 0 = z 0) → ∀ i j : Keys J,
    ‖test (c.listen i x y) (c.listen j x z) (target N (qsum c.q (x 0))) -
      c.pred i j x (z - y)‖ ≺ₛ 1

namespace Data
open scoped SmoothBranching.FilterAll
variable (c : Data I J ι P)

def err' [UIdx] (x y z : X) (i j : Keys J) : ℂ :=
  test (c.listen i x y) (c.listen j x z) (target N (qsum c.q (x 0))) - c.pred i j x (z - y)

def check [UIdx] (r : ℝ) : Prop :=
  r * (N⁻¹ * r) ≤ tolerance ∧
  (∀ i : Keys J, ∀ x y, Access c.U (N⁻¹ * r) x y → r * ‖c.err x i.d i.2 y‖ ≤ 1) ∧
  (∀ i j : Keys J, ∀ x y z, Access c.U (N⁻¹ * r) x y → Access c.U (N⁻¹ * r) x z →
    y 0 = z 0 → r * ‖c.err' x y z i j‖ ≤ 1)

lemma reach {r : Hy ℝ} (hr : r ≲ₛ 1) {x y : Hy X} (h : Ev (Access c.U (N⁻¹ * r) x y)) :
    Reach x y where
  start := h.mono fun h => h.start
  time := h.mono fun h => h.stop.1
  forward := h.mono fun h => h.forward
  length := by
    have hp : Ev (0 ≤ lag x y) := h.mono fun h => sub_nonneg.mpr h.forward
    ugrow [h.mono (fun h => h.time), hp, hr]
  size := .of_le (.of_forall (norm_nonneg _)) (h.mono fun h => h.size)

variable [Later] [QTAPI] [P.Law]

lemma check_soft (r : Hy ℝ) (hr : r ≲ₛ 1) : Ev (c.check r) := by
  unfold check
  refine ev_and.mpr ⟨by ugrow [slack, hr], ev_and.mpr ⟨?_, ?_⟩⟩
  · refine Filter.eventually_all.mpr fun i => ev_forall.mpr fun x =>
      ev_forall.mpr fun y => ev_imp.mpr fun h => ?_
    ugrow [c.approx i.d i.2 (h.mono (fun h => h.room)) (c.reach hr h), hr]
  · refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      ev_forall.mpr fun x => ev_forall.mpr fun y => ev_forall.mpr fun z =>
      ev_imp.mpr fun hy => ev_imp.mpr fun hz => ev_imp.mpr fun ht => ?_
    have h := c.reach hr hy
    have p : ‖c.err' x y z i j‖ ≺ₛ 1 :=
      c.rig.predict c.win c.width i.d j.d i.2 j.2 h.start (hy.mono fun h => h.stop.2)
        (hz.mono fun h => h.stop.2) h.pos h.length ht (by ugrow [h.space, slack])
    ugrow [p, hr]

lemma radius : ∃ ρ : Hy ℝ, Radius c ρ := by
  obtain ⟨r, hp, hg, h⟩ := widen c.check c.check_soft
  unfold check at h
  refine ⟨N⁻¹ * r, ?_, ?_, ?_, ?_, ?_⟩
  · ugrow [hp, pace]
  · ugrow [hg, pace]
  · ugrow [hp, hg, pace, h.left]
  · intro x y hy i
    change ‖c.err x i.d i.2 y‖ ≺ₛ 1
    ugrow [(h.and hy).mono (fun a => a.1.2.1 i x y a.2), hp, hg]
  · intro x y z hy hz ht i j
    change ‖c.err' x y z i j‖ ≺ₛ 1
    have a : Ev (r * ‖c.err' x y z i j‖ ≤ 1) :=
      filter_all _i => (¡h).2.2 i j x y z ¡hy ¡hz ¡ht
    ugrow [a, hp, hg]

end Data

variable [Later] (c : Data I J ι P) (i j : Keys J) {x y : Hy X}

lemma Data.pred_bound (hx : Ev (x 0 ∈ band)) (v : Hy X) : ‖c.pred i j x v‖ ≲ 1 :=
  c.rig.K_bound c.width c.win.symbol i.d j.d i.2 j.2 hx _

public lemma Data.pred_move (hx : Ev (x 0 ∈ band)) (hy : Ev (y 0 ∈ band)) (he : ‖x - y‖ ≺ₛ 1)
    {v w : Hy X} (ht : Ev (v 0 = 0)) (hv : ‖v‖ ≺ₛ 1) (hw : ‖v - w‖ ≺ₛ (N⁻¹ + ‖v‖)) :
    ‖c.pred i j x v - c.pred i j y w‖ ≺ₛ 1 := by
  have e : Ev (‖v‖ = ‖sp v‖) := by
    filter_upwards [ht] with _ ht
    simpa only [tx_sp] using show ‖tx (v 0) (sp v)‖ = ‖sp v‖ by rw [norm_tx, ht]; simp
  exact c.rig.K_stable c.width c.win.symbol i.d j.d i.2 j.2 hx hy he
    (by ugrow [e, hv]) (by
      change ‖sp (v - w)‖ ≺ₛ _
      vgrow [Ev.of_forall (norm_sp_le (v - w)), hw, e, pace])

end

variable {P : Paint}

open Kernel SmoothBranching.Packing

/-! ## Short-line claims -/

public abbrev Format (I J : Type) (ι : Indices) :=
  Hy (Sys I ι → Slot I J → Query I)

/-- Centered trace with bias taken at z. -/
@[expose] public def Data.trace (c : Data I J ι P) [UIdx]
    (i : Keys J) (z x v : X) (t : ℝ) : ℝ :=
  c.read i (x + t • v) - c.offset i z

public lemma Data.cont_trace (c : Data I J ι P) (i : Keys J) (z x v : Hy X) :
    Ev (Continuous (c.trace i z x v)) := by
  filter_upwards [c.cont_read i] with _ h
  unfold trace
  exact (h.comp' (continuous_const.add (continuous_id'.smul continuous_const))).sub
    continuous_const

/-- Statistics on an individual tape. `z` is a reference point for
both biases and predictions. -/
public structure Sharp (c : Data I J ι P) (z x v w : Hy X) : Prop where
  one (i : Keys J) : avg (c.trace i z x v) ≺ₛ 1
  two (i j : Keys J) :
    avg (fun t => c.trace i z x v t * c.trace j z (x + w) v t) - (c.pred i j z w).re ≺ₛ 1
  more (i : Keys J) (m : ℕ) : avg (fun t => c.trace i z x v t ^ (2 * m)) ≲ 1

@[expose] public def ShortLaw (c : Data I J ι P) :=
  ∃ ρ : Hy ℝ, N⁻¹ ≺ₛ ρ ∧
    ∀ {z x v w : Hy X}, Line c.U x v → ‖v‖ ≺ₛ ρ → Offset w →
      Ev (z 0 ∈ band) → ‖z - x‖ ≺ₛ 1 → Sharp c z x v w

lemma offset_fine {w : Hy X} (h : Offset w) : ‖w‖ ≺ₛ Freeze.tolerance := by
  unfold Freeze.tolerance
  fgrow [h.size, Freeze.pace]

public lemma offset_tiny {w : Hy X} (h : Offset w) : ‖w‖ ≺ₛ 1 :=
  (offset_fine h).trans Freeze.slack.2.1

/-! ## Tape queries -/

open SmoothBranching.Stat.Rf.Short

/-- Two runs, starting at x and x+w. -/
abbrev Tape := X × X × X

namespace Tape

abbrev x (p : Tape) := p.1
abbrev v (p : Tape) := p.2.1
abbrev w (p : Tape) := p.2.2

def side (p : Tape) (b : Bool) := cond b (p.x + p.w) p.x
def pt (p : Tape) (b : Bool) (t : ℝ) : X := p.side b + t • p.v

/-- Freeze at the anchor. -/
def anchor [UIdx] (p : Tape) : X :=
  tx (max 0 (p.x 0 - ‖p.v‖ - N⁻¹)) (sp p.x)

abbrev Label (J : Type) := Bool × Keys J

/-- Two-input sensor. We use it with identical inputs at higher orders. -/
def sensor {α : Type} (u v : ℝ → Arr α) : (d : ℕ) → Arr (Spool α d)
  | 0 => mean u
  | d + 1 => mean (fun t => outer (u t) (outerPow d (v t)))

omit [Freq] in
lemma sensor_fin {α : Type} {u v : ℝ → Arr α} (hu : Clip u) (hv : Clip v) :
    ∀ d, FinSupp (sensor u v d)
  | 0 => hu.mean_fin
  | d + 1 => (hu.outer (hv.outerPow d)).mean_fin

def read [UIdx] (s : Sys I ι) (S : Slot I J) (p : Tape) (m : ℕ) (i : Label J) (t : ℝ) :=
  row s S m i.2.d i.2.2 p.anchor (p.pt i.1 t)

def scan [UIdx] (s : Sys I ι) (S : Slot I J) (d : ℕ) (p : Tape) (m : ℕ)
    (k : Label J × Label J) :=
  sensor (read s S p m k.1) (read s S p m k.2) d

/-- Bank of sensors for tapes in T, all width parameters up to N,
filtering for finite support (irrelevant for the sensors we use). -/
def query (T : Hy (Finset Tape)) : Format I J ι :=
  fun s S => ⟨fun d => Panel.sample T N (scan s S d)⟩

lemma cheap {T : Hy (Finset Tape)} (h : Nat.cast T.card ≲[poly] 1)
    (s : Hy (Sys I ι)) (S : Hy (Slot I J)) : CheapQuery (query T s S) where
  fin _ := .of_forall (Panel.sample_fin _ _ _)
  card _ := Panel.sample_cost h _

/-! ## Mesh and geometry -/

section
variable [UIdx]

def Legal (p : Tape) := p.x 0 ∈ band ∧ (p.x + p.v) 0 ∈ band ∧ p.w 0 = 0
def region : Set Tape := {p | Legal p ∧ ‖p‖ ≤ N}

omit [Freq] [UIdx] in
lemma Legal.time {p : Tape} (h : Legal p) (b : Bool) (t : ℝ) :
    (p.pt b t) 0 = p.x 0 + t * p.v 0 := by
  cases b <;> simp [pt, side, h.2.2]

lemma Legal.span {p : Tape} (h : Legal p) (hn : 1 ≤ N) (b : Bool) {t : ℝ} (ht : t ∈ band) :
    p.anchor 0 ∈ band ∧ p.anchor 0 ≤ 1 - N⁻¹ ∧
    ‖p.anchor - p.x‖ ≤ ‖p.v‖ + N⁻¹ ∧
    (p.pt b t) 0 ∈ band ∧ p.anchor 0 ≤ (p.pt b t) 0 ∧
    lag p.anchor (p.pt b t) ≤ 2 * ‖p.v‖ + N⁻¹ := by
  have hx := h.1
  have hx' : p.x 0 + p.v 0 ∈ band := h.2.1
  have hy : p.x 0 + t * p.v 0 ∈ band := by
    simpa only [smul_eq_mul, add_sub_cancel_left] using
      (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).add_smul_sub_mem hx hx' ht
  have e : |t * p.v 0| ≤ ‖p.v‖ := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (norm_le_pi_norm p.v 0)
  have nn : 0 ≤ N⁻¹ := by positivity
  have nv := norm_nonneg p.v
  have e₁ : p.anchor 0 ≤ 1 - N⁻¹ := by
    rw [anchor, tx_zero]
    exact max_le (sub_nonneg.mpr (inv_le_one_of_one_le₀ hn))
      (sub_le_sub ((sub_le_self _ nv).trans hx.2) le_rfl)
  have e₂ : p.x 0 - ‖p.v‖ - N⁻¹ ≤ p.anchor 0 := by rw [anchor, tx_zero]; exact le_max_right ..
  have e₃ : p.anchor 0 ≤ p.x 0 := by
    rw [anchor, tx_zero]
    exact max_le hx.1 (le_trans (sub_le_self _ nn) (sub_le_self _ nv))
  rw [lag, h.time]
  refine ⟨⟨?_, e₁.trans (sub_le_self _ nn)⟩, e₁, ?_, hy, ?_, ?_⟩
  · rw [anchor, tx_zero]; exact le_max_left ..
  · rw [← tx_sp (p.anchor - p.x), norm_tx, sp_sub]
    rw [show sp p.anchor = sp p.x from sp_tx ..]
    simp only [sub_self, norm_zero, Pi.sub_apply, Real.norm_eq_abs]
    refine max_le ?_ (add_nonneg nv nn)
    rw [abs_of_nonpos (sub_nonpos.mpr e₃)]
    linarith only [e₂]
  · rw [anchor, tx_zero]
    exact max_le hy.1 (by linarith only [(abs_le.mp e).1, nn])
  · linarith only [(abs_le.mp e).2, e₂]

lemma size : ∀ p ∈ region, dist p 0 ≤ N := fun p h => by simpa using h.2

end

def Net (T : Hy (Finset Tape)) := Ev (Mesh region (N⁻¹ ^ 2) T)

open SmoothBranching.Stat.Rf.Freeze (pace tolerance slack)

lemma mesh : ∃ T : Hy (Finset Tape), Net T ∧ Nat.cast T.card ≲[poly] 1 := by
  obtain ⟨T, h⟩ : ∃ T : Hy (Finset Tape), Ev (Mesh region (N⁻¹ ^ 2) T) :=
    ev_exists.mp (pace.1.mono fun hn => exists_mesh (by positivity) hn.le size)
  refine ⟨T, h, (Budget.Bound.of_le (.of_forall (Nat.cast_nonneg _))
    ((h.and pace.1).mono fun h => h.1.card_le h.2.le size)).trans ?_⟩
  have b : 1 + 2 * N / (N⁻¹ ^ 2) ≲[poly] 1 := by fgrow [Freq.tame]
  simpa only [one_pow] using b.pow (Module.finrank ℝ Tape)

variable {c : Data I J ι P} {ρ : Hy ℝ} {T : Hy (Finset Tape)} {z : Hy X} {p q : Hy Tape}

/-- Use the sensors for tape q to estimate tape p. -/
structure Visit (c : Data I J ι P) (ρ : Hy ℝ) (T : Hy (Finset Tape))
    (z : Hy X) (p q : Hy Tape) : Prop where
  query_eq : Ev (c.Q = query T c.s c.S)
  radius : Radius c ρ
  line : Line c.U p.x p.v
  short : ‖p.v‖ ≺ₛ ρ
  offset : Offset p.w
  time : Ev (z 0 ∈ band)
  close : ‖z - p.x‖ ≺ₛ 1
  legal : Ev q.Legal
  mem : Ev (q ∈ T)
  ex : ‖p.x - q.x‖ ≺ₛ N⁻¹
  ev : ‖p.v - q.v‖ ≺ₛ N⁻¹
  ew : ‖p.w - q.w‖ ≺ₛ N⁻¹

lemma visit (hT : Net T) (e : Ev (c.Q = query T c.s c.S)) (r : Radius c ρ)
    (hl : Line c.U p.x p.v) (hv : ‖p.v‖ ≺ₛ ρ) (hw : Offset p.w) (hz : Ev (z 0 ∈ band))
    (he : ‖z - p.x‖ ≺ₛ 1) :
    ∃ q : Hy Tape, Visit c ρ T z p q := by
  have hp : Ev (p ∈ region) := by
    have hn : Ev (‖(p.x, p.v, p.w)‖ ≤ N) := by
      vgrow [hl.start.finite, hl.short.tiny, offset_tiny hw, pace]
    exact ev_and.mpr ⟨ev_and.mpr ⟨hl.start.time, ev_and.mpr ⟨hl.stop.time, hw.spatial⟩⟩, hn⟩
  unfold Net at hT
  obtain ⟨q, hq⟩ := ev_exists.mp ((hT.and hp).mono fun h => h.1.cover _ h.2)
  obtain ⟨hm, hd⟩ := ev_and.mp hq
  simp only [dist_eq_norm, Prod.norm_def, max_lt_iff, ev_and] at hd
  refine ⟨q, e, r, hl, hv, hw, hz, he, (hT.and hm).mono fun a => (a.1.sub a.2).1, hm, ?_, ?_, ?_⟩
  · change ‖(p - q).1‖ ≺ₛ _
    ugrow [hd.1, pace]
  · change ‖(p - q).2.1‖ ≺ₛ _
    ugrow [hd.2.1, pace]
  · change ‖(p - q).2.2‖ ≺ₛ _
    ugrow [hd.2.2, pace]

namespace Visit
variable (h : Visit c ρ T z p q)
include h

lemma v_short : ‖q.v‖ ≺ₛ ρ := by
  vgrow! [h.ev, h.short, h.radius.lower]

lemma v_long : 1 ≺ₛ N * ‖q.v‖ := by
  vgrow! [h.ev, h.line.short.lower, pace]

lemma pt_change (b : Bool) {t : Hy ℝ} (ht : Ev (t ∈ band)) :
    ‖p.pt b t - q.pt b t‖ ≺ₛ N⁻¹ := by
  have e : ‖p.side b - q.side b‖ ≺ₛ N⁻¹ := by
    cases b
    · exact h.ex
    · simp only [side, Bool.cond_true, add_sub_add_comm]
      exact h.ex.norm_add h.ew
  simp only [pt, add_sub_add_comm, ← smul_sub]
  exact e.norm_add (by vgrow [h.ev, band_bound ht])

lemma anchor_size : ‖q.anchor - p.x‖ ≺ₛ tolerance := by
  have g := (h.legal.and Freq.huge.one_lt).mono fun a =>
    (a.1.span a.2.le false band_zero).2.2.1
  refine .norm_gap_trans ?_ (h.ex.norm_gap_symm.trans slack.2.2)
  ugrow [g, h.v_short, h.radius.upper, slack]

lemma access (b : Bool) {t : Hy ℝ} (ht : Ev (t ∈ band)) :
    Ev (Access c.U ρ q.anchor (q.pt b t)) := by
  have e : ‖p.pt b t - p.x‖ ≺ₛ tolerance := by
    have a : ‖p.side b - p.x‖ ≺ₛ tolerance := by
      cases b <;> simp [side]
      · ugrow [slack]
      · exact offset_fine h.offset
    simp only [pt, add_sub_right_comm]
    exact a.norm_add (by vgrow [h.short, h.radius.upper, band_bound ht])
  have f := ((h.pt_change b ht).norm_gap_symm.trans slack.2.2).norm_gap_trans e
  have g : Ev (‖q.anchor - q.pt b t‖ ≤ tolerance) := by
    ugrow [h.anchor_size.norm_gap_trans f.norm_gap_symm, slack]
  have d : Ev (2 * ‖q.v‖ + N⁻¹ ≤ ρ) := by
    ugrow [h.v_short, h.radius.lower, h.radius.pos]
  have s := ((h.legal.and Freq.huge.one_lt).and ht).mono fun a => a.1.1.span a.1.2.le b a.2
  have y := (h.line.start.nearby (s.mono fun a => a.2.2.2.1) (by ugrow [f, slack])).mem c.isOpen
  filter_upwards [s, g, d, y] with _ s g d y
  obtain ⟨hs, hr, _, _, hf, hl⟩ := s
  exact ⟨hs, hr, y, hf, hl.trans d, g⟩

lemma band_anchor : Ev (q.anchor 0 ∈ band) :=
  (h.access false ev_band_zero).mono fun a => a.start

lemma close_anchor : ‖z - q.anchor‖ ≺ₛ 1 :=
  h.close.norm_gap_trans (h.anchor_size.norm_gap_symm.trans slack.2.1)

end Visit

/-! ## Readings and predictions -/

abbrev voice (c : Data I J ι P) [UIdx] (p : Tape) (i : Label J) (t : ℝ) :=
  c.listen i.2 p.anchor (p.pt i.1 t)

abbrev value (c : Data I J ι P) [UIdx] (z : X) (p : Tape) (i : Label J) :=
  c.trace i.2 z (p.side i.1) p.v

namespace Visit

variable [Later] (h : Visit c ρ T z p q)
include h

lemma sing (i : Label J) : Melody (voice c q i) :=
  c.rig.melody c.width q.anchor (q.side i.1) q.v
    (ev_forall.mpr fun _ => ev_imp.mpr fun ht => (h.access i.1 ht).mono fun a => a.forward)
    h.v_long i.2.d i.2.2

lemma heard (i j : Label J) (d : ℕ) :
    Ev (sensor (voice c q i) (voice c q j) d ∈ c.Q.rows d) := by
  filter_upwards [Panel.sample_ask h.mem c.width (scan c.s c.S d) (i, j),
    h.query_eq, (h.sing i).clip, (h.sing j).clip] with _ ask eq ci cj
  rw [eq]
  exact ask (sensor_fin ci cj d)

lemma pure (i : Label J) (d : ℕ) :
    Ev (mean (fun t => outerPow d (voice c q i t)) ∈ c.Q.rows d) := by
  cases d
  · exact h.heard i i 0
  · rename_i d; exact h.heard i i (d + 1)

omit h [Later] in
lemma via_sub {x y z w : Hy ℝ} (a : x - y ≺ₛ 1) (b : z - w ≺ₛ 1) :
    ‖(↑(x - z) : ℂ) - ↑(y - w)‖ ≺ₛ 1 := by
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  ugrow [a, b, Ev.of_forall (sub_sub_sub_comm x z y w)]

lemma take [QTAPI] [P.Law] (i : Label J) :
    Take (value c z p i) (voice c q i) (c.A (q.anchor 0)) where
  melody := h.sing i
  clip := (h.sing i).clip
  cont := (c.cont_trace ..).mono fun a => a.continuousOn
  size t _ := by
    change c.read i.2 (p.pt i.1 t) - c.offset i.2 z ≲ₛ 1
    ugrow [c.soft_read i.2 (p.pt i.1 t), c.soft_offset i.2 h.time]
  close t ht := by
    refine .norm_gap_trans ?_ (h.radius.first (h.access i.1 ht) i.2)
    exact via_sub (c.read_move i.2 (h.pt_change i.1 ht))
      (c.offset_move i.2 h.time h.band_anchor h.close_anchor)

variable {C : Hy (FPair I I)}
    (hC : PairLittle (C - target N (qsum c.q (q.anchor 0))))
include hC

lemma cost (i j : Label J) (t : Hy ℝ) (ht : Ev (t ∈ band)) :
    ‖test (voice c q i t) (voice c q j t) C -
      c.pred i.2 j.2 q.anchor (q.pt j.1 t - q.pt i.1 t)‖ ≺ₛ 1 := by
  refine .norm_gap_trans ?_ (h.radius.second (h.access i.1 ht) (h.access j.1 ht)
    (h.legal.mono (fun a => by rw [a.time, a.time])) i.2 j.2)
  change ‖test _ _ _ - test (voice c q i t) (voice c q j t) _‖ ≺ₛ 1
  simp only [test, ← pair_sub_right, ← smul_sub]
  simp only [pair_rsmul_right]
  vgrow [(h.sing i).adjust_cost (h.sing j) hC ht, pace]

lemma variance (i : Label J) (t : Hy ℝ) (ht : Ev (t ∈ band)) :
    ‖test (voice c q i t) (voice c q i t) C‖ ≲ 1 := by
  vgrow! [h.cost hC i i t ht,
    c.pred_bound i.2 i.2 h.band_anchor (q.pt i.1 t - q.pt i.1 t)]

lemma cross (i j : Keys J) (t : Hy ℝ) (ht : Ev (t ∈ band)) :
    ‖test (voice c q (false, i) t) (voice c q (true, j) t) C - c.pred i j z p.w‖ ≺ₛ 1 := by
  refine .norm_gap_trans (h.cost hC (false, i) (true, j) t ht) ?_
  simp only [pt, side, Bool.cond_false, Bool.cond_true, add_sub_add_right_eq_sub, add_sub_cancel_left]
  exact (c.pred_move i j h.time h.band_anchor h.close_anchor h.offset.spatial
    (offset_tiny h.offset) (w := q.w) (by ugrow [h.ew, pace])).norm_gap_symm

lemma center_cross (i j : Keys J) :
    ‖center N C (voice c q (false, i)) (voice c q (true, j)) - c.pred i j z p.w‖ ≺ₛ 1 := by
  have a : ‖∫ t in (0 : ℝ)..1,
      test (voice c q (false, i) t) (voice c q (true, j) t) C - c.pred i j z p.w‖ ≺₀[subpow] 1 :=
    unit_bound fun t ht => .inr (h.cross hC i j t ht)
  have b : Ev (center N C (voice c q (false, i)) (voice c q (true, j)) - c.pred i j z p.w =
      ∫ t in (0 : ℝ)..1, test (voice c q (false, i) t) (voice c q (true, j) t) C - c.pred i j z p.w) := by
    filter_upwards [(h.sing (false, i)).clip, (h.sing (true, j)).clip] with _ ci cj
    have u := ci.outer cj
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const, sub_zero, one_smul,
      Stat.Rf.Short.center, duo, u.pair_mean]
    · rfl
    · exact (u.cont_pair ((N ^ 3)⁻¹ • C)).intervalIntegrable ..
    · exact intervalIntegrable_const
  vgrow [a, b]

omit h hC [Later] in
lemma via_re {x : Hy ℝ} {y : Hy ℂ} (a : ‖(x : ℂ) - y‖ ≺ₛ 1) : x - y.re ≺ₛ 1 := by
  change ((x : ℂ) - y).re ≺ₛ _
  vgrow [a]

omit hC in
lemma sharp_run [QTAPI] [P.Law] : Sharp c z p.x p.v p.w := by
  obtain ⟨F, _, hF, s⟩ := c.run.wave.measured _ h.band_anchor
  constructor
  · intro i
    exact (h.take (false, i)).one s (h.pure (false, i) 0)
  · intro i j
    exact via_re (((h.take (false, i)).two (h.take (true, j)) s
      (h.heard (false, i) (true, j) 1)).norm_gap_trans (h.center_cross hF i j))
  · intro i m
    cases m with
    | zero =>
      simp only [mul_zero, pow_zero, Optic.avg, intervalIntegral.integral_const, sub_zero,
        one_smul]
      exact .rfl
    | succ m =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
      exact (h.take (false, i)).more s (2 * m + 1) ⟨m + 1, by omega⟩ (h.pure (false, i) _)
        (h.variance hF (false, i))

end Visit

end Tape

/-! ## Query result -/

variable [Later] [QTAPI]

public lemma short_format (P : Paint) [P.Law] :
    ∃ f : Format I J ι,
      (∀ (s : Hy (Sys I ι)) (S : Hy (Slot I J)), CheapQuery (f s S)) ∧
      ∀ c : Data I J ι P, Ev (c.Q = f c.s c.S) → ShortLaw c := by
  obtain ⟨T, hT, h⟩ := Tape.mesh
  refine ⟨Tape.query T, Tape.cheap h, ?_⟩
  intro c e
  obtain ⟨ρ, r⟩ := c.radius
  refine ⟨ρ, r.lower, ?_⟩
  intro z x v w hl hv hw hz he
  obtain ⟨q, hq⟩ := Tape.visit (p := (x, v, w)) hT e r hl hv hw hz he
  exact hq.sharp_run

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law
