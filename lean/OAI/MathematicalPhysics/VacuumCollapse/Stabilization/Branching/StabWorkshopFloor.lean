module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Drum
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Basics for machine wellposedness

Elementary rules for

* `Machine.Ready` (regular machine without specifying a bound),
  `Machine.Can` (ready and reaching a specified level);
* solutions, running, estimates;
* advancement (re-centering the time).

These include running a wellposed machine as a linear solver.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching

open Branching.Ground SmoothBranching.Ground Branching.Micro SmoothBranching.Micro Set

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Ha
open SmoothBranching.Ha

variable {I : Type} {T T' : Set ℝ} {c : Shop} {a b P : ℝ}

namespace Machine

variable [Fintype I]

/-- Qualitatively regular at coefficient level r. -/
def Ready (l : Machine I) (c : Shop) (r : ℝ) (T : Set ℝ) : Prop :=
  ∃ C, l.Regular c r T C

/-- License for wellposedness, reaching solution level s. -/
def Can (l : Machine I) (c : Shop) (s : ℝ) (T : Set ℝ) : Prop :=
  ∃ r, l.Reaches r s ∧ l.Ready c r T

end Machine

namespace Shop
open SmoothBranching.Ha.Shop

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s A : ℝ} {f : Ground E}

theorem force_of_safe {c' : Shop} (h : c.force s T f A)
    (hs : ∀ t ∈ T, c'.Safe t (f t)) : c'.force s T f A :=
  ⟨hs, h.cont, h.ws⟩

theorem force_full (h : c.force s T f A) : c.full.force s T f A :=
  force_of_safe h (fun _ _ _ hx => hx.elim)

end Shop

namespace Delay

variable {d : Delay I}

theorem aligned_zero : d.Aligned 0 := fun _ => ⟨0, by simp⟩

theorem Aligned.add (ha : d.Aligned a) (hb : d.Aligned b) : d.Aligned (a + b) := by
  intro hc
  obtain ⟨i, rfl⟩ := ha hc
  obtain ⟨j, rfl⟩ := hb hc
  exact ⟨i + j, by rw [Int.cast_add, add_mul]⟩

theorem Aligned.neg (ha : d.Aligned a) : d.Aligned (-a) := by
  intro hc
  obtain ⟨i, rfl⟩ := ha hc
  exact ⟨-i, by rw [Int.cast_neg, neg_mul]⟩

theorem Aligned.sub (ha : d.Aligned a) (hb : d.Aligned b) : d.Aligned (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

theorem Aligned.int_mul (ha : d.Aligned a) (i : ℤ) : d.Aligned (i * a) := by
  intro hc
  obtain ⟨j, rfl⟩ := ha hc
  exact ⟨i * j, by rw [Int.cast_mul, mul_assoc]⟩

theorem off_count : (off (I := I)).count = 0 := rfl

theorem aligned_off : (off (I := I)).Aligned a := fun h => (h off_count).elim

theorem periodic_off : (off (I := I)).Periodic P where
  aligned := aligned_off
  sensor i hi := ((Nat.not_lt_zero i) hi).elim
  sender i hi := ((Nat.not_lt_zero i) hi).elim

variable [Fintype I] {r r' C C' : ℝ}

theorem Regular.nonneg (h : d.Regular c r T C) : 0 ≤ C :=
  (Nat.cast_nonneg _).trans h.count

theorem Regular.weaken (h : d.Regular c r T C) (hr : r' ≤ r) (hC : C ≤ C') :
    d.Regular c r' T C' where
  count := h.count.trans hC
  schedule := h.schedule
  sensor i hi := WS_valid.mono (h.sensor i hi) hC
  cont := h.cont
  sender i hi := Shop.force_valid.mono
    (Shop.force_of_le (h.sender i hi) (by gcongr)) hC

theorem Regular.mono (h : d.Regular c r T C) (hs : T' ⊆ T) :
    d.Regular c r T' C where
  count := h.count
  schedule := h.schedule
  sensor i hi := WS_mono (h.sensor i hi) hs
  cont i hi := (h.cont i hi).mono (fun _ hp => hs hp)
  sender i hi := Shop.force_mono (h.sender i hi) hs

theorem Regular.erase (h : d.Regular c r T C) : d.Regular c.erase r T C :=
  { h with sender := fun i hi => Shop.force_erase (h.sender i hi) }

theorem Regular.full (h : d.Regular c r T C) : d.Regular c.full r T C :=
  { h with sender := fun i hi => Shop.force_full (h.sender i hi) }

theorem regular_of_count_zero (h : d.count = 0) (hn : 0 ≤ C) : d.Regular c r T C where
  count := by rwa [h, Nat.cast_zero]
  schedule hc := (hc h).elim
  sensor _ hi := by simp [h] at hi
  cont _ hi := by simp [h] at hi
  sender _ hi := by simp [h] at hi

theorem regular_off (hn : 0 ≤ C) : (off (I := I)).Regular c r T C :=
  regular_of_count_zero off_count hn

end Delay

namespace Machine

variable {l : Machine I} {r r' s s' C C' : ℝ}

theorem aligned_zero : l.Aligned 0 := Delay.aligned_zero

theorem NoDelay.aligned (h : l.NoDelay) : l.Aligned a := fun hn => (hn h).elim

theorem Periodic.aligned (h : l.Periodic P) : l.Aligned P := h.delay.aligned

theorem free_noDelay : l.free.NoDelay := Delay.off_count

theorem free_aligned : l.free.Aligned a := free_noDelay.aligned

theorem Periodic.free (h : l.Periodic P) : l.free.Periodic P :=
  ⟨h.lc, h.pulse, Delay.periodic_off⟩

theorem Para.free (h : l.Para) : l.free.Para := ⟨h.1, free_noDelay⟩

theorem Reaches.mono (h : l.Reaches r s) (hr : r ≤ r') : l.Reaches r' s :=
  h.imp_left (fun hs => hs.trans (by gcongr))

theorem Reaches.of_le (h : l.Reaches r s) (hs : s' ≤ s) : l.Reaches r s' :=
  h.imp_left hs.trans

theorem Reaches.free (h : l.Reaches r s) : l.free.Reaches r s :=
  h.imp_right Para.free

variable [Fintype I]

/-! ## Regularity licenses -/

theorem Regular.nonneg (h : l.Regular c r T C) : 0 ≤ C := h.delay.nonneg

theorem Regular.weaken (h : l.Regular c r T C) (ht : threshold ≤ r')
    (hr : r' ≤ r) (hC : C ≤ C') : l.Regular c r' T C' :=
  { h with
    reg := ht
    path := h.path.weaken hr hC
    principal := h.principal.weaken le_rfl hC
    delay := h.delay.weaken hr hC }

theorem Regular.of_le (h : l.Regular c r T C) (ht : threshold ≤ r')
    (hr : r' ≤ r) : l.Regular c r' T C :=
  h.weaken ht hr le_rfl

theorem Regular.inc (h : l.Regular c r T C) (hC : C ≤ C') : l.Regular c r T C' :=
  h.weaken h.reg le_rfl hC

theorem Regular.mono (h : l.Regular c r T C) (hs : T' ⊆ T) : l.Regular c r T' C :=
  { h with
    path := h.path.restrict hs
    principal := h.principal.restrict hs
    out := h.out.mono hs
    inner := h.inner.mono hs
    pad := fun hn => ⟨(h.pad hn).1, fun t ht => (h.pad hn).2 t (hs ht)⟩
    delay := h.delay.mono hs }

theorem Regular.free (h : l.Regular c r T C) : l.free.Regular c r T C :=
  { h with delay := Delay.regular_off h.nonneg }

theorem Regular.erase (h : l.Regular c r T C) : l.Regular c.erase r T C :=
  { h with
    shop := h.shop.erase
    inner := Shop.past_empty
    stencil := fun cfg p he =>
      ⟨(h.stencil cfg p he).1.erase, (h.stencil cfg p he).2.erase⟩
    pad := fun hn => ⟨(h.pad hn).1, fun _ _ => disjoint_empty _⟩
    delay := h.delay.erase }

theorem Regular.full (h : l.Regular c r T C) : l.Regular c.full r T C :=
  { h with
    shop := Shop.good_full
    out := Shop.past_univ
    inner := Shop.past_empty
    stencil := fun _ _ _ => ⟨Shop.accepts_full, Shop.accepts_full⟩
    pad := fun _ => ⟨subset_univ _, fun _ _ => disjoint_empty _⟩
    delay := h.delay.full }

theorem Regular.ready (h : l.Regular c r T C) : l.Ready c r T := ⟨_, h⟩

theorem Ready.mono (h : l.Ready c r T) (hs : T' ⊆ T) : l.Ready c r T' :=
  h.imp fun _ hr => hr.mono hs

theorem Ready.of_le (h : l.Ready c r T) (ht : threshold ≤ r')
    (hr : r' ≤ r) : l.Ready c r' T :=
  h.imp fun _ hh => hh.of_le ht hr

theorem Ready.shop (h : l.Ready c r T) : c.Good :=
  let ⟨_, hr⟩ := h
  hr.shop

theorem Ready.reg (h : l.Ready c r T) : threshold ≤ r :=
  let ⟨_, hr⟩ := h
  hr.reg

theorem Ready.can (h : l.Ready c r T) (hs : l.Reaches r s) : l.Can c s T :=
  ⟨r, hs, h⟩

theorem Ready.free (h : l.Ready c r T) : l.free.Ready c r T :=
  h.imp fun _ hr => hr.free

theorem Can.free (h : l.Can c s T) : l.free.Can c s T :=
  h.imp fun _ hr => ⟨hr.1.free, hr.2.free⟩

theorem Ready.erase (h : l.Ready c r T) : l.Ready c.erase r T :=
  h.imp fun _ hr => hr.erase

theorem Can.erase (h : l.Can c s T) : l.Can c.erase s T :=
  h.imp fun _ hr => ⟨hr.1, hr.2.erase⟩

theorem Ready.full (h : l.Ready c r T) : l.Ready c.full r T :=
  h.imp fun _ hr => hr.full

theorem Can.full (h : l.Can c s T) : l.Can c.full s T :=
  h.imp fun _ hr => ⟨hr.1, hr.2.full⟩

theorem Can.mono (h : l.Can c s T) (hs : T' ⊆ T) : l.Can c s T' :=
  h.imp fun _ hr => ⟨hr.1, hr.2.mono hs⟩

theorem Can.of_le (h : l.Can c s T) (hs : s' ≤ s) : l.Can c s' T :=
  h.imp fun _ hr => ⟨hr.1.of_le hs, hr.2⟩

theorem Can.ready (h : l.Can c s T) : l.Ready c threshold T :=
  let ⟨_, _, hr⟩ := h
  hr.of_le le_rfl hr.reg

theorem Can.shop (h : l.Can c s T) : c.Good := h.ready.shop

theorem Ready.reaches20 (h : l.Ready c r T) : l.Reaches r 20 :=
  Or.inl (le_trans (by unfold threshold; norm_num : (20 : ℝ) ≤ threshold + 1)
    (by gcongr; exact h.reg))

theorem Ready.can20 (h : l.Ready c r T) : l.Can c 20 T := h.can h.reaches20

theorem Can.max20 (h : l.Can c s T) : l.Can c (max s 20) T := by
  rcases le_total s 20 with h' | h'
  · rw [max_eq_right h']; exact h.ready.can20
  · rw [max_eq_left h']; exact h

/-! ## Solution rules -/

variable {f g u v : Ground (I → ℝ)}

theorem Eqn.mono (hu : l.Eqn c T f u) (hs : T' ⊆ T) : l.Eqn c T' f u :=
  fun t ht => hu t (hs ht)

theorem Eqn.congr_force (hu : l.Eqn c T f u) (he : ∀ t ∈ T, EqOn (f t) (g t) c.out) :
    l.Eqn c T g u :=
  fun t ht => (hu t ht).trans (he t ht)

theorem Eqn.add (hu : l.Eqn c T f u) (hv : l.Eqn c T g v) :
    l.Eqn c T (f + g) (u + v) := by
  intro t ht
  rw [map_add]
  exact fun _ hx => congrArg₂ (· + ·) (hu t ht hx) (hv t ht hx)

theorem Eqn.sub (hu : l.Eqn c T f u) (hv : l.Eqn c T g v) :
    l.Eqn c T (f - g) (u - v) := by
  intro t ht
  rw [map_sub]
  exact fun _ hx => congrArg₂ (· - ·) (hu t ht hx) (hv t ht hx)

theorem Eqn.smul (hu : l.Eqn c T f u) (d : ℝ) :
    l.Eqn c T (d • f) (d • u) := by
  intro t ht
  rw [map_smul]
  exact fun x hx => congrArg (d • ·) (hu t ht hx)

theorem Sol.erase (hu : l.Sol c s T f u) : l.Sol c.erase s T f u :=
  { hu with fits := hu.fits.erase }

theorem Sol.of_le (hu : l.Sol c s T f u) (hs : s' ≤ s) : l.Sol c s' T f u :=
  { hu with wave := Wave_mem_of_le hu.wave hs }

theorem Sol.mono (hu : l.Sol c s T f u) (hs : T' ⊆ T) : l.Sol c s T' f u :=
  ⟨Wave_mem_mono hu.wave hs, hu.fits.mono hs, hu.smooth.mono hs, hu.eqn.mono hs⟩

theorem Sol.congr_force (hu : l.Sol c s T f u) (he : ∀ t ∈ T, EqOn (f t) (g t) c.out) :
    l.Sol c s T g u := { hu with eqn := hu.eqn.congr_force he }

theorem Sol.class_one (hu : l.Sol c s T f u) : u.Class 1 T := hu.smooth.of_le (by decide)

theorem Sol.pair_mem (hu : l.Sol c s T f u) {t : ℝ} (ht : t ∈ T) :
    (c.state s t).mem (u.pair t) :=
  Shop.state_mem.mpr ⟨hu.fits _ ht, Wave_pair_mem hu.wave ht⟩

theorem Sol.zero : l.Sol c s T 0 0 where
  wave := Wave_valid.zero_mem
  fits t _ := by
    change c.Fits t ((0 : Ground _).pair t).1 ∧ c.Fits t ((0 : Ground _).pair t).2
    rw [pair_zero]; exact ⟨Shop.fits_zero, Shop.fits_zero⟩
  smooth := Class.zero
  eqn := by intro t _; rw [map_zero]; exact fun _ _ => rfl

theorem Sol.add (hu : l.Sol c s T f u) (hv : l.Sol c s T g v) :
    l.Sol c s T (f + g) (u + v) where
  wave := Wave_valid.add_mem hu.wave hv.wave
  fits t ht := ⟨(hu.fits t ht).1.add (hv.fits t ht).1, by
    rw [hu.class_one.dt_add hv.class_one ht]
    exact (hu.fits t ht).2.add (hv.fits t ht).2⟩
  smooth := hu.smooth.add hv.smooth
  eqn := hu.eqn.add hv.eqn

theorem Sol.sub (hu : l.Sol c s T f u) (hv : l.Sol c s T g v) :
    l.Sol c s T (f - g) (u - v) where
  wave := Wave_valid.sub_mem hu.wave hv.wave
  fits t ht := ⟨(hu.fits t ht).1.sub (hv.fits t ht).1, by
    rw [hu.class_one.dt_sub hv.class_one ht]
    exact (hu.fits t ht).2.sub (hv.fits t ht).2⟩
  smooth := hu.smooth.sub hv.smooth
  eqn := hu.eqn.sub hv.eqn

theorem Sol.smul (hu : l.Sol c s T f u) (d : ℝ) :
    l.Sol c s T (d • f) (d • u) where
  wave := Wave_valid.smul_mem d hu.wave
  fits t ht := ⟨(hu.fits t ht).1.smul d, by
    rw [hu.class_one.dt_smul d ht]; exact (hu.fits t ht).2.smul d⟩
  smooth := hu.smooth.smul d
  eqn := hu.eqn.smul d

/-! ## Solver and cycle -/

variable {x : Phase (I → ℝ)}

theorem solve_erase : l.solve c.erase a b = l.solve c a b := rfl

theorem cycle_erase : l.cycle c.erase a b = l.cycle c a b := rfl

theorem cycle_apply (hs : (l.solve c a b (x, 0)).Class 1 T) (ht : b ∈ T) :
    l.cycle c a b x = (l.solve c a b (x, 0)).pair b :=
  hs.trace_eq ht

theorem Sol.solveAux (hu : l.Sol c 20 (Icc a b) f u) (hab : a ≤ b) (hx : u.pair a = x) :
    l.Sol c 20 (Icc a b) f (l.solveAux c a b (x, f)) ∧ (l.solveAux c a b (x, f)).pair a = x := by
  rw [solveAux_def]
  refine chooseLin_spec (R := fun p : Phase (I → ℝ) × _ => fun u =>
    l.Sol c 20 (Icc a b) p.2 u ∧ u.pair a = p.1)
    ⟨Sol.zero, pair_zero _⟩ ?_ ?_ (x, f) u ⟨hu, hx⟩
  · intro p v p' v' hv hv'
    exact ⟨hv.1.add hv'.1, (hv.1.class_one.pair_add hv'.1.class_one (left_mem_Icc.mpr hab)).trans
      (congrArg₂ _ hv.2 hv'.2)⟩
  · intro d p v hv
    exact ⟨hv.1.smul d, (hv.1.class_one.pair_smul d (left_mem_Icc.mpr hab)).trans
      (congrArg _ hv.2)⟩

/-- If a solution exists with specified initial pair, and we have uniqueness
on the erased shop, the solver produces one too. -/
theorem Sol.solve (hu : l.Sol c s (Icc a b) f u) (hs : 20 ≤ s)
    (hab : a < b) (hr : l.Runs c.erase a b) (hx : u.pair a = x) :
    l.Sol c s (Icc a b) f (l.solve c a b (x, f)) ∧ (l.solve c a b (x, f)).pair a = x := by
  obtain ⟨hv, hvx⟩ := (hu.of_le hs).erase.solveAux hab.le hx
  have he := hr.unique (hu.of_le hs).erase hv (hx.trans hvx.symm)
  refine ⟨⟨hu.wave.imp (fun _ hw => Wave_congr hw (Span.Icc hab) hv.class_one he), ?_,
    hv.smooth, hv.eqn⟩, hvx⟩
  intro t ht
  change c.Fits t ((l.solveAux c.erase a b (x, f)).pair t).1 ∧
    c.Fits t ((l.solveAux c.erase a b (x, f)).pair t).2
  rw [← hu.class_one.pair_congr hv.class_one (Span.Icc hab) he ht]
  exact hu.fits t ht

/-! ## Consequences of the IVP estimate -/

variable {A B : ℝ}

theorem Estimate.ws (h : l.Estimate c s a b C) (hu : l.Sol c 20 (Icc a b) f u)
    (hx : Phase.gauge s (u.pair a) A) (hm : (c.force (max s 20) (Icc a b)).mem f)
    (hf : WS (s - 1) 0 (Icc a b) f B) :
    Wave s (Icc a b) u (C * (A + (b - a) * B)) := by
  have hw := h hu hx hm continuousOn_const (WS_zero_iff.mp hf).2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hw
  exact hw

theorem Estimate.force (h : l.Estimate c s a b C) (hu : l.Sol c 20 (Icc a b) f u)
    (hs : 20 ≤ s)
    (hx : Phase.gauge s (u.pair a) A) (hf : c.force s (Icc a b) f B) :
    Wave s (Icc a b) u (C * (A + (b - a) * B)) :=
  h.ws hu hx (by rw [max_eq_left hs]; exact ⟨_, hf⟩) hf.ws

theorem Estimate.hom (h : l.Estimate c s a b C) (hu : l.Sol c 20 (Icc a b) 0 u)
    (hx : Phase.gauge s (u.pair a) A) : Wave s (Icc a b) u (C * A) := by
  simpa only [mul_zero, add_zero] using h.ws hu hx Shop.force_valid.zero_mem WS_valid.zero

theorem Estimate.nonneg (h : l.Estimate c s a b C) : 0 ≤ C := by
  rw [← mul_one C]
  refine Wave_valid.nonneg (h.hom Sol.zero ?_)
  rw [pair_zero]; exact Phase.gauge_valid.mono Phase.gauge_valid.zero zero_le_one

theorem Estimate.mono (h : l.Estimate c s a b C) (hab : a ≤ b) (hC : C ≤ C') :
    l.Estimate c s a b C' := by
  intro f u A d hu hx hm hd hf
  exact Wave_valid.mono (h hu hx hm hd hf) (mul_le_mul_of_nonneg_right hC
    (add_nonneg (Phase.gauge_valid.nonneg hx)
      (intervalIntegral.integral_nonneg hab (fun t ht => (hf t ht).nonneg))))

theorem Estimate.of_erase (h : l.Estimate c.erase s a b C) : l.Estimate c s a b C := by
  intro f u A d hu hx hm hd hf
  exact h hu.erase hx (Shop.force_mem_erase hm) hd hf

theorem Estimate.upgrade (h : l.Estimate c s a b C) (hs : 20 ≤ s)
    (hu : l.Sol c 20 (Icc a b) f u) (hx : (Phase.gauge s).mem (u.pair a))
    (hf : (c.force s (Icc a b)).mem f) : l.Sol c s (Icc a b) f u := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hf⟩ := hf
  exact { hu with wave := ⟨_, h.force hu hs hx hf⟩ }

theorem Runs.solve (h : l.Runs c a b) (hr : l.Runs c.erase a b) (hab : a < b)
    (hx : (c.state 20 a).mem x)
    (hf : (c.force 20 (Icc a b)).mem f) :
    l.Sol c 20 (Icc a b) f (l.solve c a b (x, f)) ∧ (l.solve c a b (x, f)).pair a = x :=
  let ⟨_, hu, hx⟩ := h.ex hx hf
  hu.solve le_rfl hab hr hx

end Machine

end Ha

/-! ## Advancing time -/

namespace Ground

variable {E : Type*}

/-- Advance a field by a given time. -/
def advance (r : ℝ) (u : Ground E) : Ground E := fun t => u (t + r)

theorem advance_apply (r : ℝ) (u : Ground E) (t : ℝ) : advance r u t = u (t + r) := rfl

theorem advance_advance (r p : ℝ) (u : Ground E) :
    advance r (advance p u) = advance (r + p) u := by
  funext t; exact congrArg u (add_assoc ..)

theorem advance_zero_time (u : Ground E) : advance 0 u = u :=
  funext fun t => congrArg u (add_zero t)

theorem advance_of_periodic {u : Ground E} {r : ℝ} (h : Function.Periodic u r) :
    advance r u = u :=
  funext h

theorem advance_uncurry (r : ℝ) (u : Ground E) :
    (advance r u).uncurry = fun z => u.uncurry (z + tx r 0) := by
  funext z
  rw [uncurry_apply, uncurry_apply]
  have he : sp (z + tx r 0) = sp z := by
    funext i; change z i.succ + tx r 0 i.succ = z i.succ
    rw [tx_succ, Pi.zero_apply, add_zero]
  rw [he]; rfl

theorem tx_add_time (t r : ℝ) (x : V 3) : tx t x + tx r 0 = tx (t + r) x := by
  simpa only [txCLE_apply, Prod.fst_add, Prod.snd_add, add_zero] using
    (map_add (txCLE 3) (t, x) (r, 0)).symm

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dt_advance (r : ℝ) (u : Ground E) : (advance r u).dt = advance r u.dt := by
  funext t x; exact deriv_comp_add_const (fun t => u t x) r t

theorem pair_advance (r : ℝ) (u : Ground E) (t : ℝ) :
    (advance r u).pair t = u.pair (t + r) :=
  Prod.ext rfl (congrFun (dt_advance r u) t)

private theorem pd_shift (f : V 4 → E) (a : V 4) (i : Fin 4) :
    pd i (fun z => f (z + a)) = fun z => pd i f (z + a) := by
  funext z; rw [pd, fderiv_comp_add_right]; rfl

theorem j1_advance (r : ℝ) (u : Ground E) : (advance r u).j1 = advance r u.j1 := by
  funext t x
  rw [j1, advance_apply (u := u.j1), j1]
  congr 1
  funext i
  rw [grad, advance_uncurry, pd_shift, ← tx_add_time]; rfl

theorem j2_advance (r : ℝ) (u : Ground E) : (advance r u).j2 = advance r u.j2 := by
  funext t x
  rw [j2, advance_apply (u := u.j2), j2, j1_advance]
  congr 1
  funext i j
  rw [WJ.hess, advance_uncurry, pd_shift, pd_shift, ← tx_add_time]; rfl

variable {r s A : ℝ} {T T' : Set ℝ} {u : Ground E} {j : ℕ}

theorem Class.advance (h : u.Class j T) (hm : MapsTo (· + r) T' T) :
    (advance r u).Class j T' := by
  intro t ht x
  rw [advance_uncurry]
  refine ContDiffAt.comp (f := fun z => z + tx r 0) (g := u.uncurry) _
    ?_ (contDiffAt_id.add contDiffAt_const)
  simpa only [tx_add_time] using h _ (hm ht) x

theorem WS_advance (h : WS s j T u A) (hm : MapsTo (· + r) T' T) :
    WS s j T' (advance r u) A :=
  Gauge.cube_translate h hm

theorem Wave_advance (h : Wave s T u A) (hm : MapsTo (· + r) T' T) :
    Wave s T' (advance r u) A :=
  ⟨h.nonneg, h.smooth.advance hm, fun t ht => by rw [pair_advance]; exact h.pair _ (hm ht)⟩

end Ground

namespace Ha
open SmoothBranching.Ha

variable {T T' : Set ℝ} {r q s A : ℝ} {I : Type}

namespace Shop
open SmoothBranching.Ha.Shop

def advance (r : ℝ) (c : Shop) : Shop := { c with inner := fun t => c.inner (t + r) }

theorem advance_advance (r p : ℝ) (c : Shop) :
    advance r (advance p c) = advance (r + p) c := by
  simp only [advance, add_assoc]

theorem advance_zero (c : Shop) : advance 0 c = c := by simp only [advance, add_zero]

variable {c : Shop}

theorem Periodic.advance (h : c.Periodic r) : advance r c = c := by
  rw [Shop.advance, show (fun t => c.inner (t + r)) = c.inner from funext h]

theorem Accepts.advance {st : Stencil 3} (h : c.Accepts st) (r : ℝ) :
    (advance r c).Accepts st :=
  ⟨h.out, fun _ => h.inner _⟩

theorem Good.advance (h : c.Good) (r : ℝ) : (advance r c).Good :=
  ⟨h.out, fun _ => h.inner _, fun _ => h.sub _⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Ground E}

theorem force_advance (h : c.force s T u A) (hm : MapsTo (· + r) T' T) :
    (c.advance r).force s T' (Ground.advance r u) A :=
  ⟨fun _ ht => h.safe _ (hm ht), h.cont.comp (continuous_id.add continuous_const).continuousOn hm,
    WS_advance h.ws hm⟩

variable [FiniteDimensional ℝ E]

theorem state_advance (r t : ℝ) :
    (c.advance r).state (E := E) s t = c.state s (t + r) :=
  rfl

theorem FitsOn.advance (h : c.FitsOn T u) (hm : MapsTo (· + r) T' T) :
    (c.advance r).FitsOn T' (Ground.advance r u) := by
  intro t ht; rw [dt_advance]; exact h _ (hm ht)

end Shop

namespace Delay

/-- Time advancement, changing only active channels (so periodicity gives
identity even if unused rows aren't periodic). -/
def advance (r : ℝ) (d : Delay I) : Delay I where
  count := d.count
  span := d.span
  sensor i := if i < d.count then Ground.advance r (d.sensor i) else d.sensor i
  sender i := if i < d.count then Ground.advance r (d.sender i) else d.sender i

variable {d : Delay I} {i : ℕ}

theorem sensor_advance (r : ℝ) (hi : i < d.count) :
    (d.advance r).sensor i = Ground.advance r (d.sensor i) :=
  ite_eq_left hi

theorem sender_advance (r : ℝ) (hi : i < d.count) :
    (d.advance r).sender i = Ground.advance r (d.sender i) :=
  ite_eq_left hi

theorem advance_advance (r p : ℝ) (d : Delay I) :
    advance r (advance p d) = advance (r + p) d := by
  simp only [advance]; congr 1 <;> funext i <;>
    by_cases hi : i < d.count <;> simp only [hi, ↓reduceIte, Ground.advance_advance]

theorem advance_zero (d : Delay I) : advance 0 d = d := by
  simp only [advance, Ground.advance_zero_time, ite_self]

theorem Periodic.advance (h : d.Periodic r) : d.advance r = d := by
  rw [Delay.advance]
  apply congrArg₂ (Delay.mk d.span d.count) (x' := d.sensor) (y' := d.sender)
  · funext i; split
    · exact advance_of_periodic (h.sensor i ‹_›)
    · rfl
  · funext i; split
    · exact advance_of_periodic (h.sender i ‹_›)
    · rfl

theorem Periodic.int_mul (h : d.Periodic r) (n : ℤ) : d.Periodic (n * r) :=
  ⟨h.aligned.int_mul _, fun i hi => (h.sensor i hi).int_mul n,
    fun i hi => (h.sender i hi).int_mul n⟩

end Delay

theorem Shop.Periodic.int_mul {c : Shop} (h : c.Periodic r) (n : ℤ) : c.Periodic (n * r) :=
  Function.Periodic.int_mul h n

namespace Machine

def advance (r : ℝ) (l : Machine I) : Machine I :=
  { l with lc := Ground.advance r l.lc
           damp := { l.damp with pulse := fun t => l.damp.pulse (t + r) }
           delay := l.delay.advance r }

theorem advance_advance (r p : ℝ) (l : Machine I) :
    advance r (advance p l) = advance (r + p) l := by
  simp only [advance, Delay.advance_advance, Ground.advance_advance, add_assoc]

theorem advance_zero (l : Machine I) : advance 0 l = l := by
  simp only [advance, Delay.advance_zero, Ground.advance_zero_time, add_zero]

variable {l : Machine I}

theorem Periodic.advance (h : l.Periodic r) : l.advance r = l := by
  rw [Machine.advance, Ground.advance_of_periodic h.lc,
    show (fun t => l.damp.pulse (t + r)) = _ from funext h.pulse, h.delay.advance]

theorem Periodic.int_mul (h : l.Periodic r) (n : ℤ) : l.Periodic (n * r) :=
  ⟨h.lc.int_mul _, h.pulse.int_mul _, h.delay.int_mul _⟩

end Machine

end Ha

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
