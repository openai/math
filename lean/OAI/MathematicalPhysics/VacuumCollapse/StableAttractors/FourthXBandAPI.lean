module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.XBand.Ruling -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.XBand.Ignition -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.XBand.Bills -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.XBand.Charts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillXVac -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import Mathlib.Analysis.Real.Pi.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthRunCut -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Transit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthPathHSum -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorSingle

-- internal

/-!
# Approximate band solution for exterior continuation

EXBand. The equation is local; periodicity uses the spatial torus while the
zone is in a single copy. No incoming-data error: exact support matters for
iteration. We give the derivative estimates needed in the closure step.

This file: periodize, settle the slow debt, and conclude.
Reduce to recent sources via a partition of unity in translates. Get back
periodic solutions by summation and folding. Use EXLow after periodization
(which still gives inlet clearance and the host property for the debt).
Finally upgrade accuracy by cap renewal.

Result `solveBandX` at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section
open scoped Price

-- begin internal

section
namespace Fourth.XBand
open scoped Dominance Epoch
open Ep Cyl ER
open scoped Accelerate FastAdditive

epoch_bundle Bank where
  low := solve_lowX

variable [Epoch]

structure Input (s : Side) (T : ℋ ℝ) (f : ℋ TenF) : Prop where
  time : Ev (∃ n : ℕ, T = n*Δ ∧ 1 ≤ T ∧ T ≤ H.val)
  band : (View.all H _).Band 0 bandInX bandInX f
  smooth : Ev (COn ⊤ f Set.univ)
  period : Ev (PerX T f)
  inlet : Ev (StartsX s 3 f)

@[price_unfold] def value (i : ℕ) := Epoch.big (20_000_000 + i)

/-- A payment after periodization. Costs in H powers instead of K
except in `equation` (transported directly from `Paid.equation`). -/
structure Returned (s : Side) (T : ℋ ℝ) (f u r : ℋ TenF) : Prop where
  good : Ev (COn ⊤ u Set.univ ∧ PerX T u ∧ StartsX s 3 u)
  band : (View.all H _).Band 0 (value 100) (value 100) u
  low : (View.all H _).Band 0 (σX/10) (value 100) r
  margin : ∃ b : ℋ ℝ, Ev (3 < b) ∧ H.Lo 0 (b - 3) ∧ Ev (PerX T r ∧ StartsX s b r)
  host : Ev (∀ x, r x ≠ 0 → s.region.actual x = s.region.host x)
  equation : ∀ x : ℋ (X 4), Ev (x ∈ zone s) → K.Bd (-coin 200) (op s u x + r x - f x)

open Filter Topology Set

/-! ### Wrapping a recent field -/

def hop (T : ℝ) (i : ℤ) : X 4 := X.cons (i*T) 0

def move (T : ℝ) (u : TenF) (i : ℤ) : TenF :=
  fun x => u (x + hop T i)

def roll (T : ℝ) (u : TenF) : TenF :=
  fun x => ∑ᶠ i, move T u i x

/-- Periodize a sufficiently local field. -/
def wrap (T : ℝ) (u : TenF) : TenF :=
  roll T u ∘ foldX

omit [Epoch] in
lemma wrap_per (T : ℝ) (u : TenF) : PerX T (wrap T u) := by
  apply perX_fold
  intro x
  unfold roll
  calc
    _ = ∑ᶠ i : ℤ, move T u (i+1) x := by
      apply finsum_congr
      intro i
      simp only [move, hop, Int.cast_add, Int.cast_one, add_mul, one_mul]
      rw [add_assoc, ← X.cons_add, zero_add, add_comm T]
    _ = _ := finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun i => move T u i x)

omit [Epoch] in
lemma origin {T : ℝ} {u : TenF} {x : X 4} (ne : roll T u x ≠ 0) :
    ∃ i, u (x + hop T i) ≠ 0 := by
  by_contra! n
  exact ne (finsum_eq_zero_of_forall_eq_zero n)

section
variable [Cur]

def days : ℝ := H.val ^ 2

structure Local (u : TenF) : Prop where
  smooth : COn ⊤ u univ
  recent (x : X 4) : u x ≠ 0 → |x 0| ≤ days
  space (x : X 4) : u x ≠ 0 → ‖X.tail x‖ ≤ 2

structure Window (T : ℝ) (x : X 4) (l r : ℤ) : Prop where
  one : 1 ≤ T
  lo : x 0 + l*T ≤ -days - 2
  hi : days + 2 ≤ x 0 + r*T
  le : l ≤ r
  size : ((Finset.Ico l r).card : ℝ) ≤ 10*days

lemma window {T : ℝ} (t : 1 ≤ T) (x : X 4) : ∃ l r, Window T x l r := by
  let a := (-days - 2 - x 0)/T
  let b := (days + 2 - x 0)/T
  have d : 1 ≤ days := one_le_pow₀ H.one_lt.le
  have pos : 0 < T := by positivity
  have le : ⌊a⌋ ≤ ⌈b⌉ := by
    exact_mod_cast (Int.floor_le a).trans
      ((show a ≤ b by unfold a b; gcongr; price only [d]).trans (Int.le_ceil b))
  refine ⟨_, _, t, ?_, ?_, le, ?_⟩
  · rw [add_comm]; exact le_sub_iff_add_le.mp ((le_div_iff₀ pos).mp (Int.floor_le a))
  · rw [add_comm (x 0)]; exact sub_le_iff_le_add.mp ((div_le_iff₀ pos).mp (Int.le_ceil b))
  rw [Int.card_Ico, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr le), Int.cast_sub]
  have : b - a ≤ days * 6 := by
    rw [show b-a = (days*2+4)/T by unfold a b; ring]
    exact (div_le_self (by positivity) t).trans (by price only [d])
  price only [this, d, Int.lt_floor_add_one a, Int.ceil_lt_add_one b]

namespace Local
variable {u : TenF} (h : Local u) {T : ℝ} {x : X 4} {l r : ℤ}
include h

lemma segment (w : Window T x l r) :
    roll T u =ᶠ[𝓝 x] ∑ i ∈ Finset.Ico l r, move T u i := by
  filter_upwards [((continuous_apply (0 : Fin 4) (A := fun _ => ℝ)).continuousAt
    (x := x)).eventually (Metric.ball_mem_nhds (x 0) one_pos)] with y hy
  rw [Finset.sum_apply, roll]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  have d : |y 0 - x 0| < 1 := hy
  have a : |y 0 + i*T| ≤ days := h.recent _ hi
  apply Finset.mem_Ico.mpr
  price only [d, a, w.lo, w.hi, w.one]

lemma move_reg (k : ℕ∞) (T : ℝ) (i : ℤ) (x : X 4) : CAt k (move T u i) x :=
  ((h.smooth _ trivial).lower le_top).comp _ (contDiffAt_id.add contDiffAt_const)

open scoped Real in
lemma collar (x : X 4)
    (hi : ‖X.tail x‖ ∈ Icc (π - 0.1) (π + 0.1)) : roll T u x = 0 := by
  by_contra ne
  obtain ⟨i, hi'⟩ := origin ne
  have := h.space _ hi'
  rw [X.tail_add, hop, X.tail_cons, add_zero] at this
  price only [this, hi.1, Real.pi_gt_three]

lemma regular (t : 1 ≤ T) : COn ⊤ (wrap T u) univ := by
  intro y _
  apply cat_comp_foldX h.collar
  obtain ⟨_, _, w⟩ := window t (foldX y)
  apply ContDiffAt.congr_of_eventuallyEq _ (h.segment w)
  rw [Finset.sum_fn]
  exact ContDiffAt.sum (fun _ _ => h.move_reg _ T _ _)

lemma jet (w : Window T (foldX x) l r) (v : List (Fin 4)) :
    pds v (wrap T u) x =
      ∑ i ∈ Finset.Ico l r, pds v u (foldX x + hop T i) := by
  rw [wrap, pds_comp_foldX h.collar, pds_congr v (h.segment w),
    Finset.sum_fn, pds_sum _ (fun _ _ => h.move_reg _ T _ _)]
  exact Finset.sum_congr rfl (fun _ _ => congrFun (pds_translate _ _) _)

lemma local_form (w : Window T x l r) (hx : x ∈ tube 1) :
    wrap T u =ᶠ[𝓝 x] ∑ i ∈ Finset.Ico l r, move T u i := by
  have eq := foldX_of_lt ((tail_le hx).trans_lt (by price only [Real.pi_gt_three]))
  have hf := comp_foldX_near (h.collar (T := T)) x
  rw [eq, sub_self] at hf
  simp only [add_zero] at hf
  exact hf.trans (h.segment w)

lemma op_wrap (w : Window T x l r) (hx : x ∈ tube 1)
    {s : Side} (per : PerX T (coeff s)) :
    op s (wrap T u) x = ∑ i ∈ Finset.Ico l r, op s u (x + hop T i) := by
  rw [op, Twin.single_congr _ (h.local_form w hx),
    Twin.single_sum _ (fun _ _ => h.move_reg _ T _ _)]
  exact Finset.sum_congr rfl fun i _ => EX.single_translate (per.int_mul i).time u x

end Local

def cut (s : Side) (T : ℝ) (f : TenF) : TenF :=
  fun x => (s.region.cut (-T) x - s.region.cut 0 x) • f x

lemma h_one (R : Region) : R.h ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos K.one_lt.le (neg_nonpos.mpr R.mesh_pos.le)

omit [Epoch] [Cur] in
private lemma telescopes (g : ℤ → ℝ) {l r : ℤ} (h : l ≤ r) :
    ∑ i ∈ Finset.Ico l r, (g (i+1) - g i) = g r - g l := by
  induction r, h using Int.leInduction with
  | base => simp
  | succ r h ih =>
    rw [← Finset.insert_Ico_right_eq_Ico_add_one h, Finset.sum_insert (by simp),
      ih, sub_add_sub_cancel]

lemma cut_sum {T : ℝ} {x : X 4} {l r : ℤ} (w : Window T x l r) {f : TenF}
    (s : Side) (p : PerX T f) :
    ∑ i ∈ Finset.Ico l r, cut s T f (x + hop T i) = f x := by
  let g := fun i => s.region.cut 0 (x + hop T i)
  have d : 0 ≤ days := sq_nonneg _
  have left : g l = 0 := s.region.cut_zero (by change x 0 + l*T ≤ 0; price only [d, w.lo])
  have right : g r = 1 := s.region.cut_one (by
    change _ ≤ x 0 + r*T; price only [d, w.hi, h_one s.region])
  have eq i : cut s T f (x + hop T i) = (g (i+1) - g i) • f x := by
    have per : f (x + hop T i) = f x := (p.int_mul i).time x
    have shift : s.region.cut (-T) (x + hop T i) = g (i+1) := by
      simp only [g, Region.cut, hop, Pi.add_apply, X.cons_zero, Int.cast_add, Int.cast_one]
      ring_nf
    rw [cut, per, shift]
  simp_rw [eq]
  rw [← Finset.sum_smul, telescopes _ w.le, left, right, sub_zero, one_smul]

end

/-! ### Size conversion and finite sums -/

variable {s : Side} {T : ℋ ℝ} {f u r : ℋ TenF}

theorem rebase {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℋ (X 4 → F)} {x : ℋ (X 4)} {b c : ℝ} :
    H.g.Sym ⊤ g x (fun _ => H.val ^ b) (H.val ^ c) ↔
    K.g.Sym ⊤ g x (fun _ => K.val ^ (a * b)) (K.val ^ (a * c)) := by
  simp only [H_pow]
  exact ⟨fun h => ⟨h.uc, fun w l _ => H_dom.mp (h.bound w l)⟩,
    fun h => ⟨h.uc, fun w l _ => H_dom.mpr (h.bound w l)⟩⟩

theorem units {b c : ℝ} (hb : 0 ≤ b) :
    (View.all H _).Band 0 b c f ↔ plain.Band 0 (a*b) (a*c) f := by
  rw [plain, View.band_zero_all hb, View.band_zero_all (mul_nonneg a_pos.le hb)]
  exact forall_congr' fun _ => rebase

theorem window_ev (t : Ev (1 ≤ T)) (x : ℋ (X 4)) :
    ∃ l r : ℋ ℤ, Ev (Window T x l r) ∧
      K.Bd (2*a) ((Finset.Ico l r).card : ℋ ℝ) := by
  have h := t.mono fun p => window p x
  simp only [Ev.exists_iff] at h
  obtain ⟨l, r, w⟩ := h
  refine ⟨_, _, w, ?_⟩
  have size := w.mono Window.size
  have nn : Ev (0 ≤ ((Finset.Ico l r).card : ℝ)) := Ev.all (Nat.cast_nonneg _)
  unfold days at size
  dominance only [size, nn]

theorem Charge.local_field {b c : ℝ} (h : Charge (LocalHit s) b c u) : Ev (Local u) := by
  have days : Ev (∀ x, u x ≠ 0 → |x 0| ≤ days) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun ne => ?_
    unfold XBand.days
    dominance only [a_pos, (h.hit x ne).time]
  have space : Ev (∀ x, u x ≠ 0 → ‖X.tail x‖ ≤ 2) :=
    Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun n => (h.hit x n).space
  evt [h.smooth, days, space] with sm t sp
  exact ⟨sm, t, sp⟩

theorem Charge.wrap_band {b c : ℝ} (h : Charge (LocalHit s) b c u) (t : Ev (1 ≤ T)) :
    plain.Band 0 b (2*a+c) (wrap T u) := by
  refine View.Band.intro (fun x _ k hk => ?_) ?_
  · evt [h.local_field, t] with f t
    exact (f.regular t x trivial).lower le_top
  intro v
  apply View.bd_all.mpr
  intro x
  obtain ⟨l, r, w, size⟩ := window_ev t (foldX x)
  rw [add_assoc]
  have sum := size.dhsum (f := fun i => pds v u (foldX x + hop T i))
    (fun i _ => (h.band.jet v).all_val _)
  exact sum.congr (((h.local_field).and w).mono fun p => (p.1.jet p.2 v).symm)

lemma Input.time_one (p : Input s T f) : Ev (1 ≤ T) :=
  p.time.mono fun ⟨_, _, h, _⟩ => h

variable [Ladder]

theorem Input.bill (p : Input s T f) : Bill s (coin 0) (cut s T f) := by
  constructor
  · evt [p.smooth] with sm
    exact fun _ hx => ((s.region.smooth_cut _ _ hx).sub
      (s.region.smooth_cut _ _ hx)).smul (sm _ hx)
  · have b : plain.Band 0 (coin 0) (coin 0) f :=
      (units (by price only)).mp p.band
    have cb (u : ℋ ℝ) : plain.Band 0 (coin 0) 0 (s.region.cut u) :=
      ((View.band_zero_all s.region.mesh_pos.le).mpr
        (fun x => (s.region.tame_cut u x).sym)).widen (by
          unfold Region.mesh Region.base; cases s <;> dsimp [Side.region] <;> price only)
    have band := b.smul_left ((cb (-T)).sub (cb 0))
    rw [zero_add] at band
    exact band
  intro x ne
  constructor
  · evt [p.inlet, ne] with h ne
    by_contra! low
    exact ne (by rw [cut, h x low, smul_zero])
  have recent : Ev (|x 0| ≤ H.val) := by
    evt [p.time, ne] with t ne
    obtain ⟨_, _, t, h⟩ := t
    rw [abs_le]
    constructor
    · by_contra! low
      apply ne
      rw [cut, Region.cut_zero _ (by price only [low, t, h]),
        Region.cut_zero _ (by price only [low, t, h]),
        sub_self, zero_smul]
    · by_contra! hi
      apply ne
      rw [cut, Region.cut_one _ (by price only [hi, t, h, h_one s.region]),
        Region.cut_one _ (by price only [hi, t, h, h_one s.region]),
        sub_self, zero_smul]
  dominance only [recent]

/-! ### Wrapping the payment -/

section
omit [Ladder]

section
variable [Cur]

structure Orbit (s : Side) (T : ℝ) : Prop where
  one : 1 ≤ T
  start : PerX T (startX s)
  post : PerX T (postX s)
  coeff : PerX T (XBand.coeff s)
  actual : PerX T s.region.actual
  host : PerX T s.region.host

variable {T b : ℝ} (o : Orbit s T)
include o

omit o [Epoch] [Cur] in
lemma at_copy {F : Type} {v : X 4 → F} (p : PerX T v) (x) (i) :
    v (foldX x + hop T i) = v x :=
  ((p.int_mul i).time _).trans (p.fold x)

lemma Orbit.starts (u : TenF) (h : StartsX s b u) :
    StartsX s b (wrap T u) := by
  intro x hx
  by_contra ne
  obtain ⟨i, ne'⟩ := origin ne
  exact ne' (h _ (by rw [at_copy o.start]; exact hx))

lemma Orbit.zone {x} (hx : x ∈ zone s) (i) : x + hop T i ∈ zone s := by
  refine ⟨?_, hx.2.1.trans_eq ((o.start.int_mul i).time x).symm, ?_⟩
  · simpa [tube, rad, hop, X.tail_add] using hx.1
  exact ((o.post.int_mul i).time x).trans_le hx.2.2

end

lemma Paid.buffer (pay : Paid s (coin 90) (cut s T f) u r) :
    ∃ d : ℋ ℝ, Ev (3 < d) ∧ H.Lo 0 (d-3) ∧ Ev (StartsX s d r) := by
  obtain ⟨d, m, pass⟩ := Transit.underspill (p := fun d => StartsX s (3+d) r) (by
    intro d _ tiny
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun low => ?_
    by_contra no
    have hit := pay.debt.hit x (Ev.not_iff.mpr no)
    have near : Ev (|startX s x - 3| ≤ d) := by
      evt [hit.start, low] with s low
      price only [low, s]
    have mag := hit.lit
    unfold Lit at mag
    dominance only [tiny, mag, near])
  refine ⟨3+d, m.pos.mono (fun h => lt_add_of_pos_right _ h), ?_, pass⟩
  simpa [H_lo] using m.2

variable [Air]

lemma Input.orbit (p : Input s T f) : Ev (Orbit s T) := by
  obtain ⟨_, _, m⟩ := Air.markers.point
  have h := Air.climate.temper s.region
  evt [m, p.time, pde_global s, h.actual.periodic, h.host.periodic] with m t c g k
  obtain ⟨n, eq, one, _⟩ := t
  rw [eq] at one ⊢
  exact ⟨one, (m.start s).nat_mul n, (m.post s).nat_mul n, c.2.1.nat_mul n,
    g.nat_mul n, k.nat_mul n⟩

end

variable [Air]

lemma pay_accuracy (p : Input s T f) (pay : Paid s (coin 90) (cut s T f) u r)
    (x : ℋ (X 4)) (hx : Ev (x ∈ zone s)) :
    K.Bd (-coin 200) (op s (wrap T u) x + wrap T r x - f x) := by
  obtain ⟨l, n, w, size⟩ := window_ev p.time_one x
  have sum := size.dhsum
    (f := fun i => (fun y => op s u y + r y - cut s T f y) (x + hop T i))
    (fun i _ => pay.equation _ (by
      evt [p.orbit, hx] with o hx
      exact o.zone hx i))
  apply (sum.mono (by price only : _ ≤ -coin 200)).congr
  evt [w, hx, p.orbit, p.period, pay.solution.local_field, pay.debt.localize.local_field]
    with w hx o p u r
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, cut_sum w s p,
    u.op_wrap w hx.1 o.coeff, (r.local_form w hx.1).eq_of_nhds, Finset.sum_apply]
  rfl

theorem bring (solve : Covers s) (p : Input s T f) :
    ∃ u r : ℋ TenF, Returned s T f u r := by
  obtain ⟨u, r, pay⟩ := solve _ p.bill
  have debt := pay.debt.localize
  refine ⟨wrap T u, wrap T r, ?_, ?_, ?_, ?_, ?_, pay_accuracy p pay⟩
  · evt [p.orbit, pay.solution.local_field, pay.solution.basic.starts] with o l h
    exact ⟨l.regular o.one, wrap_per _ _, o.starts _ h⟩
  · rw [units (by price only)]
    exact (pay.solution.wrap_band p.time_one).mono le_rfl (by price only) (by price only)
  · rw [units (by unfold σX; price only)]
    exact (debt.wrap_band p.time_one).mono le_rfl (by unfold σX; price only) (by price only)
  · obtain ⟨d, pos, lower, start⟩ := pay.buffer
    refine ⟨d, pos, lower, ?_⟩
    evt [p.orbit, start] with o h
    exact ⟨wrap_per _ _, o.starts _ h⟩
  have host : Ev (∀ x, r x ≠ 0 → s.region.actual x = s.region.host x) :=
    Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun nz => (pay.debt.hit x nz).host
  evt [p.orbit, host] with o h
  intro x ne
  obtain ⟨i, n⟩ := origin ne
  exact (at_copy o.actual x i).symm.trans ((h _ n).trans (at_copy o.host x i))

/-! ### Settle the slow debt -/

theorem settle [Bank] (solve : Covers s) (p : Input s T f) :
    ∃ z : ℋ TenF,
      Ev (COn ⊤ z univ ∧ PerX T z ∧ StartsX s 3 z) ∧
      (View.all H _).Band 0 (value 110) (value 110) z ∧
      (View.of H (zone s)).Bd (-value 190) (op s z - f) := by
  obtain ⟨u, r, q⟩ := bring solve p
  obtain ⟨b, hb, mb, per⟩ := q.margin
  obtain ⟨v, good, band, error⟩ :=
    Bank.low s T p.time b hb mb r (value 100) q.low per q.host
  refine ⟨u+v, ?_, ?_, ?_⟩
  · evt [q.good, good] with a b
    refine ⟨fun _ hx => (a.1 _ hx).add (b.1 _ hx), a.2.1.add b.2.1, ?_⟩
    intro x hx; rw [Pi.add_apply, a.2.2 x hx, b.2.2 x hx, add_zero]
  · exact View.Band.add (q.band.mono le_rfl (by price only) (by price only))
      (band.mono le_rfl (by price only) (by price only))
  apply View.bd_of.mpr
  intro x hx
  obtain ⟨_, _, m⟩ := map_exists
  have zone : Ev (x ∈ zoneX s 2 widthX) := by
    evt [m, hx]
    exact ⟨hx.1, hx.2.1, hx.2.2.trans (by price only [m.zone_width, width_pos])⟩
  have slow := error.bd.of_val x zone
  have fast : H.Bd (-value 200) (op s u x + r x - f x) := by
    rw [H_bd, mul_neg]; exact q.equation x hx
  apply ((fast.add_max slow).mono (by unfold vacX; price only : _ ≤ -value 190)).congr
  evt [q.good, good, pde_global s] with a b e
  have reg : COn 2 v univ := fun _ hx => (b.1 _ hx).lower le_top
  rw [← e.2.2 v reg]
  simp only [op, Pi.sub_apply]
  rw [Twin.single_add _ ((a.1 x trivial).lower le_top) (reg x trivial)]
  abel

/-! ### Renew precision through all jets -/

theorem renewal (p : Input s T f) (smooth : Ev (COn ⊤ u univ))
    (band : (View.all H _).Band 0 (value 110) (value 110) u)
    (err : (View.of H (zone s)).Bd (-value 190) (op s u - f)) :
    (View.of H (zone s)).Band 0 (value 110) (-value 190) (s.region.frozen.linF (gX s) u - f) := by
  obtain ⟨_, _, m⟩ := map_exists
  have w : Cv (widthX^4) 0 :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds Air.climate.aperture.1
      (Ev.all (by intro; positivity))
      (m.mono fun h => by price only [h.zone_post, h.positive])
  have reg := Air.markers.zone s 2 _ (Ev.all ⟨by norm_num, by norm_num⟩) w
  have sub : (View.of H (zone s)).Sub (View.all H _) :=
    fun _ _ => ⟨trivial, .refl⟩
  have cf : (View.of H (zone s)).Band 0 (value 0) (value 0) (coeff s) := by
    rw [View.band_zero_of (by price only)]
    intro x hx
    rw [rebase]
    exact (gate_coeff s).set_sym (by price only) x
      (by evt [hx, m]; exact m.zone_gate hx)
  have cap : (View.of H (zone s)).Cap (value 110) (op s u - f) :=
    ((band.cap.restrict sub).single (cf.cap.mono (by price only))).sub
      (p.band.cap.weaken sub (by unfold bandInX; price only))
  have jet := (reg.mono (by price only : 0 ≤ value 110)).renew_bd cap err
  apply jet.congr
  evt [pde_global s, smooth] with eq sm
  rw [eq.2.2 _ (fun _ hx => (sm _ hx).lower le_top)]

end Fourth.XBand
end

-- end internal

namespace Ep

open ER Cyl

/-- Exterior band solution (EXBand). -/
public theorem solveBandX : Usually (
    ∀ (s : Side) (T : ℋ ℝ), Ev (∃ n : ℕ, T = n*Δ ∧ 1 ≤ T ∧ T ≤ H.val) →
    ∀ f : ℋ TenF,
    (View.all H _).Band 0 bandInX bandInX f →
    Ev (COn ⊤ f Set.univ) →
    Ev (PerX T f) →
    Ev (StartsX s 3 f) →
    ∃ u : ℋ TenF,
      Ev (COn ⊤ u Set.univ) ∧
      (View.all H _).Low (nX s + 20) bandOutX u ∧
      Ev (PerX T u) ∧
      Ev (StartsX s 3 u) ∧
      (View.of H (zoneX s 2 (widthX^4))).Low (nX s + 10) (-bandInX)
        (s.region.frozen.linF (gX s) u - f)) := /-impl-/
  open Fourth.XBand in by
    refine (ruling.and (ignition.and (Bank.usually.and (Air.usually.and ladder)))).mono ?_
    rintro _ ⟨r, i, _, _, _⟩ s T time f hf smooth per inlet
    have p : Input s T f := ⟨time, hf, smooth, per, inlet⟩
    obtain ⟨u, good, band, err⟩ := settle (covers (r s) (i s).1 (i s).2) p
    simp only [Ev.and_iff] at good
    have jet := renewal p good.1 band err
    have mx : max (value 110) 0 = value 110 := max_eq_left (by price only)
    unfold bandOutX bandInX
    refine ⟨u, good.1, (band _).grow ?_, good.2.1, good.2.2, (jet _).grow ?_⟩ <;>
      cases s <;> simp only [Nat.sub_zero, nX, Nat.cast_add, Nat.cast_ofNat, mx, add_mul] <;>
        price only

end Ep

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
