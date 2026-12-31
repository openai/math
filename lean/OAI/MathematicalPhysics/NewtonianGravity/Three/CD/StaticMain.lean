module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.StaticSpec
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Chip
import OAI.MathematicalPhysics.NewtonianGravity.Query
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac

/-!
# Static drains

Drain designated axes completely into their partner axes, with
exact lift. The pop sweep already gives the transfer up to a
small dyadic central fee. Prepay this before touching any of the
digits (which must still be readable when computing the fee).
This can be done bit by bit with just a control flag, using the
query subroutine.

Snapshot prediction through this process stays within budget.
In particular, partial payments affect only a central frame,
not the operands of even the last query.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Static

open OAI.MathematicalPhysics.NewtonianGravity.Two CB NC Macro Filter

variable {d : ℕ} {A : Alphabet d} {E : Engine A} (K : Knobs)

/-! ## Size and precision of central fee -/

lemma dyad_weight (n D) :
    DyadAt (K.tabBits n + k) (weight K n D) := by
  rw [weight, radix_cast]
  exact (dyadAt_tablet ..).mul (dyadAt_div_nat ..)

namespace Route

variable (r : Route d)

lemma abs_tax (j a) : |r.tax K j a| ≤ K.tablet r.n ^ 2 := by
  rw [tax]
  split
  · rw [abs_mul, home]
    est [small_weight K r.n (r.symbol_lt j a),
      anchors_le K r.n (r.height j) (r.word j) a.swap]
  · rw [abs_zero]
    exact sq_nonneg _

lemma abs_charge (j) : |r.charge K j| ≤ 2 * K.tablet r.n ^ 2 := by
  rw [charge]
  cases move r.g r.h j with
  | none => rw [Option.elim_none, abs_zero]; positivity
  | some a =>
    rw [Option.elim_some]
    est [r.abs_tax K j a, r.abs_tax K (j + 1) a.swap]

lemma abs_total (j) : |r.total K j| ≤ j * (2 * K.tablet r.n ^ 2) := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_sum fun _ _ => r.abs_charge K _).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

variable (hn : 1 ≤ r.n) (hh : r.h ≤ r.n) (hl : ∀ a, r.l a ≤ r.n)
include hn hh hl

lemma dyad_tax (j a) : DyadAt (horizon r.n) (r.tax K j a) := by
  rw [tax]
  split
  · refine ((dyad_weight K _ _).mul (dyadAt_anchors ..)).mono ?_
    rw [horizon, add_mul, mul_assoc]
    have := tabBits_le K r.n
    have := Nat.le_mul_of_pos_right k hn
    have := Nat.mul_le_mul_left k ((r.height_le j a.swap).trans (Nat.add_le_add hh (hl _)))
    rw [mul_add] at this
    omega
  · exact .zero

lemma dyad_charge (j) : DyadAt (horizon r.n) (r.charge K j) := by
  rw [charge]
  cases move r.g r.h j
  · exact .zero
  · exact (r.dyad_tax K hn hh hl _ _).sub (r.dyad_tax K hn hh hl _ _)

lemma dyad_total (j) : DyadAt (horizon r.n) (r.total K j) :=
  DyadAt.sum (fun _ _ => r.dyad_charge K hn hh hl _)

end Route

namespace Drain

def trip (n h : ℕ) (g : Drivers d) (s : Stacks d) : Route d :=
  ⟨n, g, h, fun _ => h, s⟩

def pay (n h) (g : Drivers d) (s) :=
  -(trip n h g s).total K (d * h)

def flag (n h) (g : Drivers d) (s j) :=
  Chip.onBit (horizon n) (pay K n h g s) j

def paid (n h) (g : Drivers d) (s j) :=
  Chip.part (horizon n) (pay K n h g s) j

def steps (n : ℕ) := 2 * (horizon n + 1)

structure Small (E : Engine A) (K : Knobs) (n h : ℕ) (g : Drivers d) (s : Stacks d) : Prop where
  dyad : DyadAt (horizon n) (pay K n h g s)
  amount : |pay K n h g s| ≤ (2 ^ (6 * (fmt E K n).shift))⁻¹

lemma tab_small (c : ℕ) :
    ∀ᶠ i in atTop, (c : ℝ) * i * K.tablet i ≤ 1 := by
  have p : IsPoly atTop (fun i => i) (fun i => c * i) := (IsPoly.const c).mul .self
  have e : ∀ᶠ i in atTop, c * i ≤ 2 ^ K.tabBits i :=
    p.size_polylog.rate.eventually_le_pow_cd tendsto_id (by positivity)
  filter_upwards [e] with i hi
  rw [Knobs.tablet, ← div_eq_mul_inv, div_le_one (by positivity)]
  exact_mod_cast hi

variable {K}

lemma eventually_small (ready : Ready E K) :
    ∀ᶠ n in atTop, ∀ h ≤ n, ∀ g s, Small E K n h g s := by
  filter_upwards [eventually_ge_atTop 1, tab_small K (2 * d), ready.tabBits 0]
    with n hn ht hw h hh g s
  refine ⟨((trip n h g s).dyad_total K hn hh (fun _ => hh) _).neg, ?_⟩
  rw [pay, abs_neg]
  refine ((trip n h g s).abs_total ..).trans (le_trans (b := K.tablet n) ?_ ?_)
  · simp only [trip, Nat.cast_mul]
    rw [Nat.cast_mul, Nat.cast_ofNat] at ht
    est [ht, K.tablet_pos n, Nat.cast_le (α := ℝ) |>.mpr hh]
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_lt_two.le hw)

section
variable {n h : ℕ} {g : Drivers d} {s : Stacks d}

lemma paid_zero : paid K n h g s 0 = 0 := Chip.part_zero ..

lemma Small.paid_end (hpay : Small E K n h g s) :
    paid K n h g s (steps n) = pay K n h g s :=
  Chip.part_full hpay.dyad (hpay.amount.trans (inv_le_one_of_one_le₀
    (one_le_pow₀ one_lt_two.le)))

lemma paid_succ {j} (hj : j < steps n) :
    paid K n h g s (j + 1) = paid K n h g s j +
      (if flag K n h g s j then CC.coin (Chip.parity j) (horizon n - j / 2) else 0) :=
  Chip.part_coin _ _ _ hj

lemma settle :
    (trip n h g s).pose K (d * h) * Lift.central (pay K n h g s : ℂ) = drained K n h s g := by
  let r := trip n h g s
  change r.pose K (d * r.h) * _ = _
  rw [r.pose_end K rfl, mul_assoc, ← Lift.central_add, pay, Complex.ofReal_neg]
  change _ * Lift.central ((r.total K (d * r.h) : ℂ) + -(r.total K (d * r.h) : ℂ)) = _
  rw [add_neg_cancel, Lift.central_zero, mul_one]
  rfl
end

variable {α : Type} {C : Ctx α} {m : NC.Mode}
  {n h j mem : α → ℕ} {g : α → Drivers d} {s : α → Stacks d}

@[local nc] lemma runs_steps (hn : Runs m C n) :
    Runs m C (fun a => steps (n a)) := by unfold steps; nc

@[local nc] lemma poly_steps {f : Filter α} {i} (hn : IsPoly f i n) :
    IsPoly f i (fun a => steps (n a)) := by unfold steps; nc

lemma known (hn : Large C n) (hh : Runs m C h) (hg : Runs m C g) (hs : Runs m C s)
    (short : ∀ᶠ a in C.l, h a ≤ n a) :
    Route.Known m C (fun a => trip (n a) (h a) (g a) (s a)) :=
  ⟨hn, hg, hh, .pi fun _ => hh, hs, short.mono fun _ ha => ⟨ha, fun _ => ha⟩⟩

lemma payQ (K : Knobs) (hn : Large C n) (hh : Runs m C h) (hg : Runs m C g) (hs : Runs m C s)
    (short : ∀ᶠ a in C.l, h a ≤ n a) :
    RunsQ m C (fun a => pay K (n a) (h a) (g a) (s a)) :=
  ((known hn hh hg hs short).totalQ K ((Runs.const d).mul hh)
    ((IsPoly.const d).mul (hn.poly.mono short))).neg

/-! ## Flag program -/

def target (K : Knobs) (n : ℕ) := K.width n / 2

def extra (h : ℕ) (g : Drivers d) (j : ℕ) := code (h, g, j)

def lens (d h : ℕ) : Lens d := fun _ => h

/-- Precondition. -/
def OK (K : Knobs) (n h mem : ℕ) (s : Stacks d) : Prop :=
  h ≤ n ∧ mem.size ≤ target K n ∧ Fits (lens d h) s

lemma room (K : Knobs) : ∀ᶠ i in atTop,
    target K i < cap K i ∧ target K i ≤ limit K i := by
  filter_upwards [K.tendsto_width.eventually (eventually_ge_atTop (2 * b + 10))] with i hi
  unfold target cap limit
  omega

lemma OK.valid {n h mem} {s : Stacks d} (hok : OK K n h mem s)
    (ht : target K n < cap K n) :
    ValidQ K n (target K n) (lens d h) mem s :=
  ⟨ht, fun _ => hok.1, hok.2.1.trans ht.le, hok.2.2⟩

structure Sample (d : ℕ) (K : Knobs) where
  n : ℕ
  h : ℕ
  g : Drivers d
  mem : ℕ
  s : Stacks d
  ok : OK K n h mem s
  j : ℕ
  bound : j < steps n

lemma extra_small (f : Filter (Sample d K)) :
    IsPoly f Sample.n (fun a => (extra a.h a.g a.j).size) := by
  obtain ⟨c, hc⟩ := Set.finite_range (fun g : Drivers d => (code g).size) |>.bddAbove
  exact (IsPoly.self.mono (.of_forall fun a => a.ok.1)).size.weave
    (((IsPoly.const c).mono (.of_forall fun _ => hc (Set.mem_range_self _))).weave
      ((poly_steps .self).mono (.of_forall fun a => a.bound.le)).size)

variable (Q : Reader E K)

def Program (p : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ h g mem s, OK K n h mem s → ∀ j < steps n,
    Q.returns n p (extra h g j) (target K n) (lens d h)
      (blank (target K n) mem) s (flag K n h g s j)

lemma has_program : ∃ p, Program Q p := by
  let f : Filter (Sample d K) := comap Sample.n atTop
  have hn : Tendsto Sample.n f atTop := tendsto_comap
  obtain ⟨p, ret⟩ := Q.compile (s := Sample.s) (m := Sample.mem)
    (bit := fun a => flag K a.n a.h a.g a.s a.j)
    hn (extra_small f)
    ((hn.eventually (room K)).mono fun a h => a.ok.valid h.1) (by
      intro C e e' hx _ _ _ hs
      have hn' : Large C Sample.n := ⟨congrFun e.symm, e' ▸ hn⟩
      have hd : Runs .nc C (fun a => (a.h, a.g, a.j)) := .of_encode hx
      exact (Chip.runs_onBit (by nc) (by nc)
        (payQ K hn' hd.fst hd.snd.fst hs (.of_forall fun a => a.ok.1)) hd.snd.snd).up)
  rw [eventually_comap] at ret
  exact ⟨p, ret.mono fun n r h g mem s ok j hj =>
    r (Sample.mk n h g mem s ok j hj) rfl⟩

/-! ## Drain plan -/

variable (T : Kit E K) (p : ℕ)

def ask (n h : ℕ) (g : Drivers d) (j : ℕ) :=
  Q.query n p (extra h g j) (target K n) (lens d h)

def pulse (n j : ℕ) :=
  T.mint.plan (fmt E K n).shift .ct (Chip.parity j) (horizon n - j / 2) (.bit (target K n))

def step (n h : ℕ) (g : Drivers d) (j : ℕ) :=
  let q := ask Q p n h g j
  q ++ pulse T n j ++ undo q

def len (n : ℕ) := qLen K n + T.mintLen n + qLen K n

def prepay (n h : ℕ) (g : Drivers d) :=
  sweep (steps n) (step Q T p n h g)

def drain (n h : ℕ) (g : Drivers d) :=
  fit (drainLen K n) .skip (prepay Q T p n h g ++ T.transfer n g h)

lemma length_step (n h g j) : (step Q T p n h g j).length = len T n := by
  simp only [step, ask, pulse, List.length_append, length_undo, Q.length, T.mint.length]
  rfl

lemma length_prepay (n h g) :
    (prepay Q T p n h g).length = steps n * len T n :=
  length_sweep (fun _ _ => length_step ..)

lemma fits (time : K.lo 32970 < K.lo 32950)
    {f : Filter α} (hn : Tendsto n f atTop) (ph : IsPoly f n h) :
    ∀ᶠ a in f, (prepay Q T p (n a) (h a) (g a) ++ T.transfer (n a) (g a) (h a)).length ≤
      drainLen K (n a) := by
  simp only [List.length_append, length_prepay, T.length_transfer]
  refine RateBound.eventually_le_pow_cd
    (RateBound.size_add_poly_cd ?_ (by nc) (by positivity)) hn time
  exact (((rate_qLen K).size_add_poly_cd (T.poly_mintLen .self) (by positivity)).size_add
    (rate_qLen K)).size_poly_mul_cd (poly_steps .self)

@[local nc] lemma runs_extra (hh : Runs m C h) (hg : Runs m C g) (hj : Runs m C j) :
    Runs m C (fun a => extra (h a) (g a) (j a)) := by unfold extra; nc

@[local nc] lemma runs_target (K : Knobs) (hn : Runs m C n) :
    Runs m C (fun a => target K (n a)) := by unfold target; nc

@[local nc] lemma runs_lens (d : ℕ) (hh : Runs m C h) :
    Runs m C (fun a => lens d (h a)) := .pi fun _ => hh

@[local nc] lemma runs_len (hn : Large C n) : Runs .nc C (fun a => len T (n a)) := by unfold len; nc

@[local nc] lemma index_step (hn : Large C n) (hh : Runs .nc C h) (hg : Runs .nc C g)
    (hj : Runs .nc C j) :
    Index .nc C (fun a => step Q T p (n a) (h a) (g a) (j a)) := by
  have iq : Index .nc C (fun a => ask Q p (n a) (h a) (g a) (j a)) :=
    Q.index hn (.const p) (by nc) (by nc) (by nc)
  exact (iq.append
    (T.mint.index (by nc) (by nc) (.const _) (by nc) (by nc) (by nc))).append
    (index_undo iq)

lemma index (hn : Large C n) (hh : Runs .nc C h) (hg : Runs .nc C g) :
    Index .nc C (fun a => drain Q T p (n a) (h a) (g a)) := by
  have : Index .nc C (fun a => prepay Q T p (n a) (h a) (g a)) :=
    index_sweep (by nc) (runs_len T hn) (fun _ _ _ _ =>
      ⟨.of_forall fun _ => length_step .., by nc⟩)
  unfold drain; nc

/-! ## Execution -/

def snapshot (K : Knobs) (n h : ℕ) (g : Drivers d) (s : Stacks d) (j : ℕ) : Lift d ℂ :=
  place K n (lens d h) s * Lift.central (paid K n h g s j : ℂ)

def marked (K : Knobs) (n h) (g : Drivers d) (mem s j) :=
  Rev.toggle mem (target K n) (flag K n h g s j)

section
variable {n h mem j : ℕ} {g : Drivers d} {s : Stacks d}

lemma test (ok : OK K n h mem s) :
    (Rev.Wire.bit (target K n)).read (marked K n h g mem s j) = flag K n h g s j := by
  simp [Rev.Wire.read, marked, testBit_of_size_le ok.2.1]

lemma snapshot_next (ok : OK K n h mem s) (hj : j < steps n) :
    Shape.ct.lift (if (Rev.Wire.bit (target K n)).read (marked K n h g mem s j)
      then (CC.coin (Chip.parity j) (horizon n - j / 2) : ℂ) else 0) * snapshot K n h g s j =
      snapshot K n h g s (j + 1) := by
  rw [test ok, Shape.lift_ct, (Lift.central_commute ..).eq, snapshot, mul_assoc, snapshot,
    ← Lift.central_add, paid_succ hj, Complex.ofReal_add]
  split
  · rfl
  · rw [Complex.ofReal_zero]

end

lemma exec_pulse (hn : Large C n) (hj : Runs .nc C j)
    (ok : ∀ᶠ a in C.l, OK K (n a) (h a) (mem a) (s a))
    (bound : ∀ᶠ a in C.l, j a < steps (n a))
    (hrun : RunsState m C (fun a =>
      ⟨marked K (n a) (h a) (g a) (mem a) (s a) (j a),
        snapshot K (n a) (h a) (g a) (s a) (j a)⟩)) :
    Exec m C (fun a => fmt E K (n a)) (fun a => pulse T (n a) (j a))
      (fun a => box K (n a) (lens d (h a)))
      (fun a => ⟨marked K (n a) (h a) (g a) (mem a) (s a) (j a),
        snapshot K (n a) (h a) (g a) (s a) (j a)⟩)
      (fun a => ⟨marked K (n a) (h a) (g a) (mem a) (s a) (j a),
        snapshot K (n a) (h a) (g a) (s a) (j a + 1)⟩) := by
  refine ((T.mint.exec (by nc) (by nc) (.const _) (by nc) (by nc) (by nc)
    hrun.mem ?_).frame_one hrun.pose ?_).dst ?_
  · filter_upwards [ok, hn.eventually (room K), hn.eventually (eventually_small T.ready),
      hn.eventually (T.ready.tendsto_shift.eventually (eventually_ge_atTop T.mint.start))]
      with a ha rwid small start
    have ht := rwid.1.trans_le (cap_le_width ..)
    refine ⟨start, ht, size_toggle (ha.2.1.trans ht.le) ht _,
      (Nat.sub_le ..).trans (T.reach _), fun hit _ => ?_⟩
    specialize small _ ha.1 (g a) (s a)
    exact Chip.onBit_depth small.dyad small.amount ((test ha).symm.trans hit)
  · filter_upwards [hn.eventually (T.ready.tablet 1)] with a ha z hz
    rw [one_mul] at ha
    exact (place_le _ _ _ (s a) hz).trans ha
  · filter_upwards [ok, bound] with a ha hb
    exact congrArg _ (snapshot_next ha hb)

lemma frame_central {f plan dom} {x y : α → State d}
    (run : Exec m C f plan dom x y) {amt : α → ℝ} (ha : RunsQ m C amt) :
    Exec m C f plan dom
      (fun a => (x a).frame (Lift.central (amt a : ℂ)))
      (fun a => (y a).frame (Lift.central (amt a : ℂ))) :=
  run.frame (.central ha.runsR.ofReal) (.of_forall fun _ _ hz => hz)

section
variable {Q p} (prog : Program Q p) {r r' : ℝ}
  (budget : r + K.lo 32900 ≤ r') (hr : 0 ≤ r)
  (hn : Large C n) (hh : Runs .nc C h) (hg : Runs .nc C g)
  (hm : Runs (.rate r) C mem) (hs : Runs (.rate r) C s)
  (ok : ∀ᶠ a in C.l, OK K (n a) (h a) (mem a) (s a))
include prog budget hr hn hh hg hm hs ok

lemma exec_step (hj : Runs .nc C j) (bound : ∀ᶠ a in C.l, j a < steps (n a)) :
    Exec (.rate r') C (fun a => fmt E K (n a))
      (fun a => step Q T p (n a) (h a) (g a) (j a))
      (fun a => box K (n a) (lens d (h a)))
      (fun a => ⟨mem a, snapshot K (n a) (h a) (g a) (s a) (j a)⟩)
      (fun a => ⟨mem a, snapshot K (n a) (h a) (g a) (s a) (j a + 1)⟩) := by
  have ask_run := Q.exec
    (bit := fun a => flag K (n a) (h a) (g a) (s a) (j a))
    budget hr hn (.const p) (runs_extra hh hg hj)
    (runs_target _ hn.runs) (runs_lens d hh) hm hs (by
      filter_upwards [ok, bound, hn.eventually prog, hn.eventually (room K)] with a ha hj ret ht
      exact ⟨ha.valid ht.1, ret _ _ _ _ ha _ hj⟩)
  have le : Below (.rate r) (.rate r') :=
    (le_add_of_nonneg_right (K.lo_pos _).le).trans budget
  have pay_run := payQ K hn hh.up hg.up (le.runs hs) (ok.mono fun _ ha => ha.1)
  have paid_run {i} (hi : Runs .nc C i) :
      RunsQ (.rate r') C (fun a => paid K (n a) (h a) (g a) (s a) (i a)) := by
    unfold paid; nc
  have left := frame_central ask_run (paid_run hj)
  exact (left.append (exec_pulse T hn hj ok bound left.dst_runs)).append
    (frame_central ask_run (paid_run hj.succ)).rev

lemma exec_prepay :
    Exec (.rate r') C (fun a => fmt E K (n a))
      (fun a => prepay Q T p (n a) (h a) (g a))
      (fun a => box K (n a) (lens d (h a)))
      (fun a => ⟨mem a, place K (n a) (lens d (h a)) (s a)⟩)
      (fun a => ⟨mem a, place K (n a) (lens d (h a)) (s a) *
        Lift.central (pay K (n a) (h a) (g a) (s a) : ℂ)⟩) := by
  refine (Exec.sweep_pos (g := fun a => step Q T p (n a) (h a) (g a))
    (runs_steps hn.runs) (runs_len T hn)
    (fun a i => ⟨mem a, snapshot K (n a) (h a) (g a) (s a) i⟩)
    (.of_forall fun _ => by unfold steps; positivity)
    (fun e _ hj bound => ⟨.of_forall fun _ => length_step ..,
      exec_step T prog budget hr (hn.lift e) (hh.lift e) (hg.lift e)
        (hm.lift e) (hs.lift e) (e.tendsto.eventually ok) hj bound⟩)).congr ?_
  filter_upwards [ok, hn.eventually (eventually_small T.ready)] with a ha hs
  refine ⟨rfl, ?_, ?_⟩
  · rw [snapshot, paid_zero, Complex.ofReal_zero, Lift.central_zero, mul_one]
  · rw [snapshot, (hs _ ha.1 (g a) (s a)).paid_end]

lemma exec (time : K.lo 32970 < K.lo 32950) :
    Exec (.rate r') C (fun a => fmt E K (n a))
      (fun a => drain Q T p (n a) (h a) (g a))
      (fun a => box K (n a) (lens d (h a)))
      (fun a => ⟨mem a, place K (n a) (lens d (h a)) (s a)⟩)
      (fun a => ⟨mem a, drained K (n a) (h a) (s a) (g a)⟩) := by
  have pre := exec_prepay T prog budget hr hn hh hg hm hs ok
  have short := ok.mono fun _ ha => ha.1
  have raw := T.exec_transfer (known hn hh.up hg.up hs short) hg hh hm (by
    filter_upwards [ok, hn.eventually (room K)] with a ha ht
    exact ⟨ha.2.1.trans ht.2, fun _ _ => le_rfl⟩)
  have post := frame_central raw (payQ K hn hh.up hg.up hs short)
  have le : Below (.rate r) (.rate r') :=
    (le_add_of_nonneg_right (K.lo_pos _).le).trans budget
  exact (pre.append ((post.mode le).dst
    (.of_forall fun _ => congrArg (State.mk _) settle))).pad (by nc)
    (fits Q T p time hn.tendsto (IsPoly.self.mono short))
end

lemma has_drainer (E : Engine A) : ∀ᶠ K in hierarchy,
    Reader E K → Kit E K → Nonempty (Drainer E K) := by
  have hr : ∀ᶠ (K : Knobs) in hierarchy,
      K.lo 32900 ≤ K.lo 32850 ∧ K.lo 32970 < K.lo 32950 := by knobs
  filter_upwards [hr] with K rates Q T
  obtain ⟨p, prog⟩ := has_program Q
  exact ⟨{ drain := drain Q T p
           length := fun _ _ _ => length_fit ..
           index := index Q T p
           exec := fun budget hr hn hh hg hm hs ok =>
             exec T prog ((add_le_add_right rates.1 _).trans budget)
               hr hn hh hg hm hs ok rates.2 }⟩

end Drain
end OAI.MathematicalPhysics.NewtonianGravity.Three.CD.Static

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD

public theorem staticSpec : Macro.AssemblerTheorem → CC.Minting → StaticSpec := by
  intro asm mint d hd A bands E spec
  filter_upwards [eventually_ready spec, Static.Query.has_reader asm E,
    Static.Drain.has_drainer E] with K ready has_reader has_drainer
  obtain ⟨R, reach⟩ := ready.multiple (6 * k + 2)
  obtain ⟨m⟩ := mint d hd R
  let T : Static.Kit E K := ⟨bands, ready, R, reach, m⟩
  obtain ⟨q⟩ := has_reader T
  exact ⟨⟨q⟩, has_drainer q T⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CD
