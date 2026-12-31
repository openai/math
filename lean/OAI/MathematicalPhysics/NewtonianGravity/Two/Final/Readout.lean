module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Precision
-- Power and physical meaning of readouts
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip.Cost
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Meridian
public import OAI.MathematicalPhysics.NewtonianGravity.Bound
import OAI.MathematicalPhysics.NewtonianGravity.Superpose
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Calls
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.AAll
import OAI.MathematicalPhysics.NewtonianGravity.KickNC
import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.Two.Ops
import OAI.MathematicalPhysics.NewtonianGravity.NC.Product
import OAI.MathematicalPhysics.NewtonianGravity.NC.Power
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bits
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Precision

open NC Metric Set Filter

variable {d : ℕ} {P : Plant d} {C D : ℕ} {T U : ℕ → Trip d} {b : Bool}
  {s t : ℕ → Set (Loc d)}

/-! ## Composition and reversal -/

namespace Lane

public lemma mono (h : Lane P C T b s) (hl : C ≤ D) : Lane P D T b s :=
  {h with safe := h.safe.mono hl}

public lemma subset (h : Lane P C T b t) (hs : ∀ i, s i ⊆ t i) :
    Lane P C T b s :=
  {h with
    safe := h.safe.comp (f := id) (tendsto_wide.mpr
      ⟨tendsto_top, wide_mem.mono fun _ hx => hs _ hx⟩)
    fast := h.fast.mono hs
    params := fun i x hx => h.params i x (hs _ hx)
  }

public lemma concat (h : Lane P C T b s) (h' : Lane P C U b t)
    (seam : ∀ i, (T i).finish b = (U i).start b)
    (maps : ∀ i, MapsTo ((T i).map b).eval (s i) (t i)) :
    Lane P (300*C) (fun i => (T i).concat b (U i)) b s where
  safe := by
    have hr : Tendsto (fun z => (z.1, ((T z.1).map b).eval z.2)) (wide ⊤ s) (wide ⊤ t) :=
      tendsto_wide.mpr ⟨tendsto_top, wide_mem.mono fun _ hx => maps _ hx⟩
    have hc := h.safe.concat (h'.safe.comp hr) (.of_forall fun _ => seam _)
    exact hc.congr .rfl .rfl (.of_forall fun _ => by
      dsimp only; rw [Trip.map_concat (seam _), Arr.eval_mul])
  fast := h.fast.concat h'.fast seam maps
  params := h.params
  start := by simp only [Trip.start_concat]; exact h.start
  finish := by simp only [Trip.finish_concat]; exact h'.finish

public lemma reverse (h : Lane P C T b s) :
    Lane P C T (!b) (fun i => ((T i).map (!b)).eval ⁻¹' s i) := by
  have eq i x : ((T i).map b).eval (((T i).map (!b)).eval x) = x := by
    rw [Trip.map_not, Arr.eval_eval_inv]
  refine ⟨?_, ?_, fun i x hx => h.params i (((T i).map (!b)).eval x) hx,
    by simp only [Trip.start_not]; exact h.finish,
    by simp only [Trip.finish_not]; exact h.start⟩
  · let f (z : ℕ × Loc d) := (z.1, ((T z.1).map (!b)).eval z.2)
    refine (h.safe.comp (f := f) ?_).reverse.congr .rfl (.of_forall fun _ => eq _ _) .rfl
    exact tendsto_wide.mpr ⟨tendsto_top, wide_mem⟩
  · intro α Z i x hi pi hx he
    have g := h.fast (x := fun a => ((T (i a)).map (!b)).eval (x a)) hi pi
      (hx.elim (fun hr => .inr (hr.congr (.of_forall fun _ => (eq _ _).symm))) .inl) he
    exact g.flip.congr .rfl (.of_forall fun _ => eq _ _)

end Lane

/-- Power width margin between domains. -/
@[expose] public def Buffer {X : Type} [PseudoMetricSpace X]
    (P : Plant d) (B : ℕ) (s t : ℕ → Set X) : Prop :=
  ∃ δ > 0, ∀ i, ∀ x ∈ s i, ball x (δ * r P.toStage B i) ⊆ t i

variable {B : ℕ}

/-- Use inverse cost bounds to get a margin in reverse. -/
lemma Buffer.reverse (h : Lane P C T b t) (hb : Buffer P B s t) :
    Buffer P (C+C+B) (fun i => ((T i).map b).eval '' s i)
      (fun i => ((T i).map (!b)).eval ⁻¹' t i) := by
  obtain ⟨ε, he, bt⟩ := hb
  obtain ⟨δ, hd, M, hm, bound⟩ := h.reverse.safe.fee
  obtain ⟨a, ha, -, move⟩ := shrink (E := Loc d) (F := Loc d) P.toStage C B hd he hm
  refine ⟨a, ha, ?_⟩
  intro i x hx y hy
  have hx' : ((T i).map (!b)).eval x ∈ s i := by
    obtain ⟨z, hz, rfl⟩ := hx
    rwa [Trip.map_not, Arr.eval_inv_eval]
  have fee := eventually_top.mp (eventually_wide.mp bound) i x
    (bt _ _ hx' (mem_ball_self (mul_pos he (rp ..))))
  apply bt i _ hx'
  refine (move i ?_).2 y hy
  rw [← Trip.toStop_end, div_eq_mul_inv]
  exact fee.eval _

/-! ## Cost to any stop, expressed as bounds for reading and for K -/

def reading (t : Trip d) (b : Bool) (j : Trip.Stop) (y : Loc d) : Reading d :=
  let A := t.toStop b j
  let g := t.prim j
  (A.eval y, A.clock g y, A.yaw g y)

/-- Bundle bounds on a common radius. We include K since we want to
use finite differences of K first, before taking jets of the reading. -/
lemma reading_cost (hs : Wing.Safe P C ⊤ T b s) (hle : 10*C ≤ D) :
    ∃ δ > 0, ∃ M > 0, ∀ i x, x ∈ s i → ∀ j,
      ABound (δ * r P.toStage D i) (reading (T i) b j) x (M * (r P.toStage D i)⁻¹) ∧
      ABound (δ * r P.toStage D i) ((T i).toStop b j).K x (M * (r P.toStage D i)⁻¹) := by
  obtain ⟨a, ha, A, hA, fe⟩ := hs.fee
  obtain ⟨c, hc, F, hF, cl⟩ := hs.clock
  obtain ⟨e, he, G, hG, ya⟩ := hs.yaw
  obtain ⟨δ, hd, da, dc, de⟩ := show ∃ δ > 0, δ ≤ a ∧ δ ≤ c ∧ δ ≤ e from
    ⟨_, lt_min ha (lt_min hc he), min_le_left ..,
      min_le_of_right_le (min_le_left ..), min_le_of_right_le (min_le_right ..)⟩
  let M := max A (max F G)
  have hM : 0 < M := lt_max_of_lt_left hA
  refine ⟨δ, hd, M, hM, ?_⟩
  intro i x hx j
  obtain ⟨h, hf, hc', hy'⟩ := eventually_top.mp
    (eventually_wide.mp (hs.hit.and (fe.and (cl.and ya)))) i x hx
  specialize hc' (Trip.origin b) j
  specialize hy' (Trip.origin b) j
  rw [h.eval_origin] at hc' hy'
  have ht : C ≤ D := by omega
  have width {g : ℝ} (hg : δ ≤ g) :=
    mul_le_mul_of_nonneg_left (r_le P.toStage ht i) hd.le |>.trans
      (mul_le_mul_of_nonneg_right hg (rp ..).le)
  have cheap {B : ℝ} {N : ℕ} (hn : N ≤ D) (hB : B ≤ M) :=
    mul_le_mul hB (inv_anti₀ (rp ..) (r_le P.toStage hn i)) (inv_pos.mpr (rp ..)).le hM.le
  refine ⟨?_, ((hf.K j).shrink (width da)).mono (cheap ht (le_max_left ..))⟩
  exact ((((hf.eval j).shrink (width da)).prodMk
    ((hc'.shrink (width dc)).prodMk (hy'.shrink (width de))))).mono
    (max_le (cheap ht (le_max_left ..))
      (max_le (cheap hle (le_max_of_le_right (le_max_left ..)))
        (cheap hle (le_max_of_le_right (le_max_right ..)))))

/-! ## Computing a reading from trip algorithms -/

/-- Two reading requests: mark or end. -/
def stop (t : Trip d) (b : Bool) (whole : Bool) (q : Option ℕ) :=
  bif whole then Trip.origin (!b)
  else Trip.Stop.mark (q.getD t.word.length)

abbrev arrow (t : Trip d) (b whole : Bool) (q : Option ℕ) :=
  t.toStop b (stop t b whole q)

section

variable {α : Type} {Z : Ctx α} {i : α → ℕ} {y : α → Loc d}
    {q : α → Option ℕ} {whole : Bool}

lemma ask {t : α → Trip d} (run : Trip.RunsDir Z t b y)
    (hq : Runs .nc Z q) (whole : Bool) :
    RunsR .nc Z (fun a => (arrow (t a) b whole (q a)).eval (y a)) ∧
    RunsR .nc Z (fun a => (arrow (t a) b whole (q a)).K (y a)) := by
  cases whole
  · have qr := hq.getD run.length
    cases b
    · simp only [arrow, Trip.toStop_false]
      have r := Trip.RunsAt.query run qr
      exact ⟨r.eval, r.K⟩
    · have r := Trip.RunsAt.query run qr
      exact ⟨r.eval, run.K.add r.K⟩
  · simp only [arrow, stop, Bool.cond_true, Trip.toStop_end]
    exact ⟨run.right, run.K⟩

abbrev gauge (t : Trip d) (b whole : Bool) (q : Option ℕ) :=
  t.prim (stop t b whole q)

/-- Availability of endpoint gauges for whole-trip readings only. -/
def Knows (P : Plant d) (T : ℕ → Trip d) (b whole : Bool) :=
  whole = true → P.Fast ∧ Level P (fun i => ((T i).finish b).prim)

lemma gauge_runs (know : Knows P T b whole) (q : α → Option ℕ)
    (hi : Runs .nc Z i) (pi : Z.Poly i) (hy : RunsR .nc Z y)
    (hm : ∀ᶠ a in Z.l, (y a).1 ∈ P.patch) :
    RunsR .nc Z (fun a => (gauge (T (i a)) b whole (q a)).wt) ∧
    RunsR .nc Z (fun a => (gauge (T (i a)) b whole (q a)).scale (y a).1) := by
  cases whole
  · constructor
    · refine RunsR.pi (x := fun _ => (epochPrim d).wt) fun j => ?_
      change RunsR .nc Z (fun _ => if j.val = 0 then (2 : ℝ) else 0)
      split_ifs
      · rw [← Rat.cast_ofNat]; exact RunsR.real_ratCast _
      · exact RunsR.zero
    · change RunsR .nc Z (fun _ => (1 : ℝ))
      rw [← Rat.cast_one]; exact RunsR.real_ratCast _
  · simp only [gauge, stop, Bool.cond_true, Trip.prim_end]
    obtain ⟨hf, h | h⟩ := know rfl <;> simp only [congrFun h]
    · exact ⟨RunsR.zero, hf.S hi pi hy.fst hm⟩
    · exact ⟨RunsR.zero, hf.S (Runs.const 0) (IsPoly.const 0) hy.fst hm⟩

end

abbrev readingAt (T : ℕ → Trip d) (b whole : Bool) (i : ℕ) (q : Option ℕ) :=
  reading (T i) b (stop (T i) b whole q)

lemma reading_ready {whole : Bool} (costSafe : Wing.Safe P C ⊤ T b t)
    (fast : Trip.FastOn T b t) (params : ∀ i, ∀ x ∈ t i, x.1 ∈ P.patch)
    (know : Knows P T b whole)
    (hb : Buffer P B s t) (hc : 10*C ≤ D) (hle : B ≤ D) :
    Ready P.toStage D s (readingAt T b whole) := by
  obtain ⟨δ, hd, M, hm, bound⟩ := reading_cost costSafe hc
  obtain ⟨ε, he, ht⟩ := hb
  let e := min δ (ε / 2)
  let rad i := e * r P.toStage D i
  have hp : 0 < e := lt_min hd (half_pos he)
  have small i : rad i ≤ δ * r P.toStage D i :=
    mul_le_mul_of_nonneg_right (min_le_left ..) (rp ..).le
  refine ⟨e, hp, M, hm, ?_, ?_⟩
  · intro i q x hx
    rw [div_eq_mul_inv]
    exact (bound i x (ht _ _ hx (mem_ball_self (mul_pos he (rp ..)))) _).1.shrink (small i)
  intro α Z i q x y hi pi hq hx hy he'
  have ball : ∀ᶠ a in Z.l, ball (y a) (rad (i a)) ⊆ t (i a) := by
    filter_upwards [hx, he'] with a ha ha'
    refine (ball_subset_ball' ((add_le_add_right ha'.le _).trans ?_)).trans (ht _ _ ha)
    rw [← add_mul]
    exact mul_le_mul ((add_le_add (min_le_right ..) (min_le_right ..)).trans_eq
      (add_halves ε)) (r_le _ hle _) (rp ..).le he.le
  have yt := ball.mono fun _ h => h (mem_ball_self (mul_pos hp (rp ..)))
  obtain ⟨hw, hs⟩ := gauge_runs know q hi pi hy (yt.mono fun _ h => params _ _ h)
  have g := guard P.toStage D pi
  have yaw : RunsR .nc Z (fun a =>
      (arrow (T (i a)) b whole (q a)).yaw (gauge (T (i a)) b whole (q a)) (y a)) := by
    refine Arr.runs_yaw (s := fun a => t (i a)) hy hw hs ((Guarded.const hp).mul g)
      ((Moderate.const M).mul g.moderate_inv (.of_forall fun _ => (inv_pos.mpr (rp ..)).le))
      ?_ ?_ ?_
    · filter_upwards [ball, yt] with a ha hy'
      obtain ⟨h, k⟩ := bound _ _ hy' (stop _ b whole (q a))
      exact ⟨ha, (h.shrink (small _)).fst.snd, k.shrink (small _)⟩
    · intro β _ _ e z hz ht'
      exact (ask (fast (hi.lift e) (e.poly pi) (.inl hz) ht') (hq.lift e) whole).1.snd
    · intro β _ _ e z hz ht'
      exact (ask (fast (hi.lift e) (e.poly pi) (.inl hz) ht') (hq.lift e) whole).2
  obtain ⟨loc, lift⟩ := ask (fast hi pi (.inl hy) yt) hq whole
  exact loc.pair ((lift.add (hy.fst.fst.real_mul yaw)).pair yaw)

lemma report_ready
    (h : Ready P.toStage D s (fun i _ => Wing.read T b i))
    (k : Ready P.toStage D s (fun i => mark (T i) b)) :
    Ready P.toStage D s (report T b) := by
  have start := k.fixed (some 0)
  unfold report
  simp only [sub_eq_add_neg]
  exact h.pair (start.pair (k.pair (k.projections.2.add start.projections.2.neg)))

/-- Readings, with power-cost estimates and numerical service even with buffers. -/
public lemma Lane.ready (h : Lane P C T b t) (hf : P.Fast)
    (hb : Buffer P B s t) (hc : 10*C ≤ D) (hle : B ≤ D) :
    Ready P.toStage D s (report T b) := by
  have hr whole := reading_ready (whole := whole) h.safe h.fast h.params
     (fun _ => ⟨hf, h.finish⟩) hb hc hle
  have he : readingAt T b true = fun i _ => Wing.read T b i := by
    funext i q y
    simp only [readingAt, stop, Bool.cond_true, reading, Trip.prim_end, Trip.toStop_end]
    rfl
  exact report_ready (he ▸ hr true) (hr false)

/-- Finite precision predictions in both directions for trips with lane service. -/
public theorem Lane.both (h : Lane P C T b t) (hf : P.Fast)
    (hb : Buffer P B s t) (hc : 10*C ≤ D) (hle : C+C+B ≤ D) :
    Both P D T b s :=
  ⟨(h.ready hf hb hc ((Nat.le_add_left ..).trans hle)).precise,
    (h.reverse.ready hf (hb.reverse h) hc hle).precise⟩

/-! ## The eventually version, including at the hyperbolic ends -/

lemma transfer_tail {X : Type} {p : ℕ × X → Prop} {s : ℕ → Set X}
    (h : ∀ᶠ z in wide atTop s, p z) :
    ∀ᶠ m in atTop, ∀ᶠ z in wide ⊤ (late m s), p z := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp (eventually_wide.mp h)
  exact (eventually_ge_atTop k).mono fun _ hm =>
    eventually_wide.mpr (eventually_top.mpr fun _ _ hx => hk _ (hm.trans hx.2) _ hx.1)

lemma late_safe (h : Wing.Safe P D atTop T b t) :
    ∀ᶠ m in atTop, Wing.Safe P D ⊤ T b (late m t) := by
  obtain ⟨u, fin, good, stock⟩ := h.stock
  obtain ⟨r, hr, M, hm, cost⟩ := h.cost
  filter_upwards
    [transfer_tail h.unit, transfer_tail h.hit, transfer_tail stock, transfer_tail cost]
    with m hu hh hs hc
  exact ⟨hu, hh, ⟨u, fin, good, hs⟩, ⟨r, hr, M, hm, hc⟩⟩

public theorem travel (h : Wing.Travel P D T b s) :
    ∃ m, ∀ j, Precise P.toStage (100*D) j (late m s) (report T b) := by
  obtain ⟨n, fast⟩ := h.service.fast
  obtain ⟨k, hk⟩ := eventually_atTop.mp h.service.params
  obtain ⟨m, safe, read, hm, hn⟩ :=
    ((late_safe h.service.safe).and
      ((ready_of_power h.read).and
        ((eventually_ge_atTop k).and (eventually_ge_atTop n)))).exists
  have hb : Buffer P D (late m s) (late m (Wing.thick P D s)) := by
    refine ⟨1, one_pos, ?_⟩
    intro i x hx
    rw [one_mul]
    exact fun _ hy => ⟨mem_thickening_iff.mpr ⟨_, hx.1, hy⟩, hx.2⟩
  have hle : D ≤ 100*D := by omega
  have mark := reading_ready (whole := false) safe
    (fast.mono fun _ _ hx => ⟨hn.trans hx.2, hx.1⟩)
    (fun i _ hx => hk i (hm.trans hx.2) _ hx.1) (by intro h; cases h)
    hb (by omega) hle
  exact ⟨m, (report_ready (read.mono hle) mark).precise⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Precision

end

/-!
# Local gauge changes

Implement changes of patch lifted via `pred:primitive` as
**empty** trips. In particular, for short transfers this lets us use
band coordinates also at the outer end (compare the convention after
`det:gauge`). We put these changes on the same footing as other passages:
uniform power estimates, parallel evaluation and concatenation.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Precision
open Filter Metric Set NC

variable {d : ℕ}
section Local

variable (P : Plant d) (b : Bool) (c : Option Bool) (w : Word d)

public lemma bridge_start (i) : (bridge P b c w i).start b = localPort P c w i :=
  Trip.start_oriented ..

public lemma bridge_finish (i) : (bridge P b c w i).finish b = P.port c i :=
  Trip.finish_oriented ..

public lemma bridge_word (i) : (bridge P b c w i).word = [] :=
  Trip.word_oriented ..

lemma stop_empty {T : Trip d} (h : T.word = []) (j) :
    T.toStop b (.mark j) = (T.start b).push := by
  rw [← Trip.toStop_first, Trip.first]
  unfold Trip.toStop Trip.between
  simp only [Trip.node, Trip.pref, h, List.take_nil]

/-- Bridge's reduced map and lift are exactly the shift (in direction b). -/
public lemma bridge_map (i) : (bridge P b c w i).map b = shift P w i := by
  have h := Trip.toStop_last (bridge P b c w i) b
  rw [Trip.first, stop_empty b (bridge_word ..), bridge_start, bridge_finish] at h
  exact mul_left_cancel (a := P.chart c i) h.symm

variable (i : ℕ) (x : Loc d)

lemma shift_dK (v : Loc d) (hs : DifferentiableAt ℝ (P.S i) x.1) :
    fderiv ℝ (shift P w i).K x v =
      P.S i x.1 * fderiv ℝ w.K x.2 v.2 + (w.K x.2 - w.K 0) * fderiv ℝ (P.S i) x.1 v.1 := by
  have hk := w.contDiff_K.differentiable (by decide) x.2
  have dd := (hs.hasFDerivAt.comp x hasFDerivAt_fst).mul
    ((hk.hasFDerivAt.comp x hasFDerivAt_snd).sub_const (w.K 0))
  exact DFunLike.congr_fun dd.fderiv v

lemma shift_df (v : Loc d) :
    fderiv ℝ (shift P w i).f x v = fderiv ℝ w.act x.2 v.2 := by
  have h := w.contDiff_act.differentiable (by decide) x.2
  exact DFunLike.congr_fun (h.hasFDerivAt.comp x hasFDerivAt_snd).fderiv v

/-- The shift in level longitude. Thus even a translation of patch
(e.g. a short-transfer prescription) may change the gauge. -/
public lemma shift_yaw (hs : DifferentiableAt ℝ (P.S i) x.1) :
    (shift P w i).yaw (P.gauge i) x = -((w.K x.2 - w.K 0) * fderiv ℝ (P.S i) x.1 ej) := by
  rw [Arr.yaw, shift_dK _ _ _ _ _ hs, shift_df]
  simp only [map_zero, mul_zero, zero_add, zero_sub]

/-- Calibration for translations (short transfers, detector gauge). -/
public lemma shift_translation (hs : DifferentiableAt ℝ (P.S i) x.1)
    (v : PC d) (h : ∀ z, w.act z = z + v) :
    (shift P w i).yaw (P.gauge i) x = -((v.2 ⬝ᵥ x.2.1) * fderiv ℝ (P.S i) x.1 ej) := by
  have he : w.act = (Word.translate v).act := funext fun z => by rw [h, Word.act_translate]
  have hk : (fun z => w.K z - w.K 0) = (Word.translate v).K := by
    refine eq_of_fderiv_eq
      ((w.contDiff_K.differentiable (by decide)).sub_const _)
      ((Word.translate v).contDiff_K.differentiable (by decide)) ?_ 0 (by simp)
    intro z
    rw [fderiv_sub_const]
    exact ContinuousLinearMap.ext fun u => by rw [Word.fderiv_K, Word.fderiv_K, he]
  rw [shift_yaw _ _ _ _ hs, congrFun hk x.2, Word.K_translate]

public lemma shift_reg (hs : (P.gauge i).Good x.1) :
    (shift P w i).Reg (P.gauge i) (P.gauge i) x := by
  have ha : AnalyticAt ℝ (P.S i) x.1 := hs.2
  refine ⟨hs, hs, w.contDiff_act.contDiffAt.analyticAt.comp analyticAt_snd,
    (ha.comp analyticAt_fst).mul
      ((w.contDiff_K.contDiffAt.analyticAt.comp analyticAt_snd).sub analyticAt_const), ?_⟩
  have e (z : Loc d) (v : PC d) :
      (P.gauge i).beta z v = P.S i z.1 * kickPrimitive d z.2 v := by
    simp [Stage.gauge, Prim.beta, Prim.level, Prim.bil_apply, kickPrimitive_apply, dotProduct]
  filter_upwards [continuousAt_fst.eventually ha.eventually_analyticAt] with y hy v
  rw [shift_dK _ _ _ _ _ hy.differentiableAt, shift_df, e, e, w.fderiv_K,
    mul_sub, map_zero, mul_zero, add_zero]
  rfl

/-! ## Analytic estimates for the bridge -/

def wordHomeo : PC d ≃ₜ PC d :=
  ⟨w.equiv, w.continuous_act, w.rev.continuous_act⟩

abbrev site := P.patch ×ˢ (w.act ⁻¹' P.disk)

/-- Rate needed for the scale inverse. -/
abbrev weight (i : ℕ) := (P.τ i ^ 2)⁻¹

lemma unit : P.τ i ∈ Ioc 0 1 :=
  ⟨P.τ_pos _, P.τ_le_one i⟩

lemma sq_le : P.τ i ^ 2 ≤ 1 := pow_le_one₀ (unit P i).1.le (unit P i).2

lemma sq_pos : 0 < P.τ i ^ 2 := pow_pos (unit P i).1 _

lemma depth_const (f : ℕ → ℝ) : AAll P.patch (fun i _ => f i) f :=
  AEst.const (.of_forall fun _ => one_pos) (Asymptotics.isBigO_refl ..)

variable {P} {k N C : ℕ}

namespace Bridge

variable (h : P.Valid k N C)
include h

lemma scale : AAll P.patch P.S 1 := by
  refine ((((h.scale.bound.times (depth_const P fun i => P.τ i ^ 2)).switch (one_mul _)).relax
    (fun i => (abs_of_pos (sq_pos P i)).trans_le (sq_le P i)))).via ?_
  exact fun i p => (div_mul_cancel₀ _ (sq_pos P i).ne').symm

lemma invScale : AAll P.patch (fun i => (P.S i)⁻¹) (weight P) := by
  refine ((h.scale.inv.times (depth_const P (weight P))).switch (one_mul _)).via ?_
  intro i p
  change (P.S i p)⁻¹ = (P.S i p / _)⁻¹ * _⁻¹
  rw [← mul_inv, div_mul_cancel₀ _ (sq_pos P i).ne']

lemma hit (hx : x ∈ site P w) :
    (bridge P b c w i).Hit b x (((bridge P b c w i).map b).eval x) := by
  rw [bridge_map]
  have hr := (h.charts.good c i ((shift P w i).eval x) hx).1
  apply Trip.Hit.change (bridge_word ..)
  · rw [bridge_start]
    exact hr.mul (shift_reg P w i x hr.source)
  · rw [bridge_finish]
    exact hr
  · rw [bridge_start, bridge_finish]; rfl
  · rw [bridge_start, bridge_finish]; rfl

lemma safe : Wing.Safe P 200 ⊤ (bridge P b c w) b (fun _ => site P w) := by
  have compact := h.compact.prod ((wordHomeo w).isCompact_preimage.mpr (isCompact_closedBall
    (0 : PC d) P.room))
  have idx := AAll.ident (s := site P w) compact
  have param := idx.oneProj
  have change : AAll (site P w) (fun i => (shift P w i).eval) 1 :=
    param.pair (idx.twoProj.follow w.contDiff_act)
  have lift : AAll (site P w) (fun i => (shift P w i).K) 1 :=
    (((scale h).pre param (fun _ _ hx => hx.1)).times
      (idx.twoProj.follow (w.contDiff_K.sub contDiff_const))).switch (one_mul _)
  have maps i : MapsTo (shift P w i).eval (site P w) (P.patch ×ˢ P.disk) :=
    fun _ hx => hx
  have push : AAll (site P w) (fun i => (localPort P c w i).push.eval) 1 :=
    param.pair ((h.charts.red c).pre change maps)
  have localK : AAll (site P w) (fun i => (localPort P c w i).push.K) 1 :=
    lift.plus ((h.charts.scalar c).pre change maps)

  have hp : ∀ᶠ z in wide ⊤ (fun _ : ℕ => site P w), z.2.1 ∈ P.patch :=
    wide_mem.mono fun _ hx => hx.1
  have growth : AAll P.patch P.S (weight P) :=
    (scale h).relax fun i => (abs_one).trans_le
      ((inv_one (G := ℝ)).symm.trans_le (inv_anti₀ (sq_pos P i) (sq_le P i)))
  have sc := growth.rebase Prod.fst hp
  have inv := (invScale h).rebase Prod.fst hp

  refine Trip.Slim.safe (k := 2) (Trip.slim_of_marks (.of_forall fun _ => unit ..)
    (wide_mem.mono fun _ hx => hit _ _ _ _ _ h hx) ?_ ?_ idx ?_ ?_ ?_ ?_)
  · exact ⟨∅, finite_empty, by simp, by simp [bridge_word]⟩
  · exact ⟨0, by simp [bridge_word]⟩
  · simp only [bridge_map]; exact change
  · obtain ⟨-, r, hr, M, -, bound⟩ := push
    refine ⟨r, hr, M, bound.mono fun _ hz n => ?_⟩
    rw [stop_empty b (bridge_word ..), bridge_start]
    simp only [mul_one, Pi.one_apply, abs_one] at hz
    exact hz
  · simp only [bridge_start]
    exact ⟨.of_forall fun _ => rfl, sc, inv, localK⟩
  · simp only [bridge_finish, bridge_map]
    exact ⟨.of_forall fun _ => rfl, sc, inv,
      (h.charts.scalar c).rebase Prod.fst (wide_mem.mono fun _ hx => maps _ hx)⟩

end Bridge

/-- All-depth service for the change of patch. -/
public theorem bridges (h : P.Valid k N C) (hf : P.Fast) (hw : w.Dyadic) :
    Lane P 200 (bridge P b c w) b (fun _ => P.patch ×ˢ (w.act ⁻¹' P.disk)) where
  safe := Bridge.safe b c w h
  params _ _ hx := hx.1
  start := by simp only [bridge_start]; exact .inl rfl
  finish := by simp only [bridge_finish]; exact .inl rfl
  fast := by
    intro α Z i x hi pi known hx
    let y a := (shift P w (i a)).eval (x a)
    have hy : ∀ᶠ a in Z.l, y a ∈ P.patch ×ˢ P.disk := hx
    have rx : RunsR .nc Z x := by
      rcases known with r | r
      · exact r
      simp only [bridge_map] at r
      exact (r.fst.pair (r.snd.word_act hw.rev)).congr
        (.of_forall fun _ => Prod.ext rfl (w.rev_act_act _))
    have ry : RunsR .nc Z y := rx.fst.pair (rx.snd.word_act hw)
    have loc := rx.fst.pair (hf.chart c hi pi ry hy)
    have lift := hf.chart_K c hi pi ry hy
    refine Trip.RunsDir.empty (.of_forall fun _ => bridge_word ..) (y := y)
      (.of_forall fun _ => by rw [bridge_map]) ?_ ?_
    · simp only [bridge_start]
      have rs := hf.S hi pi rx.fst (hx.mono fun _ ha => ha.1)
      exact ⟨rx, loc, (rs.real_mul ((rx.snd.word_K hw).sub (RunsR.zero.word_K hw))).add lift⟩
    · simp only [bridge_finish]
      exact ⟨ry, loc, lift⟩

end Local

/-! ## Columns: service in band coordinates -/

variable {P : Plant d} {k N C : ℕ} {b : Bool}
    {t : SyncBranch d} {l : Option (SyncBranch d)}

abbrev rate (C : ℕ) := 300 * (200 + C)

abbrev full (P : Plant d) (l : Option (SyncBranch d)) :=
  band P l P.R (P.buffer/2)

lemma seam (i) : (bridge P b none t.word i).finish b = (P.reach b t i).start b := by
  rw [bridge_finish, P.reach_start]
  rfl

/-- In particular, the reduced map towards root is
`x ↦ ((P.reach b t i).map b).eval (x.1, t.word.act x.2)`. -/
public lemma column_map (i) : (column P b (some t) i).map b =
    (P.reach b t i).map b * shift P t.word i := by
  rw [column, Trip.map_concat (seam _), bridge_map]

lemma leg_valid (h : P.Valid k N C) (ht : t ∈ P.legs b) : t.Valid := by
  cases b
  · exact h.req.send.valid _ ht
  · exact h.req.recv.valid _ ht

lemma column_lane (h : P.Valid k N C) (hf : P.Fast) (hl : l ∈ Wing.choices P b) :
    Lane P (rate C) (column P b l) b (fun i => P.patch ×ˢ full P l i) := by
  cases l with
  | none =>
    have base : Lane P C (P.col b) b (fun i => P.patch ×ˢ P.thin i) := by
      refine ⟨(h.col b).safe, hf.col b, fun _ _ hx => hx.1, ?_, ?_⟩
      · simp only [P.col_start]; exact .inl rfl
      · simp only [P.col_finish]; exact .inr rfl
    exact (base.mono (by unfold rate; omega)).subset fun _ _ hx =>
      ⟨hx.1, hx.2.1, hx.2.2.1⟩
  | some t =>
    have ht := hl _ rfl
    let s i := P.patch ×ˢ full P (some t) i
    have first : Lane P 200 (bridge P b none t.word) b s := by
      apply (bridges b none _ h hf (leg_valid h ht).dyadic).subset
      have half := half_le_self (h.positive.trans_le h.buffer).le
      intro i x hx
      have pos : x.2 ∈ P.input t := cthickening_mono half _ (hx.2.2.2 _ rfl)
      exact ⟨hx.1, ((h.spacing.legs b).inside _ ht).2
        (self_subset_cthickening _ ⟨_, pos, rfl⟩)⟩
    have last : Lane P C (P.reach b t) b (fun i => P.patch ×ˢ (t.word.act '' P.band t i)) := by
      refine ⟨(h.reach b t ht).safe, hf.reach b t ht, fun _ _ hx => hx.1, ?_, ?_⟩
      · simp only [P.reach_start]; exact .inl rfl
      · simp only [P.reach_finish]; exact .inr rfl
    refine (first.mono (Nat.le_add_right ..)).concat
      (last.mono (Nat.le_add_left ..)) seam ?_
    intro i x hx
    rw [bridge_map]
    exact ⟨hx.1, x.2, ⟨⟨hx.2.1, hx.2.2.1⟩, hx.2.2.2 _ rfl⟩, rfl⟩

/-! ## Margins -/

variable {K : Set Param} {a m : ℝ}

section

variable {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {s t : ℕ → Set X} {u v : ℕ → Set Y}

lemma Buffer.prod (hx : Buffer P 1 s t) (hy : Buffer P 1 u v) :
    Buffer P 1 (fun i => s i ×ˢ u i) (fun i => t i ×ˢ v i) := by
  obtain ⟨δ, hd, hx⟩ := hx
  obtain ⟨ε, he, hy⟩ := hy
  refine ⟨min δ ε, lt_min hd he, ?_⟩
  intro i z hz w hw
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hw
  exact ⟨hx i _ hz.1 (hw.1.trans_le
    (mul_le_mul_of_nonneg_right (min_le_left ..) (rp ..).le)),
    hy i _ hz.2 (hw.2.trans_le (mul_le_mul_of_nonneg_right (min_le_right ..) (rp ..).le))⟩

lemma compact_margin {s t : Set X} (hc : IsCompact s) (hk : s ⊆ interior t) :
    Buffer P 1 (fun _ => s) (fun _ => t) := by
  obtain ⟨δ, hd, h⟩ := hc.exists_thickening_subset_open isOpen_interior hk
  exact ⟨δ, hd, fun _ _ hx _ hy =>
    interior_subset (h (mem_thickening_iff.mpr
      ⟨_, hx, hy.trans_le (mul_le_of_le_one_right hd.le (r1 ..))⟩))⟩

end

lemma band_margin (ha : a < P.R) (hm : 0 ≤ m) (hm' : m < P.buffer / 2) :
    Buffer P 1 (band P l a m) (full P l) := by
  let δ := min (P.R - a) (P.buffer / 2 - m)
  have hd : 0 < δ := lt_min (sub_pos.mpr ha) (sub_pos.mpr hm')
  have da : δ + a ≤ P.R := le_sub_iff_add_le.mp (min_le_left ..)
  have dm : δ + m ≤ P.buffer / 2 := le_sub_iff_add_le.mp (min_le_right ..)
  refine ⟨δ, hd, ?_⟩
  intro i x hx y hy
  rw [mem_ball, r, pow_one, mul_comm δ] at hy
  have near := hy.trans_le (mul_le_of_le_one_left hd.le (P.τ_le_one _))
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · rw [Prod.dist_eq, max_lt_iff, dist_eq_norm] at near
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add near.1.le hx.1).trans da)
  · rw [Prod.dist_eq, max_lt_iff, dist_eq_norm y.2] at hy
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add hy.2.le hx.2.1).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left da (P.τ_pos _).le
  · exact thickening_subset_cthickening _ _
      (thickening_mono dm _ (thickening_cthickening_subset _ hm _
        (mem_thickening_iff.mpr ⟨x, hx.2.2 t ht, near⟩)))

/-! ## Inputs in root or unscaled units -/

lemma linear (u : Units) (i : ℕ) :
    ∃ L : PC d →L[ℝ] PC d, (⇑L) = convert P u i ∧ ‖L‖ ≤ (P.τ i ^ 3)⁻¹ := by
  have h : 1 ≤ (P.τ i ^ 3)⁻¹ := by
    rw [← inv_pow]
    exact one_le_pow₀ (P.inv_tau_ge i)
  cases u with
  | depth => exact ⟨_, rfl, ContinuousLinearMap.norm_id_le.trans h⟩
  | root => exact ⟨_, rfl, P.depthL_le i⟩
  | unscaled => exact ⟨_, rfl, (P.narrow_le i).trans h⟩

lemma convert_bound (u : Units) (i : ℕ) (x : Loc d) :
    ABound (r P.toStage 3 i) (fun z : Loc d => (z.1, convert P u i z.2)) x
      (‖(x.1, convert P u i x.2)‖ + 1) := by
  obtain ⟨l, e, hl⟩ := linear (P := P) u i
  let L := (ContinuousLinearMap.id ℝ Param).prodMap l
  have hi : 1 ≤ (r P.toStage 3 i)⁻¹ := (one_le_inv₀ (rp ..)).mpr (r1 ..)
  have hn : ‖L‖ ≤ (r P.toStage 3 i)⁻¹ :=
    Stage.op_prod_le (ContinuousLinearMap.norm_id_le.trans hi) hl
  rw [← e]
  change ABound _ L x (‖L x‖ + 1)
  refine ((ABound.const _).add ((ABound.sub_center.clm L).mono ?_)).congr ?_
  · exact (mul_le_mul_of_nonneg_right hn (rp ..).le).trans_eq (inv_mul_cancel₀ (rp ..).ne')
  · intro z _
    simp

lemma convert_ready (u : Units) (ha : 0 < a) (hc : IsCompact K) :
    Ready P.toStage 3 (fun i => K ×ˢ (convert P u i ⁻¹' band P l a m i))
      (fun i _ x => (x.1, convert P u i x.2)) := by
  obtain ⟨M, hm⟩ := hc.isBounded.exists_norm_le
  have h : 0 < max M a + 1 := add_pos (lt_max_of_lt_right ha) one_pos
  refine ⟨1, one_pos, _, h, ?_, ?_⟩
  · intro i q x hx
    rw [one_mul]
    refine (convert_bound u i x).mono (le_trans ?_ (le_div_self h.le (rp ..) (r1 ..)))
    rw [Prod.norm_def, Prod.norm_def (convert P u i x.2)]
    exact add_le_add_left (max_le_max (hm _ hx.1)
      (max_le hx.2.1 (hx.2.2.1.trans (mul_le_of_le_one_left ha.le (P.τ_le_one _))))) _
  · intro α Z i q x y hi pi _ _ hy _
    have ht : RunsR .nc Z (fun z => P.τ (i z)) := by
      simp only [Stage.τ, Stage.M, ← inv_pow]
      exact RunsR.pow_nat (by nc) hi pi
    refine hy.fst.pair ?_
    cases u with
    | depth => exact hy.snd
    | unscaled => exact hy.snd.fst.pair (ht.smul hy.snd.snd)
    | root =>
      have h : RunsR .nc Z (fun z => (P.τ (i z) ^ 3)⁻¹) := by
        simp only [Stage.τ, Stage.M, inv_pow, inv_inv]
        exact (RunsR.pow_nat (by nc) hi pi).pow _
      exact (h.smul hy.snd.fst).pair (ht.smul hy.snd.snd)

lemma column_precise (h : P.Valid k N C) (hf : P.Fast)
    (hc : IsCompact K) (hk : K ⊆ interior P.patch)
    (hl : l ∈ Wing.choices P b) (ha : 0 < a) (ha' : a < P.R)
    (hm : 0 ≤ m) (hm' : m < P.buffer / 2) :
    Column P (allowance C) K b l a m := by
  have lane := column_lane h hf hl
  have hb := (compact_margin hc hk).prod (band_margin (l := l) ha' hm hm')
  have pos : 0 < rate C := by unfold rate; omega
  have eq : allowance C = 100 * rate C := rfl
  refine ⟨lane.both hf hb (by omega) (by omega), fun u => ?_⟩
  have combined := (lane.ready hf hb le_rfl (by omega)).comp (convert_ready u ha hc)
    (fun _ _ _ hx => hx)
  exact (combined.mono (by omega)).precise

/-! ## Throughs and legs separately -/

lemma branch_precise {T : ℕ → Trip d} {bias} (hf : P.Fast)
    (hc : IsCompact K) (hk : K ⊆ interior P.patch)
    (ht : t.Valid)
    (works : P.Works N C t T b bias)
    (fast : P.FastBranch t T b)
    (ends : ∀ o, Level P (fun i => ((T i).start o).prim))
    (hm : 0 ≤ m) (hm' : m < P.buffer) :
    Branch P (allowance C) K t T b m := by
  have c : IsCompact (cthickening m t.dom) := ht.compact.cthickening
  have k : cthickening m t.dom ⊆ interior (P.input t) :=
    (cthickening_subset_thickening' (hm.trans_lt hm') hm' _).trans
      (interior_maximal (thickening_subset_cthickening ..) isOpen_thickening)
  have k' : t.word.act '' cthickening m t.dom ⊆ interior (P.output t) := by
    have e : t.word.act '' interior (P.input t) = interior (P.output t) :=
      (wordHomeo t.word).image_interior _
    rw [← e]
    exact image_mono k
  have bound : 10*C ≤ allowance C := by unfold allowance; omega
  have bound' : C+C+1 ≤ allowance C := by unfold allowance; omega
  have f o : Level P (fun i => ((T i).finish o).prim) := by
    simpa only [Trip.start_not] using ends (!o)
  have ft : Lane P C T b (fun _ => P.patch ×ˢ P.input t) :=
    ⟨works.along.path.safe, fast.along, fun _ _ hx => hx.1, ends _, f _⟩
  have bk : Lane P C T (!b) (fun _ => P.patch ×ˢ P.output t) :=
    ⟨works.against.path.safe, fast.against, fun _ _ hx => hx.1, ends _, f _⟩
  exact ⟨ft.both hf ((compact_margin hc hk).prod (compact_margin c k)) bound bound',
    bk.both hf ((compact_margin hc hk).prod
      (compact_margin (c.image t.word.continuous_act) k')) bound bound'⟩

public theorem installed (h : P.Valid k N C) (hf : P.Fast)
    (hc : IsCompact K) (hk : K ⊆ interior P.patch) :
    Installed P k (allowance C) K where
  bridges b c w := bridges b c w h hf
  lane _ _ hl := (column_lane h hf hl).mono (by unfold allowance rate; omega)
  col _ _ hl := column_precise h hf hc hk hl
  root := extension h hf hc hk
  thru t ht := branch_precise hf hc hk (h.req.thru.valid t ht) (h.thru t ht) (hf.thru t ht)
    (fun o => by cases o <;> exact .inl rfl)
  leg b t ht := branch_precise hf hc hk (leg_valid h ht) (h.leg b t ht) (hf.leg b t ht)
    (fun o => by cases o <;> cases b <;> exact .inl rfl)

/-! ## Calibrated longitude in a leg patch -/

/-- Given power predictions (on their buffers) of a longitude *difference*
measured from level longitude at work, get predictions including analytic
bounds for this difference measured from level longitude in **local**
coordinates (prescribed band patch of the leg). In depth `(u,v)` pairs,
on a domain covering even `P.input` at parameters in K, wherever the
original predictions apply. In particular use on the ray longitude of
a hyperbolic end: condition `hg` from `Wing.EndPatch.longitude`,
`g` given by `Access.longitude`.

This gives analytic bounds directly with an absolute increase of exponent:
thus also bounds for first derivatives (doubling the exponent), and
finite-precision prediction (apply `Ready.precise`).
-/
public theorem calibrated (h : P.Valid k N C) (hf : P.Fast)
    (hc : IsCompact K) (hk : K ⊆ interior P.patch) (ht : t ∈ P.legs b)
    {g : ℕ → Loc d → ℝ} {s : ℕ → Set (Loc d)} {D}
    (hg : Wing.Power P D (Wing.thick P D s) g) :
    let A := shift P t.word
    ∃ m, Ready P.toStage (4000 + D)
      (late m (fun i => (K ×ˢ P.input t) ∩ ((A i).eval ⁻¹' s i)))
      (fun i _ z => (A i).yaw (P.gauge i) z + g i ((A i).eval z)) := by
  intro A
  have tv := leg_valid h ht
  have hb : P.output t ⊆ interior P.disk :=
    (self_subset_thickening (h.positive.trans_le h.buffer) _).trans
      (interior_maximal ((thickening_subset_cthickening ..).trans
        ((h.spacing.legs b).inside t ht).2) isOpen_thickening)
  have input : P.input t ⊆ interior (t.word.act ⁻¹' P.disk) := by
    have pre : t.word.act ⁻¹' interior P.disk ⊆ _ :=
      interior_maximal (preimage_mono interior_subset)
        (isOpen_interior.preimage t.word.continuous_act)
    exact fun x hx => pre (hb ⟨x, hx, rfl⟩)
  have bm := (compact_margin (P := P) hc hk).prod
    (compact_margin tv.compact.cthickening input)
  obtain ⟨m, g_ready⟩ := (ready_of_power hg).exists
  let U := late m (fun i => (K ×ˢ P.input t) ∩ ((A i).eval ⁻¹' s i))
  have br := bridges b none _ h hf tv.dyadic
  have ready : Ready P.toStage 2000 U (fun i _ z =>
      ((A i).eval z, (A i).clock (P.gauge i) z, (A i).yaw (P.gauge i) z)) := by
    have buffer : Buffer P 1 U (fun _ => site P t.word) := by
      obtain ⟨δ, hd, buf⟩ := bm
      exact ⟨δ, hd, fun _ _ hx => buf _ _ hx.1.1⟩
    have r := (br.ready hf buffer le_rfl (by decide)).projections.1
    simp only [report, Wing.read, bridge_finish, bridge_map] at r
    exact r
  obtain ⟨e, rest⟩ := ready.projections
  have yaw := rest.projections.2.mono (show 2000 ≤ 4000 + D by omega)
  exact ⟨m, yaw.add (g_ready.comp e (fun _ _ _ hx => ⟨hx.1.2, hx.2⟩))⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Precision

end

public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final

/-- Finite precision consequences. -/
theorem numerics : Numerics where
  strings := Precision.strings
  installed h hf := Precision.installed h hf
  powers := Precision.powers
  travel := Precision.travel

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final

end
end

/-!
# Explicit first-order estimates
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip
open Filter
open scoped Topology FastNormed

variable {d : ℕ}

@[expose] public section

/-- All three readings. -/
def readings (T : Trip d) (p q : Stop) (x : Loc d) : Loc d × (ℝ × ℝ) :=
  let A := T.between p q
  let g := T.prim q
  (A.eval x, A.clock g x, A.yaw g x)

/-- Join two passages, adding their time/longitude increments. -/
def joinFees {E F G : Type*} (f : E → F × (ℝ × ℝ)) (g : F → G × (ℝ × ℝ)) (x : E) :=
  ((g (f x).1).1, (f x).2 + (g (f x).1).2)

end

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Read off a first-jet estimate with any exponent covering the value
exponent plus the radius exponent (`r` = depth scale τ). This applies
also to analytic estimates on the ray-longitude difference. -/
public lemma c1_of_analytic {f : E → F} {x : E} {δ c r M : ℝ} {k n p : ℕ}
    (hδ : 0 < δ) (hr : r ∈ Set.Ioc 0 1)
    (hb : ABound (δ * r ^ k) f x (c * (r ^ n)⁻¹))
    (hm : 0 ≤ M) (hc : max c (c / δ) ≤ M) (hp : n + k ≤ p) :
    CBound 1 f x (M / r ^ p) := by
  have pos := mul_pos hδ (pow_pos hr.1 k)
  have den := pow_pos hr.1 p
  obtain ⟨hv, hd⟩ := max_le_iff.mp hc
  refine ⟨hb.contDiffAt pos, ?_⟩
  intro j hj
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · rw [norm_iteratedFDeriv_zero]
    apply (hb.norm_le pos).trans
    rw [← div_eq_mul_inv]
    exact div_le_div₀ hm hv den (pow_le_pow_of_le_one hr.1.le hr.2 (by omega))
  · rw [norm_iteratedFDeriv_one]
    apply (hb.norm_fderiv_le pos).trans
    rw [← div_eq_mul_inv, div_div, mul_left_comm, ← pow_add, ← div_div]
    exact div_le_div₀ hm hd den (pow_le_pow_of_le_one hr.1.le hr.2 hp)

variable {ι : Type*} {pool : Atom d → Prop} {τ : ι → ℝ} {k : ℕ} {l : Filter ι}
  {t : ι → Trip d} {b : Bool} {x y : ι → Loc d}

/-- Power bounds on values and first derivatives (also in parameters)
between any two stops `p`, `q`, at the point of stop `p`.
Here the expression with `node` is the point at the stop, obtained by
applying `node` to the point at the source. Between physical cuts
(marks), these bounds include duration. -/
public theorem Safe.c1 (h : Safe pool τ k l t b x y) :
    ∃ M ≥ (1 : ℝ), ∀ᶠ i in l, ∀ p q,
      CBound 1 ((t i).readings p q)
        (((t i).node p).eval (if b then y i else x i)) (M / τ i ^ (11*k)) := by
  obtain ⟨r, hr, A, _, a⟩ := h.cost
  obtain ⟨s, hs, B, _, e⟩ := h.clock
  obtain ⟨u, hu, C, _, f⟩ := h.yaw
  have upper (j k l : ℝ) : ∃ M ≥ 1, j ≤ M ∧ k ≤ M ∧ l ≤ M :=
    ⟨max (max 1 j) (max k l), by simp⟩
  obtain ⟨M, hm, ha, hb, hc⟩ := upper (max A (A / r)) (max B (B / s)) (max C (C / u))
  refine ⟨M, hm, ?_⟩
  filter_upwards [a, e, f, h.unit] with i a e f hi p q
  have pos := zero_le_one.trans hm
  have wide : k + k ≤ 11*k := by omega
  have wide' : 10*k + k ≤ 11*k := by omega
  refine ((c1_of_analytic hr hi (a.eval p q) pos ha wide).prodMk
    ((c1_of_analytic hs hi (e p q) pos hb wide').prodMk
      (c1_of_analytic hu hi (f p q) pos hc wide'))).mono ?_
  rw [max_self, max_self]

lemma join_c1 {f : E → F × (ℝ × ℝ)} {g : F → G × (ℝ × ℝ)} {z : E} {M N : ℝ}
    (hf : CBound 1 f z M) (hg : CBound 1 g (f z).1 N) (hm : 1 ≤ M) (hn : 1 ≤ N) :
    CBound 1 (joinFees f g) z (2*M*N) := by
  have h := hg.comp (f := fun x => (f x).1) hf.fst
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, max_eq_right hm] at h
  apply (h.fst.prodMk (hf.snd.add h.snd)).mono
  have nn := hf.nonneg
  rw [max_eq_right (le_add_of_nonneg_left nn), mul_assoc, two_mul, mul_comm N]
  exact add_le_add_left (le_mul_of_one_le_right nn hn) _

lemma read_eq (T : Trip d) (p q z) :
    (T.readings p q ((T.node p).eval z)).1 = (T.node q).eval z := by
  simp only [readings, between, Arr.eval_mul, Arr.eval_inv_eval]

lemma inverse [CompleteSpace E] (f : Loc d → E) (z : Loc d)
    (hf : ContDiffAt ℝ 1 f z)
    (hi : (fderiv ℝ (fun v => f (z.1, v)) z.2).IsInvertible) :
    let A q := (q.1, f q)
    ∃ B, ContDiffAt ℝ 1 B (A z) ∧
      (∀ᶠ q in 𝓝 z, B (A q) = q) ∧ (∀ᶠ q in 𝓝 (A z), A (B q) = q) := by
  intro A
  have h : ContDiffAt ℝ 1 (fun p => f (p.1.1, p.2) - p.1.2) (A z, z.2) :=
    (hf.comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  obtain ⟨g, -, cg, sol, un⟩ := exists_implicit h one_ne_zero (sub_self _) (by
    simpa only [fderiv_sub_const] using hi)
  refine ⟨fun q => (q.1, g q), contDiffAt_fst.prodMk cg, ?_, ?_⟩
  · have ct : ContinuousAt (fun q => (A q, q.2)) z :=
      (continuousAt_fst.prodMk_nhds hf.continuousAt).prodMk_nhds continuousAt_snd
    exact (ct.eventually un).mono fun q e => Prod.ext rfl (e.mp (sub_self _))
  · exact sol.mono fun q e => Prod.ext rfl (sub_eq_zero.mp e)

lemma one_bound {f : E → F} {z : E} (hf : ContDiffAt ℝ 1 f z) :
    ∃ N : ℝ, ∀ M > N, ∀ᶠ u in 𝓝 z, CBound 1 f u M :=
  ⟨_, fun _ h => (cBound_jNorm (k := 1) (by simpa using hf)).eventually h⟩

/-- Include any fixed continuation: `Loc → E` coordinates `f`,
and (time, yaw) increments `fee` measured from the cut where
the continuation attaches. We say fixed because the piece is
the same for the whole power estimate (fixed branch, fixed
neighborhood). This applies near each point of such a branch;
so for compact patches one can also take a finite subcover
(local inverses, as always).

Besides `Safe.c1` for the original stops, use this for passage
from any stop to the added endpoint, and the reverse passage.
E.g., for continuation from a physical mark use `q` that mark,
and for `p` another physical mark (actual durations), or even
the depth anchor (including anchor corrections). As usual one
may shrink the patch `U` about `z` to keep both inverse identities,
working with local passages. The extra hypothesis is just that
the continuation applies there (the point at `q` is on the patch).
This is an estimate on compositions; one chooses `f`, `fee` to
describe the desired continuation.
-/
public theorem Safe.c1_fixed (h : Safe pool τ k l t b x y) [CompleteSpace E]
    {f : Loc d → E} {fee : Loc d → ℝ × ℝ} {z : Loc d}
    (hf : ContDiffAt ℝ 1 f z) (hc : ContDiffAt ℝ 1 fee z)
    (hi : (fderiv ℝ (fun v => f (z.1, v)) z.2).IsInvertible) :
    let A w := (w.1, f w)
    ∃ B, ContDiffAt ℝ 1 B (A z) ∧
      (∀ᶠ w in 𝓝 z, B (A w) = w) ∧ (∀ᶠ w in 𝓝 (A z), A (B w) = w) ∧
      ∃ U ∈ 𝓝 z, ∃ M > 0, ∀ᶠ i in l, ∀ p q,
        let tail w := (A w, fee w)
        let back w := (B w, -fee (B w))
        let atStop s := ((t i).node s).eval (if b then y i else x i)
        atStop q ∈ U →
          CBound 1 (joinFees ((t i).readings p q) tail)
            (atStop p) (M / τ i ^ (11*k)) ∧
          CBound 1 (joinFees back ((t i).readings q p))
            (A (atStop q)) (M / τ i ^ (11*k)) := by
  intro A
  obtain ⟨B, cb, left, right⟩ := inverse f z hf hi
  have ca : ContDiffAt ℝ 1 A z := contDiffAt_fst.prodMk hf
  have hc' : ContDiffAt ℝ 1 fee (B (A z)) := left.self_of_nhds.symm ▸ hc
  obtain ⟨N₁, tail⟩ := one_bound (ca.prodMk hc)
  obtain ⟨N₂, back⟩ := one_bound (cb.prodMk (hc'.comp _ cb).neg)
  obtain ⟨N, hN⟩ := exists_gt (max 1 (max N₁ N₂))
  obtain ⟨hn, hn₁, hn₂⟩ : 1 < N ∧ N₁ < N ∧ N₂ < N := by simpa using hN
  obtain ⟨M, hm, trips⟩ := h.c1
  have Mpos := zero_lt_one.trans_le hm
  have Npos := zero_lt_one.trans hn
  refine ⟨B, cb, left, right, _,
    left.and ((tail N hn₁).and (ca.continuousAt.eventually (back N hn₂))),
    2*M*N, by positivity, ?_⟩
  filter_upwards [trips, h.unit] with i trips unit p q
  intro Out In here
  rintro ⟨seam, cout, cin⟩
  change B (A (here q)) = here q at seam
  have lock : 1 ≤ M / τ i ^ (11*k) :=
    (one_le_div (pow_pos unit.1 _)).2 ((pow_le_one₀ unit.1.le unit.2).trans hm)
  constructor
  · rw [mul_div_right_comm, mul_div_assoc]
    refine join_c1 (trips p q) ?_ lock hn.le
    rw [read_eq]
    exact cout
  · rw [mul_right_comm, mul_div_assoc]
    refine join_c1 cin ?_ hn.le lock
    change CBound _ _ (B (A (here q))) _
    rw [seam]
    exact trips q p

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Trip
