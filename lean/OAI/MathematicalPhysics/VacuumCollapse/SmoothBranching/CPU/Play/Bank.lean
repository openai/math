module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.CPUPlayAmplifier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Dial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.SensorTest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationParams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationLane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CorePlan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Control.Dates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Sensor rank in playback

See Cg and Vf. After pure-mode subtraction, reduce the sensor tests
on actual playback to detection at the generic station. About the
common echo cycle the input to playback looks locally like the
transport of a bright word. Use a **two-sided** envelope (growth
even towards the past), so outside a bounded region the actual input
may be very different. Split these envelopes for playback estimates;
tail error disappears on a slightly more generous pair of slopes.

The development here doesn't choose any new station advice or new
generic probes. It uses:

* `Sensory` at the generic station
* dark sensor bounds, locality and generic test
* `WakeOk` on pure modes
* `MusicChannel` on ordinary-scale families

Conclusion: `MeterOk`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play.Bank

set_option autoImplicit false
set_option genSizeOf false
noncomputable section

section
open scoped Ultra.Grow Ultra.UPar

open Ultra Param Cal Stab Low Weyl Pass Code
open Set Filter
open scoped Topology FastInstances FastInstances.Elementwise Weyl.Fast

local notation "ly" => Budget.level YY

/-! ## Two-sided envelopes -/

structure Bias where
  past : ℝ
  future : ℝ

namespace Bias

def cap (b : Bias) (t : ℝ) := max (b.past*t) (b.future*t)
def wide (b : Bias) : Bias := ⟨1.5*b.past, 1.5*b.future⟩

abbrev Split (b : Bias) : Prop := b.past < 0 ∧ 0 < b.future

variable {θ : Turf} {τ : Take θ} {b : Bias} {P C l : ℝ} {w : ℤ → EndW}

abbrev Plays (b : Bias) (τ : Take θ) : Prop :=
  τ.Register b.past ∧ τ.Register b.future

lemma cap_wide (b : Bias) (t) : b.wide.cap t = 1.5 * b.cap t := by
  simp only [cap, wide, mul_assoc]
  rw [mul_max_of_nonneg _ _ (by norm_num)]

lemma floor_cap (b : Bias) (t : ℝ) :
    min (-b.past) b.future * |t| ≤ b.cap t := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) h).trans (le_max_right ..)
  · rw [abs_of_nonpos h]
    refine (mul_le_mul_of_nonneg_right (min_le_left ..) (neg_nonneg.mpr h)).trans ?_
    rw [neg_mul_neg]
    exact le_max_left ..

lemma nonneg_cap (hb : b.Split) (t : ℝ) : 0 ≤ b.cap t :=
  (mul_nonneg (le_min (neg_nonneg.mpr hb.1.le) hb.2.le) (abs_nonneg _)).trans (floor_cap b t)

lemma cap_add (b : Bias) (t u) : b.cap (t+u) ≤ b.cap t + b.cap u := by
  simp only [cap, mul_add]
  exact max_le (add_le_add (le_max_left ..) (le_max_left ..))
    (add_le_add (le_max_right ..) (le_max_right ..))

def Admits (b : Bias) (θ : Turf) (P : ℝ) (w : ℤ → EndW) (l : ℝ) : Prop :=
  ∀ p, (w p).depth ≤ θ.B ∧ ‖w p‖ ≤ l * Real.exp (b.cap (p*P))

def left (b : Bias) (P : ℝ) (w : ℤ → EndW) (p : ℤ) : EndW :=
  if b.future * (p*P) ≤ b.past * (p*P) then w p else 0

lemma split (hw : b.Admits θ P w l) :
    Take.Lyrics θ P b.past (b.left P w) l ∧
    Take.Lyrics θ P b.future (w - b.left P w) l := by
  have hl : 0 ≤ l := by simpa [cap] using (norm_nonneg _).trans (hw 0).2
  refine ⟨⟨fun p => ?_, fun p => ?_⟩, ⟨fun p => ?_, fun p => ?_⟩⟩
  · rw [left]; split; exact (hw p).1; simp
  · rw [left]; split
    next h => simpa only [cap, max_eq_left h] using (hw p).2
    rw [norm_zero]; positivity
  · rw [Pi.sub_apply, left]; split; simp; rw [sub_zero]; exact (hw p).1
  · rw [Pi.sub_apply, left]; split
    · rw [sub_self, norm_zero]; positivity
    next h =>
      rw [sub_zero]
      simpa only [cap, max_eq_right (le_of_not_ge h)] using (hw p).2

variable [Cusp.Engine] [Tracks]

lemma sound (h : τ.Power C) (hb : b.Plays τ) (hw : b.Admits θ τ.P w l) :
    Take.Sound (τ.music w) (C*l+C*l) := by
  have k := (h.music hb.1 (split hw).1).add (h.music hb.2 (split hw).2)
  rwa [map_sub, add_sub_cancel] at k

lemma shift (h : τ.Power C) (hb : b.Plays τ) (hw : b.Admits θ τ.P w l)
    (p : ℤ) (t : ℝ) :
    τ.music (fun q => w (q + p)) t = τ.music w (t + p*τ.P) := by
  have r : ∀ u v : ℤ → EndW,
      τ.music (fun q => u (q+p)) t = τ.music u (t+p*τ.P) →
      τ.music (fun q => v (q+p)) t = τ.music v (t+p*τ.P) →
      τ.music (fun q => (u+v) (q+p)) t = τ.music (u+v) (t+p*τ.P) := by
    intro u v e f
    rw [show (fun q => (u+v) (q+p)) = (fun q => u (q+p)) + (fun q => v (q+p)) from rfl,
      map_add, map_add, Pi.add_apply, Pi.add_apply, e, f]
  simpa only [add_sub_cancel] using
    r _ _ (h.shift_music hb.1 (split hw).1 p t) (h.shift_music hb.2 (split hw).2 p t)

end Bias

structure Bound (b : Hy Bias) (P : Hy ℝ) (w : Hy (ℤ → EndW)) : Prop where
  depth (p : Hy ℤ) : Ev ((w p).depth ≤ turf.B)
  growth (p : Hy ℤ) : ‖w p‖ ≲[ly] Real.exp (b.cap (p*P))

section
variable {b : Hy Bias} {P : Hy ℝ} {u v : Hy (ℤ → EndW)}

lemma Bound.uniform (h : Bound b P u) :
    ∃ l : Hy ℝ, Lim l ∧ Ev (b.Admits turf P u l) := by
  obtain ⟨l, ok, _, h'⟩ := Budget.uniform ly (fun _ : ℤ => True)
    (fun p => ‖u p‖) (fun p => Real.exp (b.cap (p*P))) (fun p _ => h.growth p)
  simp only [abs_norm, Real.abs_exp] at h'
  exact ⟨l, (Budget.bound_one _).mpr ok, ev_forall.mpr fun p =>
    (h.depth p).and (h'.mono fun f => f _ trivial)⟩

lemma wide_gap (sb : Std YY b) (hb : Ev b.Split) {t : Hy ℝ} (ht : ¬ Lim t) :
    Real.exp (b.cap t) ≺[ly] Real.exp (b.wide.cap t) := by
  let k : Hy ℝ := min (-b.past) b.future
  have hk : k ≐[ly] 1 := (NearStd.refl (sb.map fun b => min (-b.past) b.future)).order_one
    (hb.mono fun h => (lt_min (neg_pos.mpr h.1) h.2).ne')
  have lt : 1 ≺[ly] t := ht
  have le : Ev (0 ≤ k * |t| ∧ k * |t| ≤ b.cap t) :=
    hb.mono fun h => ⟨mul_nonneg (le_min (neg_nonneg.mpr h.1.le) h.2.le) (abs_nonneg _),
      b.floor_cap _⟩
  have le' : Ev (0 ≤ (k*|t|)/2 ∧ (k*|t|)/2 ≤
      Real.exp (b.wide.cap t) / Real.exp (b.cap t)) := by
    filter_upwards [le] with _ h
    rw [Bias.cap_wide, ← Real.exp_sub]
    refine ⟨div_nonneg h.1 (by norm_num), (le_trans ?_ (Real.add_one_le_exp _))⟩
    linarith [h.2]
  ugrow [lt, hk, le']

/-- Close on bounded time bands ⇒ close uniformly in a wider envelope. -/
lemma tail (sb : Std YY b) (hb : Ev b.Split) (hu : Bound b P u) (hv : Bound b P v)
    (h : ∀ p : Hy ℤ, Lim (↑p*P) → ‖u p - v p‖ ≺[ly] 1) :
    ∃ l : Hy ℝ, l ≺[ly] 1 ∧ Ev (b.wide.Admits turf P (u-v) l) := by
  have r (p : Hy ℤ) : ‖u p - v p‖ ≺[ly] Real.exp (b.wide.cap (p*P)) := by
    by_cases hp : Lim (↑p*P)
    · refine (h p hp).trans_bound (.of_le (.of_forall zero_le_one) (hb.mono ?_))
      intro _ hb
      rw [Bias.cap_wide]
      exact Real.one_le_exp (mul_nonneg (by norm_num) (Bias.nonneg_cap hb _))
    exact ((hu.growth p).norm_sub (hv.growth p)).trans_strict (wide_gap sb hb hp)
  obtain ⟨l, hl, _, hl'⟩ := Budget.uniform_little ly (fun _ : ℤ => True)
    (fun p => ‖u p - v p‖) (fun p => Real.exp (b.wide.cap (p*P))) (fun p _ => (r p).little)
  simp only [abs_norm, Real.abs_exp] at hl'
  refine ⟨l, hl, ev_forall.mpr fun p => ?_⟩
  filter_upwards [hl', hu.depth p, hv.depth p] with _ f d e
  exact ⟨WOp.depth_sub_le d e, f _ trivial⟩

end

section

variable [Bench] [Stock] [Scope] [Device] [Cal.Program] [Venue] [Display]
  [Cusp.Engine] [Tracks] [MusicChannel]
abbrev model : Family (Take turf) := (view generic turf).toTake

lemma fixed {q : Hy Req} (hq : IsTiny q) {b : Hy Bias} (sb : Std YY b)
    (r : Ev (b.Plays model)) (p : Std YY model.P)
    {w : Hy (ℤ → EndW)} (sw : Std YY w) {l : Hy ℝ} (hw : Ev (b.Admits turf model.P w l))
    {ε : Hy ℝ} (s : Std YY ε) (h : Ev (0 < ε)) :
    Ev (Take.Sound ((view (factory q) turf).music w - model.music w) (ε+ε)) := by
  have su : Std YY (b.left model.P w) := by ustd [sb, p, sw]
  have sv : Std YY (w - b.left model.P w) := sw.map₂ su (· - ·)
  have f := MusicChannel.music hq (sb.map Bias.past) su s r.left
    (hw.mono fun hw => (Bias.split hw).1) h
  have g := MusicChannel.music hq (sb.map Bias.future) sv s r.right
    (hw.mono fun hw => (Bias.split hw).2) h
  filter_upwards [f, g] with _ f g
  have k := f.2.add g.2
  rwa [sub_add_sub_comm, ← map_add, ← map_add, add_sub_cancel] at k

end

/-! ## Compact bright words -/

open SmoothBranching.Frame Ultra.Frame
open scoped Matrix Matrix.Norms.Elementwise

def tilt (c u : ℝ) (r : Rates) : Bias := ⟨-c*r.κ, u*r.κ⟩

structure Lit (d : ℕ) (c : ℝ) (r : Rates) (W : EndW) : Prop where
  depth : W.depth ≤ d
  on : W.On (fun m => m.gain r.weight ≤ c)

namespace Lit
variable {a d : ℕ} {c u : ℝ} {r : Rates} {W : EndW}

lemma move (h : Lit d c r W) (t) : Lit d c r (r.move t W) :=
  ⟨(r.depth_move ..).trans_le h.depth, (r.on_move ..).mpr h.on⟩

lemma glint (h : Lit d c r W) (a) : Lit d c r (WOp.glint a W) :=
  ⟨(WOp.depth_glint ..).trans h.depth, h.on.glint _⟩

lemma quotient (h : Lit d c r W) (a) : Lit d c r (W - WOp.glint a W) :=
  ⟨WOp.depth_sub_le h.depth (h.glint a).depth, h.on.sub (h.glint a).on⟩

lemma growth (h : Lit d c r W) (v : r.Valid a) (hu : d ≤ u) (t : ℝ) :
    ‖r.move t W‖ ≤ 4 * ‖W‖ * Real.exp ((tilt c u r).cap t) := by
  rw [mul_assoc, mul_comm ‖W‖]
  refine r.norm_move_le t W fun m => ?_
  by_cases hm : W.coeff m = 0
  · rw [hm, norm_zero, mul_zero]; positivity
  have md : m.depth ≤ d :=
    WOp.depth_le.mp h.depth m hm
  have low : -c ≤ -m.gain r.weight :=
    neg_le_neg (h.on m hm)
  have high : -m.gain r.weight ≤ u :=
    (neg_le_abs _).trans ((v.abs_gain_le m).trans ((Nat.cast_le.mpr md).trans hu))
  refine mul_le_mul ?_ (WOp.norm_coeff_le ..) (norm_nonneg _) (Real.exp_pos _).le
  rw [v.moveFactor_eq, Real.exp_le_exp]
  rw [show -(t*r.κ)*m.gain r.weight = -m.gain r.weight * r.κ * t by ring]
  rcases le_total 0 t with ht|ht
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right high v.κ_pos.le) ht)
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_right
      (mul_le_mul_of_nonneg_right low v.κ_pos.le) ht)

/-- Clearing the glint takes out exactly the right components for a sensing test. -/
lemma proper (h : Lit d c r W) (v : r.Valid a) (hc : c ≤ common a ^ 9)
    (hg : WOp.glint a W = 0) : Generic.Sense.ProperWord W := by
  classical
  have md (m : Mono) (hm : m.order ≤ 1) (hn : W.coeff m ≠ 0) : m = 0 ∨ m.Drift a :=
    (Mono.drift_iff v).mpr ⟨hm, (h.on m hn).trans hc⟩
  have tint {m i} (hc : Hue.Clear a m i) : Hue.tint i (W.coeff m) = 0 := by
    have e := Hue.tint_gleam a (W.coeff m) m i
    rw [← WOp.coeff_glint, hg, WOp.coeff_zero, map_zero, ite_eq_left hc] at e
    exact e.symm
  refine ⟨fun m h => ?_, fun m hm => ?_, ?_⟩
  · by_cases hm : m.order ≤ 1
    · exact (md m hm h).imp_right fun d => d.order.ge
    exact .inr (le_of_not_ge hm)
  · by_cases n : W.coeff m = 0
    · simp [n]
    have e := tint (.inl ⟨rfl, md m hm n⟩)
    rw [Hue.tint_zero] at e
    rw [Matrix.trace_fin_two]
    linarith
  · have e := tint (.inr ⟨rfl, rfl⟩)
    rw [Hue.tint_one] at e
    have h := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by norm_num))
    ext i j
    rw [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> first | rfl | exact h | exact h.symm

end Lit

/- For passing the brightness condition and local transports to the limit. -/

lemma continuous_speed : Continuous Rates.speed := by
  unfold Rates.speed Rates.κ Rates.b
  refine continuous_pi fun i => ?_
  induction i using Fin.cases
  · exact continuous_fst
  simp only [tx, Fin.cons_succ]
  exact (continuous_apply _).comp continuous_snd.fst

lemma continuous_rot {X : Type} [TopologicalSpace X] {r : X → Rates} {t : X → ℝ}
    (hr : Continuous r) (ht : Continuous t) : Continuous (fun x => (r x).rot (t x)) := by
  unfold Rates.rot Rates.ω Rotate.R
  fun_prop

lemma continuous_gain (m : Mono) : Continuous (fun a => m.gain a) := by
  unfold Mono.gain
  fun_prop

def boundedMove (d : ℕ) (x : Rates × EndW × ℝ) : EndW :=
  ∑ m ∈ Mono.box d, WOp.single m ((x.1.move x.2.2 x.2.1).coeff m)

lemma boundedMove_eq {r : Rates} {W : EndW} {t : ℝ} {d} (h : W.depth ≤ d) :
    boundedMove d (r, W, t) = r.move t W :=
  WOp.sum_box ((r.depth_move ..).trans_le h)

lemma continuous_move (d) : Continuous (boundedMove d) := by
  refine continuous_finsetSum _ fun m _ => ?_
  simp only [Rates.coeff_move, Rates.moveFactor]
  apply (WOp.singleL m).continuous.comp
  have hf : Continuous (fun x : Rates × EndW × ℝ => x.1) := continuous_fst
  have hn : Continuous (fun x : Rates × EndW × ℝ => x.2) := continuous_snd
  have g : Continuous (fun x : Rates × EndW × ℝ => m.gain (x.2.2 • x.1.speed)) :=
    (continuous_gain m).comp (hn.snd.smul (continuous_speed.comp hf))
  have j : Continuous (fun x : Rates × EndW × ℝ =>
      x.1.rot x.2.2 * x.2.1.coeff m * x.1.rot (-x.2.2)) := by
    apply Continuous.matrix_mul
    · apply Continuous.matrix_mul
      · exact continuous_rot hf hn.snd
      · exact (WOp.coeffL m).continuous.comp hn.fst
    · exact continuous_rot hf hn.snd.neg
  exact g.neg.rexp.smul j

def fastSet (c : ℝ) : Set (Rates × EndW) :=
  {x | ∀ m, x.2.coeff m = 0 ∨ m.gain x.1.speed ≤ x.1.κ * c}

lemma closed_fast (c : ℝ) : IsClosed (fastSet c) := by
  rw [fastSet, ofPred_forall]
  refine isClosed_iInter fun m => ?_
  rw [ofPred_or]
  exact (isClosed_eq ((WOp.coeffL m).continuous.comp continuous_snd) continuous_const).union
    (isClosed_le ((continuous_gain m).comp (continuous_speed.comp continuous_fst))
      (continuous_fst.fst.mul continuous_const))

lemma mem_fast {c : ℝ} {a : ℕ} {r : Rates} {W : EndW} (h : r.Valid a) :
    (r, W) ∈ fastSet c ↔ W.On (fun m => m.gain r.weight ≤ c) := by
  have e : r.κ • r.weight = r.speed := funext h.κ_mul_weight
  change (∀ m, W.coeff m = 0 ∨ m.gain r.speed ≤ _) ↔ _
  simp only [←e, Mono.smul_gain, mul_le_mul_iff_right₀ h.κ_pos, or_iff_not_imp_left,
    WOp.On]

lemma cube_compact (d : ℕ) (C : ℝ) : IsCompact {W : EndW | W.depth ≤ d ∧ ‖W‖ ≤ C} := by
  let L := WOp.box TT TT d
  convert (isCompact_closedBall (0 : L) C).image L.subtypeL.continuous using 1
  ext W
  simp only [mem_ofPred_eq, mem_image, Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun h => ⟨⟨_, WOp.mem_box.mpr h.1⟩, h.2, rfl⟩, fun ⟨w, h, e⟩ =>
    e ▸ ⟨WOp.mem_box.mp w.property, h⟩⟩

lemma closed_zero_glint (a : ℕ) : IsClosed {W | WOp.glint a W = 0} :=
  isClosed_eq ((WOp.glint a).mkContinuous 2 (WOp.norm_glint _)).continuous continuous_const

lemma closed_mem {X : Type} [TopologicalSpace X] {x y : Hy X} (h : NearStd YY x y)
    {S : Hy (Set X)} (s : Std YY S) (c : Ev (IsClosed S)) (hy : Ev (y ∈ S)) :
    Ev (x ∈ S) := by
  by_contra hi
  have : Ev (y ∉ S) :=
    h.ev (s.map fun S z => z ∉ S)
      ((c.and (ev_not.mpr hi)).mono fun h => h.1.isOpen_compl.mem_nhds h.2)
  exact (ev_not.mp this) hy

section

variable {r r' : Hy Rates} {W W' : Hy EndW} {d a : Hy ℕ} {c : Hy ℝ}

lemma compact_lit (nr : NearStd YY r r') (v : Ev (r.Valid a)) (v' : Ev (r'.Valid a))
    (sd : Std YY d) (sa : Std YY a) (sc : Std YY c)
    (h : Ev (Lit d c r' W')) (b : Lim ‖W'‖) (g : Ev (WOp.glint a W' = 0)) :
    ∃ W : Hy EndW, NearStd YY W W' ∧ Ev (Lit d c r W) ∧ Ev (WOp.glint a W = 0) := by
  obtain ⟨C, s, hC⟩ := (Budget.bound_one _).mp b
  simp only [abs_norm] at hC
  obtain ⟨W, j, n⟩ := NearStd.of_compact (x := W')
    (sd.map₂ s fun d C => {W : EndW | W.depth ≤ d ∧ ‖W‖ ≤ C})
    (.of_forall fun [_i : UIdx] => (cube_compact ..)) ((h.mono Lit.depth).and hC)
  have f := closed_mem (nr.prod n) (sc.map fastSet) (.of_forall (closed_fast _))
    ((h.and v').mono fun h => (mem_fast h.2).mpr h.1.on)
  refine ⟨W, n, ?_, closed_mem n (sa.map fun a => {W | WOp.glint a W = 0})
    (.of_forall (closed_zero_glint _)) g⟩
  filter_upwards [j, f, v] with _ m p v
  exact ⟨m.1, (mem_fast v).mp p⟩

lemma near_move (sd : Std YY d) (nr : NearStd YY r r') (n : NearStd YY W W')
    {t t' : Hy ℝ} (nt : NearStd YY t t') (hd : Ev (W.depth ≤ d)) (hd' : Ev (W'.depth ≤ d)) :
    NearStd YY (r.move t W) (r'.move t' W') := by
  have a := (nr.prod (n.prod nt)).map (sd.map boundedMove)
    (.of_forall fun [_i : UIdx] => (continuous_move _).continuousAt)
  have s := (nr.prod (n.prod nt)).std.map (fun x => x.1.move x.2.2 x.2.1)
  refine (NearStd.iff_dist s).mpr
    (Budget.Bound.trans_strict (.of_ev_eq ?_) a.close)
  filter_upwards [hd, hd'] with _ h h'
  rw [boundedMove_eq h', boundedMove_eq h]

end

/-! ## Echo windows on actual tickets -/

def down : Hy ℝ := α ^ 9 / 2
def up : Hy ℝ := B / 2

lemma sd : Std YY senseDepth := by upar
lemma sa : Std YY invHalf := by upar
lemma sc : Std YY down := by unfold down; upar
lemma su : Std YY up := by unfold up; upar
lemma st : Std YY turf := std_turf.mono (by decide)

lemma box : Ev (senseDepth ≤ turf.B) := by upar
lemma box' : Ev ((senseDepth : ℝ) ≤ up) := by unfold up; upar
lemma low : Ev (α^9/8 ≤ down) := by unfold down; upar
lemma high : Ev (down ≤ α ^ 9) := by unfold down; upar

lemma half_plays {θ : Turf} (τ : Take θ) (hκ : 0 < τ.rates.κ) (hB : 0 < θ.B) :
    let k := tilt (θ.α^9/2) (θ.B/2) τ.rates
    k.Split ∧ k.Plays τ ∧ k.wide.Plays τ := by
  have ha : 0 < θ.α^9 := by unfold Turf.α; positivity
  have hb : 0 < (θ.B : ℝ) := by exact_mod_cast hB
  have p := mul_pos ha hκ
  have q := mul_pos hb hκ
  refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;>
    dsimp [tilt, Bias.wide, Take.γ] <;> linarith only [p, q]

section

variable [Bench] [Stock] [Scope] [Venue] [Display]

def band : Hy Bias := tilt down up model.rates

variable [Device] [Playback] [Annual] [Cusp.Engine] [Tracks] [Cal.Program]

/-- Comparison setup. Actual rates approach generic; the period and growth
envelope are shared. -/
structure Window (z : Hy Plate) : Prop where
  near : NearStd YY model.rates (rates z)
  valid : Ev ((rates z).Valid invHalf)
  model_valid : Ev (model.rates.Valid invHalf)
  band_eq : Ev (band = tilt down up (rates z))
  mp : Ev (model.P = cal.P)
  p : Ev ((take z).P = cal.P)
  stdP : Std YY model.P
  power : ∃ C : Hy ℝ, Lim C ∧ Ev ((take z).Power C) ∧ Ev (model.Power C)
  split : Ev band.Split
  refPlays : Ev (band.Plays model)
  plays : Ev (band.Plays (take z))
  wide : Ev (band.wide.Plays (take z))
  tiny : IsTiny (actual z).req

variable [Built] [AnnualOK] [DeviceOK] [Plant] [MusicChannel] [StockOK] [StockParams]
  [SiteCore] [SiteData] [CoreSeed] [Channel] [ChannelOK] [SurfaceChannel]

lemma window [Scale] {z : Hy Plate} (hz : AlivePlate z) : Window z := by
  obtain ⟨C, s, p, q⟩ := MusicChannel.power
  have t := hz.live.tiny
  have e : Ev (rates z = (take z).rates) := Plant.rates.mono fun e => congrFun e z
  have m := StockParams.standard
  have x := StockParams.ticket _ t
  have nr : NearStd YY model.rates (take z).rates :=
    ⟨StockOK.std_generic.map Scope.rates, (ChannelOK.current_near t).map
      (.const fun x => Scope.rates x.1) (SurfaceChannel.now.mono SurfaceAt.rates)⟩
  have be : Ev (band = tilt down up (take z).rates) := by
    have ek : Ev (model.rates.κ = (take z).rates.κ) :=
      (m.κ.and x.κ).mono fun h => h.1.trans h.2.symm
    filter_upwards [ek] with _ h
    simp only [band, tilt, h]
  have hB : Ev (0 < turf.B) := by upar
  have mv : Ev (model.rates.Valid invHalf) := m.valid
  have xv : Ev ((take z).rates.Valid invHalf) := x.valid
  have mb : Ev (band.Split ∧ band.Plays model ∧ band.wide.Plays model) :=
    (mv.and hB).mono fun h => half_plays model h.1.κ_pos h.2
  have xb : Ev (band.Plays (take z) ∧ band.wide.Plays (take z)) := by
    filter_upwards [xv, be, hB] with _ v b h
    rw [b]
    exact (half_plays _ v.κ_pos h).2
  exact ⟨nr.congr (e.mono Eq.symm), (e.and xv).mono (fun h => h.1.symm ▸ h.2), mv,
    (e.and be).mono (fun h => h.1.symm ▸ h.2),
    (m.period.and cal_P).mono (fun h => h.1.trans h.2.symm),
    (x.period.and cal_P).mono (fun h => h.1.trans h.2.symm), StockOK.std_generic.map Scope.P,
    ⟨C, s.level_bound, q _ t, p⟩, mb.left, mb.right.left, xb.left, xb.right, t⟩

end

lemma near_real {x : Hy ℝ} (h : Lim x) : ∃ x' : Hy ℝ, NearStd YY x' x :=
  NearStd.of_bounded h.abs

lemma small_jet {u : Hy (Ground (EAlg.Ten ℝ))}
    (h : ∀ ε : Hy ℝ, Std YY ε → Ev (0 < ε) → Ev (Take.Sound u ε))
    {x : Hy (V 4)} (hx : Lim (x 0)) :
    jnorm 1 u.uncurry x ≺[ly] 1 := by
  obtain ⟨_, n⟩ := near_real hx
  have b : Lim (Real.exp |x 0|) :=
    (n.map_const (continuous_abs.rexp)).bound
  refine Budget.StrictBound.trans_bound (Budget.strict_level_iff.mpr ?_) b
  intro ε s p
  filter_upwards [h (ε/2) (s.map (·/2)) (p.mono (fun h => by positivity)), p] with _ a p
  rw [Real.abs_exp, abs_of_nonneg (jnorm_nonneg ..)]
  exact (a.jet x).trans_lt (mul_lt_mul_of_pos_right (half_lt_self p) (Real.exp_pos _))

section
variable [Bench] [Stock] [Scope] [Venue] [Display] [Device] [Playback]
  [Annual] [Cusp.Engine] [Tracks] [Cal.Program]

namespace Window

variable {z : Hy Plate} {u v : Hy (ℤ → EndW)} (a : Window z)
include a

lemma stdBand : Std YY band := by
  unfold band
  ustd [a.near.std, sc, su]

lemma sound (h : Bound band cal.P u) :
    ∃ C : Hy ℝ, Lim C ∧ Ev (Take.Sound ((take z).music u) C) := by
  obtain ⟨l, hl, k⟩ := h.uniform
  obtain ⟨C, c, g, _⟩ := a.power
  refine ⟨C*l+C*l, (c.mul_left hl).add (c.mul_left hl), ?_⟩
  filter_upwards [g, a.plays, k, a.p] with _ g b k p
  change (take z).P = _ at p
  exact Bias.sound g b (p.symm ▸ k)

lemma shift (h : Bound band cal.P u) :
    Ev (∀ (p : ℤ) t, (take z).music (fun q => u (q+p)) t =
      (take z).music u (t + cal.time p)) := by
  obtain ⟨_, _, k⟩ := h.uniform
  obtain ⟨_, _, g, _⟩ := a.power
  filter_upwards [g, a.plays, k, a.p] with _ g b k e p t
  change (take z).P = _ at e
  rw [Bias.shift g b (e.symm ▸ k), e]
  rfl

lemma cd (h : Bound band cal.P v) :
    Ev ((model.music v).Class 1 univ) := by
  obtain ⟨_, _, k⟩ := h.uniform
  obtain ⟨_, _, _, g⟩ := a.power
  filter_upwards [g, a.refPlays, k, a.mp] with _ g b k p
  change model.P = _ at p
  exact (Bias.sound g b (p.symm ▸ k)).cd

/-- Convergence including C¹ over bounded times. -/
lemma quiet [MusicChannel] (hu : Bound band cal.P u) (hv : Bound band cal.P v)
    (sv : Std YY v)
    (h : ∀ p : Hy ℤ, Lim (cal.time p) → ‖u p - v p‖ ≺[ly] 1)
    (ε : Hy ℝ) (s : Std YY ε) (hp : Ev (0 < ε)) :
    Ev (Take.Sound ((take z).music u - model.music v) ε) := by
  obtain ⟨l, hl, k⟩ := tail a.stdBand a.split hu hv h
  obtain ⟨d, _, i⟩ := hv.uniform
  obtain ⟨C, c, g, _⟩ := a.power
  have r : C*l + C*l ≺[ly] 1 := by unfold Lim at c; ugrow [hl, c]
  have sq := s.map (·/3)
  have qp : Ev (0 < ε/3) := hp.mono (fun h => by positivity)
  have w : Ev (Take.Sound ((take z).music v - model.music v) (ε/3+ε/3)) := by
    apply fixed a.tiny a.stdBand a.refPlays a.stdP sv (l := d) _ sq qp
    filter_upwards [i, a.mp] with _ i p
    rw [←p] at i
    exact i
  filter_upwards [g, k, a.wide, a.p, w, Budget.infinitesimal_level_iff.mp r _ sq qp] with
    _ g k b p w j
  rw [←p] at k
  have n := (Bias.sound g b k).add w
  rw [map_sub, sub_add_sub_cancel] at n
  exact n.mono (by linarith only [(abs_lt.mp j).2])

end Window
end

/-! ## Center the test; take a standard part -/

lemma shift_cap {b : Hy Bias} (s : Std YY b) {δ : Hy ℝ} (h : Lim δ) (t : Hy ℝ) :
    Real.exp (b.cap (t+δ)) ≲[ly] Real.exp (b.cap t) := by
  obtain ⟨_, n⟩ := near_real h
  have c : Lim (Real.exp (b.cap δ)) := by
    refine (n.map (s.map fun b x => Real.exp (b.cap x)) (.of_forall ?_)).bound
    intro _i
    simp only [Bias.cap]
    fun_prop
  refine Budget.Bound.trans (.of_le (.of_forall (Real.exp_pos _).le) (.of_forall ?_))
    (c.mul_left (Budget.Bound.rfl : Real.exp (b.cap t) ≲[ly] _))
  intro
  rw [mul_comm, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (b.cap_add ..)

lemma growth {r : Hy Rates} {Z : Hy EndW} {b : Hy Bias}
    (h : Ev (Lit senseDepth down r Z)) (v : Ev (r.Valid invHalf))
    (hb : Ev (b = tilt down up r)) (hz : Lim ‖Z‖) (t : Hy ℝ) :
    ‖r.move t Z‖ ≲[ly] Real.exp (b.cap t) := by
  have hc : Lim (4 * ‖Z‖) := (Std.const 4).level_bound.mul_left hz
  refine Budget.Bound.norm_of_le ?_ (hc.mul_left .rfl)
  filter_upwards [h, v, hb, box'] with _ h v e k
  rw [e]
  exact h.growth v k t

section

variable [Device] [Playback]

/-- Center the test at echo cycle e, subtracting a pure shadow. -/
def cue : Hy (Plate → ℝ → (ℤ → EndW) → EndW → ℤ → ℤ → EndW) :=
  fun z t w Z e p => w (p+e) -
    (rates z).move (cal.time (p+e)-t) (WOp.glint invHalf Z)

variable {z : Hy Plate} {t : Hy ℝ} {w : Hy (ℤ → EndW)} {Z : Hy EndW}
  {e : Hy ℤ}

lemma test_lit (h : Test z t w Z) :
    Ev (Lit senseDepth down (rates z) Z) := by
  filter_upwards [h.depth, h.bright, low] with _ d g l
  exact ⟨d, fun m hm => (g m hm).trans l⟩

lemma test_glint (h : Test z t w Z) : Lim ‖WOp.glint invHalf Z‖ :=
  Budget.Bound.norm_of_le (.of_forall (WOp.norm_glint ..))
    ((Std.const 2).level_bound.mul_left h.bound)

lemma cue_center (h : Test z t w Z) (he : Lim (cal.time e - t))
    (p : Hy ℤ) (hp : Lim (cal.time p)) :
    ‖cue z t w Z e p -
      (rates z).move (cal.time p + (cal.time e - t)) (Z - WOp.glint invHalf Z)‖ ≺[ly] 1 := by
  have hp' : Lim (cal.time (p+e)-t) := by
    simpa only [Calendar.time_add, add_sub_assoc] using hp.add he
  simpa only [cue, Calendar.time_add, add_sub_assoc, map_sub, sub_sub_sub_cancel_right]
    using h.centered (p+e) hp'

variable [Bench] [Stock] [Scope] [Venue] [Display]
  [Annual] [Cusp.Engine] [Tracks] [Cal.Program]

lemma test_growth (a : Window z) (h : Test z t w Z) (p : Hy ℤ) :
    ‖w p‖ ≲[ly] Real.exp (band.cap (cal.time p - t)) := by
  refine (h.growth p).trans (Budget.Bound.add ?_ ?_) <;>
    refine .of_le (.of_forall (Real.exp_pos _).le) (a.band_eq.mono fun hb => ?_) <;>
    rw [hb, Real.exp_le_exp]
  · exact le_max_left ..
  · exact le_max_right ..

lemma cue_bound (a : Window z) (h : Test z t w Z) (he : Lim (cal.time e - t)) :
    Bound band cal.P (cue z t w Z e) := by
  have g := (test_lit h).mono fun k => k.glint invHalf
  refine ⟨fun p => ?_, fun p => ?_⟩
  · filter_upwards [g, h.short (p+e), box] with _ k d b
    exact (WOp.depth_sub_le d (k.move _).depth).trans b
  · have hg := growth g a.valid a.band_eq (test_glint h) (cal.time (p+e) - t)
    refine ((test_growth a h (p+e)).norm_sub hg).trans ?_
    simp only [Calendar.time_add, add_sub_assoc]
    exact shift_cap a.stdBand he _

lemma score_bound (a : Window z) {W : Hy EndW}
    (s : Std YY W) (h : Ev (Lit senseDepth down model.rates W)) :
    Bound band cal.P (model.score W) := by
  constructor
  · intro p
    exact (h.and box).mono fun k => (k.1.move _).depth.trans k.2
  · intro p
    have g := growth (b := band) h a.model_valid (.of_forall rfl)
      ((s.map _).level_bound) (p*model.P)
    refine g.trans (.of_ev_eq ?_)
    filter_upwards [a.mp] with _ m
    rw [m]

end

section
variable [Bench] [Stock] [Scope] [Venue] [Display]

structure Probe (J : Hy EndW) : Prop where
  std : Std YY J
  lit : Ev (Lit senseDepth down model.rates J)
  clear : Ev (WOp.glint invHalf J = 0)

variable [Device] [Playback] [Annual] [Cusp.Engine] [Tracks] [Cal.Program]

variable {z : Hy Plate} {t : Hy ℝ} {w : Hy (ℤ → EndW)} {Z : Hy EndW}
  {e : Hy ℤ}

/-- Subtract the glint, take standard parts, move to the echo. The cue then
looks like transport of the resulting word J. It's important that the
approximation can be used at **all** bounded times. -/
lemma model_probe (a : Window z) (h : Test z t w Z) (he : Lim (cal.time e - t)) :
    ∃ J : Hy EndW, Probe J ∧
      (∀ p : Hy ℤ, Lim (cal.time p) → ‖cue z t w Z e p - model.score J p‖ ≺[ly] 1) ∧
      (Ev (J = 0) → ‖Z - WOp.glint invHalf Z‖ ≺[ly] 1) := by
  have hz := (test_lit h).mono fun k => k.quotient invHalf
  obtain ⟨W, n, f, g⟩ := compact_lit a.near a.model_valid a.valid sd sa sc hz
    (h.bound.norm_sub (test_glint h)) (.of_forall (by simp [WOp.glint_glint]))
  obtain ⟨d, m⟩ := near_real he
  let J : Hy EndW := model.rates.move d W
  have sj : Std YY J := ((a.near.std.map₂ m.std Prod.mk).map₂ n.std fun x => x.1.move x.2)
  refine ⟨J, ⟨sj, f.mono fun f => f.move d, ?_⟩, fun p hp => ?_, fun hj => ?_⟩
  · filter_upwards [g] with _ g
    unfold J
    rw [← Rates.move_glint, g, map_zero]
  · obtain ⟨u, r⟩ := near_real hp
    have nt := (r.prod m).map_const (continuous_fst.add continuous_snd)
    have y := (near_move sd a.near n nt (f.mono Lit.depth) (hz.mono Lit.depth)).close
    have nt' := (r.prod (.refl m.std)).map_const (continuous_fst.add continuous_snd)
    have y' := (near_move sd (.refl a.near.std) (.refl n.std) nt'
      (f.mono Lit.depth) (f.mono Lit.depth)).close
    have y'' : ‖model.score J p - model.rates.move (u+d) W‖ ≺[ly] 1 := by
      refine Budget.Bound.trans_strict (.of_ev_eq ?_) y'
      filter_upwards [a.mp] with _ e
      unfold J
      rw [Take.score_apply, ← Rates.move_add, dist_eq_norm]
      rw [show model.P = _ from e]
      rfl
    simp only [dist_eq_norm] at y
    exact (cue_center h he p hp).norm_gap_trans (y.norm_gap_trans y''.norm_gap_symm)
  · refine Budget.Bound.trans_strict (.of_ev_eq ?_) n.close
    filter_upwards [hj] with _ hj
    have e := congrArg (model.rates.move (-d)) hj
    unfold J at e
    rw [← Rates.move_add, neg_add_cancel, Rates.move_zero, map_zero] at e
    rw [e, dist_zero_right]

/-! ## Music about the echo -/

def track : Family (Plate → (ℤ → EndW) → ℤ → Fld) :=
  fun z u e x => ((take z).music u).uncurry (x + -tx (cal.time e) 0)

namespace Window

variable {u : Hy (ℤ → EndW)}

lemma track_cd (a : Window z) (h : Bound band cal.P u) (e : Hy ℤ) :
    Ev (∀ x, ContDiffAt ℝ 1 (track z u e) x) := by
  obtain ⟨_, _, s⟩ := a.sound h
  filter_upwards [s] with _ s x
  exact (s.cd.at trivial).comp x (contDiffAt_id.add contDiffAt_const)

lemma audible (a : Window z) (h : Bound band cal.P u) (e : Hy ℤ)
    (l : Hy Trial) (g : Hy Gate) : Audible l g e (track z u e) := by
  refine ⟨fun _ => (a.track_cd h e).mono (fun f => f _), ?_⟩
  intro x _
  obtain ⟨C, c, s⟩ := a.sound h
  have hl : Ev (1 ≤ 0.2 * Λ) := by upar
  refine Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_)
    (c.abs.mul_left .rfl)
  filter_upwards [s, hl] with _ s hl
  unfold track
  rw [jnorm_comp_add_right]
  apply (s.jet _).trans
  refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (abs_nonneg _)
  exact le_mul_of_one_le_left (abs_nonneg _) hl

lemma back (a : Window z) (h : Bound band cal.P u) (e : Hy ℤ) :
    Ev (((take z).music (fun p => u (p+ -e))).uncurry = track z u e) := by
  filter_upwards [a.shift h] with _ s
  funext x
  rw [Ground.uncurry_apply, s]
  simp [track, Ground.uncurry_apply, Calendar.time, sp_add, sp_neg]

variable [Scale] [Screen] [PlayKey] [WakeOk]

/-- Playback at the shifted origin (unadjusted track) gives the right field,
modulo scale — so actually works to test the sensors. Uses pure-mode
cancellation at the played field level. -/
lemma hear_track (a : Window z) (hz : AlivePlate z) (h : Test z t w Z)
    (he : Lim (cal.time e - t)) :
    Ev (∀ x : V 4, rad (sp x) ≤ 0.130 → ∃ c : ℝ, (wake z w).1 x =
      track z (cue z t w Z e) e x + c • EAlg.Reduced.scale) := by
  let u : Hy (ℤ → EndW) := cue z t w Z e
  let v : Hy (ℤ → EndW) := fun p => u (p + -e)
  have b := cue_bound a h he
  have g := WakeOk.pure hz t (WOp.glint invHalf Z) (.of_forall (WOp.glint_glint ..))
  have r : Ev ((wake z v).1 = (wake z w).1) := by
    filter_upwards [g] with _ g
    let q := fun p => (rates z).move (cal.time p - t) (WOp.glint invHalf Z)
    change (wake z q).1 = 0 at g
    have i : v = w - q := by
      funext p; simp [v, u, q, cue]
    rw [i, map_sub, Prod.fst_sub, g, sub_zero]
  obtain ⟨_, _, p, _⟩ := a.power
  filter_upwards [p, r, PlayKey.eqn, a.back b e, a.track_cd b e] with _ p r k f cd x hx
  let R := rollT (ticket z)
  have valid : R.Valid := p.golden.studio.periodic.setup.roll_valid
  let V := (take z).music v
  rw [← r, k, ← f]
  rw [← f] at cd
  have m : ∀ i, R.Audible V i := fun _ x _ => (cd x).continuousAt
  refine ⟨-R.trail (R.listen V) (x 0), ?_⟩
  change confine (R.adjustLinear V) x = V.uncurry x + _
  rw [confine_apply, ite_eq_left (hx.trans (by norm_num [Rcpu])),
    valid.adjustLinear_eq m, neg_smul]
  rfl

end Window

def theme : Hy (EndW → Fld) :=
  fun J => (model.music (model.score J)).uncurry

variable [MusicChannel] [StockOK]

lemma approaches (a : Window z) (h : Test z t w Z) (he : Lim (cal.time e - t))
    {J : Hy EndW} (p : Probe J)
    (n : ∀ i : Hy ℤ, Lim (cal.time i) → ‖cue z t w Z e i - model.score J i‖ ≺[ly] 1) :
    Approaches (track z (cue z t w Z e) e) e (theme J) := by
  have s := (st.map₂ StockOK.std_generic Prod.mk).map₂ p.std
    (fun x => (view x.2 x.1).score)
  have v := score_bound a p.std p.lit
  constructor
  · exact (st.map₂ StockOK.std_generic Prod.mk).map₂ s
      (fun x w => ((view x.2 x.1).music w).uncurry)
  · intro x _ _
    exact (a.cd v).mono fun h => h.at trivial
  · intro x _ hx
    refine Budget.Bound.trans_strict (.of_ev_eq (.of_forall ?_))
      (small_jet (a.quiet (cue_bound a h he) v s n) hx)
    intro
    apply congrArg (fun f => jnorm 1 f x)
    funext y
    rw [track, add_neg_cancel_right]
    rfl

variable [Scale] [Screen] [PlayKey] [WakeOk] [Built] [Paint] [SensorAPI] [SensorTest]

/-- The dark-sensor test, producing one limiting word per bank. -/
lemma soundcheck (a : Window z) (hz : AlivePlate z) (h : Test z t w Z)
    (he : Lim (cal.time e - t)) :
    ∃ J : Hy EndW, Probe J ∧ (Ev (J = 0) → ‖Z - WOp.glint invHalf Z‖ ≺[ly] 1) ∧
      ∀ {l : Hy Trial} {g : Hy Gate}, Dark l g →
        Lim (Paint.sensor l g e (wake z w).1) ∧
        (Paint.sensor l g e (wake z w).1 ≺[ly] 1 → Ev (Misses (layout.sensor g) (theme J))) := by
  obtain ⟨J, p, n, c⟩ := model_probe a h he
  refine ⟨J, p, c, fun {l g} d => ?_⟩
  have b := a.audible (cue_bound a h he) e l g
  have f : Ev (Paint.sensor l g e (wake z w).1 =
      Paint.sensor l g e (track z (cue z t w Z e) e)) :=
    d.locality fun x hx => ((a.hear_track hz h he).and hx).mono fun h => h.1 x h.2.1
  refine ⟨Budget.Bound.trans (.of_ev_eq f) (d.limit_sensor b), fun k => ?_⟩
  exact d.test b (approaches a h he p n) (Budget.Bound.trans_strict (.of_ev_eq (f.mono Eq.symm)) k)

end

/-! ## The sensing bank -/

section

variable [Bench] [Stock] [Scope] [Venue] [Display] [Tracks] [Sensory]

lemma detects (v : Ev (model.rates.Valid invHalf)) {J : Hy EndW} (p : Probe J)
    (links : Hy (Finset Link))
    (m : Ev (∀ i ∈ links, i ∈ (Display.cmd generic).job.c.links))
    (c : Ev (links.card = laneR))
    (h : Ev (∀ i ∈ links, Misses i (theme J))) : Ev (J = 0) := by
  have s : Std 1269 senseDepth := by upar
  have k : Ev (4 * (Mono.box senseDepth).card < laneR) :=
    (s.map fun d => 4 * (Mono.box d).card).lt_giant (by decide)
  have d : Ev (1000*senseDepth < turf.B) := by upar
  filter_upwards [Sensory.detects, m, d, k, c, h, p.lit, p.clear, v, high] with _ t m d k c h lit g v r
  refine t _ _ m d (k.trans_eq c.symm) J lit.depth (fun i u => (lit.on i u).trans r)
    (lit.proper v r g) (fun i => h i i.2)

end

section

lemma bank_active {c n : Hy ℕ} (a : Hy TT) (hc : Ev (c ≤ laneN)) (hn : Ev (n < laneR)) :
    Ev ((a, some (c, n)) ∈ active) := by
  filter_upwards [hc, hn] with _ c n
  simp [active, lanes, n, c]

variable [Device] [Scale] [Cal.Program] [Built] [WriterMap] [Annual] [Schedule]
  [ScheduleOK] [DeviceOK] [AnnualOK] [WriterOK]

lemma dark {i : Hy ℤ} (hi : AliveStack i) {c n : Hy ℕ} (a : Hy TT) (hc : Ev (c ≤ laneN))
    (hn : Ev (n < laneR)) :
    let l : Hy Lane := (a, some (c, n))
    Dark (actual (cal.label (cal.ending i l))) (jobGate i l) := by
  intro l
  have j : Job i l := ⟨hi, bank_active a hc hn⟩
  have e := (j.receives 0).sends.emits
  have k := AliveCycle.on e.alive e.active
  refine ⟨j.gate_mem.and j.dark, k.live, ?_⟩
  filter_upwards [j.bank, k.Q] with _ b q
  rw [b]; exact q

end

lemma inject_bank [Device] [Built] [WriterMap] [WriterOK] (i : Hy ℤ) (a : Hy TT) (c : Hy ℕ) :
    Ev (Function.Injective (fun n => layout.sensor (jobGate i (a, some (c, n))))) := by
  filter_upwards [WriterOK.valid] with _ h n m he
  have e := congrArg Link.src he
  simp [Layout.sensor, tailLink] at e
  have p := h.inj _ e
  simpa [Calendar.pen] using p

variable [Device] [Built] [WriterMap]

def marks : Hy (ℤ → TT → ℕ → ℕ → Link) :=
  fun i a c n => layout.sensor (jobGate i (a, some (c, n)))

variable [Bench] [Stock] [Scope] [Venue] [Display] [Tracks] [Sensory] [WriterOK]

lemma detect_bank (hcirc : Ev ((Display.cmd generic).job.c = circuit))
    (v : Ev (model.rates.Valid invHalf)) {J : Hy EndW} (p : Probe J)
    (i : Hy ℤ) (a : Hy TT) (c : Hy ℕ)
    (h : ∀ n : Hy ℕ, Ev (n < laneR) →
      Ev (marks i a c n ∈ layout.links ∧ Misses (marks i a c n) (theme J))) : Ev (J = 0) := by
  let L : Hy (Finset Link) := (Finset.range laneR).image (marks i a c)
  have b : Ev (∀ n < laneR,
      marks i a c n ∈ layout.links ∧ Misses (marks i a c n) (theme J)) :=
    ev_forall.mpr fun n => ev_imp.mpr (h n)
  refine detects v p L ?_ ?_ ?_
  · filter_upwards [hcirc, b] with _ e b l hl
    rw [e]
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hl
    exact (b n (Finset.mem_range.mp hn)).1
  · have r : Ev (Function.Injective (marks i a c)) := inject_bank i a c
    filter_upwards [r] with _ r
    exact (Finset.card_image_of_injective _ r).trans (Finset.card_range _)
  · filter_upwards [b] with _ b l hl
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hl
    exact (b n (Finset.mem_range.mp hn)).2

variable [Cusp.Engine] [Playback] [WakeOk] [Low.Meter] [Cal.Program] [Annual] [Screen]
  [Plant] [PlayKey] [Schedule] [DeviceOK] [AnnualOK] [BuiltOK] [ScheduleOK]
  [StockOK] [StockParams] [MusicChannel]
  [SiteCore] [SiteData] [CoreSeed] [Channel] [ChannelOK] [SurfaceChannel]
  [Paint] [SensorAPI] [SensorTest] [Write.DialAPI]

variable [KitLane] [BootPlan] [BootSpecs] [CorePlan]

public theorem makeMeterOk : MeterOk := by
  have hcirc : Ev ((Display.cmd generic).job.c = circuit) := by
    filter_upwards [KitLane.now, CorePlan.plan, BootSpecs.circuit] with _ k p d
    rw [k.base.job, ← d, ← p]
    rfl
  constructor
  intro _ i hi a c hc w Z h m
  let e : Hy ℤ := cal.sense i (a, some (c, 0))
  have he : Lim (cal.time e - edge (i-c)) :=
    Low.Control.sense_gap hi (bank_active a hc (by upar))
  have r := window hi.plate
  obtain ⟨J, p, q, f⟩ := soundcheck r hi.plate h he
  constructor
  · intro n hn
    exact Budget.Bound.trans (.of_ev_eq (Write.DialAPI.hear_sensor ..)) (f (dark hi a hc hn)).1
  · intro hm
    apply q
    refine detect_bank hcirc r.model_valid p i a c (fun n hn => ?_)
    have d := dark hi a hc hn
    refine Ev.and ?_ ((f d).2 (Budget.Bound.trans_strict (.of_ev_eq
      ((Write.DialAPI.hear_sensor i (a, some (c, n)) m).mono Eq.symm)) (hm _ hn)))
    filter_upwards [d.left, BuiltOK.valid] with _ d b
    exact b.sensor_mem d.1

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Play.Bank.makeMeterOk

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play.Bank
