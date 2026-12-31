module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit.Engine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Kernel calibration

Determine and execute the detuning from exact contacts. For PRS IV.C, achieve
the prescribed kicks uniformly with tolerance and cost estimates. Includes
robustness for layouts in which siblings needn't all be present.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit.Lay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

/-!
# Aiming the detunings

PRS IV.C short-link design. At each contact, the impact analysis gives a complex
target. We feed a fourth root of it to the layout stencil. This supplies the impact
parameter, to first order in a small detuning. Also compute the base launch wage
from the spark (calibrated kick for that detuning).

The settings vary on the path and needn't have global single-valued root functions
on configuration space; we choose roots along time and transport to the next leg.
Here we take care to repeat all choices even at joins with changing pitches.
-/

public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Filter Ultra
open scoped Topology

/-! ## Fourth roots along an interval -/

private def root (z : ℂ) : ℂ := Complex.exp (Complex.log z / 4)

private lemma fourth {z : ℂ} (hz : z ≠ 0) : root z ^ 4 = z := by
  rw [root, ← Complex.exp_nat_mul]
  norm_num
  rw [mul_div_cancel₀ _ (by norm_num), Complex.exp_log hz]

private lemma fourth_path {f : unitInterval → ℂ} (hf : Continuous f)
    (h₀ : ∀ t, f t ≠ 0) {z : ℂ} (hz : z^4 = f 0) :
    ∃ g : unitInterval → ℂ, Continuous g ∧ (∀ t, g t ^ 4 = f t) ∧ g 0 = z := by
  -- Nearby values have a canonical log-ratio.
  have hc : Continuous (fun x : unitInterval × unitInterval => f x.1 / f x.2) :=
    (hf.comp continuous_fst).div (hf.comp continuous_snd) (fun x => h₀ x.2)
  obtain ⟨r, rpos, hr⟩ := Metric.isOpen_iff.mp Complex.isOpen_slitPlane _ Complex.one_mem_slitPlane
  obtain ⟨δ, δpos, hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) r rpos
  have ratio {x y : unitInterval} (hxy : dist x y < δ) : f x / f y ∈ Complex.slitPlane := by
    apply hr
    rw [Metric.mem_ball, ← div_self (h₀ y)]
    exact hd (a := (x, y)) (b := (y, y))
      ((max_lt_iff.mpr ⟨hxy, by simpa only [dist_self]⟩))
  -- Subdivide the interval.
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt δpos
  let u (k : ℕ) (t : unitInterval) : unitInterval :=
    ⟨min (k/(m+1 : ℝ)) t.val,
      le_min (by positivity) t.property.1, (min_le_right ..).trans t.property.2⟩
  have hc (k) : Continuous (u k) :=
    (continuous_const.min continuous_subtype_val).subtype_mk _
  have hstart (t) : u 0 t = 0 := Subtype.ext (by
    dsimp only [u]
    rw [Nat.cast_zero, zero_div, min_eq_left t.property.1]
    rfl)
  have hend (t) : u (m+1) t = t := Subtype.ext (by
    dsimp only [u]
    rw [Nat.cast_add, Nat.cast_one, div_self (by positivity), min_eq_right t.property.2])
  have hzero (k) : u k 0 = 0 := Subtype.ext (min_eq_right (show 0 ≤ _ by positivity))
  have hdist (k t) : dist (u (k+1) t) (u k t) < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp only [u]
    rw [Nat.cast_add, Nat.cast_one, add_div]
    refine lt_of_le_of_lt ?_ hm
    have hp : 0 ≤ 1 / (m+1 : ℝ) := by positivity
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min (le_add_of_nonneg_right hp) le_rfl)),
      sub_le_iff_le_add, add_comm (1 / _), ← min_add_add_right]
    exact min_le_min le_rfl (le_add_of_nonneg_right hp)
  -- Product of the increments up to t.
  let R := fun k t => root (f (u (k+1) t) / f (u k t))
  have hR (k) : Continuous (R k) :=
    ((((hf.comp (hc _)).div (hf.comp (hc _)) (fun t => h₀ _)).clog
      (fun t => ratio (hdist k t))).div_const 4).cexp
  refine ⟨fun t => z * ∏ k ∈ Finset.range (m+1), R k t,
    continuous_const.mul (continuous_finsetProd _ (fun k _ => hR k)), fun t => ?_, ?_⟩
  · have eq (n : ℕ) :
        (z * ∏ k ∈ Finset.range n, R k t)^4 = f (u n t) := by
      induction n with
      | zero => simpa [hstart]
      | succ n ih =>
        rw [Finset.prod_range_succ, ← mul_assoc, mul_pow, ih]
        rw [show R n t ^ 4 = _ from fourth (div_ne_zero (h₀ _) (h₀ _)), mul_div_cancel₀ _ (h₀ _)]
    rw [eq, hend]
  · simp [R, root, hzero, div_self (h₀ _)]

private def liftRoot (f : unitInterval → ℂ) (z : ℂ) : unitInterval → ℂ :=
  Classical.epsilon (fun g => Continuous g ∧ (∀ t, g t ^ 4 = f t) ∧ (z^4=f 0 → g 0 = z))

private lemma liftRoot_spec {f : unitInterval → ℂ} (hf : Continuous f)
    (h₀ : ∀ t, f t ≠ 0) (z : ℂ) :
    Continuous (liftRoot f z) ∧ (∀ t, liftRoot f z t ^ 4 = f t) ∧
      (z^4=f 0 → liftRoot f z 0 = z) := by
  have ex : ∃ g : unitInterval → ℂ, Continuous g ∧ (∀ t, g t ^ 4 = f t) ∧
      (z^4=f 0 → g 0 = z) := by
    by_cases hz : z^4=f 0
    · obtain ⟨g, hc, h, hs⟩ := fourth_path hf h₀ hz
      exact ⟨g, hc, h, fun _ => hs⟩
    · obtain ⟨g, hc, h, _⟩ := fourth_path hf h₀ (fourth (h₀ _))
      exact ⟨g, hc, h, fun he => (hz he).elim⟩
  exact Classical.epsilon_spec ex

private def liftCards (f : Cards ℂ) : Cards ℂ
  | 0 => fun t i => liftRoot (fun s => f 0 s i) 0 t
  | n+1 => fun t i => liftRoot (fun s => f (n+1) s i)
      (if i.Active n then liftCards f n 1 i else 0) t

private lemma liftCards_eq {f : Cards ℂ} {n : ℕ} {i j : UnitID}
    (hc : i.cycle = j.cycle)
    (he : ∀ m, m ≤ n → i.Active m → ∀ s, f m s i = f m s j)
    (hi : i.Active n) (t : unitInterval) : liftCards f n t i = liftCards f n t j := by
  induction n generalizing t with
  | zero =>
    simp only [liftCards]
    rw [funext (he 0 le_rfl hi)]
  | succ n ih =>
    simp only [liftCards]
    rw [funext (he (n+1) le_rfl hi)]
    have hiff : j.Active n ↔ i.Active n := by unfold Tag.Active; rw [hc]
    by_cases hn : i.Active n
    · rw [ite_eq_left hn, ite_eq_left (hiff.mpr hn),
        ih (fun m hm => he m (Nat.le_succ_of_le hm)) hn]
    · rw [ite_eq_right hn, ite_eq_right (mt hiff.mp hn)]

private lemma schedule_dvd (S : Schedule) {m n : ℕ} (h : m ≤ n) :
    S.ticks m ∣ S.ticks n := by
  induction n, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ n _ ih => exact dvd_trans ih (S.dvd_succ _)

private lemma fourth_cards {f : Cards ℂ} {S : Schedule}
    (hm : Cards.Match f S (fun _ => id)) (hs : Cards.Single f)
    (hn : ∀ n (i : UnitID), i.Active n → ∀ s, f n s i ≠ 0) :
    ∃ g : Cards ℂ, Cards.Match g S (fun _ => id) ∧ Cards.Single g ∧
      ∀ n (i : UnitID), i.Active n → ∀ s, g n s i ^ 4 = f n s i := by
  have hc (n : ℕ) (i : UnitID) (hi : i.Active n) :
      Continuous (fun s => liftCards f n s i) ∧
      ∀ s, liftCards f n s i ^ 4 = f n s i := by
    have h (z) := liftRoot_spec (hm.cont n hi) (hn n i hi) z
    cases n <;> rw [liftCards] <;> exact ⟨(h _).1, (h _).2.1⟩
  refine ⟨liftCards f, ⟨fun n i hi => (hc n i hi).1, ?_, ?_⟩, ?_,
    fun n i hi => (hc n i hi).2⟩
  · intro n i hi
    have hi' := hi.mono (Nat.le_succ _)
    simp only [liftCards]
    rw [ite_eq_left hi]
    exact ((liftRoot_spec (hm.cont _ hi') (hn _ _ hi') _).2.2
      (((hc n i hi).2 _).trans (hm.join _ hi))).symm
  · intro n t i hi k
    symm
    refine liftCards_eq (i := i) (j := i.shift (k * S.ticks n)) rfl ?_ hi t
    intro m hmn hi s
    obtain ⟨l, hl⟩ := schedule_dvd S hmn
    rw [hl, Nat.cast_mul, mul_comm (S.ticks m : ℤ), ← mul_assoc]
    exact (hm.echo m s hi _).symm
  · intro n t i j hi he
    have hc := congrArg Tag.cycle he.2
    exact liftCards_eq hc (fun m _ hi s => hs m s hi he) hi t

/-! ## Background settings -/

open Cyl Stab.Port Flight Layout

@[expose] section

/-- Costs and rates agreed before detuning, under which the circuit must work. -/
structure Background where
  k : ℕ
  road : Road
  D : ℕ → unitInterval → ℝ
  j : ℕ → ℕ
  speed : ℕ → ℝ
  M : ℕ → ℝ
  fade : ℕ → ℝ
  δ : ℕ → ℝ

variable (r : Background)

/-- `fade` (unconstrained here) is to bound the jet of the time taper squared. -/
structure Background.OK : Prop where
  k : 5 ≤ r.k
  road : r.road.Good r.k
  high (n : ℕ) : 6 ≤ r.j n
  loss (n : ℕ) : Signal.loss (r.j n) ≤ r.k+n
  rate (n : ℕ) : Signal.rate (r.j n) (r.M n) ≤ r.speed n
  speed (n : ℕ) : 1 ≤ r.speed n
  cont (n : ℕ) : Continuous (r.D n)
  join (n : ℕ) : r.D (n+1) 0 = r.D n 1 / 4
  large (n : ℕ) (t : unitInterval) : Real.exp (100 * r.speed n) ≤ r.D n t
  δ (n : ℕ) : 0 < r.δ n

/-- Source base root gain (before multiplying by detuning size and color strength). -/
def seed (m : Mark) (n : ℕ) (t : unitInterval) (i : UnitID) : ℝ :=
  let A := Signal.spark (gout i.origin (r.road.raw n t)) (m.node n t i)
    (m.node n t i.succ) (m.time n t i)
  Real.sqrt (Real.sqrt (step n t (r.D n t) i.cycle / A))

/-- A blueprint for detuning a path of relay layouts. -/
structure Plan where
  m : Mark
  v : Cards Node

structure Plan.OK (p : Plan) : Prop extends r.OK where
  mark : p.m.OK r.road r.δ
  match_v : Cards.Match p.v r.road.schedule (fun _ => id)
  single : Cards.Single p.v
  clear (n : ℕ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, Clear n (r.road.raw n t) (move p.m p.v ε n t)
  impact (n : ℕ) (t : unitInterval) {i j : UnitID} :
    i.Active n → i.succ.Twin j →
    let g := gout i.origin (r.road.raw n t)
    let a := p.m.node n t i
    let b := p.m.node n t i.succ
    let u := p.m.time n t i
    ∃ q, Signal.asComplex (Signal.screen g a b u q) ^ 4 = Signal.aim g a b u ∧
      Tendsto (fun z : unitInterval × ℝ =>
        let f := fun k => here (r.road.raw n z.1) i.origin (move p.m p.v z.2 n z.1 k)
          (p.m.time n z.1 i)
        z.2⁻¹ • (f j - f i)) (𝓝 t ×ˢ 𝓝[>] (0:ℝ)) (𝓝 q)

end

variable {r : Background}

lemma drift_mono {k k' p : ℕ} {g : Fabric} {g' : Hy Fabric}
    (h : Drift k p g' g) (hk : k' ≤ k) : Drift k' p g' g :=
  ⟨h.echo, fun ε hε => (h.tendsto ε hε).mono fun _ he => CdBall.lower he hk⟩

lemma Background.OK.five (hr : r.OK) (n : ℕ) : 5 ≤ r.k+n :=
  hr.k.trans (Nat.le_add_right ..)

lemma Background.OK.drift (hr : r.OK) (n : ℕ) {t : unitInterval} {t' : Hy unitInterval}
    (ht : Near (𝓝 t) t') :
    Drift (r.k+n) (r.road.pitch n) (r.road.raw n t') (r.road.raw n t) :=
  ⟨.of_forall (hr.road.course n t').echo,
   fun ε hε => ht.tendsto.eventually (hr.road.cont n t ε hε)⟩

lemma Background.OK.ten (hr : r.OK) (n : ℕ) (t : unitInterval) : 10 ≤ r.D n t :=
  le_trans (by linarith only [hr.speed n]) ((Real.add_one_le_exp _).trans (hr.large n t))

lemma Background.OK.D_pos (hr : r.OK) (n : ℕ) (t : unitInterval) : 0 < r.D n t :=
  (Real.exp_pos _).trans_le (hr.large n t)

/-! ## Extracting contact data -/

section

variable [Signal.API] {m : Mark} (hr : r.OK) (hm : m.OK r.road r.δ)

include hr hm

lemma contact (n : ℕ) (t : unitInterval) {i : UnitID} (hi : i.Active n) :
    Signal.Impact Signal.kit (r.road.pitch n) i.origin (r.road.raw n t)
      (m.node n t i) (m.node n t i.succ) (m.time n t i) := by
  have hs : i.succ.Active n := hi
  exact Signal.laws.impact (hr.road.course n t) (hm.node _ _ hi) (hm.node _ _ hs)
    (hm.earlier n t hi hs rfl i.toTag.lt_succ) (hm.hit n t hi)

end

private def data (r : Background) (m : Mark) : Cards (ℝ × (V 4 →L[ℝ] V 2) × ℂ) :=
  fun n t i =>
    let g := gout i.origin (r.road.raw n t)
    let a := m.node n t i
    let b := m.node n t i.succ
    let u := m.time n t i
    (Signal.spark g a b u, Signal.screen g a b u, Signal.aim g a b u)

private lemma single {m : Mark} (hm : m.OK r.road r.δ) : Cards.Single (data r m) := by
  intro n t i j hi he
  have hs : i.succ.Twin j.succ := ⟨he.1, congrArg Tag.succ he.2⟩
  rw [data, data, he.1, hm.node_single _ _ hi he, hm.time_single _ _ hi he,
    hm.node_single _ _ (show i.succ.Active n from hi) hs]

private lemma matching [Signal.API] {m : Mark} (hr : r.OK) (hm : m.OK r.road r.δ) :
    Cards.Match (data r m) r.road.schedule (fun _ => id) where
  cont n i hi := continuous_iff_continuousAt.mpr fun t =>
    tendsto_iff_near.mpr fun t' ht => by
      have hs : i.succ.Active n := hi
      obtain ⟨h₁, h₂, h₃⟩ := (contact hr hm n t hi).near
        (drift_mono (hr.drift n ht) (hr.five n))
        (ht.map_nhds (hm.node_match.cont n hi).continuousAt)
        (ht.map_nhds (hm.node_match.cont n hs).continuousAt)
        (ht.map_nhds (hm.time_match.cont n hi).continuousAt)
      exact h₁.prodMk (h₂.prodMk h₃)
  join n i hi := by
    have hs : i.succ.Active n := hi
    rw [data, data, hr.road.join, hm.node_match.join n hi, hm.time_match.join n hi,
      hm.node_match.join n hs]
  echo n t i hi k := by
    have hs : i.succ.Active n := hi
    obtain ⟨h₁, h₂, h₃⟩ := (contact hr hm n t hi).echo k
    dsimp only [id, data, UnitID.shift_origin]
    rw [UnitID.succ_shift, hm.node_match.echo _ _ hi, hm.node_match.echo _ _ hs,
      hm.time_match.echo _ _ hi]
    exact Prod.ext h₁ (Prod.ext h₂ h₃)

private lemma map_match {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Cards X} {S : Schedule} (hf : Cards.Match f S (fun _ => id))
    {g : X → Y} (hg : Continuous g) :
    Cards.Match (fun n t i => g (f n t i)) S (fun _ => id) where
  cont _ _ hi := hg.comp (hf.cont _ hi)
  join _ _ hi := congrArg g (hf.join _ hi)
  echo _ _ _ hi _ := congrArg g (hf.echo _ _ hi _)

private lemma map_single {X Y : Type} {f : Cards X} (hf : Cards.Single f) (g : X → Y) :
    Cards.Single (fun n t i => g (f n t i)) :=
  fun n t _ _ hi he => congrArg g (hf n t hi he)

private def plane (z : ℂ) : V 2 := fun i => if i = 0 then z.re else z.im

private lemma plane_cont : Continuous plane := by
  refine continuous_pi fun i => ?_
  unfold plane
  split
  · exact Complex.continuous_re
  · exact Complex.continuous_im

private lemma complex_plane (z : ℂ) : Signal.asComplex (plane z) = z := rfl

/-- Plan a successful detuning direction. -/
theorem exists_plan [Signal.API] (hr : r.OK) (hs : Stencil r.road) : ∃ p : Plan, p.OK r := by
  obtain ⟨m, hm, shot⟩ := hs r.δ hr.δ
  have d := matching hr hm
  let f : Cards ℂ := fun n t i => (data r m n t i).2.2
  have nz (n) (i : UnitID) (hi : i.Active n) (t) : f n t i ≠ 0 :=
    (contact hr hm n t hi).aim_ne
  obtain ⟨g, mg, sg, hg⟩ := fourth_cards
    (map_match d (continuous_snd.comp continuous_snd))
    (map_single (single hm) _) nz
  let a : Aim := ⟨(fun n t i => (data r m n t i).2.1), fun n t i => plane (g n t i)⟩
  have ha : a.OK m r.road := by
    refine ⟨map_match d (continuous_fst.comp continuous_snd), map_match mg plane_cont,
      map_single (single hm) (fun x => x.2.1), map_single sg plane,
      fun n t _ hi => (contact hr hm n t hi).frame, ?_⟩
    intro n t i hi he
    have hgz : g n t i = 0 :=
      (complex_plane _).symm.trans (congrArg Signal.asComplex he)
    exact nz n i hi t ((hg n i hi t).symm.trans (by rw [hgz, zero_pow (by decide)]))
  obtain ⟨v, hv⟩ := shot a ha
  refine ⟨⟨m, v⟩, hr, hm, hv.matching, hv.single, hv.clear, ?_⟩
  intro n t i j hi he
  obtain ⟨q, hq, lim⟩ := hv.impact n t hi he
  refine ⟨q, ?_, lim⟩
  change Signal.asComplex (a.P n t i q) ^ 4 = _
  rw [hq]
  change Signal.asComplex (plane (g n t i)) ^ 4 = _
  rw [complex_plane]
  exact hg n i hi t

/-! ## Wage seeds -/

lemma Background.OK.step_cont (hr : r.OK) (n c : ℕ) :
    Continuous (fun t => step n t (r.D n t) c) := by
  have hc : Continuous (fun t : unitInterval => if c = n then (t : ℝ) else 1) := by
    split
    · exact continuous_subtype_val
    · exact continuous_const
  exact ((hr.cont n).mul continuous_const).mul hc

lemma Background.OK.step_join (hr : r.OK) (n : ℕ) {c : ℕ} (hc : c ≤ n) :
    step n 1 (r.D n 1) c = step (n+1) 0 (r.D (n+1) 0) c := by
  rw [step, step, hr.join, ite_eq_right (show c ≠ n+1 by omega),
    show n+1-c = n-c+1 by omega, pow_succ]
  rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, ite_self]
  ring

namespace Plan.OK

variable [Signal.API] {p : Plan} (h : p.OK r)
include h

lemma seed_match : Cards.Match (seed r p.m) r.road.schedule (fun _ => id) := by
  let A := fun n t i => (data r p.m n t i).1
  have ma : Cards.Match A r.road.schedule (fun _ => id) :=
    map_match (matching h.toOK h.mark) continuous_fst
  change Cards.Match (fun n t i =>
    Real.sqrt (Real.sqrt (step n t (r.D n t) i.cycle / A n t i))) _ _
  constructor
  · intro n i hi
    have nz (t) : A n t i ≠ 0 := (contact h.toOK h.mark n t hi).spark_pos.ne'
    exact ((h.step_cont n _).div (ma.cont n hi) nz).sqrt.sqrt
  · intro n i hi
    rw [ma.join n hi, h.step_join n hi]
  · intro n t i hi k
    rw [ma.echo n t hi]
    rfl

lemma seed_eq (n : ℕ) (t : unitInterval) {i : UnitID} (hi : i.Active n) :
    Signal.spark (gout i.origin (r.road.raw n t)) (p.m.node n t i)
      (p.m.node n t i.succ) (p.m.time n t i) * seed r p.m n t i ^ 4 =
        step n t (r.D n t) i.cycle := by
  have ha := (contact h.toOK h.mark n t hi).spark_pos
  have hs : 0 ≤ step n t (r.D n t) i.cycle := step_nonneg (h.D_pos n t).le
  dsimp only [seed]
  rw [show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (div_nonneg hs ha.le), mul_div_cancel₀ _ ha.ne']

lemma seed_top (n : ℕ) {i : UnitID} (hi : i.cycle = n) : seed r p.m n 1 i ≠ 0 := by
  intro hz
  have he := h.seed_eq n 1 (show i.Active n from hi.le)
  rw [hz, zero_pow (by decide), mul_zero, step, hi, ite_eq_left rfl,
    show ((1 : unitInterval) : ℝ) = 1 from rfl, mul_one, Nat.sub_self, pow_zero, mul_one] at he
  exact (h.D_pos n 1).ne he

end Plan.OK

/-! ## Moving and varying the detuning size -/

lemma shift_zero (x : Node) : x.shift 0 = x := by
  rw [Node.shift, tx_zero_zero, add_zero]
  rfl

lemma shift_sp (x : Node) (T : ℝ) : sp (x.shift T).event = sp x.event := by
  change sp (x.event + tx T 0) = _
  rw [sp_add, sp_tx, add_zero]

lemma shift_cont : Continuous (fun z : ℝ × Node => z.2.shift z.1) :=
  (continuous_snd.fst.add (continuous_fst.tx continuous_const)).prodMk continuous_snd.snd

lemma shift_add_left (x y : Node) (T : ℝ) :
    (x.shift T) + y = Node.shift T (x+y) :=
  Prod.ext (add_right_comm x.event (tx T 0) y.event) rfl

lemma shift_comm (x : Node) (T S : ℝ) :
    (x.shift T).shift S = (x.shift S).shift T :=
  Prod.ext (add_right_comm x.event (tx T 0) (tx S 0)) rfl

lemma shift_dist (x y : Node) (T : ℝ) :
    dist (x.shift T) (y.shift T) = dist x y := by
  simp only [Node.shift, Prod.dist_eq, dist_add_right]
  rfl

/-- Plan node on leg `n` at detuning size `ε`. -/
@[expose] def Plan.node (p : Plan) (n : ℕ) (t : unitInterval) (ε : ℝ) (i : UnitID) : Node :=
  move p.m p.v ε n t i

lemma Plan.node_zero (p : Plan) (n : ℕ) (t : unitInterval) (i : UnitID) :
    p.node n t 0 i = p.m.node n t i := by
  rw [node, move, zero_pow (by decide), ite_self, zero_smul, add_zero, shift_zero]

namespace Plan.OK

variable {p : Plan} (h : p.OK r) {n : ℕ} {i : UnitID}
include h

lemma node_cont (hi : i.Active n) :
    Continuous (fun z : unitInterval × ℝ => p.node n z.1 z.2 i) := by
  have hc : Continuous (fun z : unitInterval × ℝ => if i.sib then z.2^2 else (0:ℝ)) := by
    split
    · exact continuous_snd.pow _
    · exact continuous_const
  exact shift_cont.comp (hc.prodMk (((h.mark.node_match.cont n hi).comp continuous_fst).add
    (continuous_snd.smul ((h.match_v.cont n hi).comp continuous_fst))))

lemma node_near (hi : i.Active n) {t : unitInterval} {t' : Hy unitInterval} {ε : Hy ℝ}
    (ht : Near (𝓝 t) t') (he : Near (𝓝 0) ε) :
    Near (𝓝 (p.m.node n t i)) (p.node n t' ε i) := by
  rw [← Plan.node_zero]
  exact (ht.prodMk he).map_nhds (h.node_cont hi).continuousAt

lemma node_join (hi : i.Active n) (ε : ℝ) :
    p.node n 1 ε i = p.node (n+1) 0 ε i := by
  simp only [node, move, h.mark.node_match.join _ hi, h.match_v.join _ hi]

lemma node_echo (hi : i.Active n) (t : unitInterval) (ε : ℝ) (k : ℤ) :
    p.node n t ε (i.shift (k*r.road.pitch n)) =
      Node.shift (Cyl.shift (k*r.road.pitch n)) (p.node n t ε i) := by
  simp only [node, move, Road.pitch, h.mark.node_match.echo _ t hi, h.match_v.echo _ t hi,
    UnitID.shift_sib, id_eq]
  rw [shift_add_left, shift_comm]
  rfl

lemma node_twin (hi : i.Active n) {j : UnitID} (he : i.Twin j)
    (h₁ : i.sib = false) (h₂ : j.sib) (t : unitInterval) (ε : ℝ) :
    p.node n t ε j = Node.shift (ε^2) (p.node n t ε i) := by
  have hf : ¬i.sib := by simp [h₁]
  simp only [node, move, ite_eq_left h₂, ite_eq_right hf, shift_zero,
    h.mark.node_single _ t hi he, h.single _ t hi he]

end Plan.OK

/-- Positive legwise scalar path with joins. -/
structure Scale where
  ε : ℕ → unitInterval → ℝ
  pos (n : ℕ) (t : unitInterval) : 0 < ε n t
  cont (n : ℕ) : Continuous (ε n)
  join (n : ℕ) : ε n 1 = ε (n+1) 0

private lemma minorant {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) :
    ∃ s : Scale, ∀ n t, s.ε n t ≤ d n := by
  let a (n : ℕ) := min (d (n-1)) (d n)
  have ha (n) : 0 < a n := lt_min (hd _) (hd _)
  let ε := fun n (t : unitInterval) => (1-(t : ℝ)) * a n + (t : ℝ) * a (n+1)
  have cont (n) : Continuous (ε n) :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have join (n) : ε n 1 = ε (n+1) 0 := by simp [ε]
  have pos (n t) : 0 < ε n t := by
    rcases t.property.1.eq_or_lt with e | e
    · dsimp only [ε]
      rw [← e, sub_zero, zero_mul, add_zero, one_mul]
      exact ha _
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) (ha _).le)
        (mul_pos e (ha _))
  refine ⟨⟨ε, pos, cont, join⟩, fun n t => ?_⟩
  have ha0 : a n ≤ d n := min_le_right _ _
  have ha1 : a (n+1) ≤ d n := min_le_left _ _
  exact (add_le_add (mul_le_mul_of_nonneg_left ha0 (sub_nonneg.mpr t.property.2))
    (mul_le_mul_of_nonneg_left ha1 t.property.1)).trans (by rw [← add_mul, sub_add_cancel, one_mul])

lemma exists_scale {P : ℕ → ℝ → Prop} (h : ∀ n, ∀ᶠ ε in 𝓝[>] (0 : ℝ), P n ε) :
    ∃ s : Scale, ∀ n t, P n (s.ε n t) := by
  have hex (n) := mem_nhdsGT_iff_exists_Ioc_subset.mp (h n)
  choose d hd hs using hex
  obtain ⟨s, he⟩ := minorant hd
  exact ⟨s, fun n t => hs n ⟨s.pos n t, he n t⟩⟩

end
end

/-!
# Precision after detuning

Execute the detuning plan at a small finite size ε. We show that before
choosing the final duty widths, we can attain any prescribed leg-wise
precision in the angular symbol for the kernels.

One subtlety is quantifier order. We want detuning sizes **continuous**
on the path. And our asymptotic packet theorems give ε → 0 statements
with also a metric compatibility condition: the ray displacements have
to match on that scale. We make this connection explicit by a `Bridge`
condition at contact links.

We prove that all sufficiently small detuning sizes work under this condition.
Later, after fixing continuous detuning sizes, `Bridge` itself will be free,
just by requiring sufficient precision in the metric and the nodes.
-/

@[expose] public section
noncomputable section

open Filter Ultra Cyl Stab.Port Flight Layout
open scoped Topology ContDiff FastInstances

/-! ## Geometry requirements -/

def enter (g : Fabric) (b : Bool) (x : Node) : ℝ :=
  cross g b b (launch g b x) radius

/-- Contact locations belong to both open rays, and the crossing
and ray data are stable as the geometry moves. -/
structure Regular : Prop where
  hit {n p : ℕ} {g : Fabric} {b : Bool} {x y : Node} {u : ℝ} :
    Course n p g → SafeNode g b x → SafeNode g b y → Earlier g b x.event y.event →
    Hit g b (launch g b x) (launch g b y) u →
    u < y.time ∧ enter g b x < u ∧ enter g b y < u
  stable {n p : ℕ} {g : Fabric} {b : Bool} {x : Node} {g' : Hy Fabric} {x' : Hy Node} :
    Course n p g → SafeNode g b x → Drift 5 p g' g → Near (𝓝 x) x' →
    Near (𝓝 (enter g b x)) (enter g' b x') ∧
    ∀ {u : ℝ} {u' : Hy ℝ}, enter g b x < u → Near (𝓝 u) u' →
      Near (𝓝 (here g b x u)) (here g' b x' u')

variable (r : Background)

/-- Two home indices, same chamber. -/
structure Duo (n : ℕ) (i j : UnitID) : Prop where
  ia : i.Active n
  ja : j.Active n
  ih : i.Home (r.road.pitch n)
  jh : j.Home (r.road.pitch n)
  same : j.origin = i.origin

def later (n : ℕ) (j : UnitID) (e : ℕ) : UnitID :=
  j.shift (e * r.road.pitch n)

def lag (n e : ℕ) : ℝ :=
  Cyl.shift (e * r.road.pitch n)

def cost (n e : ℕ) : ℝ :=
  Real.exp (r.speed n * lag r n e)

/-- A request for a kernel. Source node `x` to receiver node `y`, possibly echoed. -/
structure Query where
  t : unitInterval
  x : Node
  y : Node
  h : ℝ
  g : Fabric
  P : Signal.Forecast
  χ : ℝ → ℝ

/-- Admissible request with errors ≤ `tol` relative to planned path,
at detuning size `ε`. -/
structure Valid (p : Plan) (n : ℕ) (i j : UnitID) (q : Query) (ε tol : ℝ) : Prop where
  echo : Echo (r.road.pitch n) q.g
  cd : IsCd ∞ q.g
  approx : CdBall (r.k+n) (q.g - r.road.raw n q.t) tol
  air : Signal.Air (r.j n) (Signal.loss (r.j n)) (r.M n) (r.speed n)
    (gout i.origin q.g) q.P
  smooth : ContDiff ℝ ∞ q.χ
  bound (u : ℝ) : jnorm (Signal.loss (r.j n)) q.χ u ≤ r.fade n
  one (u : ℝ) : u ≤ Cyl.shift (i.slot + 2) → q.χ u = 1
  x : dist q.x (p.node n q.t ε i) ≤ tol
  y : dist q.y (p.node n q.t ε j) ≤ tol
  self : i = j → q.x = q.y
  h : |q.h - ε * seed r p.m n q.t i| ≤ tol

def tap (n : ℕ) (i : UnitID) (q : Query) (e : ℕ) : ℝ :=
  Signal.tap (gout i.origin q.g) q.P q.x (q.y.shift (lag r n e)) q.χ

/-- Precision at one pair and lag, before color factor. -/
def Accurate (n : ℕ) (i j : UnitID) (q : Query) (e : ℕ) (prec : ℝ) : Prop :=
  |tap r n i q e * -(q.h^4) -
    (if i.toTag.succ = (later r n j e).toTag then
      step n q.t (r.D n q.t) i.cycle else 0)| ≤ prec * cost r n e

/-- Planned rays remain defined inside both lanes at the old contact time. -/
def OpenRay (p : Plan) (n : ℕ) (i j : UnitID) (t : unitInterval) (e : ℕ) (ε : ℝ) : Prop :=
  i.toTag.succ = (later r n j e).toTag →
    let g := r.road.raw n t
    let u := p.m.time n t i
    enter g i.origin (p.node n t ε i) < u ∧
    enter g i.origin (p.node n t ε (later r n j e)) < u

/-- Compatibility of relative ray displacement to detuning precision. -/
def Bridge (p : Plan) (n : ℕ) (i j : UnitID) (q : Query) (e : ℕ) (ε : ℝ) : Prop :=
  i.toTag.succ = (later r n j e).toTag →
    let u := p.m.time n q.t i
    let f := fun k => here (r.road.raw n q.t) i.origin (p.node n q.t ε k) u
    dist
      (here q.g i.origin (q.y.shift (lag r n e)) u - here q.g i.origin q.x u)
      (f (later r n j e) - f i) ≤ ε^2

variable {r}

/-! ## Compactness helpers -/

variable {p : Plan} {n : ℕ} {i j : UnitID}

lemma ev_duo {P : Hy (UnitID → UnitID → Prop)}
    (h : ∀ i j, Duo r n i j → Ev (P i j)) : Ev (∀ i j, Duo r n i j → P i j) := by
  let s := UnitID.roster n (r.road.pitch n)
  have hs : Ev (∀ i ∈ s, ∀ j ∈ s, Duo r n i j → P i j) := by
    refine (eventually_all_finite s.finite_toSet).mpr fun i _ =>
      (eventually_all_finite s.finite_toSet).mpr fun j _ =>
        ev_imp.mpr fun hd => h i j (ev_const.mp hd)
  exact hs.mono fun he i j hd => he _ (UnitID.mem_roster.mpr ⟨hd.ia, hd.ih⟩)
    _ (UnitID.mem_roster.mpr ⟨hd.ja, hd.jh⟩) hd

lemma ev_lags {P : Hy (ℕ → Prop)} (hf : ∀ e : ℕ, Ev (P e))
    (hl : ∀ e : Hy ℕ, Near atTop e → Ev (P e)) : Ev (∀ e, P e) := by
  refine ev_forall.mpr fun e => ?_
  by_cases hs : ∃ k : ℕ, Ev (e ≤ k)
  · obtain ⟨k, hk⟩ := hs
    have hu : Ev (∀ u ∈ Set.Iic k, P u) :=
      (eventually_all_finite (Set.finite_Iic k)).mpr fun u _ => hf u
    exact (hu.and hk).mono fun he => he.1 _ he.2
  · apply hl
    push Not at hs
    exact tendsto_atTop.2 fun k => (ev_not.mpr (hs k)).mono fun he => (not_le.mp he).le

lemma Background.OK.cost_one (h : r.OK) (n e : ℕ) : 1 ≤ cost r n e := by
  have hlag : 0 ≤ lag r n e := by
    unfold lag Cyl.shift
    push_cast
    exact mul_nonneg (by positivity) (Real.log_pos (by norm_num)).le
  exact Real.one_le_exp (mul_nonneg (zero_le_one.trans (h.speed n)) hlag)

lemma lag_long (r : Background) (n : ℕ) {e : Hy ℕ} (he : Near atTop e) :
    Near atTop (lag r n e) := by
  unfold lag Cyl.shift
  push_cast
  have hp : 0 < (r.road.pitch n : ℝ) := Nat.cast_pos.mpr (r.road.schedule.pos n)
  exact ((tendsto_natCast_atTop_atTop.comp he.tendsto).atTop_mul_const hp).atTop_mul_const
    (Real.log_pos (by norm_num))

lemma Duo.lag_le (d : Duo r n i j) {e : ℕ}
    (hl : i.toTag.succ = (later r n j e).toTag) : e ≤ 1 :=
  Tuner.Link.lag_le ⟨d.ih, d.jh, hl⟩

lemma Duo.self (d : Duo r n i j) {e : ℕ} : later r n j e = i ↔ j = i ∧ e = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · subst i
    have hh := Tag.epoch_eq_zero d.ih
    rw [later, UnitID.epoch_shift_mul _ _ (r.road.schedule.pos n),
      Tag.epoch_eq_zero d.jh, zero_add] at hh
    have he := Int.natCast_eq_zero.mp hh
    exact ⟨by simp [he, later], he⟩
  · rintro ⟨rfl, rfl⟩
    simp [later]

/-- Convergence stage common to the small-detuning and fixed-path arguments. -/
structure Stage (r : Background) (p : Plan) (n : ℕ) (i j : UnitID)
    (q : Hy Query) (ε tol : Hy ℝ) (t : unitInterval) : Prop where
  plan : p.OK r
  duo : Duo r n i j
  valid : Ev (Valid r p n i j q ε tol)
  tol_near : Near (𝓝 0) tol
  at_t : Near (𝓝 t) q.t

namespace Stage

variable {q : Hy Query} {ε tol : Hy ℝ} {t : unitInterval}
  (s : Stage r p n i j q ε tol t)
include s

lemma drift : Drift (r.k+n) (r.road.pitch n) q.g (r.road.raw n t) := by
  refine ⟨s.valid.mono fun h => h.echo, fun d hd => ?_⟩
  have hd' := half_pos hd
  filter_upwards [s.valid, (s.plan.drift n s.at_t).tendsto _ hd',
    s.tol_near.tendsto.eventually (ge_mem_nhds hd')] with _ h hr ht
  have hg := (cdGauge_valid _).add (h.approx.mono ht) hr
  rwa [sub_add_sub_cancel, add_halves] at hg

lemma hearing [Signal.API] :
    Signal.Hearing Signal.kit (r.j n) (r.road.pitch n) (r.speed n) i.origin
      (r.road.raw n t) q.g q.P q.χ := by
  have hm := s.plan.loss n
  obtain ⟨M, hM⟩ := s.plan.road.mem n t
  exact Signal.laws.hearing (s.plan.road.course n t) ⟨M, CdBall.lower hM hm⟩
    (drift_mono s.drift hm) (s.valid.mono fun h => h.cd) (s.plan.rate n)
    (s.valid.mono fun h => h.air) (s.valid.mono fun h => h.smooth)
    (fun u => .trans (.of_le (.of_forall (jnorm_nonneg ..)) (s.valid.mono fun h => h.bound u))
      (.const _))

lemma later_close (e : ℕ) :
    Ev (dist (q.y.shift (lag r n e)) (p.node n q.t ε (later r n j e)) ≤ tol) := by
  filter_upwards [s.valid] with _ h
  rw [later, s.plan.node_echo s.duo.ja, lag, shift_dist]
  exact h.y

lemma same (e : ℕ) (hs : later r n j e = i) : Ev (q.y.shift (lag r n e) = q.x) := by
  obtain ⟨hji, rfl⟩ := s.duo.self.mp hs
  filter_upwards [s.valid] with _ h
  rw [lag, Int.natCast_zero, zero_mul, Cyl.shift, Int.cast_zero, zero_mul, shift_zero,
    h.self hji.symm]

lemma near_src {a : Node} (hx : Near (𝓝 a) (p.node n q.t ε i)) : Near (𝓝 a) q.x :=
  near_close hx s.tol_near (s.valid.mono fun h => h.x)

lemma near_dst {a : Node} (hy : Near (𝓝 a) (p.node n q.t ε j)) : Near (𝓝 a) q.y :=
  near_close hy s.tol_near (s.valid.mono fun h => h.y)

lemma near_later {a : Node} (e : ℕ)
    (hy : Near (𝓝 a) (p.node n q.t ε (later r n j e))) :
    Near (𝓝 a) (q.y.shift (lag r n e)) :=
  near_close hy s.tol_near (s.later_close e)

lemma near_seed [Signal.API] :
    Near (𝓝 (seed r p.m n t i)) (seed r p.m n q.t i) :=
  s.at_t.map_nhds (s.plan.seed_match.cont n s.duo.ia).continuousAt

lemma near_h [Signal.API] {d : ℝ} (he : Near (𝓝 d) ε) :
    Near (𝓝 (d * seed r p.m n t i)) q.h :=
  near_close (he.mul s.near_seed) s.tol_near
    (s.valid.mono fun h => h.h)

end Stage

/-! ## The split sibling case -/

private lemma split_sibling {x y a : Hy Node} {ε : Hy ℝ} (he : Near (𝓝 0) ε)
    (hp : Ev (0 < ε)) (hx : Ev (dist x a ≤ ε^3)) (hy : Ev (dist y (a.shift (ε^2)) ≤ ε^3)) :
    Ev (x.time < y.time) ∧
    Near (𝓝 (tx 1 (0 : V 3))) ((y.time-x.time)⁻¹ • (y.event-x.event)) := by
  have hz : Near (𝓝 (tx 1 (0 : V 3))) ((ε^2)⁻¹ • (y.event-x.event)) := by
    have he2 : Near (𝓝 0) (ε+ε) := by
      simpa only [zero_add] using he.add he
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ he2.tendsto
    filter_upwards [hp, hx, hy] with _ hp hx hy
    have dx : dist x.event a.event ≤ ε^3 := (le_max_left ..).trans hx
    have dy : dist y.event (a.event + tx (ε^2) 0) ≤ ε^3 := (le_max_left ..).trans hy
    have eq : tx 1 (0 : V 3) =
        (ε^2)⁻¹ • ((a.event + tx (ε^2) 0) - a.event) := by
      rw [add_sub_cancel_left, ← tx_smul, inv_mul_cancel₀ (by positivity), smul_zero]
    rw [eq, dist_smul₀, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [inv_mul_le_iff₀ (by positivity), mul_add, ← pow_succ]
    exact (dist_sub_sub_le _ _ _ _).trans (add_le_add dy dx)
  have ht : Near (𝓝 1) ((ε^2)⁻¹ * (y.time-x.time)) := by
    have h0 := hz.apply 0
    rw [tx_zero] at h0
    exact h0
  constructor
  · filter_upwards [hp, ht.ev_pos zero_lt_one] with _ hp ht
    exact sub_pos.mp (pos_of_mul_pos_right ht (by positivity))
  · have hw := (ht.inv one_ne_zero).smul hz
    rw [inv_one, one_smul] at hw
    exact hw.congr (by
      filter_upwards [hp] with _ hp
      rw [smul_smul, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one])

/-! ## Designated links -/

structure Contact (r : Background) (p : Plan) (n : ℕ) (i j : UnitID) (e : ℕ) : Prop where
  reg : Regular
  plan : p.OK r
  duo : Duo r n i j
  eq : i.toTag.succ = (later r n j e).toTag

namespace Contact

variable {e : ℕ} (c : Contact r p n i j e)
include c

lemma twin : i.succ.Twin (later r n j e) :=
  ⟨c.duo.same.symm, c.eq⟩

lemma node_eq (t : unitInterval) :
    p.m.node n t (later r n j e) = p.m.node n t i.succ :=
  (c.plan.mark.node_single n t (show i.succ.Active n from c.duo.ia) c.twin).symm

lemma inside (t : unitInterval) :
    p.m.time n t i < (p.m.node n t i.succ).time ∧
    enter (r.road.raw n t) i.origin (p.m.node n t i) < p.m.time n t i ∧
    enter (r.road.raw n t) i.origin (p.m.node n t i.succ) < p.m.time n t i := by
  have hi := c.duo.ia
  have hs : i.succ.Active n := hi
  exact c.reg.hit (c.plan.road.course n t) (c.plan.mark.node _ _ hi)
    (c.plan.mark.node _ _ hs) (c.plan.mark.earlier _ _ hi hs rfl i.toTag.lt_succ)
    (c.plan.mark.hit _ _ hi)

lemma short (t : unitInterval) : p.m.time n t i ≤ Cyl.shift (i.slot + 2) := by
  have hu := (c.plan.mark.slot n t (show i.succ.Active n from c.duo.ia)).2
  rw [UnitID.succ_toTag, Tag.succ_slot] at hu
  apply (c.inside t).1.le.trans
  unfold Cyl.shift at hu ⊢
  have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  split at hu <;> push_cast at hu ⊢ <;> linarith only [hu, this]

lemma openRay {ε : Hy ℝ} (he : Near (𝓝 0) ε) (t : Hy unitInterval) :
    Ev (OpenRay r p n i j t e ε) := by
  obtain ⟨t₀, ht⟩ := exists_near_of_compactSpace t
  have hi := c.duo.ia
  have hu := ht.map_nhds (c.plan.mark.time_match.cont _ hi).continuousAt
  have drift := drift_mono (c.plan.drift n ht) (c.plan.five n)
  have cg := c.plan.road.course n t₀
  have hx := (c.reg.stable cg (c.plan.mark.node _ _ hi) drift
    (c.plan.node_near hi ht he)).1
  have hb := c.plan.node_near (show (later r n j e).Active n from c.duo.ja) ht he
  rw [c.node_eq] at hb
  have hy := (c.reg.stable cg
    (c.plan.mark.node _ _ (show i.succ.Active n from hi)) drift hb).1
  have ineq := (c.inside t₀).2
  exact ((hx.ev_lt hu ineq.1).and
    (hy.ev_lt hu ineq.2)).mono fun h _ => h

end Contact

/-! ## The detuning limit -/

structure Detune (r : Background) (p : Plan) (n : ℕ) (i j : UnitID)
    (q : Hy Query) (ε : Hy ℝ) (t : unitInterval) : Prop
    extends Stage r p n i j q ε (ε^3) t where
  small : Near (𝓝 0) ε
  pos : Ev (0 < ε)

namespace Detune

variable {q : Hy Query} {ε : Hy ℝ} {t : unitInterval}
  (s : Detune r p n i j q ε t)
include s

lemma near_x : Near (𝓝 (p.m.node n t i)) q.x :=
  s.near_src (s.plan.node_near s.duo.ia s.at_t s.small)

lemma near_y : Near (𝓝 (p.m.node n t j)) q.y :=
  s.near_dst (s.plan.node_near s.duo.ja s.at_t s.small)

lemma near_z (e : ℕ) :
    Near (𝓝 (p.m.node n t (later r n j e))) (q.y.shift (lag r n e)) :=
  s.near_later e (s.plan.node_near (i := later r n j e) s.duo.ja s.at_t s.small)

lemma src_safe : SafeNode (r.road.raw n t) i.origin (p.m.node n t i) :=
  s.plan.mark.node n t s.duo.ia

variable [Signal.API]

lemma sibling (e : ℕ) (he : i.Twin (later r n j e)) (hd : later r n j e ≠ i) :
    tap r n i q e ≲ 1 := by
  let u := later r n j e
  have ua : u.Active n := s.duo.ja
  have hs : i.sib ≠ u.sib := fun h => hd (UnitID.eq_of he.2 he.1 h).symm
  have dx : Ev (dist q.x (p.node n q.t ε i) ≤ ε^3) := s.valid.mono fun h => h.x
  by_cases hi : i.sib = false
  · have hu : u.sib := Bool.eq_true_of_not_eq_false (fun h => hs (hi.trans h.symm))
    have dy : Ev (dist (q.y.shift (lag r n e))
        ((p.node n q.t ε i).shift (ε^2)) ≤ ε^3) := by
      filter_upwards [s.later_close e] with _ h
      rwa [← s.plan.node_twin s.duo.ia he hi hu]
    obtain ⟨hlt, hch⟩ := split_sibling s.small s.pos dx dy
    have hy := s.near_z e
    rw [← s.plan.mark.node_single n t s.duo.ia he] at hy
    exact s.hearing.sibling s.src_safe s.near_x hy hlt hch
  · have hi := Bool.eq_true_of_not_eq_false hi
    have hu : u.sib = false := by
      cases eq : u.sib
      · rfl
      · exact (hs (hi.trans eq.symm)).elim
    have ht : u.Twin i := ⟨he.1.symm, he.2.symm⟩
    have dx' : Ev (dist q.x ((p.node n q.t ε u).shift (ε^2)) ≤ ε^3) := by
      filter_upwards [dx] with _ h
      rwa [← s.plan.node_twin ua ht hu hi]
    have hlt := (split_sibling s.small s.pos (s.later_close e) dx').1
    refine .trans (.of_ev_eq ?_) (.const 0)
    exact hlt.mono fun h => Signal.laws.tap_late _ _ _ h

lemma miss (e : ℕ) (hne : i.toTag.succ ≠ (later r n j e).toTag) :
    tap r n i q e ≲ 1 := by
  let u := later r n j e
  have ua : u.Active n := s.duo.ja
  have uo : u.origin = i.origin := s.duo.same
  have safe : SafeNode (r.road.raw n t) i.origin (p.m.node n t u) := by
    rw [← uo]
    exact s.plan.mark.node n t ua
  rcases lt_trichotomy i.toTag u.toTag with h | h | h
  · exact (s.hearing.clean s.src_safe safe s.near_x (s.near_z e)
      (.inl ⟨s.plan.mark.earlier _ _ s.duo.ia ua uo.symm h,
        s.plan.mark.miss _ _ s.duo.ia ua uo.symm h hne⟩)).1
  · by_cases he : u = i
    · refine .trans (.of_ev_eq ?_) (s.hearing.same s.src_safe s.near_x).1
      filter_upwards [s.same e he] with _ hz
      rw [tap, hz]
    · exact s.sibling e ⟨uo.symm, h⟩ he
  · exact (s.hearing.clean s.src_safe safe s.near_x (s.near_z e)
      (.inr (s.plan.mark.earlier _ _ ua s.duo.ia uo h).lt)).1

lemma long {e : Hy ℕ} (he : Near atTop e) : tap r n i q e ≲ cost r n e := by
  have safe : SafeNode (r.road.raw n t) i.origin (p.m.node n t j) := by
    rw [← s.duo.same]
    exact s.plan.mark.node n t s.duo.ja
  exact (s.hearing.long s.src_safe safe s.near_x s.near_y (lag r n e)
    (.of_forall ⟨e, rfl⟩) (lag_long r n he)).1

lemma hit (e : ℕ) (c : Contact r p n i j e)
    (hb : Ev (Bridge r p n i j q e ε)) :
    Near (𝓝 (-Signal.spark (gout i.origin (r.road.raw n t)) (p.m.node n t i)
      (p.m.node n t i.succ) (p.m.time n t i))) (ε^4 * tap r n i q e) := by
  have hi := s.duo.ia
  have hs : i.succ.Active n := hi
  have hy := s.near_z e
  rw [c.node_eq] at hy
  obtain ⟨v, hv, hlim⟩ := s.plan.impact n t hi c.twin
  have ht : Near (𝓝 (p.m.time n t i)) (p.m.time n q.t i) :=
    s.at_t.map_nhds (s.plan.mark.time_match.cont n hi).continuousAt
  have hε : Near (𝓝[>] 0) ε :=
    s.small.within s.pos
  refine s.hearing.hit s.src_safe (s.plan.mark.node _ _ (i := i.succ) hs) s.near_x hy
    (s.plan.mark.earlier _ _ hi hs rfl i.toTag.lt_succ)
    (s.plan.mark.hit _ _ hi) hv ht hε ?_ ?_
  · exact tendsto_const_nhds.congr' (s.valid.mono fun h => (h.one _ (c.short _)).symm)
  -- Relative displacement: the old metric, moved nodes gives the same limit.
  let f : Hy (UnitID → V 4) :=
    fun k => here (r.road.raw n q.t) i.origin (p.node n q.t ε k) (p.m.time n q.t i)
  have hgap : Near (𝓝 v) (ε⁻¹ • (f (later r n j e) - f i)) :=
    hlim.comp (s.at_t.tendsto.prodMk hε.tendsto)
  refine near_close hgap s.small ?_
  filter_upwards [hb, s.pos] with _ hb hp
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_mul_le_iff₀ hp, ← pow_two]
  exact hb c.eq

lemma amplitude :
    Near (𝓝 (seed r p.m n t i)) (ε⁻¹ * q.h) := by
  have he2 : Near (𝓝 0) (ε^2) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using s.small.pow 2
  refine near_close s.near_seed he2 ?_
  filter_upwards [s.valid, s.pos] with _ h hp
  have ha (u : ℝ) : ε⁻¹ * q.h - u = ε⁻¹ * (q.h - ε * u) := by
    rw [mul_sub, ← mul_assoc _ ε, inv_mul_cancel₀ hp.ne', one_mul]
  rw [Real.dist_eq, ha, abs_mul, abs_of_pos (by positivity : 0 < ε⁻¹),
    inv_mul_le_iff₀ hp, ← pow_succ']
  exact h.h

lemma accurate_hit (e : ℕ) (c : Contact r p n i j e)
    (hb : Ev (Bridge r p n i j q e ε)) {prec : ℝ} (hp : 0 < prec) :
    Ev (Accurate r n i j q e prec) := by
  have step0 : Near (𝓝 (step n t (r.D n t) i.cycle)) (step n q.t (r.D n q.t) i.cycle) :=
    s.at_t.map_nhds (s.plan.step_cont n _).continuousAt
  have prod := (s.hit e c hb).tendsto.neg.mul (s.amplitude.tendsto.pow 4)
  rw [neg_neg, s.plan.seed_eq n t s.duo.ia] at prod
  have diff := (prod.sub step0.tendsto).abs
  rw [sub_self, abs_zero] at diff
  filter_upwards [diff.eventually (ge_mem_nhds hp), s.pos] with _ h hp'
  rw [Accurate, ite_eq_left c.eq,
    show tap r n i q e * -(q.h^4) = -(ε^4 * tap r n i q e) * (ε⁻¹ * q.h)^4 by field_simp]
  exact le_trans h (le_mul_of_one_le_right hp.le (s.plan.cost_one n e))

lemma accurate_else {e : Hy ℕ}
    (hne : Ev (i.toTag.succ ≠ (later r n j e).toTag))
    (hb : tap r n i q e ≲ cost r n e) {prec : ℝ} (hp : 0 < prec) :
    Ev (Accurate r n i j q e prec) := by
  obtain ⟨B, _, hb⟩ := hb
  have ha := s.near_h s.small
  rw [zero_mul] at ha
  have hs := (ha.tendsto.pow 4).abs.const_mul B
  rw [zero_pow (by decide), abs_zero, mul_zero] at hs
  filter_upwards [hne, hb, hs.eventually (ge_mem_nhds hp)] with _ hne hb hu
  rw [Accurate, ite_eq_right hne, sub_zero, abs_mul, abs_neg]
  have hc := zero_le_one.trans (s.plan.cost_one n e)
  rw [abs_of_nonneg hc] at hb
  refine (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hu hc

lemma accuracy (reg : Regular) {prec : ℝ} (hp : 0 < prec) :
    Ev (∀ e, Bridge r p n i j q e ε → Accurate r n i j q e prec) := by
  refine ev_lags (fun e => ev_imp.mpr fun hb => ?_) (fun e he => ev_imp.mpr fun _ => ?_)
  · by_cases h : i.toTag.succ = (later r n j e).toTag
    · exact s.accurate_hit e ⟨reg, s.plan, s.duo, h⟩ hb hp
    · have hc : 1 ≲ cost r n e :=
        .of_le (.of_forall zero_le_one) (.of_forall (s.plan.cost_one n e))
      exact s.accurate_else (e := e) (ev_const.mpr h) ((s.miss e h).trans hc) hp
  · refine s.accurate_else ?_ (s.long he) hp
    filter_upwards [he.tendsto.eventually (eventually_gt_atTop 1)] with _ he
    exact fun heq => he.not_ge (s.duo.lag_le heq)

end Detune

/-! ## Choosing detuning sizes -/

/-- Leg tests that must hold at the chosen detuning size. -/
structure Fine (r : Background) (p : Plan) (n : ℕ) (ε prec : ℝ) : Prop where
  clear (t : unitInterval) : Clear n (r.road.raw n t) (p.node n t ε)
  small (i : UnitID) : i.Active n → ∀ t, rad (sp (p.node n t ε i).event) < r.δ n
  openRay (i j : UnitID) : Duo r n i j → ∀ e t, OpenRay r p n i j t e ε
  precise (i j : UnitID) : Duo r n i j → ∀ q, Valid r p n i j q ε (ε^3) →
    ∀ e, Bridge r p n i j q e ε → Accurate r n i j q e prec

private lemma fine_small (h : p.OK r) (n : ℕ) {ε : Hy ℝ} (he : Near (𝓝 0) ε) :
    Ev (∀ i : UnitID, i.Active n → ∀ t, rad (sp (p.node n t ε i).event) < r.δ n) := by
  have hhome : Ev (∀ i ∈ UnitID.roster n (r.road.pitch n),
      ∀ t, rad (sp (p.node n t ε i).event) < r.δ n) := by
    let S := UnitID.roster n (r.road.pitch n)
    refine (eventually_all_finite S.finite_toSet).mpr fun i hi => ev_forall.mpr fun t => ?_
    obtain ⟨t₀, ht⟩ := exists_near_of_compactSpace t
    have ha := (UnitID.mem_roster.mp hi).1
    have hc : Continuous (fun x : Node => rad (sp x.event)) :=
      continuous_rad.comp (continuous_sp.comp continuous_fst)
    exact ((hc.tendsto _).comp (h.node_near ha ht he).tendsto).eventually
      (gt_mem_nhds (h.mark.small _ _ ha))
  filter_upwards [hhome] with _ hu
  intro i hi t
  let j := i.reduce (r.road.pitch n)
  have ha : j.Active n := hi
  rw [← i.shift_reduce (r.road.pitch n), h.node_echo ha, shift_sp]
  exact hu j (UnitID.mem_roster.mpr ⟨ha, i.reduce_home (r.road.schedule.pos n)⟩) t

private lemma fine_open (h : p.OK r) (reg : Regular) (n : ℕ)
    {ε : Hy ℝ} (he : Near (𝓝 0) ε) :
    Ev (∀ i j, Duo r n i j → ∀ e t, OpenRay r p n i j t e ε) := by
  refine ev_duo fun i j d => ev_lags (fun e => ev_forall.mpr fun t => ?_) (fun e he => ?_)
  · by_cases hl : i.toTag.succ = (later r n j e).toTag
    · exact Contact.openRay ⟨reg, h, d, hl⟩ he t
    · exact .of_forall (fun hh => (hl hh).elim)
  · filter_upwards [he.tendsto.eventually (eventually_gt_atTop 1)] with _ he
    exact fun _ hl => (he.not_ge (d.lag_le hl)).elim

theorem fine_small_detuning [Signal.API] (reg : Regular) (h : p.OK r)
    (n : ℕ) {prec : ℝ} (hp : 0 < prec) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Fine r p n ε prec := by
  refine eventually_iff_near.mpr fun ε het => ?_
  obtain ⟨he, hpos⟩ := tendsto_nhdsWithin_iff.mp het.tendsto
  have hex : Ev (∀ i j, Duo r n i j → ∀ q, Valid r p n i j q ε (ε^3) →
      ∀ e, Bridge r p n i j q e ε → Accurate r n i j q e prec) := by
    refine ev_duo fun i j d => ev_forall.mpr fun q => ev_imp.mpr fun hv => ?_
    obtain ⟨t, ht⟩ := exists_near_of_compactSpace q.t
    have he3 := he.pow 3
    rw [zero_pow (by decide)] at he3
    exact Detune.accuracy (t := t) ⟨⟨h, d, hv, he3, ht⟩, he, hpos⟩ reg hp
  filter_upwards [het.tendsto.eventually (h.clear n), fine_small h n he,
    fine_open h reg n he, hex]
  exact fun _ => Fine.mk

end
end

/-!
# A program of nodes and wages with certified kernel estimates

Set the detuning sizes and produce the node and wage paths. This is the PRS IV.C
compactness step after detuning. With sizes fixed positive, we use clearance of the
detuned layout to get uniform aperture and cost. And we obtain the compatibility
condition for precision just by continuity at the designated links.
-/

@[expose] public section
noncomputable section

section

open Filter Ultra Cyl Stab.Port Flight Layout
open scoped Topology ContDiff FastInstances

/-- Successful response to a kernel request. We also bound the base amplitude,
including away from zero when we might pin. -/
structure Answer (r : Background) (n : ℕ) (i j : UnitID) (q : Query)
    (prec R M : ℝ) : Prop where
  precise (e : ℕ) : Accurate r n i j q e prec
  offer (e : ℕ) : Signal.Offer (r.j n) (gout i.origin q.g) q.P q.x
    (q.y.shift (lag r n e)) (decide (j=i ∧ e=0)) q.χ R (M * cost r n e)
  base : |q.h| ≤ M
  anchor : i.cycle = n → q.t = 1 → q.h ≠ 0 ∧ |(q.h^4)⁻¹| ≤ M

/-- A planned path with user-chosen detuning sizes. -/
structure Program where
  p : Plan
  scale : Scale

def Program.node (a : Program) : Cards Node :=
  fun n t => a.p.node n t (a.scale.ε n t)

def Program.wage (a : Program) (r : Background) : Cards ℝ :=
  fun n t i => a.scale.ε n t * seed r a.p.m n t i

/-- Program for laying out actual laser relays, pre-device stage.
Tolerance, aperture and cost uniform on each leg (for all echoes and tapers). -/
structure Program.OK (a : Program) (r : Background) (prec : ℕ → ℝ) : Prop where
  node : Cards.Match a.node r.road.schedule Node.shift
  wage : Cards.Match (a.wage r) r.road.schedule (fun _ => id)
  small (n : ℕ) (t : unitInterval) {i : UnitID} :
    i.Active n → rad (sp (a.node n t i).event) < r.δ n
  clear (n : ℕ) (t : unitInterval) : Clear n (r.road.raw n t) (a.node n t)
  works (n : ℕ) : ∃ tol, 0 < tol ∧ ∃ R, 0 < R ∧ ∃ M, 1 ≤ M ∧
    ∀ i j, Duo r n i j → ∀ q,
      Valid r a.p n i j q (a.scale.ε n q.t) tol → Answer r n i j q (prec n) R M

/-! ## After fixing sizes -/

structure Scene (a : Program) (r : Background) (n : ℕ) (i j : UnitID)
    (q : Hy Query) (tol : Hy ℝ) (t : unitInterval) (prec : ℝ) : Prop
    extends Stage r a.p n i j q (a.scale.ε n q.t) tol t where
  pos : Ev (0 < tol)
  fine (t : unitInterval) : Fine r a.p n (a.scale.ε n t) prec

variable {a : Program} {r : Background} {n : ℕ} {i j : UnitID}
  {q : Hy Query} {tol : Hy ℝ} {t : unitInterval} {prec : ℝ}

namespace Scene

variable (s : Scene a r n i j q tol t prec)
include s

lemma near_scale : Near (𝓝 (a.scale.ε n t)) (a.scale.ε n q.t) :=
  s.at_t.map_nhds (a.scale.cont n).continuousAt

lemma near_node {u : UnitID} (hu : u.Active n) :
    Near (𝓝 (a.node n t u)) (a.node n q.t u) :=
  (s.at_t.prodMk s.near_scale).map_nhds (s.plan.node_cont hu).continuousAt

lemma near_x : Near (𝓝 (a.node n t i)) q.x :=
  s.near_src (s.near_node s.duo.ia)

lemma near_y : Near (𝓝 (a.node n t j)) q.y :=
  s.near_dst (s.near_node s.duo.ja)

lemma near_z (e : ℕ) :
    Near (𝓝 (a.node n t (later r n j e))) (q.y.shift (lag r n e)) :=
  s.near_later e (s.near_node (u := later r n j e) s.duo.ja)

lemma clear : Clear n (r.road.raw n t) (a.node n t) := (s.fine t).clear t

lemma safe_x : SafeNode (r.road.raw n t) i.origin (a.node n t i) :=
  s.clear.node s.duo.ia

lemma safe_y : SafeNode (r.road.raw n t) i.origin (a.node n t j) := by
  rw [← s.duo.same]
  exact s.clear.node s.duo.ja

lemma safe_z (e : ℕ) : SafeNode (r.road.raw n t) i.origin (a.node n t (later r n j e)) := by
  rw [← s.duo.same]
  exact s.clear.node (i := later r n j e) s.duo.ja

lemma bridge_fix (reg : Regular) (e : ℕ) :
    Ev (Bridge r a.p n i j q e (a.scale.ε n q.t)) := by
  by_cases hl : i.toTag.succ = (later r n j e).toTag
  · have cg := s.plan.road.course n t
    have hu : Near (𝓝 (a.p.m.time n t i)) (a.p.m.time n q.t i) :=
      s.at_t.map_nhds (s.plan.mark.time_match.cont _ s.duo.ia).continuousAt
    have d₁ := drift_mono s.drift (s.plan.five n)
    have d₂ := drift_mono (s.plan.drift n s.at_t) (s.plan.five n)
    obtain ⟨hx, hy⟩ := (s.fine t).openRay _ _ s.duo e t hl
    have f₁ := (reg.stable cg s.safe_x d₁ s.near_x).2 hx hu
    have f₂ := (reg.stable cg s.safe_x d₂ (s.near_node s.duo.ia)).2 hx hu
    have g₁ := (reg.stable cg (s.safe_z e) d₁ (s.near_z e)).2 hy hu
    have g₂ := (reg.stable cg (s.safe_z e) d₂ (s.near_node s.duo.ja)).2 hy hu
    have lim := (g₁.sub f₁).dist (g₂.sub f₂)
    rw [dist_self] at lim
    have he := lim.ev_lt (s.near_scale.pow 2)
      (pow_pos (a.scale.pos n t) _)
    exact he.mono fun he _ => he.le
  · exact .of_forall (fun he => (hl he).elim)

lemma accurate (reg : Regular) : Ev (∀ e, Accurate r n i j q e prec) := by
  have hb : Ev (∀ e, Bridge r a.p n i j q e (a.scale.ε n q.t)) := by
    refine ev_lags (s.bridge_fix reg) (fun e he => ?_)
    filter_upwards [he.tendsto.eventually (eventually_gt_atTop 1)] with _ he
    exact fun hl => (he.not_ge (s.duo.lag_le hl)).elim
  have ht := s.tol_near.ev_lt (s.near_scale.pow 3)
    (pow_pos (a.scale.pos n t) _)
  filter_upwards [s.valid, hb, ht] with _ hv hb ht
  intro e
  refine (s.fine q.t).precise _ _ s.duo _ ?_ e (hb e)
  exact {hv with
    approx := hv.approx.mono ht.le, x := hv.x.trans ht.le,
    y := hv.y.trans ht.le, h := hv.h.trans ht.le}

lemma big (C : ℝ) : Ev (C ≤ tol⁻¹) := by
  have ht : Near (𝓝[>] 0) tol := s.tol_near.within s.pos
  exact (tendsto_inv_nhdsGT_zero.comp ht.tendsto).eventually (eventually_ge_atTop C)

lemma big_of_near {x : Hy ℝ} {C : ℝ} (hx : Near (𝓝 C) x) : Ev (x ≤ tol⁻¹) := by
  filter_upwards [hx.tendsto.eventually (ge_mem_nhds (lt_add_one C)), s.big (C+1)]
  exact fun _ => le_trans

variable [Signal.API]

lemma anchor :
    Ev (i.cycle = n → q.t = 1 → q.h ≠ 0 ∧ |(q.h^4)⁻¹| ≤ tol⁻¹) := by
  refine ev_imp.mpr fun hc => ev_imp.mpr fun ht => ?_
  have et : t = 1 :=
    s.at_t.eq_of_const ht
  subst t
  have ha := s.near_h s.near_scale
  have nz := mul_ne_zero (a.scale.pos n 1).ne' (s.plan.seed_top n (ev_const.mp hc))
  exact ev_and.mpr ⟨ha.open isOpen_ne nz,
    s.big_of_near ((ha.pow 4).inv (pow_ne_zero _ nz)).norm⟩

private lemma offer_std (e : ℕ) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
      Ev (Signal.Offer (r.j n) (gout i.origin q.g) q.P q.x (q.y.shift (lag r n e))
        (decide (j=i ∧ e=0)) q.χ R C) := by
  let u := later r n j e
  have ua : u.Active n := s.duo.ja
  have uo : u.origin = i.origin := s.duo.same
  by_cases he : u = i
  · obtain ⟨R, C, hR, hC, h⟩ := (s.hearing.same s.safe_x s.near_x).2
    refine ⟨R, C, hR, hC, ?_⟩
    filter_upwards [h, s.same e he] with _ h hh
    rwa [hh, decide_eq_true (s.duo.self.mp he)]
  · simp only [decide_eq_false (show ¬(j=i ∧ e=0) by rwa [← s.duo.self])]
    refine (s.hearing.clean s.safe_x (s.safe_z e) s.near_x (s.near_z e) ?_).2
    rcases lt_or_gt_of_ne (Ne.symm he) with hi|hi
    · have miss := s.clear.disjoint s.duo.ia ua (Ne.symm he) i.origin
      rw [uo] at miss
      exact .inl ⟨s.clear.earlier s.duo.ia ua uo.symm hi, miss⟩
    · exact .inr (s.clear.earlier ua s.duo.ia uo hi).lt

lemma offer :
    Ev (∀ e, Signal.Offer (r.j n) (gout i.origin q.g) q.P q.x
      (q.y.shift (lag r n e)) (decide (j=i ∧ e=0)) q.χ tol (tol⁻¹ * cost r n e)) := by
  refine ev_lags (fun e => ?_) (fun e he => ?_)
  · obtain ⟨R, C, hR, hC, h⟩ := s.offer_std e
    filter_upwards [h, s.tol_near.tendsto.eventually (ge_mem_nhds hR), s.big C]
      with _ h hR hb
    exact Signal.Kit.Offer.mono h hR
      (hb.trans (le_mul_of_one_le_right (hC.le.trans hb) (s.plan.cost_one n e)))
  · obtain ⟨R, C, hR, _, h⟩ := (s.hearing.long s.safe_x s.safe_y s.near_x s.near_y (lag r n e)
      (.of_forall ⟨e, rfl⟩) (lag_long r n he)).2
    filter_upwards [h, s.tol_near.tendsto.eventually (ge_mem_nhds hR), s.big C,
      he.tendsto.eventually (eventually_gt_atTop 0)] with _ h hR hb he
    have hn : ¬(j=i ∧ e=0) := mt And.right he.ne'
    rw [decide_eq_false hn, mul_comm]
    exact Signal.Kit.Offer.mono h hR
      (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)

lemma answer (reg : Regular) : Ev (Answer r n i j q prec tol tol⁻¹) := by
  have hb : Ev (|q.h| ≤ tol⁻¹) :=
    s.big_of_near (s.near_h s.near_scale).norm
  filter_upwards [s.accurate reg, s.offer, hb, s.anchor]
  exact fun _ => Answer.mk

end Scene

variable [Signal.API]

/-- End of detuning and kernel choice. -/
theorem exists_program (reg : Regular) (hr : r.OK) (hs : Stencil r.road)
    {prec : ℕ → ℝ} (hp : ∀ n, 0 < prec n) :
    ∃ a : Program, a.OK r prec := by
  obtain ⟨p, h⟩ := exists_plan hr hs
  obtain ⟨s, hs⟩ := exists_scale (P := fun n ε => Fine r p n ε (prec n))
    (fun n => fine_small_detuning reg h n (hp n))
  let a : Program := ⟨p, s⟩
  refine ⟨a, ?_, ?_, fun n t _ hi => (hs n t).small _ hi t,
    fun n t => (hs n t).clear t, fun n => ?_⟩
  · exact {
      cont := fun n _ hi => (h.node_cont hi).comp (continuous_id.prodMk (s.cont n))
      join := by
        intro n i hi
        change p.node n 1 (s.ε n 1) i = p.node (n+1) 0 (s.ε (n+1) 0) i
        rw [h.node_join hi, s.join]
      echo := fun _ _ _ hi _ => h.node_echo hi _ _ _
    }
  · exact {
      cont := fun n _ hi => (s.cont n).mul (h.seed_match.cont n hi)
      join := fun n _ hi => congrArg₂ (· * ·) (s.join n) (h.seed_match.join n hi)
      echo := fun _ _ _ hi _ => congrArg (_ * ·) (h.seed_match.echo _ _ hi _)
    }
  · have he : ∀ᶠ tol in 𝓝[>] (0 : ℝ), ∀ i j, Duo r n i j → ∀ q,
        Valid r p n i j q (s.ε n q.t) tol → Answer r n i j q (prec n) tol tol⁻¹ := by
      refine eventually_iff_near.mpr fun tol ht => ev_duo fun i j d =>
        ev_forall.mpr fun q => ev_imp.mpr fun hv => ?_
      obtain ⟨t, he⟩ := exists_near_of_compactSpace q.t
      obtain ⟨ht0, hpos⟩ := tendsto_nhdsWithin_iff.mp ht.tendsto
      have scene : Scene a r n i j q tol t (prec n) :=
        ⟨⟨h, d, hv, ht0, he⟩, hpos, hs n⟩
      exact scene.answer reg
    have ht : ∀ᶠ tol in 𝓝[>] (0 : ℝ), tol ∈ Set.Ioc (0 : ℝ) 1 :=
      Ioc_mem_nhdsGT zero_lt_one
    obtain ⟨tol, ⟨h0, h1⟩, hw⟩ := (ht.and he).exists
    exact ⟨tol, h0, tol, h0, tol⁻¹, (one_le_inv₀ h0).mpr h1, hw⟩

end

/-!
# Erect the relay

Use the detuning program to realize finite tests at physical sites with two-color
amplitudes. Each color scales sending strength quartically. This split lets the tests
survive insertion of a second sibling system, potentially not even covering all cycles.
-/

open Cyl Layout Stab.Port Stab.Port.Control Replay Filter
open scoped Topology ContDiff FastInstances

/-! ## Fade budgets -/

def Background.Fades (r : Background) : Prop :=
  ∀ n (s : Site) (i : UnitID) (t : ℝ),
    jnorm (Signal.loss (r.j n)) (Circuit.fade s i) t ≤ r.fade n

/-- Site admissibility under tolerance and device cap. -/
structure Here (r : Background) (a : Program) (n : ℕ) (t : unitInterval)
    (tol cap : ℝ) (s : Site) (P : Bool → Signal.Forecast) : Prop where
  reg : s.Regular
  pitch : s.ticks = r.road.pitch n
  height (b : Bool) : s.height b ≤ n+1
  air (b : Bool) : Signal.Air (r.j n) (Signal.loss (r.j n)) (r.M n) (r.speed n)
    (gout b s.g) (P b)
  approx : CdBall (r.k+n) (s.g - r.road.raw n t) tol
  posn (i : UnitID) : s.has i → dist (s.node i) (a.node n t i) ≤ tol
  wager (i : UnitID) : s.has i → |s.amplitude i - a.wage r n t i| ≤ tol
  waits (i : UnitID) : s.has i → 10 ≤ s.wait i
  width (i : UnitID) : s.has i → s.width i ∈ Set.Ioc 0 cap

/-- Program laying out all leg warranties. -/
structure Run (r : Background) (a : Program) : Prop where
  node : Cards.Match a.node r.road.schedule Node.shift
  wage : Cards.Match (a.wage r) r.road.schedule (fun _ => id)
  small (n : ℕ) (t : unitInterval) {i : UnitID} :
    i.Active n → rad (sp (a.node n t i).event) < r.δ n
  clear (n : ℕ) (t : unitInterval) : Flight.Clear n (r.road.raw n t) (a.node n t)
  leg (n : ℕ) : ∃ tol, 0 < tol ∧ ∃ cap, 0 < cap ∧ ∃ C, ∀ t s P,
    Here r a n t tol cap s P → Tested n t (r.j n) (r.D n t) C s P

variable {r : Background} {a : Program} {n : ℕ} {t : unitInterval} {tol cap : ℝ}
  {s : Site} {P : Bool → Signal.Forecast} {side : Bool} {i j : UnitID}

def aim (t : unitInterval) (s : Site) (P : Bool → Signal.Forecast)
    (side : Bool) (i j : UnitID) : Query :=
  ⟨t, s.node i, s.node j, s.amplitude i, s.g, P side, fade s i⟩

theorem Here.active (h : Here r a n t tol cap s P) (hi : s.has i) : i.Active n :=
  Nat.lt_succ_iff.mp (lt_of_lt_of_le hi (h.height _))

theorem Here.duo (h : Here r a n t tol cap s P)
    (hi : i ∈ s.fund side) (hj : j ∈ s.fund side) : Duo r n i j := by
  obtain ⟨hi, hi', ei⟩ := Site.mem_fund.mp hi
  obtain ⟨hj, hj', ej⟩ := Site.mem_fund.mp hj
  rw [h.pitch] at hi' hj'
  exact ⟨h.active hi, h.active hj, hi', hj', ej.symm.trans ei⟩

theorem Here.valid (h : Here r a n t tol cap s P) (hf : r.Fades)
    (hi : i ∈ s.fund side) (hj : j ∈ s.fund side) :
    Valid r a.p n i j (aim t s P side i j) (a.scale.ε n t) tol := by
  obtain ⟨ha, _, rfl⟩ := Site.mem_fund.mp hi
  refine ⟨?_, h.reg.cd_g, h.approx, h.air _, (veil_cd _).pow 2, hf n s i, ?_,
    h.posn _ ha, h.posn _ (Site.mem_fund.mp hj).1, congrArg s.node, h.wager _ ha⟩
  · rw [← h.pitch]; exact h.reg.echo_g
  · intro u hu
    have hl : shift (i.slot + 2) ≤ shift (i.slot + s.wait i) := by
      apply mul_le_mul_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
      exact_mod_cast (show i.slot + 2 ≤ i.slot + (s.wait i : ℤ) by have := h.waits _ ha; omega)
    change fade s i _ = _
    rw [fade, veil_one (hu.trans hl), one_pow]

variable {d : Bool → ℝ} {border : Bool} {z : ℂ}

/-- Echo growth fits inside the twist with an extra factor back. -/
theorem Here.cost (h : Here r a n t tol cap s P) (hr : r.OK)
    (hb : Test n s.ticks t (r.D n t) s.height d border z) (e : ℕ) :
    cost r n e ≤ (‖z‖/2)^e := by
  let u := r.speed n * s.period
  have hl : 1 ≤ u := one_le_mul_of_one_le_of_one_le (hr.speed n) h.reg.one_le_period
  have hz : Real.exp u * 2 ≤ ‖z‖ := calc
    _ ≤ Real.exp u * Real.exp u :=
      mul_le_mul_of_nonneg_left (by linarith only [hl, Real.add_one_le_exp u]) (Real.exp_pos _).le
    _ ≤ Real.exp (100 * r.speed n * s.period) := by
      rw [← Real.exp_add, mul_assoc]
      exact Real.exp_le_exp.mpr (by change u + u ≤ 100 * u; linarith only [hl])
    _ ≤ _ := hb.period_lower h.reg.ticks (hr.speed _) (hr.large ..)
  rw [Lay.cost, lag, shift_mul, ← h.pitch, Int.cast_natCast, mul_left_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le ((le_div_iff₀ (by norm_num)).mpr hz) _

def tune (r : Background) (n : ℕ) (t : unitInterval) (s : Site)
    (d : Bool → ℝ) (side border : Bool) (z : ℂ) : Tuner n (r.road.pitch n) :=
  ⟨t, r.D n t, z, s.height, d, side, border⟩

variable {R M prec : ℝ}

/-- One kernel makes the grade. -/
theorem Here.kernel (h : Here r a n t tol cap s P) (hr : r.OK)
    (hp : 0 < prec) (hM : 1 ≤ M)
    (ha : Answer r n i j (aim t s P side i j) prec R M)
    (hi : i ∈ s.fund side) (hj : j ∈ s.fund side)
    (hb : Test n s.ticks t (r.D n t) s.height d border z) (e : ℕ) :
    ∃ K, Signal.Sends (s.way.met side) (P side) (s.node i)
        (s.node (j.shift (e * s.ticks))) (decide (j = i ∧ e = 0)) (fade s i) R K ∧
      Tune.Grade (tune r n t s d side border z) (r.j n) prec M j i e
        (-(s.power d i ^ 4)) K := by
  obtain ⟨_, _, rfl⟩ := Site.mem_fund.mp hi
  obtain ⟨K, hs, hd, hc⟩ := ha.offer e
  have hc' (x) : jnorm (r.j n) K x ≤ M * (‖z‖/2)^e :=
    (hc x).trans (mul_le_mul_of_nonneg_left (h.cost hr hb e) (zero_le_one.trans hM))
  refine ⟨K, ?_, hs.smooth, (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport K) hs.supp, ?_, hc'⟩
  · rw [h.reg.node j (Site.mem_fund.mp hj).1, h.pitch]
    exact hs
  · let nominal :=
      if i.toTag.succ = (later r n j e).toTag then step n t (r.D n t) i.cycle else 0
    have he : (tune r n t s d i.origin border z).edge j i e = nominal * d i.sib ^ 4 := by
      simp only [Tuner.edge, Tuner.port, tune, nominal]
      rw [ite_mul, zero_mul]
      rfl
    have harm : |Signal.DD K * -(s.amplitude i ^ 4) - nominal| ≤ prec * (‖z‖/2)^e := by
      rw [hd]
      exact (ha.precise e).trans (mul_le_mul_of_nonneg_left (h.cost hr hb e) hp.le)
    rw [he, Site.power, mul_pow, mul_comm (d i.sib ^ 4), ← neg_mul, ← mul_assoc, ← sub_mul,
      abs_mul, abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (hb.split.abs _)))
      |>.trans harm

/-- Device placement at a test fits the calibration setup. -/
theorem Here.setup (h : Here r a n t tol cap s P) (hr : r.OK) (side : Bool)
    (hp : 0 < prec) (hM : 1 ≤ M)
    (ha : ∀ i ∈ s.fund side, ∀ j ∈ s.fund side, Answer r n i j (aim t s P side i j) prec R M)
    (hb : Test n s.ticks t (r.D n t) s.height d border z)
    {wh : ℝ} (hw : cap ≤ wh) (hw₁ : wh ≤ 1) (hR : cap < R) :
    ∃ k, Sends (P side) s side R k ∧
      ∀ l : Supply, l.Good →
        Tune.Setup (tune r n t s d side border z) (r.j n) prec M wh
          (install l s n d side border) k := by
  have he (j i : UnitID) (e : ℕ) (hj : j ∈ s.fund side) (hi : i ∈ s.fund side) :=
    h.kernel hr hp hM (ha i hi j hj) hi hj hb e
  choose! k hk using he
  refine ⟨k, ⟨fun i hi x hx => ?_, fun j i e hj hi => (hk j i e hj hi).1⟩, fun l hl => ?_⟩
  · rw [mem_ball_zero_iff, Prod.norm_def]
    exact lt_of_le_of_lt (max_le (show ‖x.1‖ ≤ s.width i from hx.1) hx.2)
      (lt_of_le_of_lt (h.width _ (Site.mem_fund.mp hi).1).2 hR)
  let f := tune r n t s d side border z
  have hp' : f.Pass := by
    rw [h.pitch] at hb
    exact ⟨h.pitch ▸ h.reg.ticks, hr.ten n t, h.height, hb⟩
  have roster : s.fund side = f.active := by
    ext i
    rw [Site.mem_fund, Tuner.mem_active, h.pitch]
    exact ⟨fun hh => ⟨⟨h.active hh.1, hh.2.1⟩, hh.2.2.symm, hh.1⟩,
      fun hh => ⟨hh.2.2, hh.1.2, hh.2.1.symm⟩⟩
  have wide (i : UnitID) (hi : i ∈ s.fund side) : s.width i ∈ Set.Ioc 0 wh :=
    Set.Ioc_subset_Ioc le_rfl hw (h.width _ (Site.mem_fund.mp hi).1)
  refine ⟨hp', roster, rfl, ?_, ?_, wide, hl.clock,
    fun i hi => hl.spec _ (wide _ hi).1 ((wide _ hi).2.trans hw₁),
    fun j _ hj hi e => (hk j _ e hj hi).2⟩
  · intro i hpin
    change f.pin = some i at hpin
    have hm := hp'.pin hpin
    rw [← roster] at hm
    unfold Tuner.pin at hpin
    split at hpin
    · next hb' =>
      obtain rfl := Option.some.inj hpin
      obtain ⟨hd, ht⟩ := hp'.solo hb'
      have he : d f.root.sib = 1 := hd.1
      have hn : s.amplitude f.root ≠ 0 ∧ |(s.amplitude f.root ^ 4)⁻¹| ≤ M :=
        (ha _ hm _ hm).anchor rfl ht
      simp only [Cabinet.gain, install, Site.power, he, one_mul, inv_neg, abs_neg]
      exact ⟨neg_ne_zero.mpr (pow_ne_zero _ hn.1), hn.2⟩
    · contradiction
  · intro i hi
    rw [install]
    change |d i.sib * s.amplitude i| ≤ M
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb.split.abs _)).trans (ha _ hi _ hi).base

/-- Relay synthesis on all legs. First choose precision budgets for the
finite tests, then place and detune all relay cycles. For any ensuing
leg with its uniform tolerances and kernel costs, choose widths small
enough for the smooth wiring to realize those tests. -/
theorem run [Loop.API] [Signal.API] (reg : Regular) (hr : r.OK)
    (stencil : Stencil r.road) (hf : r.Fades) : ∃ a, Run r a := by
  choose H hH using fun n => isCompact_univ.bddAbove_image (hr.cont n).continuousOn
  choose prec hp hw using fun n => Tune.criterion n (r.road.pitch n) (H n)
  obtain ⟨plan, hplan⟩ := exists_program reg hr stencil hp
  refine ⟨plan, hplan.node, hplan.wage, hplan.small, hplan.clear, fun n => ?_⟩
  obtain ⟨tol, htol, R, hR, M, hM, ha⟩ := hplan.works n
  obtain ⟨wh, hw, C, _, hc⟩ := hw n M hM
  refine ⟨tol, htol, min (R/2) wh, lt_min (by positivity) hw.1, C,
    fun t s P h d side border z hb => ?_⟩
  obtain ⟨k, hs, hl⟩ := h.setup hr side (hp n) hM (fun i hi j hj =>
      ha _ _ (h.duo hi hj) _ (h.valid hf hi hj))
    hb (min_le_right ..) hw.2 (lt_of_le_of_lt (min_le_left ..) (half_lt_self hR))
  refine ⟨_, k, hs, fun l hg N hN => ?_⟩
  rw [h.pitch]
  exact hc _ _ _ _ (hl l hg) (hH n ⟨t, Set.mem_univ _, rfl⟩) (hr.high _) N hN

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit.Lay
