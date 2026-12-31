module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Boost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Compass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-! # Estimates for TT traces

These lemmas are used in D9 of F (comparison in a chamber). In particular we
want to retain a secular TT *field*, instead of solving from a TT launch.
Its value is recovered stably from the TT equation and a trace.

In a window, if both the complementary-block and TT responses to the
density are small, so is the resulting field — provided it meets a
TT trace condition. Instead of explicitly placing the trace on an
initial hypersurface we can give it via $y-C y$, as here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Raw Axis

variable [Zoom]

omit [Zoom] in
/-- Iterating an improvement estimate to its cap. -/
lemma absorb {P : ℝ → Prop} {ε cap : ℝ} (mono : Antitone P) (εpos : 0 < ε)
    (start : ∃ p, P p) (step : ∀ p, P p → p + ε ≤ cap → P (p + ε)) : P cap := by
  suffices ∀ n : ℕ, P (cap - n * ε) → P cap by
    obtain ⟨q, h⟩ := start
    obtain ⟨n, hn⟩ := exists_nat_gt ((cap - q) / ε)
    exact this n (mono (by linarith only [(div_lt_iff₀ εpos).mp hn]) h)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have idn : cap - n.succ * ε + ε = cap - n * ε := by rw [Nat.cast_succ]; ring
    exact fun h => ih (idn ▸ step _ h (by rw [idn]; exact sub_le_self _ (by positivity)))

namespace Pivot
variable {w : Window} {D : Set K4} {Λ : KC} {g : MF} {c p : ℝ}

variable [Booster] [SW.Theory]

section
variable [GenericTheory] [IntegrationTheory]

/-- Low-level estimate used to recover TT values from the linearised residual
and trace mismatch.

* Density readings and trace mismatch assume price `p`.
* Trace datum is supplied via $y-Cy$.
* $t$ is minus the response to density.
-/
theorem local_bill {y cy t : MF} (wg : w.Good)
    (bounds : w.Bounds c) (hd : D ⊆ w.S) (wide : w.Wide D) (closed : w.Closed D)
    (hg : Regular g) (fit : w.Fits Λ g)
    {r : ℝ} (width : UniformZ r y) (sym : ∀ x, (y x).IsSymm)
    (soft : w.SoftM y) (slice : w.Sliced y) (base : ∃ q, Price q y)
    (f_lifts : Lifts (L Λ g y))
    (tracks : ∀ q, w.Weight D q y → w.Tracks D q y)
    (hcy : w.Answers y 0 cy) (ht : w.Answers 0 (L Λ g y) t)
    (ha : w.Answers y (L Λ g y) (cy + t))
    (taper : ∀ z ∈ D, w.taper z = 1)
    (principal : PriceOn D p (w.principal (L Λ g y)))
    (tt : w.secular = true → PriceOn D p (w.make (L Λ g y)))
    (trace : w.secular = true → PriceOn D p (w.Y (y - cy))) :
    PriceOn D (p - 200 * c) (fun z => y (w.chart z)) := by
  have hc : w.rate + w.slack ≤ c := wg.speed_ge.trans bounds.speed
  have hrest {f a} (hf : w.Answers y f a) (z) (hz : z ∈ D) :
      w.rest (y - a) z = w.principal f z := by
    rw [w.lin_rest.map_sub, Pi.sub_apply]
    rw [wg.answers_rest_of_slice hf (hd hz) (slice z (hd hz)),
        taper z hz, one_smul, sub_sub_cancel]
  have trace' : PriceOn D p (w.Y (y - cy)) := by
    by_cases hs : w.secular
    · exact trace hs
    intro z hz
    have h := hrest hcy z hz
    rw [Window.rest, ite_eq_right hs, w.lin_principal.map_zero] at h
    rw [h]; exact .zero
  rw [Window.slack] at hc
  have free : 0 ≤ 100 * c - 6 * w.fee := by
    linarith only [hc, wg.rate, wg.fee]
  have error : w.Weight D (p - 100 * c) (y - (cy + t)) := by
    constructor
    · rw [← sub_sub, w.lin_Y.map_sub]
      exact (trace'.mono (by linarith only [free, wg.fee])).sub
        ((wg.unweighted hd closed ht f_lifts principal tt).mono (by linarith only [free]))
    · intro _ z hz
      rw [hrest ha z hz, Window.premium]
      exact (principal z hz).mono (by linarith only [hc, wg.rate, wg.fee])
  rw [show p - 200 * c = (p - 100 * c) - 100 * c by ring]
  apply Booster.weight_out wg bounds hd
  apply absorb (P := fun q => w.Weight D q y) (fun _ _ l W => W.mono l) wg.fee
  · obtain ⟨q, hq⟩ := base
    exact ⟨q - 100 * c, Booster.weight_in wg bounds hd
      (by rw [sub_add_cancel]; exact fun z _ => hq _)⟩
  · intro q W hq
    simpa only [sub_add_cancel] using (error.mono hq).add (Booster.contract wg hg fit hd
      wide closed ha f_lifts width sym soft slice W (tracks _ W))

end

theorem trace_clear {y cy : MF} {z : K4} (gw : w.Good) (hz : z ∈ w.S)
    (taper : w.taper z = 1)
    (near : w.secular = true → ∀ r, w.rail z = some r →
      NearZ r.now {t | w.taper (r.curve t) = 1})
    (hs : w.Sliced y) (hy : w.Answers y 0 cy) :
    w.Clear z (y - cy) where
  taper := taper
  rest := by
    rw [←Booster.principal_eq gw hy hs (sub_add_cancel y cy).symm hz taper,
        w.lin_principal.map_zero, Pi.zero_apply]
  socket hs' rail := by
    rw [Window.label_eq, w.lin_Y.map_sub, Pi.sub_apply, hy.plugged hs' z hz rail, taper]
    rw [Window.plugged, Window.algebraic, w.lin_principal.map_zero, w.lin_make.map_zero,
        Pi.zero_apply, Pi.zero_apply, smul_zero, (w.lin_render z).map_zero,
        Window.slice_eq (hs z hz), sub_zero, sub_zero, one_smul, sub_self, (w.lin_mark z).map_zero]
  along hs' r hr := by
    refine ⟨near hs' r hr, ?_⟩
    have lifts : Lifts (0 : MF) := .const 0
    have h := Booster.derivative gw hy hs lifts (sub_add_cancel y cy).symm hz hs' hr (near hs' r hr)
    rwa [w.lin_make.map_zero, Pi.zero_apply] at h

/-- Rendered TT data at a window point, supplied by the hinge. Only used when secular. -/
def tie (w : Window) (y : MF) (z : K4) : KM :=
  match w.rail z with
  | none => 0
  | some r => w.render z (r.average fun t => w.label y (r.curve t))

omit [Booster] in
/-- Trace at a secular mode depends only on the TT part over the rail's hinge. -/
theorem trace_eq {y cy : MF} {z : K4} (gw : w.Good) (hz : z ∈ w.S)
    (hy : w.Answers y 0 cy)
    (secular : w.secular = true) (taper : w.taper z = 1)
    (hs : SW.Slice (w.v z) (w.Y y z)) :
    w.Y (y - cy) z = tie w y z := by
  have alg : w.algebraic y 0 z = w.Y y z := by
    rw [Window.algebraic, Window.slice_eq hs, w.lin_principal.map_zero, Pi.zero_apply, sub_zero]
  rw [w.lin_Y.map_sub, Pi.sub_apply,tie]
  cases hr : w.rail z with
  | none =>
    rw [hy.plugged secular z hz hr, taper, one_smul, Window.plugged, alg,
      w.lin_make.map_zero, Pi.zero_apply, smul_zero, (w.lin_render z).map_zero, sub_zero, sub_self]
  | some r =>
    rw [gw.answers_along hy hz secular hr, taper, one_smul, alg, w.lin_make.map_zero]
    simp only [Pi.zero_apply, Rail.take, smul_zero, integralZ_zero, add_zero, sub_sub_cancel]

end Pivot

namespace Pivot
variable {w : Window} {y y' : MF} {z : K4}

theorem hinge_domain {D fee} {r : Rail} (g : r.Good fee D z) :
    Set.uIcc r.left r.right ⊆ r.domain :=
  Set.uIcc_subset_uIcc_union_uIcc.trans (Set.union_subset g.left (Set.uIcc_comm r.right r.now ▸ g.right))

theorem tie_congr (h : ∀ r, w.rail z = some r →
    ∀ t ∈ Set.uIcc r.left r.right, w.label y (r.curve t) = w.label y' (r.curve t)) :
    tie w y z = tie w y' z := by
  unfold tie
  cases hr : w.rail z with
  | none => rfl
  | some r =>
    simp only [Rail.average]
    rw [h _ hr _ Set.left_mem_uIcc, h _ hr _ Set.right_mem_uIcc]
    refine congrArg _ (congrArg _ (integralZ_congr' ?_))
    intro t ht
    rw [boxZ_set_k] at ht
    rw [h _ hr t ht]

theorem tie_sub :
    tie w (y-y') z = tie w y z - tie w y' z := by
  unfold tie
  cases hr : w.rail z with
  | none => exact (sub_zero _).symm
  | some r =>
    simp only [Rail.average,w.lin_label.map_sub,Pi.sub_apply,
      smul_sub,integralZ_sub,sub_add_sub_comm,(w.lin_render z).map_sub]

theorem tie_zero : tie w 0 z = 0 := by
  simpa using (tie_sub (w := w) (y := 0) (y' := 0) (z := z))

private def labelAt (w : Window) (z : K4) : KM →ₗ[KC] SW.Lane KC where
  toFun x := w.label (fun _ => x) z
  map_add' _ _ := congrFun (w.lin_label.map_add (fun _ => _) (fun _ => _)) z
  map_smul' _ _ := congrFun (w.lin_label.map_smul _ (fun _ => _)) z

private theorem label_at :
    w.label y z = labelAt w z (y (w.chart z)) := rfl

private theorem label_lifts {y : K → MF} (gw : w.Good)
    (hs : w.secular = true) (hy : Lifts (Function.uncurry y)) :
    LiftsOn (fun p => w.label (y p.1) p.2) (Set.univ ×ˢ w.S) := by
  let L (z) := (labelAt w z).restrictScalars K
  have hz : LiftsOn (fun p => y p.1 (w.chart p.2)) (Set.univ ×ˢ w.S) :=
    hy.comp (LiftsOn.id.fst.pair (gw.chart.lifts.comp LiftsOn.id.snd (fun _ h => h.2)))
      (fun _ _ => Set.mem_univ _)
  let := Fintype.ofFinite (Cart.Index KM)
  have he : LiftsOn
      (fun p => ∑ i, Cart.coord (y p.1 (w.chart p.2)) i • L p.2 (Cart.unit i))
      (Set.univ ×ˢ w.S) := .sum fun i _ =>
    (hz.coord.apply i).smul ((gw.lifts_label hs (.const (Cart.unit i))).comp
      LiftsOn.id.snd (fun _ h => h.2))
  apply he.congr
  intro p _
  simp only [←map_smul, ←map_sum, Cart.sum_coord]
  rfl

private theorem average_coeff [GenericTheory] [IntegrationTheory] {r : Rail} {fee D}
    (g : r.Good fee D z) {f : K → K → SW.Lane KC}
    (hf : LiftsOn (Function.uncurry f) (r.domain ×ˢ Set.univ)) (k : K) :
    r.average (fun t => fourierCoeffZ (f t) k)
      = fourierCoeffZ (fun x => r.average fun t => f t x) k := by
  unfold Rail.average
  rw [fourierCoeffZ_add, fourierCoeffZ_add, ←fourierCoeffZ_smul_k, ←fourierCoeffZ_smul_k]
  refine congrArg _ ?_
  simp only [←fourierCoeffZ_smul_k]
  simp only [fourierCoeffZ_apply]
  rw [integralZ_swap_finite]
  · exact integralZ_congr' fun x _ =>
      (map_integralZ _ _ ((LinearMap.lsmul KC (SW.Lane KC) (waveZ (-k) x)).restrictScalars K)).symm
  simp only [waveZ, pairZ_k, boxZ_set_k]
  exact (((LiftsOn.const _).mul LiftsOn.id.snd).wave.smul (
    (g.slope.comp LiftsOn.id.fst fun _ h => hinge_domain g h.1).smul
      (hf.mono fun _ h => ⟨hinge_domain g h.1, Set.mem_univ _⟩)))

private theorem label_coeff (y : K → MF) (k : K) :
    w.label (fun x => fourierCoeffZ (fun t => y t x) k) z
      = fourierCoeffZ (fun t => w.label (y t) z) k :=
  label_at.trans <| (map_fourierCoeffZ (labelAt w z) (fun t => y t (w.chart z)) k).trans <|
    congrArg (fun f => fourierCoeffZ f k) (funext fun _ => label_at.symm)

theorem tie_lifts [GenericTheory] [IntegrationTheory] {y : K → MF} (gw : w.Good)
    (hs : w.secular = true) (hz : z ∈ w.S)
    (hy : Lifts (Function.uncurry y)) :
    Lifts (fun t => tie w (y t) z) := by
  unfold tie
  cases hr : w.rail z with
  | none => exact .const 0
  | some r =>
    have g := gw.rail hs z hz r hr
    have hl {a} (ha : a ∈ Set.uIcc r.left r.right) :
        Lifts (fun t => w.label (y t) (r.curve a)) :=
      (label_lifts gw hs hy).comp (LiftsOn.id.pair (.const _)) fun _ h =>
        ⟨h, g.maps (hinge_domain g ha)⟩
    have hav : Lifts (fun t => r.average fun a => w.label (y t) (r.curve a)) := by
      refine .add (.add (.smul (.const _) (hl Set.left_mem_uIcc))
        (.smul (.const _) (hl Set.right_mem_uIcc))) (.integralZ_finite ?_)
      rw [boxZ_set_k]
      exact (g.slope.comp LiftsOn.id.snd fun _ h => hinge_domain g h.2).smul <|
        (label_lifts gw hs hy).comp (LiftsOn.id.fst.pair
          (g.curve.comp LiftsOn.id.snd fun _ h => hinge_domain g h.2)) fun _ h =>
            ⟨h.1,g.maps (hinge_domain g h.2)⟩
    exact hav.linear (((w.lin_render z).mk' _).restrictScalars K)

/-- Sky Fourier analysis doesn't disturb the hinge datum. -/
theorem tie_coeff [GenericTheory] [IntegrationTheory]
    {y : K → MF} (gw : w.Good) (hs : w.secular = true) (hz : z ∈ w.S)
    (hy : Lifts (Function.uncurry y)) (k : K) :
    tie w (fun x => fourierCoeffZ (fun t => y t x) k) z
      = fourierCoeffZ (fun t => tie w (y t) z) k := by
  unfold tie
  cases hr : w.rail z with
  | none => exact (fourierCoeffZ_zero k).symm
  | some r =>
    have g := gw.rail hs z hz r hr
    have hc : LiftsOn (fun p => w.label (y p.2) (r.curve p.1)) (r.domain ×ˢ Set.univ) :=
      (label_lifts gw hs hy).comp (LiftsOn.id.snd.pair
        (g.curve.comp LiftsOn.id.fst (fun _ h => h.1))) fun _ h => ⟨h.2, g.maps h.1⟩
    simp only [label_coeff]
    rw [average_coeff g (f := fun b t => w.label (y t) (r.curve b)) hc]
    exact map_fourierCoeffZ ((w.lin_render z).mk' _) _ _

end Pivot

namespace Pivot

/-- Geometry and estimates for recovery in a window. -/
structure View (w : Window) (D : Set K4) (c : ℝ) : Prop where
  good : w.Good
  bounds : w.Bounds c
  subset : D ⊆ w.S
  wide : w.Wide D
  closed : w.Closed D
  taper {z} : z ∈ D → w.taper z = 1

namespace View
variable {w : Window} {D : Set K4} {c p : ℝ}

theorem fee (v : View w D c) : 10^9*w.fee ≤ c :=
  ((le_add_of_nonneg_left v.good.rate).trans v.good.speed_ge).trans v.bounds.speed

variable {i : Type} [Finite i] {m : Plan i} {h : Horn i} {k : Clock i}
variable [Booster] [SW.Theory] [Axis.Theory] [ClockTheory]

/-- In retaining a TT mode we need a linear estimate: recover that
mode's value from density readings and a cheap hinge datum. -/
theorem bill [GenericTheory] [IntegrationTheory] (v : View w D c)
    (cal : m.Calibrated h) (hk : m.Has k) (hw : w ∈ m.windows k)
    {g : MF} (hg : m.Background g) {Λ} (hl : Λ ∈ m.Λ)
    {y : MP i} (hy : m.FineM y) (slice : m.Sliced y) (base : ∃ q, Price q y)
    (tracks : ∀ q, w.Weight D q (Clock.mode y k) → w.Tracks D q (Clock.mode y k))
    (hp : PriceOn D p (w.principal (Clock.mode (lin Λ g y) k)))
    (hm : w.secular = true → PriceOn D p (w.make (Clock.mode (lin Λ g y) k)))
    (ht : w.secular = true → PriceOn D p (tie w (Clock.mode y k))) :
    PriceOn D (p - 200*c) (fun z => Clock.mode y k (w.chart z)) := by
  obtain ⟨r, rwid⟩ := hy.fineM_regular
  have b := hy.fineM_basic
  have s := slice k hk w hw
  have f := Axis.Theory.basic_lin b rwid hg Λ
  have yl := ClockTheory.lifts_mode b.lifts k
  have fl := ClockTheory.lifts_mode f.lifts k
  have yf := b.face k hk
  have ff := f.face k hk
  have cy : w.Answers (Clock.mode y k) 0 (h.C k (Clock.mode y k)) := by
    simpa only [(cal.T_safe.linear k hk.int).map_zero, sub_zero] using
      cal.answers k hk yf yl (.zero) (.const 0) w hw
  have tf := cal.answers k hk .zero (.const 0) ff fl w hw
  rw [(cal.C_safe.linear k hk.int).map_zero, zero_sub] at tf
  have ans := cal.answers k hk yf yl ff fl w hw
  rw [sub_eq_add_neg] at ans
  rw [ClockTheory.mode_lin rwid] at fl hp hm ans tf
  refine local_bill v.good v.bounds v.subset v.wide v.closed ?_ (hg.fits k hk w hw Λ hl)
    (ClockTheory.uniform_mode rwid k) ?_ ?_ s ?_ fl tracks cy tf ans
    (fun _ => v.taper) hp hm ?_
  · exact ⟨hg.regular,hg.symm, fun x n => by simpa [n] using hg.negative x⟩
  · exact Clock.isSymm_mode (cal.sliced_symm b slice) k
  · intro l l'
    simp only [Clock.mode_entry]
    exact (hy l l').soft k hk w hw
  · obtain ⟨q,t⟩ := base
    exact ⟨q, fun x => Clock.price_mode b.lifts (fun _ => t (_,x)) k⟩
  · intro hs z hz
    rw [trace_eq v.good (v.subset hz) cy hs (v.taper hz) (s z (v.subset hz))]
    exact ht hs z hz

end View

namespace View
variable {w : Window} {D : Set K4} {c p : ℝ}
variable {i : Type} [Finite i] {m : Plan i} {h : Horn i} {k : Clock i}
variable [SW.Theory] [ClockTheory]

variable (v : View w D c) (cal : m.Calibrated h)
    (hk : m.Has k) (hw : w ∈ m.windows k)
    {y : MP i} (hy : m.Basic y) (slice : m.Sliced y)
    (sec : w.secular = true)
include v cal hk hw hy slice sec

theorem tie_eq {z : K4} (hz : z ∈ D) :
    tie w (Clock.mode y k) z
      = w.Y (Clock.mode y k - h.C k (Clock.mode y k)) z := by
  refine (trace_eq v.good (v.subset hz) ?_ sec (v.taper hz)
    (slice k hk w hw z (v.subset hz))).symm
  simpa only [(cal.T_safe.linear k hk.int).map_zero, sub_zero] using
    cal.answers k hk (hy.face k hk) (ClockTheory.lifts_mode hy.lifts k) .zero (.const 0) w hw

variable [GenericTheory] [IntegrationTheory]
variable {f : MP i} (hf : m.Basic f) {s : MF}
    (seed : Clock.mode y k = s + (h.C k (Clock.mode y k) - h.T k (Clock.mode f k)))
include hf seed

/-- Tie is computed from the launch, up to a small error from the residual readings. -/
theorem tie_price (hp : PriceOn D p (w.principal (Clock.mode f k)))
    (hm : PriceOn D p (w.make (Clock.mode f k))) :
    PriceOn D (p - c) (tie w (Clock.mode y k) - w.Y s) := by
  have fl := ClockTheory.lifts_mode hf.lifts k
  have ht := cal.answers k hk .zero (.const 0) (hf.face k hk) fl w hw
  rw [(cal.C_safe.linear k hk.int).map_zero] at ht
  have e : Clock.mode y k - h.C k (Clock.mode y k) = s + (0 - h.T k (Clock.mode f k)) :=
    sub_eq_iff_eq_add.mpr (seed.trans (by abel))
  intro z hz
  rw [Pi.sub_apply, v.tie_eq cal hk hw hy slice sec hz, e,
      w.lin_Y.map_add, Pi.add_apply, add_sub_cancel_left]
  exact (v.good.unweighted v.subset v.closed ht fl hp (fun _ => hm) z hz).mono
    (by linarith only [v.fee,v.good.fee])

/-- In particular this applies to a solution released at the fresh TT modes.
We need both the tie and the TT equation itself. -/
theorem release (clear : ∀ z ∈ D, w.Clear z s) :
    ∀ z ∈ D, tie w (Clock.mode y k) z = w.Y s z ∧ w.make (Clock.mode f k) z = 0 := by
  have ha := cal.answers k hk (hy.face k hk) (ClockTheory.lifts_mode hy.lifts k)
    (hf.face k hk) (ClockTheory.lifts_mode hf.lifts k) w hw
  have hp p : PriceOn D p (w.principal (Clock.mode f k)) := by
    intro z hz
    rw [v.good.principal_eq ha (slice k hk w hw) seed (v.subset hz) (v.taper hz), (clear z hz).rest]
    exact .zero
  have hm z (hz : z ∈ D) : w.make (Clock.mode f k) z = 0 := by
    have h' (p) := v.good.price_make_of_pale ha (slice k hk w hw) (ClockTheory.lifts_mode hf.lifts k)
      seed (v.subset hz) sec ((clear z hz).pale (p - 4*w.speed))
    simp only [sub_add_cancel] at h'
    exact (smul_eq_zero.mp (zero_of_price h')).resolve_left
      (inv_ne_zero (v.good.b_ne sec z (v.subset hz)))
  intro z hz
  refine ⟨eq_of_price (fun p => ?_),hm z hz⟩
  simpa only [Pi.sub_apply, add_sub_cancel_right] using
    v.tie_price cal hk hw hy slice sec hf seed (hp (p+c)) (fun x hx => by rw [hm x hx]; exact .zero) z hz

end View

namespace View
variable {w : Window} {D : Set K4} {c p : ℝ} (v : View w D c)
variable [Booster] {z : K4} {f : MF}
include v

theorem readings (hz : z ∈ D) (hf : Price p (f (w.chart z))) :
    Price (p - 100*c) (w.principal f z) ∧
    (w.secular = true → Price (p - 100*c) (w.make f z)) := by
  have s : Window.Site w z := ⟨v.good,v.subset hz⟩
  have h := Booster.price_F v.good v.bounds (Set.singleton_subset_iff.mpr (v.subset hz))
    (p := p - 100*c) (f := f)
    (by rintro _ rfl; rw [sub_add_cancel]; exact hf) z rfl
  exact ⟨(s.price_principal h).mono (by linarith only [s.speed_floor,v.good.rate,v.good.fee]),
    fun sec => (s.price_make sec h).mono (by linarith only [s.speed_floor,v.good.rate,v.good.fee])⟩

end View
end Pivot

/-! ## Steering to high precision

We use arc contraction also for steering. A small-gain self-map taking
lines to arcs has an approximate fixed point to arbitrary precision.
Here is a version for arrays nested as for jet tickets, preserving
an extra invariant along the way (in D9 this is used with a
stronger price farther along the aperture).
-/

namespace Steering

/-- The small Schwarz bound for arcs valued in the ticket space. -/
class Scalable (V : Type) [Prices V] [Sub V] [Arcs V] : Prop where
  bound {a : K → V} {p q : ℝ} {t : K} : Arc a → (∀ s ∈ delta, Price p (a s)) →
    Price q t → t ∈ delta → Price (q+p) (a t - a 0)

instance [ArcTheory] : Scalable KC where
  bound a s p t := by simpa only [smul_shiftZ] using p.smul (a.price_shift s _ t)

instance {I V : Type} [Prices V] [Sub V] [Arcs V] [Scalable V] : Scalable (I → V) where
  bound a s p t i := Scalable.bound (a i) (fun _ h => s _ h i) p t

instance {V W : Type} [Prices V] [Sub V] [Arcs V] [Prices W] [Sub W] [Arcs W]
    [Scalable V] [Scalable W] : Scalable (V × W) where
  bound a s p t :=
    ⟨Scalable.bound a.1 (fun _ h => (s _ h).1) p t,
     Scalable.bound a.2 (fun _ h => (s _ h).2) p t⟩

variable {V : Type} [Prices V]

structure Ready (S : V → Prop) (p : ℝ) (x : V) : Prop where
  shape : S x
  price : Price p x

variable [AddCommGroup V] [Module K V] [Arcs V]

/-- Small gain on the price ball. -/
structure Gain (S : V → Prop) (p ε : ℝ) (f : V → V) : Prop where
  add_sloped {x y} (c : K) : S x → S y → S (x + c • y)
  line {x y} : Ready S p x → Ready S p y → Arc (fun t : K => f (x + t • y))
  maps {x} : Ready S p x → Ready S (p + ε) (f x)

variable {S : V → Prop} {p ε : ℝ} {f : V → V}

omit [Zoom] [AddCommGroup V] [Module K V] [Arcs V] in
theorem Ready.mono {x q} (h : Ready S p x) (le : q ≤ p) : Ready S q x :=
  ⟨h.shape, h.price.mono le⟩

variable [PriceGroup V] [PriceSMul K V] [Scalable V]

theorem Gain.improves {x y q}
    (h : Gain S p ε f) (hx : Ready S p x) (hy : Ready S p y)
    (d : Price q (x-y)) : Price (q+ε) (f x - f y) := by
  rcases le_or_gt q p with lo|hi
  · exact ((h.maps hx).price.sub (h.maps hy).price).mono (by gcongr)
  let t := mon (q-p)
  let z := t⁻¹ • (x-y)
  have ht : ExactPrice (q-p) t := .mon _
  have hz : Ready S p z := by
    have h₀ : S 0 := by simpa using h.add_sloped (-1) hx.shape hx.shape
    have hs : S (x-y) := by simpa [sub_eq_add_neg] using h.add_sloped (-1) hx.shape hy.shape
    exact ⟨zero_add z ▸ h.add_sloped _ h₀ hs, (ht.inv.price.smul d).mono (by linarith only)⟩
  have hprice (u) (hu : u ∈ delta) : Price (p+ε) (f (y + u • z)) :=
    (h.maps ⟨h.add_sloped _ hy.shape hz.shape,
      hy.price.add (by simpa using (mem_delta.mp hu).price.smul hz.price)⟩).price
  have en : y + t • z = x := by
    dsimp only [z]
    rw [smul_inv_smul₀ ht.ne_zero, add_sub_cancel]
  have a := Scalable.bound (h.line hy hz) hprice ht.price
    (mem_delta.mpr (ht.price.high (sub_pos.mpr hi)))
  simp only [zero_smul, add_zero, en] at a
  exact a.mono (by linarith only)

theorem Gain.steer {extra : V → Prop}
    (h : Gain S p ε f) (he : 0 < ε)
    (start : ∃ x, Ready S p x ∧ extra x)
    (step : ∀ x, Ready S p x → extra x → extra (f x))
    (q : ℝ) :
    ∃ x, Ready S p x ∧ extra x ∧ Price q (x - f x) := by
  have H {x} (hx : Ready S p x) : Ready S p (f x) :=
    (h.maps hx).mono (le_add_of_nonneg_right he.le)
  apply absorb (P := fun r => ∃ x, Ready S p x ∧ extra x ∧ Price r (x - f x)) _ he
  · obtain ⟨x, hx, ex⟩ := start
    exact ⟨p, x, hx, ex, hx.price.sub (H hx).price⟩
  · rintro r ⟨x, hx, ex, d⟩ -
    exact ⟨_, H hx, step x hx ex, h.improves hx (H hx) d⟩
  · rintro r s l ⟨x, hx, ex, d⟩
    exact ⟨x, hx, ex, d.mono l⟩

end Steering

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step
