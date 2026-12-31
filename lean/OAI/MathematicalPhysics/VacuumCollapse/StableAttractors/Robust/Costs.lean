module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Pass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Long
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Poly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.JetCost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFixed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Slab
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Estimate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Budget
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Harbor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Realign
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SecondRobustPolyBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportCovariance

/-!
# Stage energy bookkeeping

`eSq` = slice energy; `bulk` = spacetime integral of the norm squared.
The energy estimates pay for final slice energy (and sometimes the bulk
cost of the first jet) in terms of `input`: initial slice energy + bulk
residual cost. On a `Stage`, with outflow.

* `Budget` (system with finite coefficient bounds) puts us under
  elementary `Wave.Energy` estimates; `Invoice` also has stage, barrier.
  Thus for a fixed good periodic system one gets `BaseEnergy`.
* However even polynomial budgets don't suffice to give polynomial
  estimates (an exponential in `Invoice.energy`). That's why we aim
  for `Gain`, a current test for polynomial loss. Saturation makes
  this uniform, reducing both `BaseEnergy` and `Long` to `Gain` targets.
* `change_gain` compares lab and aligned tensor components: a moderate
  matrix-valued multiplier intertwines the equations. Thus we can
  work in the aligned frame for `Gain` targets.
* File Stitch will reduce those targets to some retarded
  estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open StableAttractors.Extensions
open scoped Dominance Source.Config

open Set Aug Wave Wave.Energy MeasureTheory _root_.Filter
open scoped Topology Accelerate

/-! ## Elementary energy -/

theorem univ_cost {ι : Type} [Fintype ι] {s : Stage} {a : LinearEq ι} {r t C : ℝ} :
    CostAt s a r t univ C ↔ Estimate s.slice a r t C := by
  simp only [CostAt, Estimate, Stage.region_eq, mem_univ, implies_true, true_implies]

variable {s : Stage} {ι : Type} [Fintype ι]
variable {K : Scale} {E : Type} [NormedAddCommGroup E]

section

variable {M r t : ℝ} {S : Set (X 4)}

def fee (ι : Type) [Fintype ι] (M : ℝ) :=
  tax (ι → ℝ) * M ^ 10

def feeExp (ι : Type) [Fintype ι] (M d : ℝ) :=
  fee ι M * Real.exp (fee ι M * d)

namespace Budget
variable {a : LinearEq ι} (h : Budget a S M)
include h

theorem est {T : Set (X 4)} {u : X 4 → ι → ℝ} (hrt : r ≤ t)
    (hw : Energy.Window (Icc r t) T) (hs : closure T ⊆ S)
    (hx : Escapes (fun x => (a.wp x).metric) 1 T)
    (hu : COn 2 u (closure T)) :
    Estimates r t T (first u) (fun x => ‖residual a u x‖) (fee ι M) := by
  rw [← uIcc_of_le hrt] at hw
  refine estimate hw (h.reg.mono hs) (.inl ?_) hu (hu.pd 0 le_rfl)
    h.one (h.cost.mono hs) (residual_cts isClosed_closure hu (h.cts.mono hs)).norm
    (fun _ hp => h.error u (hs (subset_closure hp)))
  rcases hrt.eq_or_lt with rfl|hrt
  · intro x _ hnot _ _
    simp [hnot]
  rwa [Real.sign_of_pos (sub_pos.mpr hrt)]

end Budget

theorem space_window (hs : s.Valid) :
    Energy.Window (Icc r t) (spaceTime s.slice (Icc r t)) := by
  rw [spaceTime_slice hs]
  exact Harbor.window hs.closed hs.small

theorem space_closed (hs : s.Valid) :
    closure (spaceTime s.slice (Icc r t)) ⊆ s.slab (Icc r t) :=
  closure_minimal (spaceTime_subset ..) (hs.compact_slab isCompact_Icc).isClosed

theorem space_escapes (hs : s.Valid) {p : X 4 → WP}
    (hb : ∀ x ∈ frontier s.D, Barrier s.D (p x).metric x) :
    Escapes (fun x => (p x).metric) 1 (spaceTime s.slice (Icc r t)) := by
  rw [spaceTime_slice hs]
  exact Harbor.escape fun x _ => hb x

theorem space_cut {I : Set ℝ} (ht : t ∈ I) :
    cut (spaceTime s.slice I) t = interior (s.slice t) := by
  ext y
  simp only [cut, spaceTime, region, mem_preimage, mem_ofPred_eq, X.cons_zero,
    X.tail_cons, ht, true_and]

def sqOn (S : Set (X 4)) (f : X 4 → E) := ∫ x in S, ‖f x‖^2
def bulk (s : Stage) (r t : ℝ) := sqOn (E := E) (spaceTime s.slice (Icc r t))

theorem sqOn_nonneg (S) (f : X 4 → E) : 0 ≤ sqOn S f :=
  integral_nonneg fun _ => sq_nonneg _

theorem bulk_nonneg (s r t) (f : X 4 → E) : 0 ≤ bulk s r t f :=
  sqOn_nonneg ..

structure Invoice (s : Stage) (a : LinearEq ι) (M : ℝ) : Prop extends Budget a s.D M where
  stage : s.Valid
  barrier : ∀ x ∈ frontier s.D, Barrier s.D (a.wp x).metric x

def input (s : Stage) (r t : ℝ) (a : LinearEq ι) (u : X 4 → ι → ℝ) :=
  eSq s.slice r u + bulk s r t (residual a u)

theorem input_nonneg (s r t) (a : LinearEq ι) (u) : 0 ≤ input s r t a u :=
  add_nonneg (eSq_nonneg ..) (bulk_nonneg ..)

namespace Invoice
variable {a : LinearEq ι} {u : X 4 → ι → ℝ} (h : Invoice s a M)
include h

private theorem both (hrt : r ≤ t) (hu : COn 2 u (s.slab (Icc r t))) :
    eSq s.slice t u + bulk s r t (first u) ≤ feeExp ι M (t-r) * input s r t a u ∧
      eSq s.slice t u ≤ fee ι M * (input s r t a u + bulk s r t (first u)) := by
  obtain ⟨he, ht⟩ := h.est hrt (space_window h.stage)
    (fun _ hx => (space_closed h.stage hx).1) (space_escapes h.stage h.barrier)
    (fun _ hx => hu _ (space_closed h.stage hx))
  rw [sliceSq, sliceSq, space_cut (right_mem_Icc.mpr hrt),
    space_cut (left_mem_Icc.mpr hrt)] at he ht
  rw [abs_of_nonneg (sub_nonneg.mpr hrt)] at he
  rw [add_right_comm] at ht
  exact ⟨he, ht⟩

/-- Pay also with bulk energy of the first jet; polynomial cost. -/
theorem trace (hrt : r ≤ t) (hu : COn 2 u (s.slab (Icc r t))) :
    eSq s.slice t u ≤ fee ι M * (input s r t a u + bulk s r t (first u)) :=
  (h.both hrt hu).2

/-- Exponential cost. -/
theorem energy (hrt : r ≤ t) (hu : COn 2 u (s.slab (Icc r t))) {d : ℝ} (hd : t-r ≤ d) :
    eSq s.slice t u + bulk s r t (first u) ≤ feeExp ι M d * input s r t a u := by
  have hf : 0 ≤ fee ι M := mul_nonneg (tax_pos _).le (by positivity)
  apply (h.both hrt hu).1.trans
  refine mul_le_mul_of_nonneg_right ?_ (input_nonneg ..)
  unfold feeExp
  gcongr

theorem costAt (hrt : r ≤ t) {d : ℝ} (hd : t-r ≤ d) :
    CostAt s a r t S (feeExp ι M d) :=
  fun _ hu _ => (le_add_of_nonneg_right (bulk_nonneg ..)).trans (h.energy hrt hu hd)

theorem energy_const (K : Scale) : BaseEnergy K s.L s.slice a := by
  refine ⟨_, (K.const_bd (feeExp ι M s.L)).modt, Ev.all fun r t hrt hlen => ?_⟩
  exact univ_cost.mp (h.costAt hrt (sub_le_iff_le_add'.mpr hlen))

end Invoice
end

theorem period_first [NormedSpace ℝ E] {f : X 4 → E} {c : X 4}
    (h : Function.Periodic f c) :
    Function.Periodic (first f) c := by
  intro x
  funext i
  cases i with
  | none => exact h x
  | some i => simpa only [first_some] using Function.Periodic.pd h i x

/-- A fixed finite budget for a fixed good periodic system on a stage. -/
theorem invoice_const {a : LinearEq ι} (hs : s.Valid)
    (ha : COn 1 a s.D) (hp : Cyl.Periodic a s.L)
    (hg : ∀ x ∈ s.D, (a x).p.Good)
    (hb : ∀ x ∈ frontier s.D, Barrier s.D (a x).p.metric x) :
    ∃ M, Invoice s a M := by
  have hr : Regular a.wp s.D := ⟨fun _ hx => (ha _ hx).fst, hg⟩
  have hw : Cyl.Periodic a.wp s.L := Function.Periodic.comp hp Prod.fst
  refine (ordinary_budget (Ev.all ha.continuousOn) (Ev.all hr) ?_ ?_).imp fun _ h =>
    ⟨Ev.const_iff.mp h, hs, hb⟩
  · intro x hx
    obtain ⟨y, hy, hc⟩ := hs.period_cv hw (fun _ hy => (hr.smooth _ hy).continuousAt) hx
    exact ⟨_, hc, hg y hy⟩
  · intro x hx
    obtain ⟨_, _, h₁⟩ := hs.period_cv hp (fun _ hy => (ha _ hy).continuousAt) hx
    obtain ⟨_, _, h₂⟩ := hs.period_cv (period_first hw)
      (fun _ hy => (first_reg (n := 0) (hr.smooth _ hy)).continuousAt) hx
    exact ⟨h₁.dom, h₂.dom⟩

/-! ## Polynomial loss -/

/-- Bound with polynomial loss. -/
def Loss (K : Scale) (x : ℋ E) (y : ℋ ℝ) : Prop :=
  ∃ c : ℋ ℝ, K.Modt c ∧ Ev (‖x‖ ≤ c * |y|)

namespace Loss
variable {x : ℋ E} {y z : ℋ ℝ}

/-- Work instead with gauges: subpower losses relative to any scale
dominating all powers of K. -/
theorem iff_boost : Loss K x y ↔ ∀ L : Scale, L.Bd 0 K.val → L.g.Dom x y := by
  constructor
  · rintro ⟨c, hc, h⟩ L hL
    dominance only [hc.boost hL, h]
  intro h
  have hr : K.Modt (‖x‖ / |y|) :=
    Scale.modt_iff.mpr fun L hL => by dominance only [h L hL]
  refine ⟨_, hr, ?_⟩
  obtain ⟨L, hL⟩ := larger K
  evt [h L hL 1 zero_lt_one] with he
  by_cases hy : y = 0
  · simpa only [hy, abs_zero, mul_zero] using he
  rw [div_mul_cancel₀ _ (abs_ne_zero.mpr hy)]

theorem boost (h : Loss K x y) : ∀ L : Scale, L.Bd 0 K.val → L.g.Dom x y :=
  iff_boost.mp h

theorem mk {c : ℋ ℝ} (hc : K.Modt c) (h : Ev (‖x‖ ≤ c * y)) :
    Loss K x y :=
  iff_boost.mpr fun _ hl => by dominance only [hc.boost hl, h]

theorem trans (h : Loss K x y) (g : Loss K y z) : Loss K x z :=
  iff_boost.mpr fun L hl => (h.boost L hl).trans (g.boost L hl)

theorem uniform {α : Type} {D : ℋ (Set α)} {f : ℋ (α → E)} {b : ℋ (α → ℝ)}
    (h : ∀ x : ℋ α, Ev (x ∈ D) → Loss K (f x) (b x)) :
    ∃ c : ℋ ℝ, K.Modt c ∧ Ev (1 ≤ c ∧ ∀ x ∈ D, ‖f x‖ ≤ c * |b x|) :=
  moderate_M (P := fun x m => ‖f x‖ ≤ m * |b x|)
    (Ev.all fun _ _ _ hm hx => hx.trans (mul_le_mul_of_nonneg_right hm (abs_nonneg _)))
    h

theorem integral {α : Type} [MeasurableSpace α] {μ : ℋ (Measure α)}
    {D : ℋ (Set α)} {f b : ℋ (α → ℝ)}
    (hd : Ev (MeasurableSet D))
    (hi : Ev (IntegrableOn b D μ))
    (hn : Ev (∀ x ∈ D, 0 ≤ b x))
    (h : ∀ x : ℋ α, Ev (x ∈ D) → Loss K (f x) (b x)) :
    Loss K (∫ x in D, f x ∂μ) (∫ x in D, b x ∂μ) := by
  obtain ⟨c, hc, he⟩ := Loss.uniform (f := f) (b := b) h
  refine Loss.mk hc ?_
  evt [he, hd, hi, hn]
  rw [← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hi.const_mul c)
    ((ae_restrict_mem hd).mono fun x hx => ?_)
  simpa only [abs_of_nonneg (hn x hx)] using he.2 x hx

theorem sqOn {F : Type} [NormedAddCommGroup F]
    {S : ℋ (Set (X 4))} {f : ℋ (X 4 → E)} {b : ℋ (X 4 → F)}
    (hd : Ev (MeasurableSet S))
    (hi : Ev (IntegrableOn (fun x => ‖b x‖^2) S))
    (h : ∀ x : ℋ (X 4), Ev (x ∈ S) → Loss K (f x) ‖b x‖) :
    Loss K (sqOn S f) (sqOn S b) := by
  refine Loss.integral hd hi (Ev.all fun _ _ => sq_nonneg _) (fun x hx => ?_)
  exact iff_boost.mpr fun L hl => ((h x hx).boost L hl).norm.pow 2

theorem eSq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    {t : ℋ ℝ} {u : ℋ (X 4 → E)} {v : ℋ (X 4 → F)}
    (hs : s.Valid) (hv : Ev (COn 2 v (s.slab {t})))
    (h : ∀ x : ℋ (X 4), Ev (x ∈ s.slab {t}) → Loss K (first u x) ‖first v x‖) :
    Loss K (eSq s.slice t u) (eSq s.slice t v) := by
  refine Loss.integral (Ev.all isOpen_interior.measurableSet)
    (hv.mono fun hv => eSq_int hs fun _ hy => hv _ ⟨hy, rfl⟩)
    (Ev.all fun _ _ => sq_nonneg _) fun y hy => ?_
  have hy' : Ev (X.cons t y ∈ s.slab {t}) :=
    hy.mono fun h => ⟨(interior_subset h : y ∈ s.slice t), rfl⟩
  exact iff_boost.mpr fun L hl => ((h _ hy').boost L hl).norm.pow 2

theorem add {x y : ℋ E} {a b : ℋ ℝ} (hx : Loss K x a) (hy : Loss K y b)
    (ha : Ev (0 ≤ a)) (hb : Ev (0 ≤ b)) : Loss K (x+y) (a+b) := by
  exact iff_boost.mpr fun L hl => by dominance only [hx.boost L hl, hy.boost L hl, ha, hb]

theorem congr {x' : ℋ E} {y' : ℋ ℝ} (h : Loss K x y) (hx : Ev (x = x'))
    (hy : Ev (y = y')) : Loss K x' y' := by
  exact iff_boost.mpr fun L hl => ((h.boost L hl).congr hx).congr_right hy

end Loss

theorem loss_le {x y : ℋ ℝ} (h : Ev (0 ≤ x ∧ x ≤ y)) : Loss K x y := by
  obtain ⟨hx, h⟩ := Ev.and_iff.mp h
  exact Loss.iff_boost.mpr fun L _ => by dominance only [hx, h]

theorem Loss.join {x y z a : ℋ ℝ} (h : Loss K x a) (g : Loss K y a)
    (hz : Ev (0 ≤ z ∧ z ≤ x+y)) : Loss K z a :=
  (loss_le hz).trans (Loss.iff_boost.mpr fun L hl => (h.boost L hl).add (g.boost L hl))

/-! ## The test and reductions -/

/-- The test for energy with polynomial loss. The bound can depend
on the field; saturation gives uniformity (`Gain.cost`).

Cf. `CostAt` in Slab (finite stage, also with support condition)
and `Estimate` in Para (main quantity for the base energy estimate). -/
def Gain (K : Scale) (s : Stage) (a : ℋ (LinearEq ι))
    (r t : ℋ ℝ) (S : ℋ (Set (X 4))) : Prop :=
  ∀ u : ℋ (X 4 → ι → ℝ), Ev (COn 2 u (s.slab (Icc r t))) →
    Ev (∀ x ∈ s.slab (Icc r t), u x ≠ 0 → x ∈ S) →
    Loss K (eSq s.slice t u) (input s r t a u)

section

variable {a : ℋ (LinearEq ι)} {r t : ℋ ℝ} {S : ℋ (Set (X 4))}

theorem Gain.cost (h : Gain K s a r t S) :
    ∃ C : ℋ ℝ, K.Modt C ∧ Ev (CostAt s a r t S C) := by
  let D : ℋ (Set (X 4 → ι → ℝ)) := {u | COn 2 u (s.slab (Icc r t)) ∧
    ∀ x ∈ s.slab (Icc r t), u x ≠ 0 → x ∈ S}
  obtain ⟨C, hc, he⟩ := Loss.uniform (D := D) (f := eSq s.slice t) (b := input s r t a)
    (fun u hu => h u (hu.mono And.left) (hu.mono And.right))
  refine ⟨C, hc, ?_⟩
  evt [he]
  intro u hu hs
  have e := (le_abs_self _).trans (he.2 u ⟨hu, hs⟩)
  rwa [abs_of_nonneg (input_nonneg ..)] at e

theorem Gain.mk {C : ℋ ℝ} (hc : K.Modt C) (he : Ev (CostAt s a r t S C)) :
    Gain K s a r t S := by
  intro u hu hs
  refine Loss.mk hc ?_
  evt [he, hu, hs]
  rw [Real.norm_of_nonneg (eSq_nonneg ..)]
  exact he u hu hs

theorem gain_uniform {R : ℋ ℝ} {S : ℋ (ℝ → Set (X 4))}
    (h : ∀ r t : ℋ ℝ, Ev (r ≤ t) → Ev (t ≤ r + R) → Gain K s a r t (S t)) :
    ∃ C : ℋ ℝ, K.Modt C ∧ Ev (1 ≤ C ∧
      ∀ r t, r ≤ t → t ≤ r + R → CostAt s a r t (S t) C) := by
  let D : ℋ (Set (ℝ × ℝ)) := {x | x.1 ≤ x.2 ∧ x.2 ≤ x.1 + R}
  let P : ℋ (ℝ × ℝ → ℝ → Prop) := fun x => CostAt s a x.1 x.2 (S x.2)
  have hm : Ev (∀ x m n, m ≤ n → P x m → P x n) :=
    Ev.all fun _ _ _ hmn he u hu hs => (he u hu hs).trans
      (mul_le_mul_of_nonneg_right hmn (input_nonneg ..))
  obtain ⟨C, hc, he⟩ := moderate_M (D := D) (P := P) hm
    (fun x hx => (h x.1 x.2 (hx.mono And.left) (hx.mono And.right)).cost)
  exact ⟨C, hc, he.mono fun h =>
    ⟨h.1, fun r t h₁ h₂ => h.2 (r, t) ⟨h₁, h₂⟩⟩⟩

theorem gain_energy
    (h : ∀ r t : ℋ ℝ, Ev (r ≤ t) → Ev (t ≤ r+s.L) → Gain K s a r t univ) :
    BaseEnergy K s.L s.slice a := by
  obtain ⟨C, hc, he⟩ := gain_uniform (S := fun _ => univ) h
  exact ⟨C, hc, he.mono fun h r t h₁ h₂ => univ_cost.mp (h.2 r t h₁ h₂)⟩

end

open ER

/-- Active set for `Long`. -/
def tailSet (D : Wedge.Drum) (w t : ℝ) : Set (X 4) :=
  {x | x ∈ D.strip ∧ D.ρ x ≤ w * Wedge.depth D.b t (x 0)}

theorem gain_long {a : ℋ (LinearEq IdS)} {D : Wedge.Drum} {w : ℝ}
    (hs : s.Valid) (ha : Ev (ContinuousOn a s.D)) (hw : 0 < w)
    (h : ∀ (M : ℝ) (r t : ℋ ℝ), Ev (r ≤ t) → Ev (t ≤ r + M * Real.log K.val) →
      Gain K s a r t (tailSet D w t)) :
    Long K D s.slice a := by
  refine ⟨w, hw, fun M => ?_⟩
  obtain ⟨C, hc, he⟩ := gain_uniform (S := tailSet D w) (h M)
  refine ⟨2*|C|, by dominance only [hc], ?_⟩
  evt [he, ha]
  intro r t hrt hl u hu hz ht
  rw [Stage.region_eq] at hu hz ht
  apply (complex_cost (he.2 r t hrt hl) hs ha hrt hu ht).trans
  rw [setIntegral_eq_zero_of_forall_eq_zero, add_zero]
  intro x hx
  simp [hz x (spaceTime_subset _ _ hx)]

/-! ## Change of tensor components

`p.alignedEqn` is in lab tensor components;
`Pinned.eqn p` in aligned tensor components.
An `Adapter` moves trials between these conventions on the same
aligned stage. Forward, multiply by the action of matrix
`jacP` (Jacobian of the alignment); backward use `jacM`.

* First check the intertwining pointwise, using geometric
  covariance: for the Eulerian equation in lab coordinates,
  composing the unknown with the alignment gives `p.alignedEqn`,
  pulling back as tensor instead gives `Pinned.eqn p`.
* Then estimate the loss: in our setting (`PolyBase`) these
  changes are polynomially bounded also for the first jet.
  Hence the equivalence of gain tests.
-/

def act (A : Mat 4) (u : Ten ℝ) :=
  pack (Mat.pull (unpack u) A)

theorem act_zero (A : Mat 4) : act A 0 = 0 := by
  rw [act, ← pullSym_apply, map_zero]

theorem act_act {A B : Mat 4} (he : A.mm B = Mat.one 4) (u) :
    act B (act A u) = u := by
  simp only [act, ← pullSym_apply, ← pullSym_mm, he, pullSym_one]

def mulAct (A : X 4 → Mat 4) (u : TenF) : TenF := fun x => act (A x) (u x)

theorem reg_act {A} {u : TenF} {x} {k : ℕ∞} (ha : CAt k A x) (hu : CAt k u x) :
    CAt k (mulAct A u) x :=
  (hu.unpack.pull ha).pack

variable {c : Source.Config}

/-- Alignment Jacobian. -/
def jacP (p : Play c) := jac p.phi
def jacM (p : Play c) := jac p.psi ∘ p.phi

/-- Enough regularity to relate the two systems. -/
structure Rechart (p : Play c) : Prop where
  solves : p.Solves
  ice : ∀ x ∈ p.D, CAt 1 p.frozen.data (p.phi x)

namespace Rechart
variable [c.Ready] {p : Play c} (h : Rechart p)
include h

private theorem charts : p.Charts 3 :=
  h.solves.charts.lower (by budget c [])

theorem regP (x) : CAt 2 (jacP p) x := jac_reg (h.charts.phi_reg x)

theorem regM (x) : CAt 2 (jacM p) x :=
  (jac_reg (h.charts.psi_reg _)).chain ((h.charts.phi_reg x).lower (by decide))

private theorem chartAt (x) : Ray.ChartAt 2 p.phi x :=
  ⟨h.charts.phi_reg x, .of_forall p.phi_time, (h.charts.phi_det (by decide) x).ne'⟩

theorem det (x) : (jac p.phi x).det ≠ 0 :=
  (h.chartAt x).det

theorem mp (x) : (jacM p x).mm (jacP p x) = Mat.one 4 :=
  jac_left_inv ((h.charts.psi_reg _).diff (by decide)) ((h.chartAt x).reg.diff (by decide))
    (.of_forall h.charts.psi_phi)

theorem pm (x) : (jacP p x).mm (jacM p x) = Mat.one 4 :=
  Mat.mm_eq_one_swap (h.mp x)

variable {x : X 4} (hx : x ∈ p.D)
include hx

private theorem met : CAt 2 p.g (p.phi x) :=
  (h.solves.reg.g _ ⟨x, ⟨hx, trivial⟩, rfl⟩).lower (by budget c [])

omit [c.Ready] in
theorem labTime : Temporal (p.tensor (p.phi x)) :=
  h.solves.sol.ok.temporal _ ⟨x, ⟨hx, trivial⟩, rfl⟩

theorem pulledTime : Temporal (unpack (p.pull x)) := by
  rw [Play.pull, pullTen_eq, unpack_pullSym]
  exact (h.chartAt x).temporal (h.labTime hx)

theorem wp_eq : (Pinned.eqn p x).p = (p.alignedEqn x).p := by
  change wpOf (unpack (p.pull x)) = (wpOf (p.tensor (p.phi x))).pull _
  have a := h.chartAt x
  rw [wpOf_invChange (h.labTime hx) (changeJet_time (a.reg.diff (by decide)) a.time) a.det,
    Play.pull, pullTen_eq, unpack_pullSym]
  rfl

omit [c.Ready] in
theorem auxLab : CAt 1 p.frozen.a (p.phi x) :=
  CAt.pi_iff.mpr fun i => CAt.pi_iff.mp (h.ice x hx) (.a i)

theorem reg_pinned : CAt 0 (Pinned.eqn p) x := by
  have hφ := h.charts.phi_reg x
  refine Frozen.eWave_cAt ?_ (h.pulledTime hx) ?_
  · exact cAt_pullTen hφ (h.met hx)
  have hr := CAt.pi_iff.mp ((h.ice x hx).lower (by decide : (0 : ℕ∞) ≤ 1))
  refine Frozen.data_cAt (cAt_pullAux hφ (h.det x) (h.auxLab hx)) ?_ ?_
  · exact (hr .lam).chain (hφ.lower (by decide))
  · exact cAt_pullTen (hφ.lower (by decide)) (CAt.pi_iff.mpr fun i => hr (.f i))

theorem forward_lab {u : TenF} (hu : CAt 2 u (p.phi x)) :
    residual (Pinned.eqn p) (mulAct (jacP p) (u ∘ p.phi)) x =
      act (jacP p x) (p.frozen.linF p.g u (p.phi x)) := by
  have hφ := h.charts.phi_reg x
  change residual (p.ice.eWave p.pull) (pullTen p.phi u) x = _
  rw [residual, ← Frozen.linF_eq_acc _ (h.pulledTime hx) (cAt_pullTen hφ hu)]
  exact linF_pull hφ (h.det x) (h.met hx) (h.labTime hx).lorentz.det hu
    (h.auxLab hx) (h.chartAt x).jac_time (right_ne_zero_of_mul_eq_one (mul_normalizer (h.labTime hx)))

theorem forward {u : TenF} (hu : CAt 2 u x) :
    residual (Pinned.eqn p) (mulAct (jacP p) u) x =
      act (jacP p x) (residual p.alignedEqn u x) := by
  have hp : CAt 2 (u ∘ p.psi) (p.phi x) := by
    apply CAt.chain _ ((h.charts.psi_reg _).lower (by decide))
    rwa [h.charts.psi_phi]
  have he : (u ∘ p.psi) ∘ p.phi = u := funext fun _ => congrArg u (h.charts.psi_phi _)
  rw [← he, h.forward_lab hx hp, ← h.solves.realign hx hp]
  rfl

theorem backward {u : TenF} (hu : CAt 2 u x) :
    residual p.alignedEqn (mulAct (jacM p) u) x =
      act (jacM p x) (residual (Pinned.eqn p) u x) := by
  have he := h.forward hx (reg_act (h.regM x) hu)
  have hu : mulAct (jacP p) (mulAct (jacM p) u) = u :=
    funext fun y => act_act (h.mp y) _
  rw [hu] at he
  rw [he, act_act (h.pm x)]

end Rechart

variable [c.Ready] {p : ℋ (Play c)}

theorem rechart (h : PolyBase K s p) : Ev (Rechart p) := by
  obtain ⟨L, hl⟩ := larger K
  have he : Ev (∀ x ∈ p.D, CAt 1 p.frozen.data (p.phi x)) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => (h.frozen_sym hl ?_).uc 1 le_top
    evt [h.evSolves, h.evValid, hx] with hs hv hx
    exact hs.charts.domain_subset hv ⟨x, hx, rfl⟩
  evt [h.evSolves, he] with hs he
  exact ⟨hs, he⟩

theorem sym_act {G : Gauge} {k : ℕ∞} {u : ℋ TenF}
    {A : ℋ (X 4 → Mat 4)} {x : ℋ (X 4)} {z : ℋ ℝ} {w : ℋ (Fin 4 → ℝ)}
    (ha : G.Sym k A x w 1) (hu : G.Sym k u x w z) :
    G.Sym k (mulAct A u) x w z := by
  simpa only [one_mul, mul_one] using! ((hu.clm unpackCLM).pull ha).clm packCLM

/-- A moderate tensor intertwiner between two systems. -/
structure Adapter (K : Scale) (s : Stage) (a b : ℋ (LinearEq IdS))
    (A : ℋ (X 4 → Mat 4)) : Prop where
  stage : s.Valid
  cts : Ev (ContinuousOn a s.D)
  reg : Ev (∀ x, CAt 2 A x)
  sym (L : Scale) : L.Bd 0 K.val → ∀ x : ℋ (X 4), L.g.Sym 1 A x 1 1
  cov : Ev (∀ x ∈ s.D, ∀ u : TenF, CAt 2 u x →
    residual b (mulAct A u) x = act (A x) (residual a u x))

namespace Adapter

variable {a b : ℋ (LinearEq IdS)} {A B : ℋ (X 4 → Mat 4)}
    {u : ℋ TenF} {I : ℋ (Set ℝ)} {r t : ℋ ℝ} {S : ℋ (Set (X 4))}
    (h : Adapter K s a b A)
include h

theorem map_reg (hu : Ev (COn 2 u (s.slab I))) :
    Ev (COn 2 (mulAct A u) (s.slab I)) := by
  evt [h.reg, hu] with hr hu
  exact fun x hx => reg_act (hr x) (hu x hx)

theorem map_e (hu : Ev (COn 2 u (s.slab I))) (ht : Ev (t ∈ I)) :
    Loss K (eSq s.slice t (mulAct A u)) (eSq s.slice t u) := by
  have hu' : Ev (COn 2 u (s.slab {t})) := by
    evt [hu, ht]
    intro x hx
    exact hu x ⟨hx.1, (show x 0 = t from hx.2).symm ▸ ht⟩
  refine Loss.eSq h.stage hu' fun x hx => Loss.iff_boost.mpr fun L hl => first_dom
    (sym_act (h.sym L hl x) (sym_of_first Gauge.Dom.self_norm ?_))
  evt [hu', hx]
  exact (hu' x hx).lower (by decide)

theorem map_f (hu : Ev (COn 2 u (s.slab (Icc r t)))) :
    Loss K (bulk s r t (residual b (mulAct A u))) (bulk s r t (residual a u)) := by
  refine Loss.sqOn (Ev.all (measurable_spaceTime h.stage measurableSet_Icc)) ?_ ?_
  · evt [hu, h.cts] with hu hc
    exact residual_int h.stage isCompact_Icc hu (hc.mono fun _ hx => hx.1)
  intro x hx
  have he : Ev (residual b (mulAct A u) x = act (A x) (residual a u x)) := by
    evt [hx, h.cov, hu] with hx hc hu
    have hx' := spaceTime_subset _ _ hx
    exact hc x hx'.1 u (hu x hx')
  refine Loss.iff_boost.mpr fun L hl => ?_
  have hh : L.g.Dom (act (A x) (residual a u x)) ‖residual a u x‖ :=
    (sym_act (h.sym L hl x) (Gauge.Sym.const (a := residual a u x)
      Gauge.Dom.self_norm)).val
  exact hh.congr (he.mono Eq.symm)

theorem map_input (hu : Ev (COn 2 u (s.slab (Icc r t)))) (hrt : Ev (r ≤ t)) :
    Loss K (input s r t b (mulAct A u)) (input s r t a u) := by
  exact (h.map_e hu (hrt.mono left_mem_Icc.mpr)).add (h.map_f hu)
    (Ev.all (eSq_nonneg ..)) (Ev.all (bulk_nonneg ..))

theorem gain (g : Adapter K s b a B)
    (hi : Ev (∀ x, (A x).mm (B x) = Mat.one 4))
    (hrt : Ev (r ≤ t)) (hg : Gain K s b r t S) :
    Gain K s a r t S := by
  intro u hu hs
  have hv := h.map_reg hu
  have ht := g.map_e hv (hrt.mono right_mem_Icc.mpr)
  have he : Ev (eSq s.slice t (mulAct B (mulAct A u)) = eSq s.slice t u) := by
    evt [hi]
    exact congrArg _ (funext fun x => act_act (hi x) _)
  refine (ht.congr he (Ev.all rfl)).trans ((hg _ hv ?_).trans (h.map_input hu hrt))
  evt [hs]
  intro x hx hn
  refine hs x hx (fun hz => hn ?_)
  rw [mulAct, hz, act_zero]

end Adapter

theorem watch_big (c : Source.Config) [c.Ready] : (2 : ℕ∞) ≤ watch c := by
  budget c []

theorem adapterP (h : PolyBase K s p) :
    Adapter K s p.alignedEqn (Pinned.eqn p) (jacP p) := by
  have hr := rechart h
  refine ⟨h.valid, ?_, hr.mono fun hx => hx.regP, ?_, ?_⟩
  · evt [hr, h.stage, h.settings] with hr he hs
    rw [← he]
    exact (hr.solves.alignedEqn_reg (by rw [he]; exact h.valid) hs).continuousOn
  · exact fun _ hl x => (h.phi_drift hl x).along_jac (watch_big _)
  · evt [hr, h.stage] with hr he
    rw [← he]
    exact fun x hx _ hu => hr.forward hx hu

theorem adapterM (h : PolyBase K s p) :
    Adapter K s (Pinned.eqn p) p.alignedEqn (jacM p) := by
  have hr := rechart h
  refine ⟨h.valid, ?_, hr.mono fun hx => hx.regM, ?_, ?_⟩
  · evt [hr, h.stage] with hr he
    rw [← he]
    exact fun _ hx => (hr.reg_pinned hx).continuousAt.continuousWithinAt
  · intro L hl x
    have hφ := (h.phi_drift hl x).lower (PolyBase.one_le_watch _)
    exact ((h.psi_drift hl _).along_jac (watch_big _)).comp hφ.fits_one
  · evt [hr, h.stage] with hr he
    rw [← he]
    exact fun x hx _ hu => hr.backward hx hu

/-- `Gain` doesn't depend on the choice of tensor components. -/
theorem change_gain (h : PolyBase K s p) {r t : ℋ ℝ} {S}
    (hrt : Ev (r ≤ t)) :
    Gain K s p.alignedEqn r t S ↔ Gain K s (Pinned.eqn p) r t S :=
  ⟨(adapterM h).gain (adapterP h) ((rechart h).mono fun hx => hx.mp) hrt,
   (adapterP h).gain (adapterM h) ((rechart h).mono fun hx => hx.pm) hrt⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
