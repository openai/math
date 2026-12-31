module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow.Inner
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalThicken
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCapGeo
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCertAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.Low
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.E5Persistence
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonPersistence
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.IsHorizon
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthStowBarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullOp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow.Running
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntChain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsIntMul
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsNemy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Patch

/-!
# Launches (Stow)

`Ready.local_result`: with both charts ready, the model attracts
ball data, through horizon formation, stably at full order.

1. Two-cylinder evolution. Starting from the interior run of `Running`,
   control the input to the exterior (including top order), run the
   exterior, persist horizon and prove vacuum through horizon.
2. The local attraction theorem. Open up the domains locally for
   full spacelike traces; record the geometric and convergence data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow

noncomputable section
open scoped Price
set_option autoImplicit false

/-!
## Running exterior (Stow)

* From an interior run with scale correction, prepare an exterior
  scale correction, block settings and matching collar solution.
* `Buffer`: input estimates in the collar. Sufficient to run:
  by `ancient_low` and `top_tracking` we get the actual blocks.
  Then verify these input estimates, using the tilted-box slice
  argument for the full-order collar estimate.
* `Ready.ride`: the coordinated `Flight`, with estimates (`Ride`).
* `vacuum_ancient`: vacuum through the horizon on the exterior.
  Gives the model result. `Ready.vacuum`: also for actual launches,
  via horizon persistence and stress clearance.
-/

open scoped Accelerate FastAdditive

section

open Set ER E5

open Wave Filter Topology

/-! ### Annuli -/

section
variable {r R a b : ℝ}

lemma ann_compact : IsCompact (ann r R) :=
  (ball_compact R).of_isClosed_subset (isClosed_Icc.preimage continuous_len)
    (fun _ hx => hx.2)

lemma ann_lip (hr : 0 < r) (h : r < R) : LipDomain (ann r R) := by
  have e : ann r R = ball R \ interior (ball r) := by
    rw [ball_interior]
    ext
    simp only [ann, ball, mem_ofPred_eq, mem_Icc, Set.mem_sdiff, not_lt, and_comm]
  rw [e]
  apply (ball_lip (hr.trans h)).diff (ball_lip hr).interior_domain
  rw [(ball_lip hr).closure_interior, (ball_compact r).isClosed.closure_eq, ball_interior]
  exact fun _ hx => lt_of_le_of_lt hx h

private def splitTime : X 4 ≃L[ℝ] ℝ × X 3 :=
  (X.consEquiv 3).toContinuousLinearEquiv.symm

lemma ring_lip (hr : 0 < r) (h : r < R) (ha : a < b) :
    LipDomain (cyl (ann r R) a b) :=
  ((lipDomain_Icc ha).prod (ann_lip hr h)).preimage_cle splitTime

lemma ring_compact : IsCompact (cyl (ann r R) a b) :=
  splitTime.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod ann_compact)

lemma ring_thick (hr : 0 < r) (h : r < R) (ha : a < b) :
    cyl (ann r R) a b ⊆ closure (interior (cyl (ann r R) a b)) := by
  rw [(ring_lip hr h ha).closure_interior]
  exact subset_closure

end

def band := {x : X 4 | x ∈ over ∧ x 0 ≤ finish}

lemma band_thick : band ⊆ closure (interior band) := by
  have e : band = splitTime ⁻¹' (Iic finish ×ˢ ann 0.5 1) := Set.ext fun _ => and_comm
  have hl : LipDomain band := e.symm ▸
    ((show LipDomain (Iic finish) from Grid.times_lip ⟨.outer, 0⟩).prod
      (ann_lip (by norm_num) (by norm_num))).preimage_cle splitTime
  rw [hl.closure_interior]
  exact subset_closure

variable {p : Candidate}
local notation "I" => Side.inner
local notation "O" => Side.outer
local notation "Xw" => (p.grid I)
local notation "W" => (p.grid O)
local notation "g₀" => (p.g O)
local notation "l₀" => (p.scl O)

lemma band_outer : band ⊆ (W).domain := fun _ hx => ⟨hx.1.2, hx.2⟩

lemma band_inner : MapsTo (cross O) band (Xw).domain := by
  intro x hx
  refine ⟨(cross_over hx.1).2, ?_⟩
  have t := hx.2
  unfold finish at t
  change 0 ≤ 1.5 - rad x - x 0
  linarith only [t, (show rad x ≤ 1 from hx.1.2)]

/-! ### Exterior scale correction: sample the interior correction at a
smoothly extended reversed time. -/

def turn (x : X 4) : ℝ := 1.5 - Real.smoothTransition (4 * rad x - 1) * rad x

def rewind (x : X 4) : X 4 := X.cons (turn x - x 0) 0

def second (d : ScalF) := d ∘ rewind

section
variable {x : X 4}

lemma turn_bounds (hx : x ∈ tube 1) : turn x ∈ Icc 0.5 1.5 := by
  have hr := rad_nonneg x
  have hlo := mul_nonneg (Real.smoothTransition.nonneg (4 * rad x - 1)) hr
  have hhi := (mul_le_of_le_one_left hr (Real.smoothTransition.le_one (4 * rad x - 1))).trans hx
  unfold turn; constructor <;> linarith

lemma turn_over (hx : x ∈ over) : turn x = 1.5 - rad x := by
  rw [turn, Real.smoothTransition.one_of_one_le (by price [hx.1]), one_mul]

lemma turn_reg : CAt ⊤ turn x := by
  rcases lt_or_ge 0 (rad x) with h|h
  · have hr : CAt ⊤ rad x := rad_cAt h
    have hf : CAt ⊤ (fun y => 4 * rad y - 1) x :=
      (contDiffAt_const.mul hr).sub contDiffAt_const
    exact contDiffAt_const.sub
      ((Real.smoothTransition.contDiff.contDiffAt.comp _ hf).mul hr)
  refine (CAt.const 1.5).congr ?_
  have h' : rad x < 1/4 := h.trans_lt (by norm_num)
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds h')] with y (hy : rad y < _)
  rw [turn, Real.smoothTransition.zero_of_nonpos (by price), zero_mul, sub_zero]

lemma rewind_reg : CAt ⊤ rewind x :=
  CAt.clm ((turn_reg.sub (contDiff_apply ℝ ℝ 0).contDiffAt).prodMk
    (contDiffAt_const (c := (0 : X 3)))) splitTime.symm.toContinuousLinearMap

lemma rewind_tube : rewind x ∈ tube 1 := by
  rw [rewind, tube_mem, rad_cons, len_zero]
  exact zero_le_one

lemma rewind_tick (t : ℝ) (x : X 4) :
    rewind (x + X.cons (-t) 0) = rewind x + X.cons t 0 := by
  simp only [rewind, turn, rad_tick, tick_time, sub_eq_add_neg, neg_add_rev, neg_neg,
    ← X.cons_add, add_zero]
  rw [add_comm t, ← add_assoc]

lemma second_reg {d : ScalF} (hd : COn ⊤ d (tube 1)) :
    COn ⊤ (second d) (tube 1) :=
  fun _ _ => (hd _ rewind_tube).chain rewind_reg

lemma second_over {d : ScalF} (ht : TimeOnly d) : EqOn (second d) (d ∘ cross O) over :=
  fun x hx => ht _ _ (by rw [rewind, X.cons_zero, turn_over hx]; rfl)

end

lemma back_end : (W).b = finish := start_add _

lemma inner_time (hl : 2 ≤ p.L) {t ρ : ℝ} (ht : t ∈ Icc (start p.L - 0.001) (finish + 0.001))
    (hr : ρ ∈ Icc 0.497 1.5) :
    ρ - t ∈ Icc (Xw).lo (Xw).hi := by
  change _ ∈ Icc 0 (0 + 2 * p.L)
  unfold start finish at ht
  constructor <;> price [ht.1, ht.2, hr.1, hr.2]

lemma bin_time_pad {t : ℝ} (ht : t ∈ Icc (W).a (W).b) :
    t ∈ Ioo (start p.L - 0.001) (finish + 0.001) := by
  rw [back_end] at ht
  exact ⟨lt_of_lt_of_le (sub_lt_self _ (by norm_num)) ht.1,
    ht.2.trans_lt (lt_add_of_pos_right _ (by norm_num))⟩

lemma second_map (hl : 2 ≤ p.L) : MapsTo rewind (W).bin (Xw).wide := by
  intro x hx
  have hr := turn_bounds hx.2
  exact ⟨inner_time hl (Ioo_subset_Icc_self (bin_time_pad hx.1))
    ⟨le_trans (by norm_num) hr.1, hr.2⟩, rewind_tube⟩

lemma second_slip (hl : 2 ≤ p.L) {a : Pace} {D : ℋ ℝ} {d : ℋ ScalF}
    (h : Slip Xw a D d) : Slip W a D (second d) where
  reg := h.reg.mono second_reg
  error j := ((h.wide j).comp (JetDom.fixed box_compact (fun _ _ => rewind_reg))
    (Ev.all (fun hx => second_map hl hx))).congr (Ev.all (by
      intro; funext x
      change d (rewind x + X.cons (j * p.L) 0) - D =
        d (rewind (x + X.cons (-(j * p.L)) 0)) - D
      rw [rewind_tick]))

/-! ### Transfer through the overlap -/

abbrev across := pullTen (cross O)

lemma tensor_across (g : TenF) :
    tensor (across g) = pullMetric (cross O) (tensor g) :=
  funext (tensor_pullTen _ _)

lemma temporal_across {g : TenF} {x : X 4} {k : ℕ∞} (hx : rad x ∈ Ioo 0 1.5)
    (hr : CAt k g (cross O x)) (ht : Temporal (tensor g (cross O x)))
    (hs : SwitchTime (tensor g) I (cross O x)) :
    Temporal (tensor (across g) x) := by
  rw [tensor_across]
  exact (SwitchTime.pull hs hx (temporal_point hr ht)).1.2.self_of_nhds

namespace Ready

variable {h : Horizon} {q : Orbit} {M J : ℕ} {κ δ : ℝ}
  (r : Ready p h q M J κ δ)

include r

lemma across_ref : EqOn g₀ (across (p.g I)) over := by
  intro x hx
  apply unpack_injective
  change tensor g₀ x = tensor (across _) x
  rw [tensor_across]
  exact r.good.agree_side O hx

lemma transfer {U V : Set (X 4)} {l e : ScalF} {Λ : ℝ} {g : TenF} {s : Frozen}
    (hs : Solve (run Xw p.s l Λ g) l Λ g U) (hc : ClearOn (run Xw p.s l Λ g) g U)
    (sw : Swaps I g U)
    (hv : Frame s e Λ V) (hb : s.Bare p.e V e Λ)
    (hd : V ⊆ closure (interior V)) (ho : V ⊆ over)
    (hm : MapsTo (cross O) V U) (he : EqOn e (l ∘ cross O) V) :
    Solve s e Λ (across g) V ∧ ClearOn s (across g) V := by
  have hg : COn 10 (across g) V :=
    fun _ hx => cAt_pullTen (cross_cAt (over_rad (ho hx)).1) (hs.low _ (hm hx))
  have ht x (hx : x ∈ V) : Temporal (tensor (across g) x) :=
    temporal_across (over_rad (ho hx)) (hs.low _ (hm hx)) (hs.temporal _ (hm hx))
      (sw _ (hm hx) (le_trans (by norm_num [innerEdge]) (cross_over (ho hx)).1))
  have hi := hs.mono (inter_subset_left (t := over))
  have tr := r.compatible.corresponds hb
    (r.bare_inner inter_subset_right (hi.scale.lower le_top) Λ g)
    hd ho (fun _ hx => ⟨hm hx, cross_over (ho hx)⟩) he
    ⟨hg.lower (by decide), hv.a.lower le_top, ht⟩
    ⟨hi.low.lower (by decide), hi.a.lower le_top, hi.temporal⟩ (eqOn_refl ..)
  exact ⟨⟨hv, hg, ht, fun _ hx => (tr.F_zero hx).mpr (hs.solves _ (hm hx))⟩,
    ⟨fun x hx => hb.f x hx, fun _ hx => (tr.C_zero hx).mpr (hc.gauge (hm hx))⟩⟩

end Ready

lemma clear_congr {U : Set (X 4)} {l : ScalF} {Λ : ℝ} {g u : TenF} {s : Frozen}
    (hd : U ⊆ closure (interior U)) (hs : Solve s l Λ g U) (ht : Solve s l Λ u U)
    (he : EqOn g u U) (hc : ClearOn s u U) :
    ClearOn s g U :=
  ⟨hc.stress, (c_match hd (hs.low.lower (by decide)) (ht.low.lower (by decide))
    he (eqOn_refl ..)).trans hc.gauge⟩

/-- The incoming solution on the overlap band. It solves for the
running exterior settings frozen using any field `u`. -/
def Incoming (p : Candidate) (Λ : ℝ) (d : ScalF) (g : TenF) :=
  ∀ u, Solve (p.active O d Λ u) (p.scl O + d) Λ (across g) band ∧
    ClearOn (p.active O d Λ u) (across g) band

variable {h : Horizon} {q : Orbit} {M J : ℕ} {κ δ : ℝ}
  (r : Ready p h q M J κ δ)

include r in
lemma Ready.incoming {Λ : ℝ} {d : ScalF} {g : TenF} {u : DiskData}
    (hd : COn ⊤ d (tube 1))
    (hs : Solve (p.active I d Λ g) (p.scl I + d) Λ g (Xw).domain)
    (sw : Swaps I g (Xw).domain)
    (e : Enter p J Λ u d g) : Incoming p Λ (second d) g := by
  intro v
  have hv : Frame (p.active O (second d) Λ v) (l₀ + second d) Λ band :=
    ((r.anchor O).frame
      (fun x hx => (r.scale.reg _ x hx).add (second_reg hd x hx)) Λ v).mono
      (fun _ hx => hx.1.2)
  exact r.transfer hs e.clear sw hv
    (r.bare_outer (fun _ hx => hx.1) (hv.scale.lower le_top) Λ v)
    band_thick (fun _ hx => hx.1) band_inner (fun _ hx =>
      congrArg₂ (· + ·) (r.scale.agree_side O hx.1) (second_over e.time hx.1))

lemma Incoming.from_collar {Λ d g} (z : Incoming p Λ d g) {u}
    (hs : Solve (p.active O d Λ u) (l₀+d) Λ u (W).domain)
    (sw : Swaps O u (W).domain)
    {b : ℝ} (hb : b < 1)
    (he : ∀ x ∈ band, b ≤ rad x → u x = across g x) :
    EqOn u (across g) band ∧ ClearOn (p.active O d Λ u) u band := by
  have h := hs.mono band_outer
  obtain ⟨ht, hc⟩ := z u
  suffices e : EqOn u (across g) band from
    ⟨e, clear_congr band_thick h ht e hc⟩
  have hom := h.regOn.sub_hom (ht.low.lower (by decide)) ht.temporal
    (fun x hx => (h.solves x hx).trans (ht.solves x hx).symm)
  intro x hx
  refine sub_eq_zero.mp (hom.collar_past O
    (fun _ hy hy' => sw _ (band_outer ⟨hy, hy'⟩) hy.1)
    ⟨1.5 - b, by price, ?_⟩ x hx.1 hx.2)
  intro y hy ht hr
  change 1.5 - rad y < _ at hr
  exact sub_eq_zero.mpr (he y ⟨hy, ht⟩ (by price))

include r in
lemma Ready.clear_outer_over : ClearOn (p.refRun O) g₀ over := by
  have h := (r.anchor O).solve.mono over_subset
  obtain ⟨ht, hc⟩ := r.transfer (r.anchor I).solve r.clear_inner (r.swaps I)
    h.toFrame (r.bare_outer Subset.rfl (h.scale.lower le_top) 0 g₀)
    over_thick Subset.rfl (fun _ hx => (cross_over hx).2)
    (fun _ hx => r.scale.agree_side O hx)
  exact clear_congr over_thick h ht r.across_ref hc

/-! ### Exterior block settings -/

namespace Candidate
variable (p : Candidate)

/-- Bulk settings sampled for given correction. -/
def strip (d : ScalF) (D : ℝ) (j : ℕ) : ScalF :=
  p.scl O + fun x => (p.grid O).sh j d x - D

def patch (Λ D : ℝ) (d : ScalF) (j : ℕ) :=
  reset p.e (p.strip d D j) (amplitude Λ (D - j * p.P))

def collar (g : TenF) (j : ℕ) :=
  (p.grid O).sh j (across g)

end Candidate

namespace Ready
include r

lemma bias (d D j) :
    (W).sh j (l₀ + d) = fun x => p.strip d D j x + (D - j * p.P) :=
  (r.anchor O).shift_log.bias ..

lemma run_zero (l Λ) : run W p.e l Λ 0 = (reset p.e l Λ).base := by
  unfold run Settings.base
  rw [Frozen.mk.injEq]
  refine ⟨?_, rfl, ?_⟩
  · funext x
    rw [runningAux, r.outer.cap.gauge, feed_nil, Pi.zero_apply, add_zero]; rfl
  · rw [r.outer.cap.constraint, feed_nil, feed, responseRep_zero, sub_zero, add_zero]; rfl

lemma patch_fires {Λ D d j g} (hd : COn ⊤ d (tube 1))
    (hg : ∀ x ∈ (W).bin, (p.patch Λ D d j).law.F g x = 0) :
    Fires p.e ((W).sh j (l₀ + d)) Λ g (W).bin := by
  refine ⟨p.strip d D j, D - j * p.P, ?_, ?_, hg⟩
  · intro x hx
    have ht := hd _ ((W).maps_bin r.pos j hx).1
    have hr : CAt ⊤ ((W).sh j d) x := (shift_cAt_iff ..).mpr ht
    exact (r.scale.reg _ _ hx.2).add (hr.sub contDiffAt_const)
  · intro x hx
    change _ = (p.patch Λ D d j).actual g x + _
    have nil : (p.patch Λ D d j).scale = [] := r.outer.cap.scale
    rw [r.bias d D j, Settings.actual, nil, response_nil, add_zero]; rfl

end Ready

def coreRadius : ℝ := 0.7

namespace Grid
variable (w : Grid)
abbrev belt (r : ℝ) := cyl (ann r 1) w.a w.b

abbrev collar := w.belt coreRadius

lemma belt_bin (r) : w.belt r ⊆ w.bin := fun _ hx => ⟨hx.1, hx.2.2⟩

lemma collar_over : w.collar ⊆ over :=
  fun _ hx => ⟨le_trans (by norm_num [coreRadius]) hx.2.1, hx.2.2⟩
end Grid

lemma coreRadius_mem : coreRadius ∈ Ioo 0 1 := by norm_num [coreRadius]

include r in
lemma Ready.collar_base {Λ d g} (z : Incoming p Λ d g) (D j) :
    ∀ x ∈ (W).collar, (p.patch Λ D d j).base.F (p.collar g j) x = 0 := by
  have e : move ((W).offset j) (p.active O d Λ 0) = (p.patch Λ D d j).base :=
    ((r.anchor O).shift_bias (r.bias d D j) Λ 0).trans (r.run_zero ..)
  intro x hx
  rw [← e, Candidate.collar, Grid.sh, move_F]
  have hy := (W).maps_bin r.pos j ((W).belt_bin _ hx)
  have ho : x + (W).tick j ∈ over :=
    (echo_over (s := .inner)).mpr ((W).collar_over hx)
  exact (z 0).1.solves _ ⟨ho, hy.2⟩

lemma collar_join (p : Candidate) (g : TenF) :
    Joins (ann coreRadius 1) (p.grid O).a p.L (p.collar g) := by
  intro j
  rw [Candidate.collar, Candidate.collar, Grid.sh, Grid.sh, ydata_shift, ydata_shift]
  have e : (p.grid O).a + p.L + (p.grid O).offset (j + 1) =
      (p.grid O).a + (p.grid O).offset j := by
    change _ + _ + -(((j + 1 : ℕ) : ℝ) * p.L) = _ + -(j * p.L)
    push_cast; ring
  rw [e]
  exact pair_refl

abbrev Candidate.out_base (p : Candidate) :=
  ScaleBase (p.grid O) p.e (p.g O) (p.scl O) p.P

private lemma jets_trivial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 4 → E} {k : ℕ∞} {U : Set (X 4)} {c : ℝ} (hc : 0 ≤ c) :
    JetsBd k (f - f) U c := by
  rw [sub_self]
  change JetsBd k (fun _ => 0) U c
  exact ⟨fun _ _ => contDiffAt_const,
    fun w _ _ _ => by rw [pds_zero, norm_zero]; exact hc⟩

/-! ### Use ancient exterior stability and high persistence -/

structure Buffer (p : Candidate) (J : ℕ) (a : Pace) (Λ D : ℋ ℝ)
    (d : ℋ ScalF) (v : ℋ (ℕ → TenF)) : Prop where
  joins : Ev (Joins (ann coreRadius 1) (start p.L) p.L v)
  solves : Ev (∀ j, ∀ x ∈ (p.grid O).collar, (p.patch Λ D d j).base.F (v j) x = 0)
  jet (j : ℋ ℕ) : JetDom (J - 3 : ℕ) (v j - p.g O) (p.grid O).collar (a.size j)
  slice (j : ℋ ℕ) : SliceDom J (v j - p.g O) (ann coreRadius 1) (p.grid O).a (p.grid O).b (a.size j)

structure Low (p : Candidate) (a : Pace) (Λ D : ℋ ℝ)
    (d : ℋ ScalF) (v f : ℋ (ℕ → TenF)) (b : ℝ) : Prop where
  width : b ∈ Ioo coreRadius 1
  collar : Ev (∀ j, EqOn (f j) (v j) ((p.grid O).belt b))
  meets : Ev ((p.grid O).Meets f)
  solves : Ev (∀ j, ∀ x ∈ (p.grid O).bin, (p.patch Λ D d j).law.F (f j) x = 0)
  jet (j : ℋ ℕ) : JetDom 300 (f j - p.g O) (p.grid O).bin (a.size j)

namespace Ready
variable {a : Pace} {Λ D : ℋ ℝ} {d : ℋ ScalF}
    (h₀ : p.out_base J a Λ D d)

local notation "P" => (p.patch Λ D d)
include r h₀

lemma patch_near (m : ℕ) {c : ℋ ℝ} (hc : Huge c) (j : ℋ ℕ) :
    Ev (Near m (W).bin (P j) p.e (c * a.size j)) := by
  have hlam := hc.bound (h₀.exp_dom j) (a.size_pos j)
  have hell := (h₀.slip.error j).lower (show (↑(m + 1 : ℕ) : ℕ∞) ≤ ⊤ from le_top)
    |>.bd hc (a.size_pos j)
  evt [hlam, hell]
  have n := (norm_nonneg _).trans hlam
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, jets_trivial n, jets_trivial n, jets_trivial n, jets_trivial n⟩
  · rw [h₀.periodic.Lambda, sub_zero]; exact hlam
  · change JetsBd _ (p.strip _ _ _ - _) _ _
    rw [Candidate.strip, r.extLog, add_sub_cancel_left]
    exact_mod_cast hell

private lemma prepare (m : ℕ) {δ' : ℝ} (hδ : 0 < δ') (F : ℋ (ℕ → ℝ → Prop))
    (hb : ∀ c : ℋ ℝ, Huge c → ∀ j : ℋ ℕ, Ev (F j (c * a.size j))) :
    ∃ C : ℝ, Ev (C * a.α ∈ Ioc 0 δ' ∧
      (∀ j, Near m (W).bin (P j) p.e (C * a.α * a.θ ^ j)) ∧
      (∀ j, F j (C * a.α * a.θ ^ j))) := by
  have h : ∃ C : ℝ, 1 ≤ C ∧ Ev (∀ j,
      Near m (W).bin (P j) p.e (C * a.size j) ∧ F j (C * a.size j)) :=
    of_huge fun c hc => Ev.forall_iff.mpr fun j =>
      (r.patch_near h₀ m hc j).and (hb c hc j)
  obtain ⟨C, hC, h⟩ := h
  have cv : Cv (C * a.α) 0 := by simpa using a.tiny.cv.const_mul C
  refine ⟨C, ?_⟩
  simp only [mul_assoc]
  evt [h, a.tiny.pos, cv.eventually (gt_mem_nhds hδ)] with h ha hb
  change C * a.α < δ' at hb
  exact ⟨⟨mul_pos (zero_lt_one.trans_le hC) ha, hb.le⟩, fun j => (h j).1, fun j => (h j).2⟩

variable {v : ℋ (ℕ → TenF)} (hv : Buffer p J a Λ D d v)

include hv in
lemma low : ∃ b : ℝ, ∃ f : ℋ (ℕ → TenF), Low p a Λ D d v f b := by
  have hm := r.Mbig
  have hj := r.Jbig
  obtain ⟨b, hb, η, hη, K, _, step⟩ := ancient_low (10 * M) (by omega)
    (cycle_lower r.outer.cycle (by norm_cast; omega)) r.outer.stable
    (r.outer.decay _ (by omega) (by omega)) coreRadius_mem
  obtain ⟨C, hC⟩ := r.prepare h₀ (10 * M + 30) hη
    (fun j => JetsBd (10 * M + 30 : ℕ) (v j - g₀) (W).collar)
    (fun _ hc j => ((hv.jet j).lower (by norm_cast; omega)).bd hc (a.size_pos j))
  have out := (hC.and (hv.joins.and hv.solves)).mono fun
    | ⟨⟨small, near, bd⟩, joins, solves⟩ =>
      step _ small _ ⟨a.pos, a.lt_one.le⟩ P v near joins bd solves
  obtain ⟨f, hf⟩ := Ev.exists_iff.mp out
  refine ⟨b, f, hb, ?_, hf.mono And.left, hf.mono (fun h => h.2.2.1), ?_⟩
  · exact hf.mono fun h j x hx => h.2.2.2 j x hx.2.1
  · intro j
    have e : Ev (JetsBd (10 * M - 10 : ℕ) (f j - g₀) (W).bin ((K * C) * a.size j)) := by
      evt [hf]; simpa only [mul_assoc] using! hf.2.1 j
    exact (JetDom.of_const e).lower (by norm_cast; omega)

variable {f : ℋ (ℕ → TenF)} {b : ℝ} (hf : Low p a Λ D d v f b)
include hv hf

lemma low_march : March W J p.e g₀ l₀ a Λ d f := by
  have he (j : ℋ ℕ) := (hf.jet j).lower (show 2 ≤ _ by decide)
  refine ⟨?_, hf.meets, he, ?_⟩
  · evt [hf.solves, h₀.slip.reg] with hs hd
    exact fun j => r.patch_fires hd (hs j)
  have hj := r.order
  have hb := coreRadius_mem.1.trans hf.width.1
  have sl (j : ℋ ℕ) : SliceDom J (f j - g₀) (ann b 1) (W).a (W).b (a.size j) := by
    have sub : ann b 1 ⊆ ann coreRadius 1 := fun _ h => ⟨hf.width.1.le.trans h.1, h.2⟩
    refine ((hv.slice j).mono (Ev.all fun hx => sub hx)).replace
      (Ev.all fun hx => ring_thick hb hf.width.2 ((W).a_lt r.pos) hx) ?_ ?_ ?_
    · exact (((hv.jet j).lower (show (↑(1 : ℕ) : ℕ∞) ≤ _ by norm_cast; omega)).reg).mono
        fun h x hx => h x ⟨hx.1, sub hx.2⟩
    · exact (((hf.jet j).lower (show (↑(1 : ℕ) : ℕ∞) ≤ _ by decide)).reg).mono
        fun h x hx => h x ((W).belt_bin _ hx)
    · exact hf.collar.mono fun h x hx => congrArg (· - g₀ x) (h j hx).symm
  obtain ⟨η, hη, K, _, step⟩ := top_tracking J (by omega)
    (cycle_lower r.outer.cycle (by norm_cast; omega))
    (fun i hi => r.outer.decay i (by omega)) ⟨hb, hf.width.2⟩ ⟨a.pos, a.lt_one⟩
  obtain ⟨C, hC⟩ := r.prepare h₀ (J + 10) hη
    (fun j ε => JetsBd 300 (f j - g₀) (W).bin ε ∧
      SliceBd J (ann b 1) (W).a (W).b (f j - g₀) ε)
    (fun _ hc j => ((hf.jet j).bd (n := 300) hc (a.size_pos j)).and
      ((sl j).bd hc (a.size_pos j)))
  intro j
  refine SliceDom.of_const (C := K * C) ?_
  evt [hC, hf.solves, h₀.persist_temporal he, hf.meets] with hC hs ht hm
  simpa only [mul_assoc] using! step hC.1.1 hC.1.2 hC.2.1 (fun j => (hC.2.2 j).1)
    hs ht hm (fun j => (hC.2.2 j).2) j

end Ready

/-! ### Tilted collar estimates

To obtain top slice estimates right up to the rim, use an open
overlap around the collar on which the interior system and its
coefficients are pulled back (regardless of the exterior system).
The tracking there is relative to the pulled reference and has
the same rate, by using the *same* block index on both grids.
-/

structure Tilt (U V : Set (X 4)) : Prop where
  compact : IsCompact V
  geom : ∃ L, HGeom V L
  thick : V ⊆ closure (interior V)
  maps : MapsTo (cross O) V U
  range : ∀ x ∈ V, rad x ∈ Ioo 0 1.5
  edge : ∀ x ∈ V, innerEdge I ≤ rad (cross O x)

namespace Tilt

local notation "φ" => (cross O)

variable {U V : Set (X 4)} (t : Tilt U V) {k : ℕ∞} {ε : ℋ ℝ}

include t

lemma reg : COn k φ V := fun _ hx => cross_cAt (t.range _ hx).1

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℋ (X 4 → E)} {b : X 4 → E}

abbrev bundle (f : X 4 → E) (x : X 4) := (x, f (φ x))

lemma bundle_reg (hb : COn k b U) : COn k (bundle b) V :=
  fun x hx => contDiffAt_id.prodMk ((hb _ (t.maps hx)).chain (t.reg x hx))

variable [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma jet_comp (he : Tiny ε) (hb : COn k b U) (h : JetDom k (f - b) U ε)
    (q : X 4 × E → F) (hq : ∀ y, y.1 ∈ V → CAt (k + 1) q y) :
    JetDom k (q ∘ bundle f - q ∘ bundle b) V ε := by
  have h₁ : JetDom k (id - id) V ε := by rw [sub_self]; exact .zero
  have h₂ : JetDom k (bundle f - bundle b) V ε :=
    h₁.prod (h.comp (.fixed t.compact t.reg) (Ev.all fun hx => t.maps hx))
  exact h₂.sub_post he t.compact (t.bundle_reg hb) (fun _ hx => hq _ hx)

lemma sob_comp {n : ℕ} (hn : 4 + 2 < 2 * n)
    (he : Tiny ε) (hb : COn n b U) (h : HDom n (f - b) U ε)
    (q : X 4 × E → F) (hq : ∀ y, y.1 ∈ V → CAt ((n + 1 : ℕ) : ℕ∞) q y) :
    HDom n (q ∘ bundle f - q ∘ bundle b) V ε := by
  obtain ⟨_, hg⟩ := t.geom
  have hd : ∀ x ∈ V, Function.Injective (fderiv ℝ φ x) := by
    intro x hx a b e
    apply Mat.mv_injective (cross_det (s := O) (t.range x hx))
    rw [jac_mv, jac_mv, e]
  have h₁ : HDom n (id - id) V ε := by rw [sub_self]; exact RDom.zero
  have h₂ : HDom n (bundle f - bundle b) V ε :=
    h₁.hPair (h.hPull t.compact t.reg t.maps hd)
  exact h₂.hPost_sub he.cv ((t.bundle_reg hb).hOn t.compact) t.compact hg hn
    (fun _ hx => hq _ hx)
end

def yTen (v : X 4 × Ten ℝ) := pullTen φ (fun _ => v.2) v.1

lemma ten_reg (y) (hy : y.1 ∈ V) : CAt k yTen y :=
  (CAt.pull (CAt.unpack contDiffAt_snd)
    ((jac_reg (t.reg _ hy)).chain contDiffAt_fst)).pack

local notation "Y" => (X 4 × Data ℝ)

def yAux (v : Y) := pullAux φ (fun _ => v.2.a) v.1

def yLam (v : Y) := v.2.lam

def yF (v : Y) := yTen (v.1, v.2.f)

omit t in
lemma slot (y : Y) (i) : CAt k (fun v => v.2 i) y :=
  CAt.pi_iff.mp contDiffAt_snd i

lemma f_reg (y) (hy : y.1 ∈ V) : CAt k yF y :=
  (t.ten_reg _ hy).chain (contDiffAt_fst.prodMk
    (CAt.pi_iff.mpr fun i => slot y (.f i)))

lemma aux_reg (y) (hy : y.1 ∈ V) : CAt k yAux y :=
  cAt_pullAux_param (p := Prod.fst) (t.reg _ hy) (cross_det (t.range _ hy))
    contDiffAt_fst (CAt.pi_iff.mpr fun i => slot y (.a i))

lemma pull_a {s : Frozen} (hs : COn k s.a U) : COn k (pullFrozen φ s).a V :=
  fun _ hx => cAt_pullAux (t.reg _ hx) (cross_det (t.range _ hx)) (hs _ (t.maps hx))

lemma data_jet {s₀ : Frozen} {s : ℋ Frozen} (he : Tiny ε)
    (ha : COn 1 s₀.a U) (hb : COn ⊤ s₀.data U)
    (h : JetDom ⊤ (s.data - s₀.data) U ε) :
    JetDom k ((pullFrozen φ s).data - (pullFrozen φ s₀).data) V ε := by
  apply data_dom _ _ _ (t.pull_a ha)
  · exact (t.jet_comp he hb h yAux t.aux_reg).lower le_top
  · exact (t.jet_comp he hb h yLam (fun y _ => slot y .lam)).lower le_top
  · exact (t.jet_comp he hb h yF t.f_reg).lower le_top

lemma across_reg {g : TenF} (hg : COn k g U) : COn k (across g) V :=
  fun _ hx => cAt_pullTen (t.reg _ hx) (hg _ (t.maps hx))

lemma pull_exact {g : TenF} {s : Frozen} (ha : COn 1 s.a U)
    (hs : ExactOn s g U) (sw : Swaps I g U) :
    ExactOn (pullFrozen φ s) (across g) V := by
  have hg := t.across_reg hs.low
  have ht x (hx : x ∈ V) :=
    temporal_across (t.range x hx) (hs.low _ (t.maps hx)) (hs.temporal _ (t.maps hx))
      (sw _ (t.maps hx) (t.edge x hx))
  have tr : (pullFrozen φ s).Corresponds s (across g) g V U φ :=
    ⟨⟨hg, t.pull_a ha, ht⟩, ⟨hs.low, ha, hs.temporal⟩, t.thick, t.maps, t.reg,
      fun _ hx => cross_det (t.range _ hx), eqOn_refl .., eqOn_refl ..,
      eqOn_refl .., eqOn_refl ..⟩
  exact ⟨ht, fun _ hx => (tr.F_zero hx).mpr (hs.solves _ (t.maps hx)), hg⟩

lemma pull_data {s : Frozen} {l : ScalF} {Λ : ℝ} (hf : Frame s l Λ U) :
    COn k (pullFrozen φ s).data V :=
  fun x hx => Frozen.data_cAt ((t.pull_a hf.a x hx).lower le_top)
    (((hf.lam _ (t.maps hx)).lower le_top).chain (t.reg x hx))
    ((t.across_reg hf.f x hx).lower le_top)

end Tilt

namespace Candidate
variable (p : Candidate)

def skirt :=
  cyl (ann 0.65 1.002) (start p.L - 0.001) (finish + 0.001)

end Candidate

namespace Ready
include r

lemma tilt : Tilt (Xw).wide p.skirt := by
  have hr : (0 : ℝ) < 0.65 := by norm_num
  have hr' : (0.65 : ℝ) < 1.002 := by norm_num
  have ht : start p.L - 0.001 < finish + 0.001 := by unfold start; price [r.pos]
  have rad_mem {x} (hx : x ∈ p.skirt) : rad x ∈ Icc 0.65 1.002 := hx.2
  have range x (hx : x ∈ p.skirt) : rad x ∈ Ioo 0 1.5 :=
    ⟨hr.trans_le (rad_mem hx).1, (rad_mem hx).2.trans_lt (by norm_num)⟩
  refine ⟨ring_compact, (ring_lip hr hr' ht).hGeom ring_compact.isBounded,
    ring_thick hr hr' ht, ?_, range, ?_⟩
  · intro x hx
    obtain ⟨lo, hi⟩ := rad_mem hx
    have hh : 1.5 - rad x ∈ Icc 0.497 1.5 := ⟨by price, by price⟩
    suffices rad (cross O x) ≤ 1 from ⟨inner_time r.long hx.1 hh, this⟩
    rw [rad_cross (range x hx)]
    price
  · intro x hx
    rw [rad_cross (range x hx), innerEdge]
    price [(rad_mem hx).2]

omit r in
lemma collar_skirt : (W).collar ⊆ interior p.skirt := by
  intro x hx
  have ht := bin_time_pad hx.1
  have lo : 0.65 < rad x := lt_of_lt_of_le (by norm_num [coreRadius]) hx.2.1
  have hi : rad x < 1.002 := hx.2.2.trans_lt (by norm_num)
  exact mem_interior_iff_mem_nhds.mpr (inter_mem
    ((continuous_apply 0).continuousAt (Icc_mem_nhds ht.1 ht.2))
    (continuous_rad.continuousAt (Icc_mem_nhds lo hi)))

lemma collar_dense : (W).collar ⊆ closure (interior (W).collar) :=
  ring_thick coreRadius_mem.1 coreRadius_mem.2 ((W).a_lt r.pos)

omit r in
lemma collar_eq (g : TenF) (j : ℕ) :
    p.collar g j = across ((Xw).sh j g) := by
  change shift (-(j * p.L)) (pullTen _ _) = _
  rw [shift_pullTen (cross_tick _ _), neg_neg]; rfl

variable {a : Pace} {Λ D : ℋ ℝ} {d : ℋ ScalF} {g : ℋ TenF}
    (c : p.tracking I J a Λ D d g)

include c

local notation "φ" => (cross O)
local notation "u₀" => (across (p.g I))

lemma skirt_jet (j : ℋ ℕ) :
    JetDom (J - 3 : ℕ) (p.collar g j - u₀) p.skirt (a.size j) := by
  simp only [collar_eq]
  exact r.tilt.jet_comp (a.small j) (c.wide_field.lower (by norm_cast; omega))
    (c.wide_jet j) Tilt.yTen r.tilt.ten_reg

lemma skirt_sob (j : ℋ ℕ) :
    HDom J (p.collar g j - u₀) p.skirt (a.size j) := by
  simp only [collar_eq]
  exact r.tilt.sob_comp (by price [r.order]) (a.small j)
    (c.wide_field.lower (by norm_cast; omega)) (c.wide_sob j)
    Tilt.yTen r.tilt.ten_reg

lemma skirt_box (j : ℋ ℕ) :
    TrackBox J (pullFrozen φ (p.refRun I)) u₀
      (pullFrozen φ (move ((Xw).offset j) (p.active I d Λ g)))
      (p.collar g j) p.skirt (a.size j) := by
  have t := r.tilt
  have h₀ := c.solve.mono (show (Xw).wide ⊆ tube 1 from fun _ hx => hx.2)
  have f₀ := h₀.toFrame
  have a₀ : COn 1 (p.refRun I).a (Xw).wide := f₀.a.lower le_top
  refine ⟨c.order, a.small j, t.compact, t.pull_data f₀, t.across_reg c.wide_field,
    t.pull_exact a₀ h₀.exactOn (fun _ hx => r.swaps I _ hx.2), ?_, ?_,
    (r.skirt_jet c j).lower (by norm_cast; price [r.order])⟩
  · evt [c.live, r.tracking_swaps c] with hs sw
    rw [collar_eq]
    exact t.pull_exact ((Xw).sh_reg r.pos (hs.a.lower le_top) j)
      (hs.exactOn.wide r.pos j) (sw.shift ((Xw).maps_wide r.pos j))
  · exact t.data_jet (a.small j) a₀ f₀.data (c.wide_frame (fun i => (c.wide_box i).field) j)

lemma buffer_stats (j : ℋ ℕ) :
    JetDom (J - 3 : ℕ) (p.collar g j - g₀) (W).collar (a.size j) ∧
    SliceDom J (p.collar g j - g₀) (ann coreRadius 1) (W).a (W).b (a.size j) := by
  have hs := (r.skirt_box c j).to_slice (r.skirt_sob c j)
    ring_compact collar_skirt
  have sub : (W).collar ⊆ p.skirt := collar_skirt.trans interior_subset
  have hj := (r.skirt_jet c j).mono (Ev.all fun hx => sub hx)
  have reg : COn (J - 3 : ℕ) u₀ (W).collar :=
    fun _ hx => ((r.skirt_box c j).reg _ (sub hx)).lower (by norm_cast; omega)
  have reg' : Ev (COn (J - 3 : ℕ) (p.collar g j - g₀) (W).collar) :=
    (hj.reg_of_sub (Ev.all reg)).mono fun h x hx => (h x hx).sub
      (((r.anchor O).field x hx.2.2).lower (by norm_cast; omega))
  have eq : Ev (EqOn (p.collar g j - u₀) (p.collar g j - g₀) (W).collar) :=
    Ev.all fun {_} {x} hx => congrArg (p.collar g j x - ·)
      (r.across_ref ((W).collar_over hx)).symm
  have low : (1 : ℕ∞) ≤ (J - 3 : ℕ) := by norm_cast; price [r.order]
  exact ⟨hj.replace (Ev.all fun hx => r.collar_dense hx) reg' eq,
    hs.replace (Ev.all fun hx => r.collar_dense hx)
      (hj.reg.mono fun h => h.lower low) (reg'.mono fun h => h.lower low) eq⟩

lemma mk_buffer (hz : Ev (Incoming p Λ (second d) g)) :
    Buffer p J a Λ D (second d) (p.collar g) where
  joins := Ev.all (collar_join p g)
  solves := hz.mono fun z => r.collar_base z D
  jet j := (r.buffer_stats c j).1
  slice j := (r.buffer_stats c j).2

lemma back {v : ℋ DiskData} (he : Ev (Enter p J Λ v d g)) :
    ∃ u : ℋ TenF,
      p.tracking O J a Λ D (second d) u ∧
      Ev (EqOn u (across g) band ∧ ClearOn (p.active O (second d) Λ u) u band) := by
  have hz : Ev (Incoming p Λ (second d) g) := by
    evt [he, c.slip.reg, c.live, r.tracking_swaps c] with he hd hs sw
    exact r.incoming hd hs sw he
  have buf := r.mk_buffer c hz
  have s : p.out_base J a Λ D (second d) :=
    ⟨r.anchor O, c.toCharges, second_slip r.long c.slip⟩
  obtain ⟨b, f, hf⟩ := r.low s buf
  obtain ⟨u, ce, hu⟩ := s.glue (r.low_march s buf hf)
  refine ⟨u, ce, ?_⟩
  evt [hu, hz, ce.live, r.tracking_swaps ce, hf.collar] with hu hz hs sw hf'
  apply hz.from_collar hs sw hf.width.2
  intro x hx hb
  obtain ⟨j, y, hy, rfl⟩ := (W).cover r.pos (band_outer hx)
  rw [Grid.tick, rad_tick] at hb
  exact (hu j hy).trans (hf' j ⟨hy.1, hb, hy.2⟩)

end Ready

/-! ### Both cylinders -/

abbrev Twin := Side → TenF

def Candidate.activeRun (p : Candidate) (d : LogField) (Λ : ℝ) (g : Twin) (s : Side) :=
  p.active s (d s) Λ (g s)

structure Flight (p : Candidate) (J : ℕ) (Λ : ℝ) (u : DiskData) (d : LogField) (g : Twin) : Prop
    extends Enter p J Λ u (d I) (g I) where
  solve (s) : Solve (p.activeRun d Λ g s) (p.scl s + d s) Λ (g s) (p.grid s).domain
  swaps (s) : Swaps s (g s) (p.grid s).domain
  high (s x) : HAt J (g s) x
  drift (s) : COn ⊤ (d s) (tube 1)
  agree : EqOn (g O) (across (g I)) band
  overlap : EqOn (d O) (d I ∘ cross O) over
  outer : ClearOn (p.activeRun d Λ g O) (g O) band

def both {E : Type} (x y : E) : Side → E
  | .inner => x
  | .outer => y

structure Ride (p : Candidate) (J : ℕ) (a : Pace) (Λ D : ℋ ℝ)
    (u : ℋ DiskData) (d : ℋ LogField) (g : ℋ Twin) : Prop where
  tracking (s) : p.tracking s J a Λ D (d s) (g s)
  flight : Ev (Flight p J Λ u d g)

lemma ev_both {q : ℋ (Side → Prop)} (h : ∀ s, Ev (q s)) : Ev (∀ s, q s) :=
  ((h I).and (h O)).mono fun h => fun | .inner => h.1 | .outer => h.2

include r in
theorem Ready.ride {α β Λ : ℋ ℝ} {u : ℋ DiskData} (ht : TwoTiny α β) (hb : Ev (|Λ| ≤ β))
    (he : Ev (Eligible u J Λ)) (hu : Ev (dataSize J (u - (p.model h).data) < β)) :
    ∃ (a : Pace) (D : ℋ ℝ) (d : ℋ LogField) (g : ℋ Twin),
      Ride p J a Λ D u d g := by
  obtain ⟨a, D, d, g, ci, entry⟩ := r.inside ht hb he hu
  obtain ⟨v, ce, hv⟩ := r.back ci entry
  have c (s) : p.tracking s J a Λ D (both d (second d) s) (both g v s) := by
    cases s
    · exact ci
    · exact ce
  refine ⟨a, D, both d (second d), both g v, c, ?_⟩
  evt [entry, hv, ev_both fun s => (c s).live, ev_both fun s => r.tracking_swaps (c s),
    ev_both fun s => (c s).high, ev_both fun s => (c s).slip.reg]
    with en hv hs sw hg hr
  exact ⟨en, hs, sw, hg, hr, hv.1, second_over en.time, hv.2⟩

/-! ### Outer vacuum through the cone -/

section
variable {b : ℝ}

local notation "S" => (slab (Iic b))
local notation "P" => (S ∩ Set.ofPred (fun x => 0 < gap h x))

section
variable {J' : ℕ∞} {G : GField} {x : X 4}
  (hh : IsHorizon J' O G (Iic b) h)
include hh

lemma plus_open (hx : x ∈ P) : P ∈ 𝓝[S] x :=
  inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds
      ((hh.reg_gap hx.1.2 (lt_trans (by price [(hh.range x hx.1.2).1])
        (sub_pos.mp hx.2))).continuousAt (lt_mem_nhds hx.2)))

lemma plus_thick : P ⊆ closure (interior P) := by
  have hs : LipDomain S := slab_lip
    (.of_convex (convex_Iic _) (by rw [interior_Iic]; exact nonempty_Iio))
  intro x hx
  have hxS : x ∈ closure (interior S) := by rw [hs.closure_interior]; exact subset_closure hx.1
  exact thick_nhds hxS (eventually_nhdsWithin_iff.mp (plus_open hh hx))

lemma plus_reach (hx : x ∈ S) (hg : 0 ≤ gap h x) : x ∈ closure (interior P) := by
  rcases lt_or_eq_of_le hg with hp|he
  · exact plus_thick hh ⟨hx, hp⟩
  have hr : rad x < 1 := (hh.rad_mem hx.2 he.symm).2.trans (by norm_num)
  refine (closure_minimal (plus_thick hh) isClosed_closure)
    (mem_closure_iff_frequently.mpr ?_)
  exact ((hh.frequently_gap_pos hg).and_eventually
    (continuous_rad.continuousAt.eventually (ge_mem_nhds hr))).mono
      (fun y hy => ⟨⟨hy.2, hy.1.1.symm ▸ hx.2⟩, hy.1.2⟩)

end

variable {j k : ℕ∞} {c Λ : ℝ} {f l : ScalF} {g : TenF} {s : Frozen}

lemma past_or_over {x : X 4} {A : Mat 4} (hx : x ∈ S) (ht : Temporal A) :
    PastFace A S x ∨ ∀ᶠ y in 𝓝[S] x, y ∈ over ∧ y 0 ≤ b := by
  rcases lt_or_eq_of_le (tube_mem.mp hx.1) with hr|hr
  · have a : x ∈ interior (tube 1) := by rwa [tube_interior]
    exact .inl (past_upper (PastFace.of_mem (mem_interior_iff_mem_nhds.mp a)) ht b)
  right
  rw [eventually_nhdsWithin_iff]
  have c : 0.5 < rad x := by rw [hr]; norm_num
  filter_upwards [continuous_rad.continuousAt.eventually (le_mem_nhds c)] with y cy hy
  exact ⟨⟨cy, hy.1⟩, hy.2⟩

lemma vacuum_ancient (hs : Solve s l Λ g S)
    (hh : IsHorizon j O (tensor g) (Iic b) h)
    (hc : Cert k O (tensor g) (Iic b) h f c) (hk : 1 ≤ k)
    (hf : ∀ x ∈ P, s.f x = 0)
    (ho : ∀ x ∈ S, x ∈ over → s.C g x = 0)
    {x} (hx : x ∈ S) (hg : 0 ≤ gap h x) :
    ric (tensor (physical l g)) x = Λ • tensor (physical l g) x := by
  have z : EqOn s.f 0 P := fun x hx => hf x hx
  have w := (hs.mono inter_subset_left).gauge_wave (plus_thick hh) z
  let B := bad (s.C g) S
  have sub : B ⊆ S := bad_subset (slab_closed isClosed_Iic)
  have compact (a b') : IsCompact (B ∩ {x | x 0 ∈ Icc a b'}) :=
    (slab_compact isCompact_Icc).of_isClosed_subset
      (bad_closed.inter (isClosed_Icc.preimage (continuous_apply 0)))
      (fun _ hy => ⟨(sub hy.1).1, hy.2⟩)
  have past (y) (hy : y ∈ B) : PastFace (tensor g y) S y := by
    rcases past_or_over (sub hy) (hs.temporal y (sub hy)) with pf|ov
    · exact pf
    refine False.elim (not_bad.mpr ?_ hy)
    filter_upwards [self_mem_nhdsWithin, ov] with z hz o
    exact ho z hz o.1
  have prop := hc.propagate_ancient hk compact sub
    (fun _ hy => hc.le_one hk hh (sub hy).2 (sub hy).1)
    (fun _ hy => hs.temporal _ (sub hy))
    (fun y hy hpos => w.descends_local (sub hy) hy (plus_open hh ⟨sub hy, hpos⟩) (past y hy))
  exact hs.vacuum hx (plus_reach hh hx hg) inter_subset_left z
    (fun y hy => zero_not_bad hy.1 (fun h => not_lt.mpr (prop y h) hy.2))

end

namespace Ready
include r

lemma model_vacuum (s : Side) (x) (hx : x ∈ tube 1) (hg : Through h s x) :
    ric ((p.model h).phys s) x = 0 := by
  have hs := (r.anchor s).solve
  let G := tensor (physical (p.scl s) (p.g s))
  suffices ric G x = (0 : ℝ) • G x from this.trans (zero_smul ..)
  cases s with
  | inner =>
    exact hs.vacuum hx (tube_thick zero_lt_one hx) Subset.rfl
      r.clear_inner.stress r.clear_inner.gauge
  | outer =>
    obtain ⟨_, _, hc, _⟩ := r.geo.radial
    refine vacuum_ancient (b := x 0) (hs.mono (fun _ hy => hy.1))
      (r.geo.null.mono (subset_univ _)) (hc.mono le_rfl (subset_univ _))
      (by norm_cast; price [r.Mbig]) ?_
      (fun _ _ ho => r.clear_outer_over.gauge ho)
      ⟨hx, le_refl (x 0)⟩ (hg rfl)
    obtain ⟨ε, hε, h⟩ := r.outer_clearance
    exact (h (fun _ hy => (neg_neg_of_pos hε).trans hy.2)
      (fun _ hy => (hs.scale _ hy.1.1).lower le_top) 0 g₀).f

theorem local_model : LocalModel (p.model h) q M J κ δ where
  toLocalGeo := r.geo
  pos := r.pos
  scale := r.scale
  periodic := r.metric_periodic
  good := good_upgrade r.good fun s => (r.high_field s).lower (by norm_cast; omega)
  horizon := r.geo.null.of_le (by norm_cast; price [r.Mbig])
  horPeriodic := r.horizon
  vacuum := r.model_vacuum
  extra := good_upgrade r.good fun s => (r.high_field s).lower (by norm_cast; omega)

end Ready

/-! ### Horizon persistence -/

section

variable {L : ℝ} {x : ℋ (X 4)} {y : X 4}
variable {k : ℕ∞}

private lemma Center.hor {u : ℋ Horizon} (cen : Center L x y) (hy : 0 < rad y)
    (hc : ∀ n : ℋ ℤ, HorCmp k u (n * L) h) : CvJet k u x h y := by
  obtain ⟨n, cv⟩ := cen
  simpa only [X.cons_tail] using hc n
    (show Cv (x 0 - n * L) (y 0) from cv.post (continuous_apply 0).continuousAt)
    (Center.tail ⟨n, cv⟩) (rad_pos.mp hy)
end

/-- Cut off the perturbation near the final time, for a full-cylinder comparison. -/
def cutoff (x : X 4) := Real.smoothTransition (247 - 500 * x 0)

def blend (v g : TenF) := cutoff • (v - g) + g

section
variable {x : X 4}

lemma blend_on (hx : x 0 ≤ 0.49) (v g) : blend v g =ᶠ[𝓝 x] v := by
  have ht : x 0 < 0.492 := by price
  filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds ht)]
    with y (hy : y 0 < _)
  have hon : 1 ≤ 247 - 500 * y 0 := by linarith only [hy]
  rw [blend, Pi.add_apply, Pi.smul_apply', cutoff, Real.smoothTransition.one_of_one_le hon,
    one_smul, Pi.sub_apply, sub_add_cancel]

lemma cutoff_off (hx : finish ≤ x 0) : cutoff =ᶠ[𝓝 x] 0 := by
  have ht : 0.494 < x 0 := by unfold finish at hx; price
  filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds ht)]
    with y (hy : _ < y 0)
  exact Real.smoothTransition.zero_of_nonpos (by linarith only [hy])

end

lemma blend_jet {k : ℕ∞} {a : ℋ ℝ} {v : ℋ TenF} {g : TenF}
    (h : JetDom k (v - g) (slab (Iic finish)) a) :
    JetDom k (blend v g - g) (tube 1) a := by
  simp only [blend, add_sub_cancel_right]
  intro x hx
  by_cases off : Ev (finish ≤ x 0)
  · refine (JetDom.zero x hx).congr ?_
    evt [off]
    filter_upwards [cutoff_off off] with y he
    rw [Pi.smul_apply', he, Pi.zero_apply, zero_smul, Pi.zero_apply]
  have hx' : Ev (x ∈ slab (Iic finish)) := by
    evt [hx, Ev.not_iff.mpr off] with hx ht
    exact ⟨hx, (not_le.mp ht).le⟩
  have c : Flat k cutoff x 1 := Gauge.Drift.smoothTransition
    ((Gauge.Drift.const 247).sub (Gauge.Drift.id.clm ((500 : ℝ) • Axes.coord (E := X 4) 0)))
  simpa only [one_mul] using! c.smul (h x hx')

local notation "earlyV" => (early O)

/-- Jet comparison on the rim. -/
def rimNear (m : ℕ) (u h : Horizon) (ε : ℝ) :=
  ∀ x : X 4, rad x = 1 → ∀ w : List (Fin 4), w.length ≤ m →
    |pds w u x - pds w h x| ≤ ε

/-- Horizon and radial certificate on the slab, uncoated. -/
structure Dock (g : TenF) (h : Horizon) (M : ℕ) (ε : ℝ) (u : Horizon) : Prop where
  graph : IsHorizon (M - 20 : ℕ) O (tensor g) earlyV u
  cert : ∃ f c, Cert (M - 20 : ℕ) O (tensor g) earlyV u f c
  near : rimNear (M - 20) u h ε
  past : ∀ η > (0 : ℝ), ∃ T, ∀ x : X 4, x 0 ≤ T → rad x = 1 → |u x - h x| ≤ η

namespace Ready

local notation "kH" => (M - 20 : ℕ)

include r

lemma attraction : IsAttractor (M - 20) O (tensor g₀) h :=
  r.geo.attractor r.Mbig r.kappa.1 (r.local_model.good.of_le
    (by norm_cast; price [r.Jbig])) r.pos r.metric_periodic r.horizon (by omega)

lemma met_reg : COn J (tensor g₀) (tube 1) :=
  fun _ hx => (r.local_model.good.good O _ hx).1

variable {a : Pace} {Λ D : ℋ ℝ} {d : ℋ ScalF} {g : ℋ TenF}
    (c : p.tracking O J a Λ D d g)

local notation "kP" => (kH + 15 : ℕ)
local notation "G" => (blend g g₀)

include c

lemma blended : JetDom kP (G - g₀) (tube 1) a.α :=
  (blend_jet c.global_jet).lower (by norm_cast; price [r.Mbig, r.Jbig])

omit c in
lemma blend_order : kP ≤ 2 * J := by price [r.Jbig, r.Mbig]

lemma blended_good : Ev (GoodSide kP O (tensor G)) := by
  evt [r.persist_both (r.blended c) a.tiny.cv r.blend_order Subset.rfl] with good
  refine ⟨fun _ hx => (good _ hx).1, ?_⟩
  intro x v hr hv h0
  obtain ⟨ht, hs⟩ := good x (tube_mem.mpr hr.le)
  have sw := hs (by rw [hr]; norm_num [innerEdge])
  exact (sw.rad_speed (by rw [hr]; norm_num) ht.2.self_of_nhds hv h0).trans (by norm_num)

private lemma cmp (n : ℋ ℤ) : MetCmp kP (tensor G) (n * p.L) (tensor g₀) := by
  intro t t₀ z z₀ ht hz hw
  have hy := disk_compact.isClosed.mem_of_tendsto hz hw
  exact (r.center_cv (r.blended c) a.tiny.cv r.blend_order (center_cons ht hz)
    (hw.mono fun h => tube_mem_cons.mpr h) (tube_mem_cons.mpr hy)).clm unpackCLM

lemma blended_past : Ev (∀ ε > (0 : ℝ), ∃ T, ∀ x ∈ tube 1, x 0 ≤ T →
      ∀ w : List (Fin 4), w.length ≤ 1 → ‖pds w (tensor G) x - pds w (tensor g₀) x‖ ≤ ε) := by
  have tr : Trail W a J (tensor g - tensor g₀) := c.trail.clm unpackCLM
  have p0 := tr.to_past r.long (by price [r.order])
    (r.met_reg.lower (by norm_cast; price [r.order]))
  evt [p0]
  intro ε he
  obtain ⟨T, hT⟩ := p0 ε he
  refine ⟨min T 0.49, ?_⟩
  intro x hx ht w hw
  obtain ⟨ht, ht'⟩ := le_min_iff.mp ht
  have e : tensor G =ᶠ[𝓝 x] tensor g :=
    (blend_on ht' g g₀).mono fun _ h => congrArg unpack h
  rw [pds_congr _ e]
  exact hT x hx ht w hw

omit c in
private lemma rim_near {u : ℋ Horizon}
    (cmp : ∀ n : ℋ ℤ, HorCmp (kH + 10) u (n * p.L) h)
    {ε : ℝ} (he : 0 < ε) : Ev (rimNear kH u h ε) := by
  refine Ev.forall_imp.mpr fun x hx => Ev.forall_words fun w hw => ?_
  obtain ⟨y, _, cen⟩ := center_tube r.pos (hx.mono fun h => tube_mem.mpr h.le)
  have ry := tendsto_nhds_unique cen.rad_cv
    (tendsto_const_nhds.congr' (hx.mono fun h => h.symm))
  have pos : 0 < rad y := ry.symm ▸ zero_lt_one
  have j := cen.hor pos cmp
  have j' := (cen.jet r.horizon (r.geo.null.reg y trivial pos)).cv w
    (by norm_cast; omega)
  exact ((j.cv w (by norm_cast; omega)).sub j').abs.eventually
    (ge_mem_nhds (by rw [sub_self, abs_zero]; exact he))

lemma dock : ∃ u : ℋ Horizon, ∀ ε : ℝ, 0 < ε → Ev (Dock g h M ε u) := by
  have hm := r.Mbig
  have hj := r.order
  have cast : (kH : ℕ∞) + 15 = kP := by norm_cast
  obtain ⟨u, hu, hcmp⟩ := persist_horizon_grid
    (by rw [cast]; exact r.blended_good c) r.attraction
    (r.geo.null.of_le (by norm_cast; omega)) p.L ⟨p.L, Ev.all ⟨r.pos, le_rfl⟩⟩
    (by rw [cast]; exact r.cmp c)
  obtain ⟨_, _, hc, hp⟩ := r.geo.radial
  obtain ⟨η, hη, _, _, step⟩ :=
    (hc.mono (j := kH) (by norm_cast; omega) Subset.rfl).stable (by norm_cast; omega)
      ((r.local_model.good.of_le (by norm_cast; omega)).good O)
      r.local_model.horizon r.pos (r.metric_periodic O) r.horizon hp
  have met := near_jets (n := 1) a.tiny
    ((c.global_jet.sub_clm unpackCLM).lower (by norm_cast; omega))
    (Ev.all fun _ hx => (r.met_reg _ hx.1).lower (by norm_cast; omega)) hη
  refine ⟨u, fun _ he => ?_⟩
  evt [r.rim_near hcmp he, r.rim_near hcmp hη, hu, met, r.blended_good c,
    r.blended_past c, c.live] with near near' hu met good past hs
  have graph : IsHorizon kH O (tensor g) earlyV u :=
    ((hu.of_le le_self_add).mono (subset_univ _)).change_metric
      (fun _ ht _ => congrArg unpack (blend_on ht g g₀).self_of_nhds.symm)
  refine ⟨graph, ⟨_, _, step _ _ _ ?_ graph ?_ ?_⟩, near,
    (hu.of_le (by norm_cast; omega)).converges
      (good.of_le (by norm_cast; omega)) r.attraction past⟩
  · intro x hx ht
    have hx' := (W).slab_sub (show x ∈ _ from ⟨hx, ht⟩)
    exact temporal_point ((hs.low _ hx').lower (by decide)) (hs.temporal _ hx')
  · exact fun _ hx ht => met _ ((W).slab_sub ⟨hx, ht⟩)
  · exact fun x hx _ w hw => near' x hx w (by omega)

end Ready

def Candidate.activePhys (p : Candidate) (d : LogField) (g : Twin) (s : Side) :=
  tensor (physical (p.scl s + d s) (g s))

def Vacuum (p : Candidate) (d : LogField) (g : Twin) (Λ : ℝ) (u : Horizon) :=
  ∀ s, ∀ x ∈ slab (early s), Through u s x →
    ric (p.activePhys d g s) x = Λ • p.activePhys d g s x

namespace Ready
include r

lemma gap_margin {u g η} (du : Dock g h M η u)
    {x} (hx : x 0 ∈ earlyV) (hg : 0 < gap u x) : -η < gap h x := by
  have pos := lt_trans (by norm_num : (0 : ℝ) < 0.24)
    ((du.graph.range x hx).1.trans (sub_pos.mp hg))
  have hz := du.near (X.cons (x 0) (ang x.tail)) (len_ang (rad_pos.mp pos))
    [] (Nat.zero_le _)
  have hn : -η ≤ u x - h x := by
    rw [du.graph.radial x, show h x = _ from r.geo.null.radial x]
    exact (abs_le.mp hz).1
  exact hn.trans_lt (sub_lt_sub_right (sub_pos.mp hg) _)

lemma vacuum {a : Pace} {Λ D : ℋ ℝ} {d : ℋ LogField}
    {g : ℋ Twin} {b : ℋ DiskData} (c : Ride p J a Λ D b d g) {ε : ℝ} (he : 0 < ε) :
    Ev (∃ u : Horizon, Dock (g O) h M ε u ∧ Vacuum p d g Λ u) := by
  obtain ⟨u, hu⟩ := r.dock (c.tracking O)
  obtain ⟨η, hη, m⟩ := r.outer_clearance
  evt [hu ε he, hu η hη, c.flight] with du dη f
  refine ⟨u, du, ?_⟩
  intro s x hx hg
  cases s with
  | inner =>
    have hx' := (Xw).slab_sub hx
    exact (f.solve I).vacuum hx' ((Xw).thick hx') Subset.rfl f.clear.stress f.clear.gauge
  | outer =>
    obtain ⟨_, _, hc⟩ := du.cert
    have hs := (f.solve O).mono (W).slab_sub
    refine vacuum_ancient hs du.graph hc (by norm_cast; price [r.Mbig]) ?_ ?_ hx (hg rfl)
    · exact (m (fun _ hy => r.gap_margin dη hy.1.2 hy.2)
        (fun _ hy => (hs.scale _ hy.1).lower le_top) Λ (g O)).f
    · exact fun _ hy ho => f.outer.gauge ⟨ho, ((W).slab_sub hy).2⟩

end Ready

end

/-!
## From readiness to the stowed theorem
-/

open Set ER E5 Wave Filter Topology

/-! ### Spacelike traces -/

section

variable {n : ℕ} {s : Frozen} {g : TenF} {x : X 4}

/-- Germ of an exact solution in an open set. -/
structure Complete (n : ℕ) (s : Frozen) (g : TenF) (x : X 4) : Prop where
  order : 16 ≤ n
  high : HAt n g x
  temporal : Temporal (tensor g x)
  aux : CAt (n + 1 : ℕ) s.a x
  lam : CAt n s.lam x
  f : CAt n s.f x
  solves : ∀ᶠ y in 𝓝 x, s.F g y = 0

lemma temporal_ev (hg : ContinuousAt g x) (ht : Temporal (tensor g x)) :
    ∀ᶠ y in 𝓝 x, Temporal (tensor g y) :=
  hg.eventually (temporal_eventually ht)

lemma low_reg (hg : HAt n g x) (hn : 16 ≤ n) : CAt 10 g x :=
  hg.cAt (k := 10) (by omega)

namespace Complete

variable (h : Complete n s g x)
include h

lemma eventually : ∀ᶠ y in 𝓝 x, Complete n s g y := by
  filter_upwards [h.high.eventually, temporal_ev h.high.continuousAt h.temporal,
    h.aux.eventually (by simp), h.lam.eventually (by simp), h.f.eventually (by simp),
    h.solves.eventually_nhds] with y h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h.order, h₁, h₂, h₃, h₄, h₅, h₆⟩

lemma low : CAt 10 g x := low_reg h.high h.order

lemma climb : Climb n s g {x} := by
  refine ⟨h.order, ?_, ?_, ?_, ?_⟩ <;> rintro _ rfl
  · exact Frozen.data_cAt (h.aux.lower (by norm_cast)) h.lam h.f
  · exact h.low
  · exact h.temporal
  · exact h.solves.self_of_nhds

lemma strong : Energy.Strong n s.qeq g x :=
  Energy.strong_of_high h.climb.level (hlAt_coe.mpr h.high)
    (h.climb.safe rfl)
    (h.eventually.mono fun _ hy => hy.climb.eq rfl)

lemma reduced : s.reduce g x = 0 := by
  simpa only [Frozen.F_eq_reduce, smul_eq_zero, normalizer_ne_zero h.temporal, false_or]
    using h.solves.self_of_nhds

end Complete

lemma det_ev {φ : VecF} (hφ : CAt ⊤ φ x) (hj : (jac φ x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, (jac φ y).det ≠ 0 :=
  (jac_reg (k := ⊤) (hφ.lower le_top)).det.continuousAt.eventually_ne hj

lemma Complete.pull {φ : VecF}
    (h : Complete n s g (φ x))
    (hφ : CAt ⊤ φ x) (hj : (jac φ x).det ≠ 0)
    (ht : Temporal (tensor (pullTen φ g) x)) :
    Complete n (pullFrozen φ s) (pullTen φ g) x := by
  have hn := h.order
  refine ⟨hn, ?_, ht, cAt_pullAux (hφ.lower le_top) hj h.aux,
    h.lam.chain (hφ.lower le_top), cAt_pullTen (hφ.lower le_top) h.f, ?_⟩
  · have hg := h.high.comp_smooth (hφ.lower le_top) (by
      intro a b e; apply Mat.mv_injective hj; rw [jac_mv, jac_mv]; exact e)
    apply (((jac_reg (hφ.lower le_top)).hAt).prod hg).postcomp
      (F := fun z => pack (Mat.pull (unpack z.2) z.1)) (by omega)
    exact ((CAt.unpack contDiffAt_snd).pull contDiffAt_fst).pack
  · filter_upwards [hφ.continuousAt.eventually h.eventually, det_ev hφ hj,
      (hφ.lower (show 3 ≤ _ from le_top)).eventually (by decide)] with y hy dj reg
    rw [Frozen.F_eq_reduce, reduce_pull reg dj (hy.low.lower (by decide))
      hy.temporal.lorentz.det (hy.aux.lower (by norm_cast; omega)),
      pullTen_eq _ (s.reduce g), hy.reduced, map_zero, smul_zero]

end

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
  {u : X 4 → E} {x : X 3}

def TraceAlong (n : ℕ) (G : X 3 → X 4) (u : X 4 → E) (x : X 3) :=
  HAt n (u ∘ G) x ∧ ∀ i, HAt (n - 1) (pd i u ∘ G) x

/-- Full-order horizontal slice regularity. -/
abbrev Horizontal (n : ℕ) (u : X 4 → E) (x : X 3) :=
  TraceAlong n (X.cons 0) u x

lemma cons_cont : ContinuousAt (X.cons 0) x :=
  (cAt_cons (k := 1) _ _).continuousAt

lemma Complete.horizontal {s g} (h : Complete n s g (X.cons 0 x)) :
    Horizontal n (fun y => (y, g y)) x := by
  have hn := h.order
  have r := h.low.lower (by decide : (1 : ℕ∞) ≤ 10)
  obtain ⟨a, b⟩ := h.strong.slices.self_of_nhds
  rw [X.cons_zero, X.tail_cons, hlAt_coe] at a
  refine ⟨(cAt_cons 0 x).hAt.prod a, fun i => ?_⟩
  suffices hg : HAt (n - 1) (slice (pd i g) 0) x by
    apply ((CAt.const (axis (X 4) i)).hAt.prod hg).congr
    filter_upwards [cons_cont.eventually (r.ev (by decide))] with y hy
    have idy : DifferentiableAt ℝ (fun z => z) (X.cons 0 y) := differentiableAt_id
    rw [Function.comp_apply, pd_prod i idy hy.diff1, pd_id]
    rfl
  revert i
  refine Fin.cases ?_ fun i => ?_
  · apply hlAt_coe.mp
    simpa using b
  · apply ((a.of_le (by omega : n - 1 + 1 ≤ n)).pd_high (by omega) i).congr
    filter_upwards [cons_cont.eventually (r.ev (by decide))] with _ hy
    exact pd_slice i hy.diff1

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma Horizontal.post (h : Horizontal n u x) (hn : 16 ≤ n)
    (hu : CAt 1 u (X.cons 0 x)) (K : E → F) (hK : CAt n K (u (X.cons 0 x)))
    {v : X 4 → F} (e : v =ᶠ[𝓝 (X.cons 0 x)] K ∘ u) :
    Horizontal n v x := by
  refine ⟨(h.1.postcomp (by omega) hK).congr (cons_cont.eventually e.symm), fun i => ?_⟩
  have hd := (h.1.of_le (by omega : n-1 ≤ n)).postcomp (by omega)
    (hK.fderiv_c (by norm_cast; omega))
  apply (hd.clm_apply (h.2 i) (by omega)).congr
  have kr := hK.lower (by norm_cast; omega : (1 : ℕ∞) ≤ n)
  filter_upwards [cons_cont.eventually (hu.ev (by decide)),
    cons_cont.eventually (hu.continuousAt.eventually (kr.ev (by decide))),
    cons_cont.eventually (pd_congr_ev i e)] with y uy ky ey
  have eq := pd_chain i ky.diff1 uy.diff1
  exact (ey.trans eq).symm

lemma Horizontal.eval (h : Horizontal n u x) (hn : 16 ≤ n) {v : X 4 → X 4}
    (hv : CAt (n - 1 : ℕ) v (X.cons 0 x)) :
    HAt (n - 1) (slice (fun y => fderiv ℝ u y (v y)) 0) x := by
  change HAt _ (fun y => fderiv ℝ u (X.cons 0 y) (v (X.cons 0 y))) x
  simp only [fderiv_eq_sum]
  rw [← Finset.sum_fn]
  exact hAt_sum fun i _ =>
    (cAt_slice (hv.clm (Axes.coord i))).hAt.smul_field (h.2 i) (by omega)

lemma Horizontal.along {φ : VecF} (h : Horizontal n (u ∘ φ) x) (hn : 16 ≤ n)
    (hu : CAt 1 u (φ (X.cons 0 x))) (hφ : CAt ⊤ φ (X.cons 0 x))
    (hj : (jac φ (X.cons 0 x)).det ≠ 0) :
    TraceAlong n (φ ∘ X.cons 0) u x := by
  refine ⟨h.1, fun i => ?_⟩
  apply (h.eval hn (((jac_reg (hφ.lower le_top)).matInv hj).mv
    (CAt.const (axis (X 4) i)))).congr
  filter_upwards [cons_cont.eventually (det_ev hφ hj),
    cons_cont.eventually (hφ.continuousAt.eventually (hu.ev (by decide))),
    cons_cont.eventually ((hφ.lower (show 1 ≤ _ from le_top)).ev (by decide))]
    with y dj uy fy
  simp only [slice, Function.comp_apply]
  rw [fderiv_comp _ uy.diff1 fy.diff1, ContinuousLinearMap.comp_apply,
    ← jac_mv, Mat.mv_inv_mv dj]
  rfl

end

section
variable {n : ℕ} {s : Frozen} {g : TenF} {F : X 3 → X 4} {x : X 3}

/-- Extend a spacelike chart. -/
lemma thicken (h : IsLorentz (tensor g (F x))) (hF : CAt ⊤ F x)
    (hp : (pullMetric F (tensor g) x).PosDef) :
    ∃ φ : VecF, φ ∘ X.cons 0 = F ∧ CAt ⊤ φ (X.cons 0 x) ∧
      (jac φ (X.cons 0 x)).det ≠ 0 ∧ Temporal (tensor (pullTen φ g) (X.cons 0 x)) := by
  obtain ⟨v, hv, _⟩ := h.exists_pos
  obtain ⟨φ, reg, e', dj, _⟩ := exists_thickening le_top hF hp hv
  have e : φ ∘ X.cons 0 = F := funext e'
  refine ⟨φ, e, reg, dj, ?_⟩
  rw [tensor_pullTen]
  rw [← e] at h hp
  apply (h.pull dj).temporal
  have sl := pullMetric_cons 0 (pullMetric φ (tensor g)) x
  rw [pullMetric, pullMetric] at sl
  rw [Function.comp_apply, ← sl]
  rwa [pullMetric, jac_comp (reg.diff le_top) ((cAt_cons _ _).diff1), Mat.pull_mm] at hp

variable {d : ScalF}

abbrev clad (d : ScalF) (g : TenF) : GField := coat d (tensor g)

lemma clad_high {z} (hg : HAt n g z) (hn : 16 ≤ n) (hd : CAt n d z) :
    HAt n (clad d g) z :=
  (CAt.hAt ((CAt.const 2).mul hd).exp).smul_field (hg.clm unpackCLM) (by omega)

/-- Spacelike trace, via a temporal coordinate change and unpulling. -/
lemma Complete.trace (h : Complete n s g (F x)) (hd : CAt n d (F x))
    (hF : CAt ⊤ F x) (hp : (pullMetric F (clad d g) x).PosDef) :
    TraceAlong n F (clad d g) x := by
  have hp' : (pullMetric F (tensor g) x).PosDef := by
    rw [pullMetric, clad, coat, Mat.smul_pull] at hp
    have b := Real.exp_pos (2 * d (F x))
    simpa only [pullMetric, inv_smul_smul₀ b.ne'] using hp.smul (inv_pos.mpr b)
  obtain ⟨φ, rfl, hφ, hj, ht⟩ := thicken h.temporal.lorentz hF hp'
  have hn := h.order
  apply Horizontal.along _ hn ((clad_high h.high hn hd).cAt (k := 1) (by omega)) hφ hj
  have h' := h.pull hφ hj ht
  apply h'.horizontal.post hn (contDiffAt_id.prodMk (h'.low.lower (by decide)))
    (fun z => Real.exp (2 * d (φ z.1)) • Mat.pull (unpack z.2) (jac φ z.1).inv)
  · let z := (X.cons 0 x, pullTen φ g (X.cons 0 x))
    have a : CAt n (fun y => d (φ y.1)) z :=
      (hd.chain (f := φ) (x := X.cons 0 x) (hφ.lower le_top)).chain
        (x := z) (f := Prod.fst) contDiffAt_fst
    have b : CAt n (fun y => (jac φ y.1).inv) z :=
      ((jac_reg (hφ.lower le_top)).matInv hj).chain (x := z) (f := Prod.fst) contDiffAt_fst
    exact ((CAt.const 2).mul a).exp.smul ((CAt.unpack contDiffAt_snd).pull b)
  · filter_upwards [det_ev hφ hj] with y hy
    change _ = _ • Mat.pull (tensor (pullTen φ g) y) _
    rw [tensor_pullTen, ← Mat.pull_mm, Mat.mm_inv hy, Mat.pull_one]
    rfl

end

/-! ### Completing to the edges

We need traces on the early slab. Secure a local completion for each point.
For inner launch past the initial face use seam-datum extension. At
the exterior cylinder rim use the overlap.
-/

section

variable {n : ℕ} {D : Set (X 4)} {s : Frozen} {l : ScalF} {Λ : ℝ}
  {g : TenF} {x : X 4}

def Opens (n : ℕ) (g : TenF) (D : Set (X 4)) (x : X 4) :=
  ∃ s v, Complete n s v x ∧ v =ᶠ[𝓝[D] x] g

lemma opens (h : Solve s l Λ g D) (hx : x ∈ D) (hn : 16 ≤ n)
    (hg : Energy.Gains n s.qeq g D x) : Opens n g D x := by
  obtain ⟨v, hv, e⟩ := hg
  have e' : v =ᶠ[𝓝[D] x] g := e.symm.mono fun _ i => congrFun i none
  have ht : Temporal (tensor v x) := by
    rw [tensor, show v x = _ from e'.eq_of_nhdsWithin hx]
    exact h.temporal x hx
  have hi := hlAt_coe.mp hv.high
  refine ⟨s, v, ⟨hn, hi, ht, (h.a x hx).lower le_top, (h.lam x hx).lower le_top,
    (h.f x hx).lower le_top, ?_⟩, e'⟩
  filter_upwards [temporal_ev hi.continuousAt ht, hi.eventually, hv.solves] with y ty iy ey
  rw [s.F_eq_acc ty ((low_reg iy hn).lower (by decide)), sub_eq_zero]
  exact ey

lemma disk_open {u : X 3 → Ten ℝ} (hu : HOn n u disk) (hn : 3 < 2 * n) :
    ∃ v, (∀ y, HAt n v y) ∧ EqOn u v disk := by
  obtain ⟨_, hL⟩ := disk_geom
  exact ⟨_, fun _ => (hu.mem.extend_high hL hn).hAt univ_mem,
    (hu.eq_extend hL hn).symm⟩

local notation "U" => (slab (early Side.inner))

lemma inner_opens (h : Solve s l Λ g U) (hn : 16 ≤ n) (hg : ∀ y, HAt n g y)
    (sw : Swaps .inner g U) (hreg : YOn n disk (ydata g 0))
    (hx : x ∈ U) : Opens n g U x := by
  apply opens h hx hn
  have pf := past_tube hx.1 (h.temporal x hx) (fun he => sw x hx (by rw [he]; norm_num [innerEdge]))
  rcases lt_or_eq_of_le (show 0 ≤ x 0 from hx.2) with ht|ht
  · refine (h.climb hn).gains hx ?_ (fun y _ => hg y)
    obtain ⟨t, a, b⟩ := pf
    exact ⟨t, a, (b.and ((continuous_apply 0).continuousAt.eventually (le_mem_nhds ht))).mono
      (fun _ ⟨e, z⟩ => ⟨fun hy => e.mp hy.1, fun hy => ⟨e.mpr hy, z⟩⟩)⟩
  obtain ⟨u, hu, eu⟩ := disk_open hreg.1 (by omega)
  obtain ⟨v, hv, ev⟩ := disk_open hreg.2 (by omega)
  refine (h.climb hn).gains_bottom hx
    ⟨_, pf, by rw [← ht]; exact Eventually.of_forall fun _ => Iff.rfl⟩
    (d := (u, v)) (hu _) (hv _) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy he
  have hz : X.cons 0 y.tail = y := by rw [ht, ← he, X.cons_tail]
  have hd : y.tail ∈ disk := hy.1
  have hr : CAt 1 g (X.cons 0 y.tail) := (low_reg (hg _) hn).lower (by decide)
  exact (congrArg (jet g (pd 0 g)) hz.symm).trans
    (jet_slice hd hr ((hu _).cAt (k := 1) (by omega))
      (eventually_mem_nhdsWithin.mono fun _ hi => eu hi) (ev hd))

end

variable {p : Candidate} {h : Horizon} {q : Orbit} {M J : ℕ} {κ δ : ℝ}
  (r : Ready p h q M J κ δ)
local notation "I" => Side.inner
local notation "O" => Side.outer
local notation "Xw" => (p.grid I)
local notation "W" => (p.grid O)

section
variable {Λ D : ℝ} {g : Twin} {b : DiskData} {d : LogField} {x : X 4}
  (f : Flight p J Λ b d g) (hn : 16 ≤ J)

include f hn

lemma Flight.opens_in (hx : x ∈ (Xw).domain) : Opens J (g I) (Xw).domain x :=
  inner_opens (f.solve I) hn (f.high I) (f.swaps I) f.reg hx

lemma Flight.opens_out (hx : x ∈ (W).domain) : Opens J (g O) (W).domain x := by
  have st := f.solve O
  have ht := st.temporal _ hx
  rcases past_or_over hx ht with pf|hb
  · exact opens st hx hn ((st.climb hn).gains hx pf (fun y _ => f.high _ y))
  have hx' := hb.self_of_nhdsWithin hx
  have hr := over_rad hx'.1
  obtain ⟨s, v, hv, e⟩ := f.opens_in hn (band_inner hx')
  have cφ : CAt ⊤ (cross O) x := cross_cAt hr.1
  have t : Tendsto (cross O) (𝓝[(W).domain] x) (𝓝[(Xw).domain] (cross O x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨cφ.continuousAt.continuousWithinAt,
      hb.mono fun _ hy => band_inner hy⟩
  have ee : pullTen (cross O) v =ᶠ[𝓝[(W).domain] x] g O :=
    ((t.eventually e).and hb).mono fun _ ⟨i, j⟩ =>
      (pullTen_congr (by rfl) i).trans (f.agree j).symm
  refine ⟨_, _, hv.pull cφ (cross_det hr) ?_, ee⟩
  rw [tensor, ee.eq_of_nhdsWithin hx]
  exact ht

lemma Flight.opens (s) (hx : x ∈ (p.grid s).domain) :
    Opens J (g s) (p.grid s).domain x := by
  cases s
  · exact f.opens_in hn hx
  · exact f.opens_out hn hx

end

section
variable {D : Set (X 4)} {x : X 4} {d : ScalF} {g : TenF}

lemma clad_good (hn : 16 ≤ J) (hg : HAt J g x) (ht : Temporal (tensor g x))
    (hd : CAt J d x) : GoodAt (J - 3 : ℕ) (clad d g) x :=
  (temporal_point (hg.cAt (by omega)) ht).smul
    ((CAt.const 2).mul (hd.lower (by norm_cast; omega))).exp (Real.exp_pos _)

def Traces (J : ℕ) (G : GField) (x : X 4) : Prop :=
  HAt J G x ∧ GoodAt (J - 3 : ℕ) G x ∧
    ∀ (F : X 3 → X 4) (y : X 3), F y = x → CAt ⊤ F y →
      (pullMetric F G y).PosDef → TraceAlong J F G y

lemma Opens.clad_ext (h : Opens J g D x) (hd : CAt J d x) :
    ∃ G, G =ᶠ[𝓝[D] x] clad d g ∧ ∀ᶠ y in 𝓝 x, Traces J G y := by
  obtain ⟨s, v, hv, e⟩ := h
  refine ⟨clad d v, e.mono (fun _ i => congrArg (fun z => _ • unpack z) i), ?_⟩
  filter_upwards [hv.eventually, hd.ev_nat] with y hy dy
  refine ⟨clad_high hy.high hy.order dy, clad_good hy.order hy.high hy.temporal dy, ?_⟩
  rintro F z rfl hF hp
  exact hy.trace dy hF hp

lemma trace_of_ext {G : GField} {F : X 3 → X 4} {z : X 3}
    (hn : 16 ≤ J) (hG : HAt J G (F z)) (hF : CAt ⊤ F z)
    (hp : (pullMetric F G z).PosDef)
    (hx : ∀ᶠ y in 𝓝 z, F y ∈ D)
    (hd : D ⊆ closure (interior D))
    (h : ∃ v, v =ᶠ[𝓝[D] (F z)] G ∧ ∀ᶠ y in 𝓝 (F z), Traces J v y) :
    TraceAlong J F G z := by
  obtain ⟨v, e, hv⟩ := h
  have t : Tendsto F (𝓝 z) (𝓝[D] (F z)) := tendsto_nhdsWithin_iff.mpr ⟨hF.continuousAt, hx⟩
  have hp' : (pullMetric F v z).PosDef := by
    rw [pullMetric, e.eq_of_nhdsWithin hx.self_of_nhds]
    exact hp
  obtain ⟨h₁, h₂⟩ := hv.self_of_nhds.2.2 F z rfl hF hp'
  refine ⟨h₁.congr (t.eventually e),
    fun i => (h₂ i).congr (t.eventually (p := fun y => pd i v y = pd i G y) ?_)⟩
  filter_upwards [self_mem_nhdsWithin, hv.filter_mono nhdsWithin_le_nhds,
    hG.eventually.filter_mono nhdsWithin_le_nhds, eventually_eventually_nhdsWithin.mpr e]
    with y hy vy Gy ey
  exact pd_eq_boundary (hd hy) ey i (vy.1.cAt (k := 1) (by omega)) (Gy.cAt (k := 1) (by omega))
end

/-! ### Cladding and reading the launch -/

def Candidate.fly (p : Candidate) (D : ℝ) (d : LogField) (g : Twin) (u : Horizon) :
    Launch where
  scl := p.scl
  g s := clad (d s) (g s)
  H := u
  D := D

section
variable {b : DiskData} {g : Twin} {Λ D ε : ℝ} {d : LogField} {u : Horizon}

local notation "L" => (p.fly D d g u)

lemma fly_phys (s) : (L).phys s = p.activePhys d g s := by
  funext x
  change Real.exp (2 * p.scl s x) • Real.exp (2 * d s x) • unpack (g s x) =
    unpack (Real.exp (2 * (p.scl s x + d s x)) • g s x)
  rw [mul_add, Real.exp_add, unpack_smul, mul_smul]

lemma coat_graph {k : ℕ∞} (h : IsHorizon k O (tensor (g O)) (early O) u) :
    IsHorizon k O ((L).g O) (early O) u :=
  ⟨h.radial, h.axis, h.reg, h.range, fun x hx he => by
    change Lightlike (Real.exp _ • _) _ (Mat.mv (Mat.inv (Real.exp _ • _)) _)
    rw [lightlike_smul (Real.exp_pos _), Mat.inv_smul, Mat.smul_mv]
    exact (h.null x hx he).smul (inv_pos.mpr (Real.exp_pos _))⟩

lemma coat_cert {k : ℕ∞} {a c} (h : Cert k O (tensor (g O)) (early O) u a c) :
    Cert k O ((L).g O) (early O) u a c :=
  ⟨h.pos, h.reg, h.rim, h.eq, h.lt, h.slope, fun x hx hr hg v hv hf =>
    h.speed x hx hr hg v hv ((future_smul (Real.exp_pos _)).mp hf)⟩

namespace Flight

variable (f : Flight p J Λ b d g) (hn : 16 ≤ J)
include f

lemma fly_data : EqOn (L).data.eval b.eval (ball 1) := by
  rw [Launch.data, fly_phys]; exact f.data

include hn

lemma clad_reg (s) : ∀ x ∈ slab (early s), HAt J ((L).g s) x :=
  fun x hx => clad_high (f.high s x) hn ((f.drift s x hx.1).lower le_top)

lemma good : GoodEarly (J - 3 : ℕ) (L).g := by
  refine ⟨fun s x hx => clad_good hn (f.high s x)
    ((f.solve s).temporal _ ((p.grid s).slab_sub hx)) ((f.drift s x hx.1).lower le_top), ?_,
    fun x hx hr => (isTime_smul (Real.exp_pos _)).mpr (f.swaps I x hx hr)⟩
  intro x hx ht
  have hb : x ∈ band := ⟨hx, ht.trans (by unfold finish; norm_num)⟩
  simp only [Candidate.fly, pullMetric, clad, coat]
  rw [tensor, f.agree hb, f.overlap hx, Mat.smul_pull, ← tensor_pullTen]
  rfl

lemma fly_ext {s x} (hx : x ∈ slab (early s)) :
    ∃ v, v =ᶠ[𝓝[(p.grid s).domain] x] (L).g s ∧ ∀ᶠ y in 𝓝 x, Traces J v y :=
  (f.opens hn s ((p.grid s).slab_sub hx)).clad_ext
    ((f.drift s x hx.1).lower le_top)

lemma fly_trace : Trace L J :=
  fun s _ _ hF hp hx => trace_of_ext hn (f.clad_reg hn s _ hx.self_of_nhds)
    hF hp (hx.mono fun _ hy => (p.grid s).slab_sub hy)
    (p.grid s).thick (f.fly_ext hn hx.self_of_nhds)

lemma past : TracePast L J :=
  fun _ hx ht => f.fly_ext (s := I) hn ⟨hx, ht.ge⟩

end Flight

structure Close (p : Candidate) (M J : ℕ) (s : Side) (G : GField) (D ε σ : ℝ) : Prop where
  near : ∀ x ∈ slab (early s), ∀ w : List (Fin 4), w.length ≤ 2 * M →
    ‖pds w G x - pds w (p.metric s) x‖ ≤ ε
  decay : ∀ t, Icc t (t + 1) ⊆ early s →
    Bound J (G - Real.exp (2 * D) • p.metric s) (slab (Icc t (t + 1))) (1 * Real.exp (-σ*|t|))

include r in
lemma Ready.tracks (f : Flight p J Λ b d g) (du : Dock (g O) h M ε u)
    (v : Vacuum p d g Λ u) (hd : |D| ≤ ε) {σ} (hs : 0 < σ)
    (c : ∀ s, Close p M J s (clad (d s) (g s)) D ε σ) :
    Tracks (p.model h) L M J Λ ε := by
  have hn : 16 ≤ J := by price [r.order]
  obtain ⟨_, _, hc⟩ := du.cert
  refine ⟨⟨r.scale.reg, r.scale.agree, f.good hn,
    coat_graph (du.graph.of_le (by norm_cast; price [r.Mbig])), f.clad_reg hn, ?_⟩,
    ⟨rfl, _, hs, 1, fun s => (c s).decay⟩, f.fly_trace hn, f.past hn, hd, fun s => (c s).near,
    coat_graph du.graph, ⟨_, _, coat_cert (hc.mono (by norm_cast; omega) Subset.rfl)⟩,
    fun x _ => du.near x, du.past⟩
  intro s
  rw [fly_phys]
  exact v s

end

namespace Ready
include r

lemma close {a : Pace} {Λ D : ℋ ℝ} {s : Side} {d : ℋ ScalF} {g : ℋ TenF}
    (c : p.tracking s J a Λ D d g) {ε : ℝ} (he : 0 < ε) :
    Ev (Close p M J s (clad d g) D ε (a.rate p.L)) := by
  have hr : COn J (p.metric s) (tube 1) :=
    fun x hx => (r.local_model.good.good s x hx).1
  have h : Trail (p.grid s) a J (tensor g - p.metric s) := c.trail.clm unpackCLM
  have hp := r.metric_periodic s
  have u := (h.coated r.pos hp hr c.toCharges c.slip (by price [r.order])).unit r.long
  have j := h.coat_uniform r.pos hp hr c.toCharges c.slip
  have t := near_jets a.tiny j
    (Ev.all fun x hx => (hr x hx.1).lower (by norm_cast; omega)) he
  evt [t, u] with t u
  exact ⟨fun x hx w hw => t x ((p.grid s).slab_sub hx) w
    (by price [r.Jbig, r.Mbig]), u⟩

omit r in
lemma exists_two : ∃ α β : ℋ ℝ, TwoTiny α β := by
  obtain ⟨a, ha, hp⟩ := exists_follows
    (Eventually.frequently (show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x from self_mem_nhdsWithin))
  have ht : Tiny a := Tiny.iff.mpr ⟨hp, ha.mono_right nhdsWithin_le_nhds⟩
  refine ⟨a, a * a, ht, hp.mono (fun h => mul_pos h h), fun hd => ?_⟩
  have hz : ordinary.Dom (1 * a) (a * a) := by simpa only [one_mul] using hd
  exact ht.small (hz.mul_cancel_right (hp.mono fun h => h.ne'))

lemma stable : Stable (p.model h) M J := by
  intro ε he
  obtain ⟨α, β, t⟩ := exists_two
  apply Ev.const_iff.mp
  refine Ev.exists_and.mpr ⟨β, t.pos, Ev.forall_imp.mpr fun Λ hl =>
    Ev.forall_imp.mpr fun b hb => Ev.imp_iff.mpr fun hu => ?_⟩
  obtain ⟨a, D, d, g, c⟩ := r.ride t (hl.mono fun hz => hz.le) hb hu
  have hd : Ev (|D| ≤ ε) := (c.tracking I).toCharges.small_height.abs.eventually
    (ge_mem_nhds (by simpa using he))
  evt [c.flight, r.vacuum c he, hd, ev_both fun s => r.close (c.tracking s) he]
    with f vac hd close
  obtain ⟨u, du, v⟩ := vac
  exact ⟨_, r.tracks f du v hd (a.rate_pos r.pos) close, f.fly_data⟩

public theorem local_result :
    LocalModel (p.model h) q M J κ δ ∧ Stable (p.model h) M J :=
  ⟨r.local_model, r.stable⟩

end Ready

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow
