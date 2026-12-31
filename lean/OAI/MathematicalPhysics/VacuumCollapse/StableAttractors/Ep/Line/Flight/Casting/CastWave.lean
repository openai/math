module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Casting.Casting
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.WaveEinsteinSuperposition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Timed

/-!
# Reconstruction and slot clipping — waves and mail

Part of `Clip`; uses basic estimates in `Casting`.

The acceleration residual and the slot commutator, and their
transformation between aligned and Eulerian fields. `known`: accuracy
for incoming beams; `docking`: outputs of a launch, including their
Cauchy data. The central estimates on the aligned side use `Bridge`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Casting

set_option autoImplicit false
open scoped Accelerate FastAdditive FastComplex

@[expose] public section
noncomputable section
open scoped Price VDom VPrice

open Packet Fifth ER PS Set Filter
open scoped Matrix.Norms.Elementwise Topology

variable [Epoch]

/-! ## Multiplication by a function of time -/

def timed (g : ℝ → ℝ) (h : CLight) : CLight :=
  fun x => g (x 0) • h x

omit [Epoch] in
theorem timed_reg {g : ℝ → ℝ} {h : CLight} {x : X 4}
    (hg : CAt 2 g (x 0)) (hh : CAt 2 h x) : CAt 2 (timed g h) x :=
  (CAt.chain (f := fun y : X 4 => y 0) hg (contDiff_apply ℝ ℝ _).contDiffAt).smul hh

section
variable (b : Birth) {y : X 4} {u v : CLight}

theorem com_time (x : X 4) : b.com x 0 = x 0 := rfl

theorem at_reg (hu : CAt 2 u y) : CAt 2 (u ∘ b.uncom) (b.com y) :=
  CAt.chain (f := b.uncom) (by simpa only [Birth.uncom_com]) (uncom_reg _ _)

variable [Cur] (l : LF)

/-- The local commutator, with the actual velocity and velocity coefficient. -/
def bell (u : CLight) : CLight := fun y =>
  deriv (deriv b.ramp) (y 0) • u y +
    deriv b.ramp (y 0) • ((2 : ℝ) • b.pt 0 u y - A1_diff b l u y)

theorem ramp_reg (s : ℝ) : CAt 2 b.ramp s := by
  rw [ramp_eq]
  exact CAt.chain Real.smoothTransition.contDiffAt (contDiffAt_id.sub contDiffAt_const)

theorem residual_ramp (hu : CAt 2 u y) :
    residual b l (timed b.ramp u) y =
      b.ramp (y 0) • residual b l u y + bell b l u y := by
  simpa only [Function.comp_apply, Birth.uncom_com] using!
    ((glass l).wave (b.com y)).timed (ramp_reg b _) (at_reg b hu)

theorem residual_sub (hu : CAt 2 u y) (hv : CAt 2 v y) :
    residual b l (u - v) y = residual b l u y - residual b l v y :=
  ((glass l).wave (b.com y)).lhs_sub (at_reg b hu) (at_reg b hv)

omit [Cur] in
theorem at_eq (h : u =ᶠ[𝓝 y] v) :
    u ∘ b.uncom =ᶠ[𝓝 (b.com y)] v ∘ b.uncom :=
  h.comp_tendsto (by simpa only [ContinuousAt, Birth.uncom_com] using
    (uncom_reg b (b.com y)).continuousAt)

theorem residual_congr (h : u =ᶠ[𝓝 y] v) :
    residual b l u y = residual b l v y :=
  ((glass l).wave (b.com y)).lhs_congr (at_eq b h)

theorem residual_window (hu : CAt 2 u y) {t : ℝ} (ht : t - 1 ≤ y 0) :
    residual b l (timed (windowFn b t) u) y =
      (1 - b.ramp (y 0)) • residual b l u y - bell b l u y := by
  have e : timed (windowFn b t) u =ᶠ[𝓝 y] u - timed b.ramp u := by
    filter_upwards [(continuous_apply 0).continuousAt.eventually (window_open b ht)]
      with v hv
    simp only [timed, hv, sub_smul, one_smul, Pi.sub_apply]
  rw [residual_congr b l e, residual_sub b l hu (timed_reg (ramp_reg b _) hu),
    residual_ramp b l hu, sub_smul, one_smul, sub_sub]

end

/-! ## Change of chart, at a regular point -/

section
variable [Cur]

theorem Charts.smooth_back (c : Charts) {x : X 4} {h : TenF}
    (hh : CAt 2 (pullTen chart h) x) : CAt 2 h (chart x) := by
  have he : pullTen chartInv (pullTen chart h) = h := by
    funext y
    rw [← pullTen_comp ((c.fw _).diff (by decide)) ((c.bw _).diff (by decide)),
      show chart ∘ chartInv = id from funext c.right, pullTen_id]
  rw [← he]
  apply cAt_pullTen ((c.bw _).lower (by decide))
  rw [c.left]; exact hh

theorem time_on (x : X 4) : chart x 0 = x 0 := rfl

/-- Pointwise good background (not assuming the vacuum equation). -/
structure Clear (l : LF) (x : X 4) : Prop extends Charts where
  temp : Temporal (unpack ((glass l).g x))
  reg : CAt 2 (glass l).g x
  aux : CAt 1 (frozen l).a (chart x)

theorem Clear.pull_lhs {l : LF} {x : X 4} (c : Clear l x)
    {h : TenF} (hh : CAt 2 (pullTen chart h) x) :
    pullTen chart ((frozen l).linF (metric l) h) x =
      pd 0 (pd 0 (pullTen chart h)) x - ((glass l).wave x).acc (pullTen chart h) x := by
  have hed : (tensor (pullTen chart (metric l)) x).det ≠ 0 :=
    c.temp.lorentz.det
  rw [tensor_pullTen, Mat.det_pull, mul_ne_zero_iff] at hed
  have hj := pow_ne_zero_iff (by decide : (2 : ℕ) ≠ 0) |>.mp hed.2
  have ht := jac_time ((c.fw x).diff (by decide)) time_on
  have hu : normalizer (metric l (chart x)) ≠ 0 := by
    rw [← normalizer_pull hj ht, ← pullTen_eq]
    exact normalizer_ne c.temp
  rw [← linF_pull ((c.fw x).lower (by decide)) hj
    (c.smooth_back c.reg) hed.1 (c.smooth_back hh) c.aux ht hu]
  exact (glass l).fr.linF_eq_acc c.temp hh

theorem Clear.pull_complex {l : LF} {x : X 4} (c : Clear l x)
    {u : CLight} (hu : CAt 2 (pullTenℂ chart u) x) :
    pullTenℂ chart (lhs l u) x =
      pd 0 (pd 0 (pullTenℂ chart u)) x - ((glass l).wave x).acc (pullTenℂ chart u) x := by
  let a := (glass l).wave x
  apply pair_ext
  · exact (c.pull_lhs (h := Re ∘ u) (hu.clm Re)).trans (a.lhs_clm Complex.reCLM hu)
  · exact (c.pull_lhs (h := Im ∘ u) (hu.clm Im)).trans (a.lhs_clm Complex.imCLM hu)

theorem recast_at (b : Birth) (u : CLight) :
    recast b u ∘ b.uncom = pullTenℂ chart u :=
  funext fun x => congrArg (pullTenℂ chart u) (b.com_uncom x)

variable {l : LF} {u : CLight} {b : Birth} {y : X 4}

/-- Covariance: component change on the Eulerian linear wave operator (`lhs`)
gives aligned operator (`residual`). This is exact. -/
theorem Clear.lhs (c : Clear l (b.com y)) (hu : CAt 2 (recast b u) y) :
    pullJ (b.com y) (lhs l u (lab b y)) = residual b l (recast b u) y := by
  have hh := at_reg b hu
  rw [recast_at] at hh
  simp only [← recast_eq, residual, recast_at]
  exact c.pull_complex hh

theorem Clear.comm (c : Clear l (b.com y)) (hu : CAt 2 (recast b u) y) :
    pullJ (b.com y) (clip b l u (lab b y)) = bell b l (recast b u) y := by
  have e : recast b (timed b.ramp u) = timed b.ramp (recast b u) := by
    funext v
    simp only [recast_eq, timed, ContinuousLinearMap.map_smul_of_tower, lab,
      Function.comp_apply, time_on, com_time]
  change pullJ (b.com y) (Line.lhs l (timed b.ramp u) _ - b.ramp (y 0) • _) = _
  rw [map_sub, ContinuousLinearMap.map_smul_of_tower, c.lhs hu,
    c.lhs (by rw [e]; exact timed_reg (ramp_reg b _) hu), e, residual_ramp b l hu]
  exact add_sub_cancel_left ..

end

/-! ## Regularity through the box -/

set_option linter.unusedSectionVars false -- uniform equipment

set_option linter.overlappingInstances false -- redundant Ladder (Prop), local for 'price'

variable [Ladder] [Equipment]
variable {b : ℋ Birth} {I : ℋ (Set ℝ)} {l : ℋ LF}
    {y : ℋ (X 4)} {t : ℋ ℝ} {u v : ℋ CLight}

theorem here_clear (hs : Sea b I) (hl : Bearing I l) (hy : Here b I y) :
    Ev (Clear l (b.com y)) := by
  have ha := hs.sail hy.time
  obtain ⟨P, e, hp⟩ := ha.make (ha.at_box hy.box)
  suffices Ev (Clear l P.z.1) from (congrArg (fun x : ℋ (X 4) => Ev (Clear l x)) e).mp this
  have hf := (Soft.content (hl hy.time)).fits hp.axis
  evt [charts, Equipment.channels.now, FlightFilm.axis_work hp.axis.center, hf.reg,
    (hl hy.time _ hp.axis.center).uc.ev_one le_top, (hf.field _ P.near_self).uc 2 le_top]
    with hc ht hw hr h hg
  refine ⟨hc, hr.metric, hg.fst.fst, ?_⟩
  exact ((ht.a_reg gStar _ hw.1).lower le_top).add h.snd.fst

theorem here_reg (hu : Rollable b I u) (hy : Here b I y) :
    Ev (CAt 2 u y) :=
  hu.ucat hy 2 le_top

/-! ## Mail recovered from a known beam -/

variable {r w : ℝ}

section
variable (hs : Sea b I) (hl : Bearing I l) (hu : Rollable b I u)
include hs hl hu

/-- The bell-to-alarm replacement. Price the velocity error by wave error. -/
theorem ring_budget (hb : Budget b I (Source.m rates-1) r (residual b l u)) :
    Budget b I (Source.m rates-1) (r+p) (bell b l u - alarm b l u) := by
  intro y hy
  have hv := lighten hs (hs.recover_vel hl hu hb) y hy
  have ha := (absent_iff_budget hs (Source.m rates-1)).mp (hs.diff_accel1 hl hu) (r+p) y hy
  refine (mul_unit ((ramp_sym b).deriv (y 0)).val
    ((mul_unit (.const 2) hv).add ha)).congr (.all ?_)
  simp only [bell, alarm, Pi.sub_apply]
  intro
  vprice! only

theorem ring_absent (hb : Absent b I (residual b l u)) :
    Absent b I (bell b l u - alarm b l u) := by
  rw [absent_iff_budget hs (Source.m rates-1)] at hb ⊢
  intro r
  exact (ring_budget hs hl hu (hb (r-p))).mono (by price only)

/-- Recording and then reconstructing in `blink` does not change the
mail calculation through any power: `rise` undoes `note` via `project`. -/
theorem record_absent :
    Absent b I (fun y => blink b l (note b l u) y - pushJ (b.com y) (alarm b l u y)) := by
  have hr := hs.roll_rise hl (hs.roll_note hl hu)
  have ha := alarm_absent hs hl (hr.sub hu hs) (hs.project hl hu)
  intro y hy
  have h₁ := push_negl (b.com y) (ha y hy)
  simp only [alarm_sub, Pi.sub_apply, map_sub] at h₁
  unfold blink
  vdom [h₁, cast_diff hs (alarm_roll hs hl hr) hy]

end

section
variable (hs : Sea b (seg b)) (hl : Bearing (seg b) l)
    (hu : Rollable b (seg b) (recast b u))
    (hk : Known b l u v r)
include hs hl hu hk

theorem known_budget :
    Budget b (seg b) (Source.m rates-1) r (residual b l (recast b u)) :=
  fun y hy => (pull_dom (b.com y) (hk.eqn ⟨hy.time, hy.box⟩)).congr (by
    evt [here_clear hs hl hy, here_reg hu hy] with hc hr
    exact hc.lhs hr)

theorem known_mail :
    Budget b (seg b) (Source.m rates-1) (r+p) (blink b l (record b l u) - v) := by
  have hb := ring_budget hs hl hu (known_budget hs hl hu hk)
  have hv : Budget b (seg b) (Source.m rates-1) r (fun y => clip b l u (lab b y) - v y) :=
    fun _ hy => hk.clip ⟨hy.time, hy.box⟩
  have ha := (absent_iff_budget hs (Source.m rates-1)).mp (record_absent hs hl hu) (r+p)
  intro y hy
  refine (((ha y hy).sub (push_dom (b.com y) (hb y hy))).add
    (hv.mono (by price only) y hy)).congr ?_
  evt [here_clear hs hl hy, here_reg hu hy] with hc hr
  rw [Pi.sub_apply, map_sub, ← hc.comm hr, hc.push_pull]
  simp only [record, Pi.sub_apply]
  vprice! only

end

variable {i : ℋ BID}

theorem known (hi : Born i) (hl : Quiet i l) (hu : OnBoard (birth i) u r)
    (hk : Known (birth i) l u v w) :
    let b : ℋ Birth := birth i
    let q : ℋ State := record b l u
    Roller b (seg b) (r + nine) q ∧
    Sized b (seg b) (w + 2*p) (flow b l q) ∧
    Budget b (seg b) (Source.m rates - 1) (w + 2*p) (blink b l q - v) := by
  obtain ⟨hr, hb⟩ := recast_roll hi hu
  have hs := sea_seg hi
  have he := bearing_seg hl
  exact ⟨(hs.roll_note he hr).renew hs (hs.note_budget he hr hb),
    (hs.recover he hr (known_budget hs he hr hk)).mono (by price only),
    (known_mail hs he hr hk).mono (by price only)⟩

/-! ## Passage through the spatial seal

`seal_solution`: clip an aligned solution and add the alarm as a source
adjustment in the residual. Then on the box (from launch time minus one)
there's no error in powers. For the spatial seal we can just use that if
a rollable error is absent (on the box) it stays absent even after applying
the wave operator (`Sea.residual_absent`, using wave factorization).
-/

theorem seal_residual (hs : Sea b I) (hl : Bearing I l)
    (hu : Rollable b I u) (hy : Here b I y) :
    K.Negl (residual b l (b.parcel.seal u) y - residual b l u y) := by
  have hv := seal_roll hs hu
  exact (hs.residual_absent hl (hv.sub hu hs) (seal_diff hs hu) y hy).congr (by
    evt [here_reg hu hy, here_reg hv hy] with hu hv
    exact residual_sub b l hv hu)

theorem seal_pt (hs : Sea b I) (hu : Rollable b I u) (hy : Here b I y) :
    K.Negl (b.pt 0 (b.parcel.seal u) y - b.pt 0 u y) := by
  have hv := seal_roll hs hu
  exact ((hv.sub hu hs).absent_pt hs (seal_diff hs hu) 0 y hy).congr (by
    evt [here_reg hu hy, here_reg hv hy] with hu hv
    exact pd_sub 0 ((at_reg b hv).diff (by decide)) ((at_reg b hu).diff (by decide)))

theorem seal_solution (hs : Sea b I) (hl : Bearing I l) (hu : Rollable b I u)
    (hb : Absent b I (residual b l u)) (hy : Here b I y) (ht : Ev (t-1 ≤ y 0)) :
    K.Negl (residual b l (b.parcel.seal (timed (windowFn b t) u)) y + alarm b l u y) := by
  have h₁ : K.Negl (residual b l (timed (windowFn b t) u) y + bell b l u y) := by
    intro r
    refine (Scale.Bd.of_dom
      (mul_unit (.sub .refl (ramp_sym b (y 0)).val) (hb y hy r).dom)).congr ?_
    evt [ht, here_reg hu hy] with ht hr
    rw [residual_window b l hr ht, sub_add_cancel]
  have h₂ := ring_absent hs hl hu hb y hy
  simp only [Pi.sub_apply] at h₂
  have hr : Rollable b I (timed (windowFn b t) u) := clock_rollable hs (window_sym b t) hu
  vdom [h₁, h₂, seal_residual hs hl hr hy]

/-! ## Returning to the laboratory frame -/

section
omit [Ladder] [Equipment]

omit [Epoch] in
def both : C →L[ℝ] Ten ℝ := (2 : ℝ) • Re

omit [Epoch] in
theorem both_negl {v : ℋ C} (hv : K.Negl v) : K.Negl (both v) := by
  vdom [hv, Ev.all (both.le_opNorm v)]

variable [Cur] (b : Birth)

def deck : X 4 → X 4 := b.uncom ∘ chartInv

def land (w : CLight) : CLight := w ∘ deck b

theorem both_lhs (l : LF) (u : CLight) (x : X 4) :
    both (lhs l u x) = (frozen l).linF (metric l) (both ∘ u) x := by
  exact (congrFun ((frozen l).linF_smul (metric l) 2 (Re ∘ u)) x).symm

theorem deck_lab (c : Charts) (y : X 4) : deck b (lab b y) = y := by
  simp only [deck, lab, Function.comp_apply, c.left _, Birth.uncom_com]

theorem lab_deck (c : Charts) (x : X 4) : lab b (deck b x) = x := by
  simp only [deck, lab, Function.comp_apply, c.right _, Birth.com_uncom]

theorem deck_cont (c : Charts) (x : X 4) : ContinuousAt (deck b) x :=
  (uncom_reg b _).continuousAt.comp (c.bw x).continuousAt

/-- Exact cancellation of the two coordinate changes. -/
theorem recast_land (c : Charts) (u : CLight) :
    recast b (land b (castBack b u)) = b.parcel.seal u := by
  funext y
  simp only [recast_eq, land, Function.comp_apply, deck_lab b c, cast_eq, c.pull_push]; rfl

end

theorem land_equation (hs : Sea b I) (hl : Bearing I l)
    (hu : Rollable b I u) (hy : Here b I y) :
    Ev (lhs l (land b (castBack b u)) (lab b y) =
      pushJ (b.com y) (residual b l (b.parcel.seal u) y)) := by
  evt [here_clear hs hl hy, here_reg (seal_roll hs hu) hy] with c h
  rw [← recast_land b c.toCharts] at h ⊢
  rw [← c.lhs h, c.push_pull]

variable {q : ℋ State} {f : ℋ Script}

/-- Returning the solution and its cutoff defect to Eulerian fields. -/
theorem land_here (hs : Sea b I) (hl : Bearing I l) (hq : Cruise b I t l f q)
    (hy : Here b I y) (ht : Ev (t-1 ≤ y 0)) :
    K.Negl (lhs l (land b (sailWave b t l q)) (lab b y) + blink b l q y) := by
  have hu := hs.roll_rise hl hq.roll
  have hb := (hs.wave hl hq.roll hq.eqn).1
  have hs' := push_negl (b.com y) (seal_solution hs hl hu hb hy ht)
  have hc := cast_diff hs (alarm_roll hs hl hu) hy
  have hv : Rollable b I (timed (windowFn b t) (rise b l q)) :=
    clock_rollable hs (window_sym b t) hu
  refine (hs'.add hc).congr ?_
  evt [land_equation hs hl hv hy] with h
  rw [map_add, ← h, add_assoc, add_sub_cancel]
  rfl

theorem land_global (hs : Sea b (stage b t)) (hl : Bearing (stage b t) l)
    (hq : Cruise b (stage b t) t l f q) (hw : Ev (window b ⊆ stage b t))
    (x : ℋ (X 4)) (ht : Ev (t-1 ≤ x 0)) :
    K.Negl ((frozen l).linF (metric l) (both ∘ land b (sailWave b t l q)) x +
      both (land b (blink b l q) x)) := by
  by_cases hy : Here b (stage b t) (deck b x)
  · refine (both_negl (land_here hs hl hq hy ht)).congr ?_
    evt [charts] with c
    rw [map_add, both_lhs, lab_deck b c]
    rfl
  · rw [here_iff, ← Ev.not_iff] at hy
    refine Scale.Negl.zero.congr ?_
    evt [charts, hy, support hs.shape hw] with c hy h
    have hc : IsClosed (zone b (stage b t)) :=
      (isClosed_Icc.preimage (continuous_apply _)).inter
        (isClosed_le X.continuous_tail.norm continuous_const)
    have hout : ∀ᶠ z in 𝓝 x, deck b z ∉ zone b (stage b t) :=
      (deck_cont b c x).eventually (hc.isOpen_compl.mem_nhds hy)
    have he : both ∘ land b (sailWave b t l q) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hout] with z hz
      simp only [Function.comp_apply, land, (h _ hz _ _).1, map_zero, Pi.zero_apply]
    rw [Frozen.linF_zero_here _ _ he, zero_add]
    simp only [land, Function.comp_apply, (h _ hy _ _).2, map_zero]

/-! ## At launch: centered coordinates

Symbols computed directly from a translated glass agree with the original
at modes, through all powers. For flight tests, use regularity (including radial plots) directly
on that translated patch.
-/

theorem fit_move {P : Patch pScope} {G : ℋ Glass} (h : P.Fits G) (v : ℋ (X 4)) :
    (P.shift (-v)).Fits (G.move v) := by
  have hn (x : ℋ (X 4)) (hx : (P.shift (-v)).near x) : P.near (x + v) := by
    have e : ∀ [Cur], x + v - P.z.1 = x - (P.z.1 + -v) := by intro; vprice! only
    simp only [Patch.near, e]
    exact hx
  refine ⟨?_, fun x hx => Gauge.Sym.translate (h.field _ (hn x hx)), fun x hx => h.time _ (hn x hx)⟩
  change Glass.Valid G ((P.z.1 + -v) + v, P.z.2)
  simp only [neg_add_cancel_right]
  exact h.valid

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : ℋ (Glass → ℝ → Z4 → E)} (ha : pScope.Regular w a)

/-- The put/fly convention. -/
def localSlice [Cur] (a : Glass → ℝ → Z4 → E) (t : ℝ) (l : LF) (z : Z3) : E :=
  a ((glass l).move (axisEvent t)) 1 (rootZ z)

theorem root_shift (t : ℝ) (z : Z3) :
    rootZ z = (X.cons t z.1 + -axisEvent t, z.2) := by
  simp only [rootZ, Line.center, axisEvent, ← sub_eq_add_neg, ← X.cons_sub, sub_self]

include ha

theorem localSlice_ok (hs : Sail b t) (hl : Soft t l)
    (hw : ∃ n : ℤ, w = n/2) (hw' : w ≤ 1) :
    SliceOK b t (localSlice a t l) 1 := by
  let v : ℋ (X 4) := axisEvent t
  let m : ℋ (Z4 → E) := a ((glass l).move v) 1
  have h : FlightOK b t (fun z => m (z.1 + -v, z.2)) 1 := by
    apply hs.ok
    intro P hp
    let Q := P.shift (-v)
    have hf := fit_move ((Soft.content hl).fits hp.axis) v
    refine ⟨?_, radial ha hf hw⟩
    have hm : K.ASym P.cap 1 m Q.z :=
      (ha.sym hf ps_one).weaken (by
        change w * P.ℓ ≤ 1
        have hh : 0 ≤ P.ℓ := by price only [show 0.96*p ≤ P.ℓ from P.lower]
        exact (mul_le_mul_of_nonneg_right hw' hh).trans
          (by price only [show P.ℓ ≤ 1.04*p from P.upper])) _ Q.box_self
    have e : ∀ [Cur] (z : Z4), z + (-v, 0) = (z.1 + -v, z.2) :=
      fun z => Prod.ext rfl (add_zero _)
    have h₁ : K.ASym P.cap 1 m (P.z + (-v, 0)) := by simp only [e]; exact hm
    simp only [← e]
    exact Gauge.Sym.translate h₁
  unfold localSlice
  have e : ∀ [Cur] (z : Z3), rootZ z = (X.cons t z.1 + -v, z.2) := root_shift t
  simp only [e]
  exact h.slice hs.air hs.shape

end

theorem put_fly (hi : Born i) (ht : Start i t) (hl : Quiet i l) :
    SliceOK (birth i) t (put t l) 1 ∧ SliceOK (birth i) t (fly t l) 1 := by
  have hs := sail hi ht
  have hb := bearing_stage hi ht hl (reach hi ht).mem
  exact ⟨localSlice_ok pScope.regular_lift hs hb ⟨-1, by norm_num⟩ (by norm_num),
    localSlice_ok pScope.regular_vel hs hb ⟨2, by norm_num⟩ le_rfl⟩

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {a : ℋ (Glass → ℝ → Z4 → A)} (ha : pScope.Regular w a)
include ha

theorem local_twin {x : ℋ (X 3)} {k : ℋ Net.Key}
    (hs : Sail b t) (hl : Soft t l)
    (hx : Ev (x ∈ b.parcel.box)) (hk : Ev (k ∈ b.parcel.band)) :
    Twin (a (glass l) 1 (mode b t x k))
      (localSlice a t l (b.pos t x, b.freq t (Net.eta k))) := by
  obtain ⟨P, e, hp, _⟩ := hs.tip hx hk
  let v : ℋ (X 4) := axisEvent t
  have hf := (Soft.content hl).fits hp.axis
  have hm := fit_move hf v
  have hm' := reg_twins ha hf hm (fun x _ => by
    change K.Negl ((glass l).film x - (glass l).film (x + -v + v))
    simp only [neg_add_cancel_right, sub_self]
    exact .zero)
  have e' : ∀ [Cur], P.z = mode b t x k := congrFun e _
  simp only [Patch.shift, e'] at hm'
  have ez : ∀ [Cur] (z : Z3), rootZ z = (X.cons t z.1 + -v, z.2) := root_shift t
  simp only [localSlice, ez]
  exact hm'

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [Join A E F] [Join.OK A E F]

theorem local_match {g : ℋ (X 4 → E)} {h : ℋ (X 3 → E)}
    (hs : Sail b t) (hl : Soft t l)
    (hg : ∀ y : ℋ (X 3), Ev (y ∈ b.parcel.box) → Twin (g (X.cons t y)) (h y))
    (x : ℋ (X 3)) (hx : Ev (x ∈ b.parcel.box)) :
    Twin (cpOpT b (a (glass l) 1) g (X.cons t x)) (cpOp b t (localSlice a t l) h x) :=
  cp_cmp hs.shape (.all rfl) (fun _ hk => local_twin ha hs hl hx hk) hg

end

/-- Reconstruction on the launch slice. -/
theorem rise_launch (hs : Reach b I t) (hl : Bearing I l) (hq : Cruise b I t l f q)
    (x : ℋ (X 3)) (hx : Ev (x ∈ b.parcel.box)) :
    Twin (rise b l q (X.cons t x)) (b.d t ^ index • cpOp b t (put t l) f x) ∧
    Twin (velo b l (rise b l q) (X.cons t x))
      (b.d t ^ index • cpOp b t (fly t l) (cpOp b t (put t l) f) x) := by
  have ha := hs.sail hs.mem
  have hb := hl hs.mem
  obtain ⟨_, hd⟩ := hs.weight index
  let u : ℋ (X 3 → C) := cpOp b t (put t l) f
  have hr (y : ℋ (X 3)) (hy : Ev (y ∈ b.parcel.box)) :
      Twin (rise b l q (X.cons t y)) (b.d t ^ index • u y) :=
    (local_match pScope.regular_lift ha hb (g := q) (h := f)
      (fun y' hy' => ⟨hq.roll.modt (.cons hs.mem hy'), hq.start y' hy'⟩) y hy).smul
      (hd hs.mem).1.modt (.all rfl)
  refine ⟨hr x hx, ?_⟩
  have ht : Twin (velo b l (rise b l q) (X.cons t x))
      (cpOp b t (fly t l) (fun y => b.d t ^ index • u y) x) :=
    local_match pScope.regular_vel ha hb (g := rise b l q)
      (h := fun y => b.d t ^ index • u y) hr x hx
  simp only [← Complex.coe_smul, cpOp_smul_right] at ht ⊢
  exact ht

/-! ## Launch data -/

section
omit [Ladder] [Equipment]
variable [Cur] (b : Birth) (t : ℝ)

/-- Real field pulled into the centered chart. -/
def cabin (w : CLight) : TenF :=
  pullTen (atTime t) (both ∘ land b w)

theorem cabin_eq (c : Charts) (u : CLight) :
    cabin b t (castBack b u) = fun x => (both ∘ (b.parcel.seal u ∘ b.uncom)) (x + axisEvent t) := by
  funext x
  have e : jac (atTime t) x = jac chart (x + axisEvent t) := by
    unfold atTime jac
    rw [fderiv_comp_add_right]
  rw [← recast_land b c, recast_at]
  let v := land b (castBack b u)
  change pullTen (atTime t) ((2 : ℝ) • (Re ∘ v)) x =
    (2 : ℝ) • pullTen chart (Re ∘ v) _
  rw [pullTen_smul, Pi.smul_apply, pullTen_eq, pullTen_eq, e]
  rfl

theorem cabin_launch (c : Charts) {x y : X 4} (e : x + axisEvent t = b.com y)
    {u : CLight} (hu : CAt 2 (b.parcel.seal u) y)
    (ht : y 0 = t) (he : t < b.slot) :
    cabin b t (castBack b (timed (windowFn b t) u)) x = both (b.parcel.seal u y) ∧
    pd 0 (cabin b t (castBack b (timed (windowFn b t) u))) x =
      both (b.pt 0 (b.parcel.seal u) y) := by
  have hw : ∀ᶠ s in 𝓝 (y 0), windowFn b t s = 1 := by
    rw [ht]
    filter_upwards [window_open b (show t-1 ≤ t from by price only), ramp_early b he] with s h₁ h₂
    rw [h₁, h₂, sub_zero]
  have ev : b.parcel.seal (timed (windowFn b t) u) =ᶠ[𝓝 y] b.parcel.seal u := by
    filter_upwards [(continuous_apply _).continuousAt.eventually hw] with z hz
    simp only [Parcel.seal, timed, hz, one_smul]
  rw [cabin_eq b t c]
  constructor
  · simp only [Function.comp_apply, e, Birth.uncom_com, ev.self_of_nhds]
  · rw [pd, fderiv_comp_add_right, e, ((at_eq b ev).fun_comp both).fderiv_eq]
    exact pd_clm _ both ((at_reg b hu).diff (by decide))

theorem slicePt_add (i : BID) (x : X 3) :
    slicePt i t x + axisEvent t = (birth i).com (X.cons t x) := by
  simp only [slicePt, axisEvent, ← X.cons_add, zero_add, sub_add_cancel, Birth.com_cons]

end

/-- Accuracy of both displacement and velocity. -/
theorem cabin_data (hs : Reach b I t) (hl : Bearing I l) (hq : Cruise b I t l f q)
    (he : Ev (t < b.slot))
    {x : ℋ (X 3)} (hx : Ev (x ∈ b.parcel.box))
    (e : Ev (y + axisEvent t = b.com (X.cons t x))) :
    K.Negl (cabin b t (sailWave b t l q) y -
      b.d t ^ index • both (cpOp b t (put t l) f x)) ∧
    K.Negl (pd 0 (cabin b t (sailWave b t l q)) y -
      b.d t ^ index • both (cpOp b t (fly t l) (cpOp b t (put t l) f) x)) := by
  have hy := Here.cons hs.mem hx
  have hu := hs.roll_rise hl hq.roll
  have hr := here_reg (seal_roll hs.toSea hu) hy
  have hu₀ := seal_diff hs.toSea hu _ hy
  have hu₁ := seal_pt hs.toSea hu hy
  have hv := (hs.wave hl hq.roll hq.eqn).2 _ hy
  simp only [Pi.sub_apply] at hu₀ hv
  obtain ⟨h₀, h₁⟩ := rise_launch hs hl hq x hx
  constructor
  · refine (both_negl (hu₀.add h₀.2)).congr ?_
    evt [charts, e, hr, he] with c e hr he
    rw [sub_add_sub_cancel, map_sub, map_smul, ← (cabin_launch b t c e hr rfl he).1]
    rfl
  · refine (both_negl (hu₁.add (hv.add h₁.2))).congr ?_
    evt [charts, e, hr, he] with c e hr he
    rw [sub_add_sub_cancel, sub_add_sub_cancel, map_sub, map_smul,
      ← (cabin_launch b t c e hr rfl he).2]
    rfl

theorem docking (hi : Born i) (ht : Start i t) (hl : Quiet i l) (hr : r ≤ 1e8)
    (hf : Packed (birth i).parcel f (K.val ^ r)) :
    Docking i t l f := by
  have hs := reach hi ht
  have hb := bearing_stage hi ht hl
  have hq := (run hi ht hl hr hf).1
  have he : Ev (t < (birth i).slot) := by
    evt [ht, lag] with ht h
    simp only [times] at ht
    simp only [Birth.slot]
    price only [ht, h]
  constructor
  · intro x hx
    simp only [swell_eq, post_eq]
    exact land_global hs.toSea hb hq (window_stage hi ht) x hx
  · intro x hx
    simp only [swell_eq]
    exact (cabin_data hs hb hq he hx (.all (slicePt_add t i x))).1
  · intro x hx
    simp only [swell_eq]
    exact (cabin_data hs hb hq he hx (.all (slicePt_add t i x))).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Casting
