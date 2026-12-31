module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticePlayed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MicroFine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS3.WaveMachineMainAzimuth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeSpinFar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBroad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Micro.Now.Headway
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticThrough
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Off-radial primary measurement

This file covers (1) velocity expansion assuming clear view; (2) symmetries
and exact optical identities; (3) angular cancellation and final velocity
theorem (`fine`).

Reflecting proof, ADS (`hgeo`, `isynth`). We work on the cleared station and
average over phase. Vary a radial probe `needle` by its y-coordinate in
primary chart units and observe the mean optical potential.

Here is its expansion in y — the self AF potential plus a linear
form from the other cells (ignoring constant terms). We measure
the error on an entire disc, precisely so that one derivative
can then be paid for easily.

* Use optical diagonalization; for the other cells insert the
  through-expansion before summing.
* The slope is defined by the *same* through fields as for the
  primary packet interaction. Group their sums over charges
  and then sites; identify with the divided-station formula.

In particular we don't need price control of derivatives of
the through-expansion remainder to begin with.

Finally:

* Pass from the potential to the measured angular velocity by
  differentiation.
* Thus the expansion and fine motion transfer, and regularity
  and exact symmetries transfer, given the remaining statements
  about fine width and exact symmetries of the potential
  (`ClearView`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Micro.Now

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave

variable [Request] [Design] [Block] [Loom]

-- Common ambient contexts for internal lemmas.

set_option linter.unusedSectionVars false

open Pack

/-! ## Probe and elementary geometry -/

abbrev YVec := Fin 3 → K

theorem pole_dir (n : KS2) : Pack.dir (pole n) = n :=
  (Pack.dir_smul (show (2 : K) ≠ 0 by norm_num) _).trans (momUnit_spec n).1

theorem needle_pair (n) (y : YVec) :
    needle n y = (pole n, spBoost y (pole n)) := by
  rw [needle, twAim, zero_smul, zero_add]
  rfl

theorem needle_cost (n) {y} (py : Price 0 y) :
    Price 0 (needle n y) := by
  rw [needle_pair]
  refine ⟨(pole_exact n).price, ?_⟩
  simpa only [add_zero] using free_spBoost.price py (pole_exact n).price

theorem needle_decomp (n : KS2) (y) :
    twTime (needle n y) = y ⬝ᵥ n.val ∧
    twImpact (needle n y) = y - (y ⬝ᵥ n.val) • n.val := by
  let t := y ⬝ᵥ n.val
  let b := y - t • n.val
  have hb : b ⬝ᵥ (Pack.dir (pole n)).val = 0 := by
    rw [pole_dir]
    simp [b, t, sub_dotProduct, smul_dotProduct, n.property]
  have hz : pole n ≠ 0 := by zprice [pole_exact n]
  have e : needle n y = twAim (pole n) t b := by
    have r := spSigma_dir (pole n)
    rw [pole_dir] at r
    rw [needle_pair, spBoost, twAim, show b = _ from sub_eq_add_neg .., add_spSigma,
      neg_spSigma, smul_spSigma, r, add_comm (spSigma y _), add_neg_cancel_left]
  rw [e]
  exact ⟨twTime_twAim hz t hb, twImpact_twAim hz t hb⟩

/-- The slope from through coefficients, evaluated on y. -/
def slope (D : Trio) (n : KS2) (y : YVec) :=
  (y ⬝ᵥ n.val) * D.second n + y ⬝ᵥ D.third n

theorem slope_opt {D : Trio} (h : D.Tangent) (n y) :
    slope D n y =
    twTime (needle n y) * D.second n + twImpact (needle n y) ⬝ᵥ D.third n := by
  rw [slope, (needle_decomp ..).1, (needle_decomp ..).2, sub_dotProduct,
    smul_dotProduct, h n, smul_zero, sub_zero]

theorem slope_lifts {P R' : Type} [Reps P R'] {U : Set P}
    {D : P → Trio} (h : Trio.Joint D U) (n y) :
    LiftsOn (fun t => slope (D t) n y) U := by
  have l : LiftsOn (fun t => D t n) U :=
    h.comp (.pair .id (.const n)) (fun _ m => m)
  exact .add (.mul (.const _) l.snd.fst)
    (.sum (fun j _ => .mul (.const _) (l.snd.snd.apply j)))

theorem slope_sum {P : Type} (μ : MeasureZ P) (D : Trio) (D' : P → Trio) (n y)
    (h : D.second n = ∫ᶻ t, (D' t).second n ∂μ)
    (h' : ∀ j, D.third n j = ∫ᶻ t, (D' t).third n j ∂μ) :
    slope D n y = ∫ᶻ t, slope (D' t) n y ∂μ := by
  simp only [slope, dotProduct, integralZ_add, integralZ_sum, integralZ_const_mul, h, h']

variable [Loft] [Vapor] [Cleared] [Through]
variable [OptNorm] [SecNorm] [Screen.Tidy] [Screen.Portal] [Turn] [Wish]
variable [ClearedSuccess] [RawAD] [LoftLaws] [HullLaw] [FitTheory]

variable [IntegrationTheory] [GenericTheory] [SiteTheory]
variable [TorusTheory] [LoadTheory] [Echo.Box.MotionTheory]
variable [OpticTheory]

def probe (n : KS2) (y : YVec) := twLoc 0 R (needle n y)

def row (n y) := tone x.boat (probe n y)

def line (n y) := note x.boat (probe n y)

/-- Diagonal sum at a named direction, variable probe. -/
def total (n y) := integralZ siteZ (line n y)

/-! ## Regular station data -/

theorem initial : x.q 0 = 0 := deck.start

theorem raw_cabin : x.boat.Cabin := ClearedSuccess.profile.cabin

abbrev budget : ℝ := c 81
abbrev room : ℝ := Bb + Jj + 0.1 * Vv

theorem R_narrow : Narrow (10^17 * budget) (Bb + Jj) R :=
  ⟨primary.1, primary.exactPrice, by zprice []⟩

theorem across_zero {i} (hi : i ≠ 0) : Pack.Across budget 0 (x.q i) :=
  initial ▸ across (Ne.symm hi)

abbrev cell (i : Site) : Sheaf := x.boat.x i

theorem plain (i) : (cell i).Plain := port.plain.site i

theorem flip (i k) : rflip (cell i k) = cell i k := (port.tight.site i).flip k

theorem small (i k) : RadSmall budget (cell i k) :=
  ⟨((plain i).band k).mono (by zprice []), (x_price i k).mono (by zprice [])⟩

theorem nice (i k) : RadNice (cell i k) := ⟨_, (plain i).band k⟩

theorem row_lifts (n y) :
    LiftsOn (Function.uncurry (row n y)) slots :=
  (sings.row.optic_lifts sings.row (.const _)).re

theorem line_lifts (n y) : Lifts (line n y) :=
  LiftsOn.integralZ_finite ((row_lifts n y).mono (fun _ m => int_readZ m.2))

/-! ## Primary site -/

theorem line_self (n) {y} (py : Price 0 y) :
    Price room ((line n y 0 - line n 0 0) - (afRead X n y - afRead X n 0)) := by
  let u := -K.log R * budMass 1 X
  have h z (p : Price 0 z) : Price room (line n z 0 - (afRead X n z + u)) := by
    have d := sings.note_self port raw_cabin primary.exactPrice.price
      (Z := needle n z) (pole_erg n) ((needle_cost n p).mono (by zprice []))
    rw [port.start, x_primary] at d
    exact d
  convert (h y py).sub (h 0 .zero) using 1
  abel

/-! ## Other sites -/

def delay (i) := 0 - x.q i

def dot (i : Site) (k : Word) : Trio := Trio.scalar fun n => (mρ (cell i k) (cell i k) n).re

/-- Share coefficients for a single charge (we don't use `first`). -/
def spark (i k) := Trio.share (delay i) R 0 (dot i k)

/-- Distant fields in raw form. -/
abbrev flare := x.boat.share true 1 0

theorem spark_second (i k n) :
    (spark i k).second n = R * (crossTime (delay i) (cell i k) (cell i k) n).re := by
  simp [spark, dot, Trio.share, crossTime]

theorem spark_third (i k n j) :
    (spark i k).third n j = R * (crossImpact (delay i) (cell i k) (cell i k) n j).re := by
  simp [spark, dot, Trio.share, crossImpact]

section

variable [TruncTheory] [MomentTheory] [OpticThroughTheory]

theorem parity (i k n) :
    mρ (cell i k) (cell i k) (-n) = mρ (cell i k) (cell i k) n := by
  rw [← (m_transport (nice i k) (nice i k)).ρ_rflip, flip]

theorem dot_good (i k) : (dot i k).Good (2*10) :=
  Trio.good_scalar ⟨fun n => congrArg KC.re (parity i k n),
    (dens_laws.regular (by norm_num) ((plain i).band k) ((plain i).band k)).re⟩

theorem dot_joint (i) : Trio.Joint (dot i) {k | IntWord k} :=
  let b : ∀ k ∈ {k | IntWord k}, RadBand 10 (cell i k) := fun k _ => (plain i).band k
  let m := dens_laws.lifts b b (plain i).lifts (plain i).lifts
  m.re.pair (.const (0, 0))

theorem spark_tangent (i k) : (spark i k).Tangent :=
  TruncTheory.shares.tangent _ _ _ (by norm_num) (dot_good i k)

theorem spark_joint {i} (hi : i ≠ 0) : Trio.Joint (spark i) {k | IntWord k} := by
  have h : Low budget (K.sin (delay i)) := across_zero hi
  exact TruncTheory.shares.joint (by norm_num) (fun _ _ => dot_good _ _)
    (fun _ _ => by zprice [h]) (.const _) (.const _) (.const _) (dot_joint i)

theorem spark_zero {i k} (e : cell i k = 0) : spark i k = 0 := by
  have q : mρ (cell i k) (cell i k) = 0 := by
    nth_rw 1 [e]
    exact (dens_laws.lin_left (nice i k)).zero
  have d : dot i k = 0 := by
    rw [dot, q, show (fun n : KS2 => ((0 : KS2 → KC) n).re) = 0 by ext; simp]
    rfl
  rw [spark, d, TruncTheory.shares.zero]

theorem spark_sum {i} (hi : i ≠ 0) (n y) :
    slope (flare i) n y = ∫ᶻ k, slope (spark i k) n y ∂gridZ := by
  rw [flare, Boat.share, ite_eq_left ⟨Ne.symm hi, (ledger.u_pos _).ne', (ledger.u_pos _).ne'⟩, port.start]
  refine slope_sum gridZ _ (spark i) _ _ ?_ ?_
  · change R * Through.totalTime (delay i) (budρ 1 (cell i)) n = _
    rw [TruncTheory.exchange.time _ _ (plain i)]
    simp only [one_pow, one_mul, spark_second, integralZ_const_mul]
  · intro j
    change R * KS2.grad (Through.impact (delay i) (budρ 1 (cell i))) n j = _
    rw [TruncTheory.exchange.impact _ _ (plain i)]
    simp only [one_pow, one_mul, spark_third, integralZ_const_mul]

theorem spark_crop {i} (hi : i ≠ 0) (n y) :
    slope (flare i) n y = ∫ᶻ k, slope (spark i k) n y ∂readZ :=
  (spark_sum hi n y).trans (gridZ_eq_readZ (slope_lifts (spark_joint hi) n y)
    (fun k _ h => (plain i).short (fun e => h (by rw [spark_zero e]; simp [slope]))))

def glint (i : Site) (k : Word) (n : KS2) :=
  (crossOpt 0 (x.q i) (x.u i) (cell i k) (cell i k) n).re

theorem row_across {i k} (hi : i ≠ 0) (hk : IntWord k) (n) {y} (py : Price 0 y) :
    Price room (row n y i k - (glint i k n + slope (spark i k) n y)) := by
  obtain ⟨U, h⟩ := narrow i
  have l : Vv ≤ U := h.3
  have g : Narrow (10^17 * budget) U (x.u i) :=
    ⟨h.pos, h.exactPrice, by zprice [l]⟩
  have pz := (needle_cost n py).mono (show -budget ≤ 0 by zprice [])
  have hz : Low budget (needle n y).1 :=
    (pole_exact n).low.mono (by zprice [])
  have a := (optic_through (by zprice []) R_narrow g (across_zero hi)
    (small i k) (small i k) (parity i k) pz hz).re
  rw [show erg (needle n y).1 = 1 from pole_erg n,
    show Pack.dir (needle n y).1 = n from pole_dir n, one_smul] at a
  simp only [KC.sub_re, KC.add_re, KC.smul_re, KC.re_sum] at a
  rw [row, sings.tone_pos _ _ _ hk g.pos, slope_opt (spark_tangent i k),
    spark_second, dotProduct]
  simp only [spark_third, mul_left_comm _ R, ← Finset.mul_sum, ← mul_add]
  exact a.mono (by zprice [l])

theorem line_across {i} (hi : i ≠ 0) (n) {y} (py : Price 0 y) :
    Price room ((line n y i - line n 0 i) - slope (flare i) n y) := by
  change Price _ ((integralZ readZ (row n y i) - integralZ readZ (row n 0 i)) - _)
  rw [spark_crop hi n y, ← integralZ_sub, ← integralZ_sub, ← zero_add room]
  refine price_integralZ_finite mass_readZ
    ((((sings.lifts_tone _ i).sub (sings.lifts_tone _ i)).sub
      (slope_lifts (spark_joint hi) _ _)).mono (fun _ => int_readZ)) ?_
  intro k m
  have hk := int_readZ m
  have a := row_across hi hk n (y := 0) .zero
  rw [show slope (spark i k) n 0 = 0 by simp [slope], add_zero] at a
  change Price _ ((row n y i k - row n 0 i k) - _)
  convert (row_across hi hk n py).sub a using 1
  abel

/-! ## Site sum, matching the paid dipole -/

theorem field_eq : x.day.sumField true x.lam = x.boat.sumField true 1 :=
  z_sq ▸ ((TruncTheory.graded deck day_cabin).inflate_sum true z_mem).symm

theorem slope_dip (n y) :
    slope dip n y = ∫ᶻ i, slope (flare i) n y ∂siteZ := by
  rw [dip, field_eq]
  refine slope_sum siteZ _ flare _ _ ?_ ?_
  · simp [Boat.sumField, Boat.selfField, Trio.integral_second, flare]
  · simp [Boat.sumField, Boat.selfField, Trio.integral_third, flare, integralZ_apply]

theorem flare_lifts (n y) : Lifts (fun i => slope (flare i) n y) :=
  slope_lifts ((TruncTheory.point (port.truncated raw_cabin)).share_joint true 0) n y

theorem flare_zero : flare 0 = 0 := by
  simp [flare, Boat.share]

theorem spike_lifts (i : Site) (a : K) :
    Lifts (fun j => if j = i then a else 0) :=
  Site.lifts_iff_ticks.mpr ⟨fun n => if n = i.tick then rep a else 0,
    fun _ => reads_ite Site.eq_tick (.rep _) .zero⟩

def remainder (n y) :=
  (total n y - total n 0) - (afRead X n y - afRead X n 0) - slope dip n y

theorem expansion (n) {y} (py : Price 0 y) :
    Price (room - Jj) (remainder n y) := by
  rw [remainder, slope_dip, ← siteZ_spike 0 (afRead X n y - afRead X n 0),
    total, total, ← integralZ_sub, ← integralZ_sub, ← integralZ_sub]
  refine price_siteZ ((((line_lifts ..).sub (line_lifts ..)).sub
    (spike_lifts ..)).sub (flare_lifts n y)) (fun i => ?_)
  obtain rfl|hi := eq_or_ne i 0
  · rw [ite_eq_left rfl, flare_zero, show slope 0 n y = 0 by simp [slope], sub_zero]
    exact line_self n py
  · rw [ite_eq_right hi, sub_zero]
    exact line_across hi n py

end

/-! ## Mean velocity

We now relate this potential to `breeze`. Phase by phase
(no need for estimates accurate through dipole order), we use
the coarse analytic width that comes with a broad probe in a fixed
station. Thus we can differentiate the mean. -/

abbrev coarse : ℝ := 10^5 * hum

def localReading (n y θ) :=
  (optic (x.boat.wave θ) (x.boat.wave θ) (probe n y)).re

theorem haar (n y) :
    integralZ Phase.haar (localReading n y) = total n y :=
  sings.diagonal _

theorem reading_lifts (n y) :
    LiftsOn (localReading n y) Phase.haar.set :=
  (sings.wave.optic_lifts sings.wave (.const _)).re.mono (Set.subset_univ _)

theorem in_radius {q} {y : YVec} (m : y ∈ disc q 0) : Price q y := by
  rw [mem_disc, sub_zero] at m
  exact m.price

theorem needle_arc (n) {g} (a : Arc g) : Arc (fun t => needle n (g t)) := by
  simp only [needle_pair]
  exact .pair (.const _) (free_spBoost.arc a (.const _))

theorem probe_arc (n) {g} (a : Arc g) : Arc (fun t => probe n (g t)) :=
  (((needle_arc n a).fst).pair ((Arc.const R).smul (needle_arc n a).snd)).linear
    (kOrth_twMove 0).equiv.toLinearMap

theorem needle_bound (n) {q y} (p : Price q y) :
    Price q (needle n y - (pole n, 0)) := by
  rw [needle_pair, Prod.mk_sub_mk, sub_self, sub_zero]
  have e := free_spBoost.price p (pole_exact n).price
  rw [add_zero] at e
  exact ⟨.zero, e⟩

theorem probe_bound (n) {q y} (p : Price q y) :
    Price q (probe n y - twBroad 0 (pole n)) := by
  rw [probe, twLoc, twBroad, ← (kOrth_twMove 0).linear.map_sub, (kOrth_twMove 0).price_iff,
    needle_pair]
  simp only [Prod.mk_sub_mk, sub_self, sub_zero]
  exact ⟨.zero, (primary.exactPrice.price.smul
    (free_spBoost.price p (pole_exact n).price)).mono (by zprice [])⟩

theorem reading_hol (n θ) :
    Hol (fun y => localReading n y θ) (disc coarse 0) := by
  have pos : 0 < hum := by zprice []
  have r := sings.wave.band θ (Set.mem_univ _)
  have h := hol_optic_broad pos r r
    ((pole_exact n).price.mono (by zprice [])) ((pole_exact n).low.mono pos.le) 0
  intro g a m
  exact (h (probe_arc n a)
    (fun _ t => (probe_bound n (in_radius (m t))).high (by zprice []))).re

def gust (n : KS2) (θ : Phase) (j : Fin 3) :=
  difZ (fun y => localReading n y θ) 0 (Pi.single j 1)

def jet (n : KS2) (j : Fin 3) :=
  difZ (total n) 0 (Pi.single j 1)

theorem gust_lifts (n) : LiftsOn (gust n) Phase.haar.set :=
  .pi (fun _ => (integrableZ_difZ_hol
    (fun _ _ => reading_hol n _) (fun _ _ => (reading_lifts ..).integrableZ)
    (NearZ.disc ..) _).lifts)

theorem gust_mean (n) : integralZ Phase.haar (gust n) = jet n := by
  funext j
  rw [integralZ_apply, jet, ← funext (haar n)]
  exact (hasDifZ_integralZ_finite_hol
    (fun _ _ => reading_hol n _) (fun _ _ => reading_lifts ..)
    (NearZ.disc ..) _).difZ.symm

theorem wind (θ n) : windRead x.boat θ n = -gust n θ + swirl n := by
  rw [swirl, ← spin_rate]
  rfl

theorem wind_lifts (n) :
    LiftsOn (fun θ => windRead x.boat θ n) Phase.haar.set := by
  simp only [wind]
  exact (gust_lifts n).neg.add (.const _)

theorem mean (n) : breeze x.boat n = -jet n + swirl n := by
  simp only [breeze, wind, integralZ_add, integralZ_neg, Phase.haar_const, gust_mean]

theorem angle [SceneRead] (θ) :
    Price (0.17 * (s 600 : ℝ)) (windRead x.boat θ - breeze x.boat) := by
  intro n
  rw [Pi.sub_apply, breeze, ← Phase.haar_const (windRead x.boat θ n),
    ← integralZ_sub, ← zero_add (0.17 * _)]
  exact price_integralZ_finite (Phase.haar_mass.symm ▸ Price.one)
    ((LiftsOn.const _).sub (wind_lifts n))
    (fun _ _ => SceneRead.wind port θ _ n)

/-! ## Transfer through a derivative -/

open scoped Matrix

abbrev zoomCost : ℝ := c 83
def centered : Set (KS2 × YVec) := {p | p.2 = 0}

abbrev spinN (a : K) (n : KS2) := KS2.rotate (KS3.az a) n
abbrev spinY (a : K) (y : YVec) := KS3.rotate (KS3.az a) *ᵥ y

/-- Remaining optical potential conditions: joint width and exact
symmetries. -/
structure ClearView : Prop where
  reg : RegularZ zoomCost (Function.uncurry total) centered
  odd (n y) : total (-n) (-y) = total n y
  axial (a n) {y} : Price 0 y → total (spinN a n) (spinY a y) = total n y

theorem swirl_odd (n) : swirl (-n) = -swirl n := by
  change cross3 β (-n.val) = -cross3 β n.val
  simpa only [neg_one_smul] using GradCalc.cross_smul β n.val (-1)

theorem swirl_spin (a n) : swirl (spinN a n) = spinY a (swirl n) := by
  have e : KS3.rotate (KS3.az a) *ᵥ β = β := by
    rw [KS3.az_mulVec]
    funext i
    fin_cases i <;> simp [β, axisZ]
  rw [swirl, swirl, spinY, GradCalc.rot_cross, e]
  rfl

def slopeLinear (D : Trio) (n : KS2) : YVec →ₗ[K] K where
  toFun := slope D n
  map_add' y z := by
    simp only [slope, add_dotProduct, add_mul]
    abel
  map_smul' t y := by
    simp [slope, smul_dotProduct, mul_add, mul_assoc]

theorem scope {y} (m : y ∈ disc zoomCost (0 : YVec)) : Price 0 y :=
  (in_radius m).mono (by zprice [])

theorem af_hol (n) : Hol (afRead X n) (disc zoomCost 0) := by
  have e : afRead X n = fun y => integralZ readZ (afTone X 0 (needle n y)) :=
    funext fun _ => GoodAF.crop PX _ _
  rw [e]
  intro g a m
  have z := m zero_mem_delta
  refine arc_integralZ_finite (fun k _ => ?_)
    (fun _ _ => (GoodAF.lifts PX _ _).mono (fun _ => int_readZ))
  have b := (PX.band k).band
  refine (arc_afOpt_probe (by norm_num) (fun _ _ => b) (fun _ _ => b) (.const _) (.const _)
    (.const 0) (needle_arc n a) ((needle_cost n (scope z)).mono (by norm_num))
    ((pole_exact n).low.mono (by norm_num)) (fun _ t => ?_)).re
  exact ((needle_bound n (in_radius (m t))).sub_trans
    (needle_bound n (in_radius z)).sub_symm).high (by zprice [])

variable [ArcTheory]

theorem zoom_slice {f : KS2 → YVec → K}
    (h : RegularZ zoomCost (Function.uncurry f) centered) (n) :
    Hol (f n) (disc zoomCost 0) :=
  fun _ a m => h.hol (n, 0) rfl ((Arc.const n).pair a)
    (fun _ t => mem_kBall_prod.mpr ⟨mem_kBall, m t⟩)

namespace ClearView

variable (h : ClearView)
include h

theorem zoom (n) : Hol (total n) (disc zoomCost 0) :=
  zoom_slice h.reg n

theorem jet_apply (n y) : jet n ⬝ᵥ y = difZ (total n) 0 y := by
  let L := ((h.zoom n).atZ (NearZ.disc ..)).difZLinear
  have e : ∑ j, y j • (Pi.single j 1 : YVec) = y := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [dotProduct_comm]
  have d := congrArg L e
  simp only [map_sum, map_smul] at d
  exact d

theorem jet_odd (n) : jet (-n) = -jet n := by
  funext j
  rw [← dotProduct_single_one (jet _) j, ← dotProduct_single_one (-jet n) j,
    neg_dotProduct, ← dotProduct_neg, h.jet_apply, h.jet_apply]
  exact difZ_congr_line (Filter.Eventually.of_forall fun _ => by
    rw [zero_add, zero_add, smul_neg, ← h.odd n, neg_neg])

theorem jet_spin (a n) : jet (spinN a n) = spinY a (jet n) := by
  have d y : jet (spinN a n) ⬝ᵥ spinY a y = spinY a (jet n) ⬝ᵥ spinY a y := by
    unfold spinY
    rw [KS3.rotate_dot, h.jet_apply, h.jet_apply]
    obtain ⟨q, pq⟩ := exists_price y
    refine difZ_congr_line ((eventually_high_nhdsZ (-q)).mono fun t pt => ?_)
    rw [zero_add, zero_add, ← Matrix.mulVec_smul]
    exact h.axial a n (neg_add_cancel q ▸
      (show Price (-q) t by simpa only [sub_zero] using pt.price).smul pq)
  funext j
  have g := d ((KS3.rotate (KS3.az a))ᵀ *ᵥ Pi.single j 1)
  simpa only [spinY, GradCalc.rot_unrot, dotProduct_single_one] using g

theorem breeze_odd (n) : breeze x.boat (-n) = -breeze x.boat n := by
  rw [mean, mean, h.jet_odd, swirl_odd]
  abel

theorem breeze_spin (a n) : breeze x.boat (spinN a n) = spinY a (breeze x.boat n) := by
  rw [mean, mean, h.jet_spin, swirl_spin]
  simp [spinY, Matrix.mulVec_add, Matrix.mulVec_neg]

theorem breeze_width [KmanTheory] :
    RegularZ (c 85) (breeze x.boat) Set.univ := by
  have p : RegularZ zoomCost jet Set.univ := by
    have u : RegularZ zoomCost (fun n : KS2 => (n, (0 : YVec))) Set.univ :=
      .pair .id' (.const 0)
    refine .pi fun i => ?_
    have d := (h.reg.difZ_snd (.const (Pi.single i 1))).comp u
      (fun _ _ => rfl)
      (fun _ _ _ m => mem_kBall_prod.mpr ⟨m, mem_disc_self⟩)
    exact d
  have r : RegularZ zoomCost swirl Set.univ :=
    GradCalc.reg_cross (.const _) ((tightZ_ksph_val _).regularZ (by zprice []))
  rw [funext mean]
  exact (p.neg.add r).weaken (by zprice [])

variable [TruncTheory] [MomentTheory] [OpticThroughTheory]

theorem hol_error (n) : Hol (remainder n) (disc zoomCost 0) :=
  (((h.zoom n).sub (.const _)).sub ((af_hol n).sub (.const _))).sub
    (Hol.id.linear (slopeLinear dip n))

theorem error_rate (n j) :
    difZ (remainder n) 0 (Pi.single j 1) =
      jet n j - -afWind X n j - slope dip n (Pi.single j 1) := by
  have m := NearZ.disc zoomCost (0 : YVec)
  let e : YVec := Pi.single j 1
  have a := ((h.zoom n).atZ m).hasDifZ e
  have b := ((af_hol n).atZ m).hasDifZ e
  have c : HasDifZ (slope dip n) 0 e (slope dip n e) :=
    HasDifZ.id.linear (slopeLinear dip n)
  have d := (((a.sub (.const (total n 0))).sub (b.sub (.const (afRead X n 0)))).sub c).difZ
  rw [sub_zero, sub_zero] at d
  rw [afWind, neg_neg]
  exact d

theorem arrives : Arrives := by
  intro n j
  have p : Price 0 (Pi.single j 1 : YVec) := by
    intro i
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  have d := ((h.hol_error n).price_difZ_disc (fun _ m => expansion n (scope m))
    mem_disc_self p).neg.mono (show fineMark ≤ _ from by zprice [])
  rw [h.error_rate, slope, single_one_dotProduct, single_one_dotProduct, mul_comm] at d
  rw [Pi.sub_apply, mean, bearing, add_sub_add_right_eq_sub]
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  convert d using 1
  abel

end ClearView

end

/-!
# Fine width and exact optics identities at a needle

Reflecting proof (ADS `hgeo`, `isynth`). Here we prove fine width and exact
symmetries of the mean optical potential, then conclude the micro
claims for primary velocity. We

* Vary the probe through the local primary chart. We must lift through
  the spinor phase ambiguity and can then use fine analytic width for each
  diagonal entry before summing: self-chart width, or through-plane width
  (horizontal probes).
* Establish exact transformation identities of these probes: spatial
  parity and spins.
* Combine the latter identity with the lattice angular cancellation
  mechanism. Moving sites can use the extra width available when
  probing a diagonal that is more separated from the primary chart.
-/

section

open ZoomCalc Wave

variable [Request] [Design] [Block] [Loom]

-- Common ambient context for internal station lemmas.

set_option linter.unusedSectionVars false

variable [Loft] [Vapor] [Cleared] [Through]
variable [OptNorm] [SecNorm] [Screen.Tidy] [Screen.Portal] [Turn] [Wish]
variable [ClearedSuccess] [RawAD] [LoftLaws] [HullLaw] [FitTheory]

open Pack
open scoped Matrix

/-! ## Spinor over the probe -/

open Cusp.Light (Point quill)

def point (z y) := twLoc 0 R (quill z y)

theorem point_pole (n y) : point (pole n) y = probe n y := by
  rw [probe, needle_pair]; rfl

theorem point_wall (z y) : point z y = twWall (quill z (R • y)) := by
  rw [point, twLoc, twMove_eq_twRot, twRot_zero, quill, quill, free_spBoost.smul_left]

theorem horizontal (z y) : twHorizontal (point z y) := by
  rw [point_wall, twHorizontal_iff_twX,
    kSympl_twWall.twX_eq (fun _ _ => (twPhase_twWall ..).symm),
    ← twHorizontal_iff_twX]
  have h := twHorizontal_twAim z 0 (R • y)
  rw [twAim, zero_smul, zero_add] at h
  exact h

theorem point_spin (a z y) :
    point (spin (KS3.az a) z) (spinY a y) =
    twWall (twSpin (KS3.az a) (twCenter (point z y))) := by
  rw [point_wall, point_wall, twCenter_twWall, Cusp.Light.twSpin_quill, Matrix.mulVec_smul]

def twice (z : KS3) := (2 : K) • z.val

theorem twice_point {n} {z : KS3} (e : Pack.dir z.val = n) : Point n (twice z) :=
  e ▸ Cusp.Light.point_two z

theorem pole_point (n) : Point n (pole n) := Cusp.Light.point n

variable [OpticTheory]

def focus (Z : Zond) (a : WallOsc) := (optic a a Z).re

theorem focus_phase {a : WallOsc} (ha : SoftZ a)
    {n z} (h : Point n z) (y : YVec) :
    focus (point z y) a = focus (probe n y) a := by
  obtain ⟨θ, g⟩ := h.phase (R • y)
  rw [Cusp.Light.needle_eq] at g
  rw [← point_pole, point_wall, point_wall]
  change twPhase θ _ = quill (pole n) _ at g
  rw [← g, ← twPhase_twWall]
  exact congrArg KC.re (optic_twPhase ha ha _ _).symm

theorem focus_spin {a b : WallOsc} (ha : SoftZ a) (hb : SoftZ b) (t : K)
    (h : b = wspin (KS3.az t) a) (n y) :
    focus (probe (spinN t n) (spinY t y)) b = focus (probe n y) a := by
  have g : Point (spinN t n) (spin (KS3.az t) (pole n)) := (pole_point n).spin _
  rw [← focus_phase hb g, point_spin, point_pole, focus, h, optic_wspin ha ha]
  rfl

theorem point_invert (z y) :
    twFlip (twRot (-K.pi) (point z y)) =
      twPhase (-(K.pi/2)) (point (antip z) (-y)) := by
  have e : twRot (-K.pi) (quill z (R • y)) = (spBoost (R • y) z, -z) := by
    simp [quill, twRot, neg_div]
  rw [point_wall, point_wall, ← twMove_eq_twRot, twMove, Function.comp_apply, e,
    twFlip_twWall, twPhase_twWall]
  have h : antip (spBoost (R • y) z) = spBoost (-(R • y)) (antip z) :=
    congrArg Prod.snd (Cusp.Light.antip_quill z (R • y))
  simp only [kOrth_flip.linear.map_neg, kOrth_spK.linear.map_neg,
    neg_neg, spK_flip, h, twPhase, quill, smul_neg]

theorem focus_invert
    {a : WallOsc} (ha : SoftZ a) (e : winvert a = a) (n y) :
    focus (probe (-n) (-y)) a = focus (probe n y) a := by
  rw [← focus_phase ha (pole_point n).antip, focus,
    ← optic_twPhase ha ha (-(K.pi/2)), ← point_invert, point_pole,
    optic_twFlip ha ha, ← optic_winvert ha ha, e, ← twRot_add, add_neg_cancel, twRot_zero]
  rfl

/-! ## Fine width -/

variable [IntegrationTheory] [GenericTheory] [SiteTheory] [ArcTheory]
variable [TorusTheory] [LoadTheory] [Echo.Box.MotionTheory]
variable [InstallTheory] [KmanTheory]

theorem lifts_focus {P S : Type} [Reps P S]
    {n : P → KS2} {y : P → YVec} {s : Set P} {a : P → WallOsc} {q}
    (hn : LiftsOn n s) (hy : LiftsOn y s) (ha : Roll q a s) :
    LiftsOn (fun t => focus (probe (n t) (y t)) (a t)) s := by
  let U : Set (P × KS3) := {t | t.1 ∈ s ∧ Pack.dir t.2.val = n t.1}
  have b := ha.comp (t := U) (.fst .id) (fun _ m => m.1)
  have z : LiftsOn (fun t => twice t.2) U :=
    (LiftsOn.const (2 : K)).smul ((LiftsOn.snd .id).ksph_val)
  have g : LiftsOn (fun t => point (twice t.2) (y t.1)) U := by
    simp only [point_wall]
    exact (z.pair (free_spBoost.lifts ((LiftsOn.const R).smul
      (hy.comp (.fst .id) (fun _ m => m.1))) z)).linear kOrth_twWall.equiv.toLinearMap
  refine liftsOn_descend_dir hn ((b.optic_lifts b g).re.congr fun t m => ?_)
  exact focus_phase (b.band t m).softZ (twice_point m.2) _

theorem joint_row {P S : Type} [Reps P S] {s : Set P}
    {n : P → KS2} {y : P → YVec} {i : P → Site} {k : P → Word}
    (hn : LiftsOn n s) (hy : LiftsOn y s)
    (hi : LiftsOn i s) (hk : LiftsOn k s) (m : ∀ t ∈ s, IntWord (k t)) :
    LiftsOn (fun t => row (n t) (y t) (i t) (k t)) s :=
  lifts_focus hn hy (sings.row.comp (hi.pair hk) m)

theorem joint_line {P S : Type} [Reps P S] {s : Set P}
    {n : P → KS2} {y : P → YVec} {i : P → Site}
    (hn : LiftsOn n s) (hy : LiftsOn y s)
    (hi : LiftsOn i s) :
    LiftsOn (fun t => line (n t) (y t) (i t)) s :=
  .integralZ_finite (joint_row (hn.comp (.fst .id) (fun _ m => m.1))
    (hy.comp (.fst .id) (fun _ m => m.1))
    (hi.comp (.fst .id) (fun _ m => m.1))
    (.snd .id) (fun _ m => int_readZ m.2))

theorem lifts_total : Lifts (Function.uncurry total) :=
  LiftsOn.integralZ_finite (joint_line (.fst (.fst .id)) (.snd (.fst .id)) (.snd .id))

abbrev slack (p : ℝ) := 10^8 * p

/-- Small motion through probe space. -/
structure Path (p : ℝ) (n : K → KS2) (y : K → YVec) : Prop where
  an : Arc n
  ay : Arc y
  py : Price 0 (y 0)
  ny : ∀ t ∈ delta, High (slack p) ((n t).val - (n 0).val)
  yy : ∀ t ∈ delta, High (slack p) (y t - y 0)

/-- Width budget for probing one diagonal. -/
structure Margin (p : ℝ) (i : Site) : Prop where
  enough : 10 ≤ p
  case_ : (i = 0 ∧ p = budget) ∨ (Pack.Across p 0 (x.q i) ∧ p ≤ budget)

theorem margin (i) : Margin budget i :=
  ⟨by zprice [], (eq_or_ne i 0).imp (fun h => ⟨h, rfl⟩)
    (fun h => ⟨across_zero h, le_rfl⟩)⟩

theorem arc_row {p i k} {n : K → KS2} {y : K → YVec}
    (h : Path p n y) (m : Margin p i) (hk : IntWord k) :
    Arc (fun t => row (n t) (y t) i k) := by
  have hp : 0 < p := lt_of_lt_of_le (by norm_num) m.enough
  obtain ⟨z, az, nz, sz⟩ := lift_arc_dir h.an
  let s := fun t => twice (z t)
  let Z := fun t => quill (s t) (y t)
  have es (t) : ExactPrice 0 (s t) := (twice_point rfl).exact
  have a : Arc s := (Arc.const (2 : K)).smul az.ksph_val
  have aZ : Arc Z := a.pair (free_spBoost.arc h.ay a)
  have pZ : Price (-p) (Z 0) := by
    have g := free_spBoost.price h.py (es 0).price
    rw [add_zero] at g
    exact (show Price 0 (Z 0) from ⟨(es 0).price, g⟩).mono (neg_nonpos.mpr hp.le)
  have lZ : Low p (Z 0).1 := (es 0).low.mono hp.le
  have mZ (t) (ht : t ∈ delta) : High (10^7 * p) (Z t - Z 0) := by
    have b : Price (slack p) (s t - s 0) := by
      rw [show s t - s 0 = (2 : K) • ((z t).val - (z 0).val) from (smul_sub ..).symm]
      have c := sz (slack p) (by unfold slack; positivity) t (h.ny t ht)
      simpa using (Price.ofNat (A := K) 2).smul c.price
    refine Price.high (p := slack p) ⟨b, ?_⟩ (mul_lt_mul_of_pos_right (by norm_num) hp)
    exact free_spBoost.price_sub h.py (es t).price (h.yy t ht).price b (by rw [add_zero])
      (by rw [zero_add])
  have b : ∀ _ ∈ delta, Band p (cell i k) :=
    fun _ _ => ((plain i).band k).band.mono m.enough m.enough
  have g : Arc (fun t => optic (inst (x.q i) (x.u i) (cell i k)) (inst (x.q i) (x.u i) (cell i k))
      (point (s t) (y t))) := by
    rcases m.case_ with ⟨rfl,rfl⟩|⟨ha,le⟩
    · rw [initial]
      exact arc_optic_self hp R_narrow b b (.const _) (.const _) aZ pZ lZ mZ 0
    · exact arc_optic_across hp (.const _) (.const _) (.const _) (.const _)
        (ledger.u_pos i) (fun _ _ => by rw [div_self (ledger.u_pos i).ne', sub_self]; exact .zero)
        ha (fun _ _ => by rw [sub_self]; exact .zero) (fun _ _ => by rw [sub_self]; exact .zero)
        (fun _ _ => primary.exactPrice.price.mono (by zprice [le]))
        b b (.const _) (.const _) aZ pZ lZ mZ (fun _ _ => horizontal ..)
  have score Z' := sings.tone_pos Z' i k hk (ledger.u_pos i)
  refine ((Arc.const (x.u i)).mul g.re).congr fun t ht => ?_
  exact (score _).symm.trans (focus_phase (sings.row.band (i,k) hk).softZ
    (twice_point (nz t ht)) _)

theorem arc_line {p i} {n : K → KS2} {y : K → YVec}
    (h : Path p n y) (m : Margin p i) :
    Arc (fun t => line (n t) (y t) i) :=
  arc_integralZ_finite (fun _ hk => arc_row h m (int_readZ hk))
    (fun _ _ => (sings.lifts_tone _ _).mono (fun _ => int_readZ))

theorem reg_total : RegularZ zoomCost (Function.uncurry total) centered := by
  refine ⟨lifts_total.mono (Set.subset_univ _), ?_⟩
  rintro ⟨n, y⟩ (e : y = 0) g a m
  subst y
  have m₁ {t} (ht : t ∈ delta) : High (slack budget) ((g t).1.val - n.val) :=
    High.mono ((mem_kBall_prod.mp (m ht)).1) (by zprice [])
  have m₂ {t} (ht : t ∈ delta) : High (slack budget) ((g t).2 - 0) :=
    High.mono ((mem_kBall_prod.mp (m ht)).2) (by zprice [])
  have p : Path budget (fun t => (g t).1) (fun t => (g t).2) :=
    ⟨a.fst, a.snd, scope (mem_kBall_prod.mp (m zero_mem_delta)).2,
      fun _ ht => (m₁ ht).sub_trans (m₁ zero_mem_delta).sub_symm,
      fun _ ht => (m₂ ht).sub_trans (m₂ zero_mem_delta).sub_symm⟩
  exact arc_integralZ_finite (fun i _ => arc_line p (margin i)) (fun _ _ => line_lifts ..)

/-! ## Independent diagonal -/

open scoped ComplexConjugate

def echo (q u : K) (n : KS2) (y : YVec) (f : Rad) :=
  u * focus (probe n y) (inst q u f)

theorem focus_scale (Z) {a : WallOsc} (h : SoftZ a) (t : K) :
    focus Z (t • a) = t^2 * focus Z a := by
  have g : SoftZ (t • a) := h.const_smul t
  have e : optic (t • a) (t • a) Z = t • optic a (t • a) Z :=
    (optic_lin g Z).smulK h t
  have d : optic a (t • a) Z = t • optic a a Z :=
    (optic_anti h Z).smulK h t
  rw [focus, e, d, smul_smul, ← sq, KC.smul_re, focus]

theorem focus_modulate (Z) {a : WallOsc} (h : SoftZ a) (t : K) :
    focus Z (KC.phase t • a) = focus Z a := by
  let z := KC.phase t
  have g : SoftZ (z • a) := h.const_smul z
  have e : optic (z • a) (z • a) Z = z • optic a (z • a) Z :=
    (optic_lin g Z).smul h z
  have d : optic a (z • a) Z = conj z • optic a a Z :=
    (optic_anti h Z).smul h z
  rw [focus, e, d, smul_smul, KC.conj_phase, ← KC.phase_add, add_neg_cancel,
    KC.phase_zero, one_smul, focus]

variable {q u : K} {f : Rad}

theorem echo_scale (hu : 0 < u) (hf : SoftZ f) (n y) (t : K) :
    echo q u n y (t • f) = t^2 * echo q u n y f := by
  have j := install q hu
  rw [echo, j.lin.smulK hf, focus_scale _ (j.soft hf), echo, mul_left_comm]

theorem echo_turn (hu : 0 < u) (hf : SoftZ f) (n y a t) :
    echo q u (spinN a n) (spinY a y) (KC.phase t • rspin (KS3.az a) f) =
    echo q u n y f := by
  have j := install q hu
  have g : SoftZ (rspin (KS3.az a) f) := (kOrth_spin _).soft_comp hf
  rw [echo, j.lin.smul g, focus_modulate _ (j.soft g),
    focus_spin (j.soft hf) (j.soft g) a (j.inst_rspin hf _), echo]

/-! ## Parity -/

theorem row_echo {k} (hk : IntWord k) (n y i) :
    row n y i k = echo (x.q i) (x.u i) n y (cell i k) :=
  sings.tone_pos _ i k hk (ledger.u_pos i)

theorem row_invert
    {k} (hk : IntWord k) (n y i) : row (-n) (-y) i k = row n y i k := by
  have j := install (x.q i) (ledger.u_pos i)
  have g := j.inst_rflip (nice i k).ess
  rw [flip] at g
  rw [row_echo hk, row_echo hk, echo, echo, focus_invert
    (j.soft ((plain i).band k).band.softZ) g.symm]

theorem odd_total (n y) : total (-n) (-y) = total n y :=
  integralZ_congr (fun _ _ => integralZ_congr (fun _ m => row_invert (int_readZ m) ..))

/-! ## Divided expression for angular cancellation -/

theorem soft_day (i k) : SoftZ (x.X i k) :=
  ((deck.plain.site i).band k).band.softZ

theorem row_dose {k} (hk : IntWord k) (n y i) :
    row n y i k = (x.lam i)^satDeg k * echo (x.q i) (x.u i) n y (x.X i k) := by
  have d : (x.z i)^2 = x.lam i := congrFun z_sq i
  rw [row_echo hk, show cell i k = (x.z i)^satDeg k • x.X i k from rfl,
    echo_scale (ledger.u_pos i) (soft_day i k), pow_right_comm, d]

theorem row_turn {k} (hk : IntWord k) (n y i a) :
    row n y i k = (x.lam i)^satDeg k * echo (x.q i) (x.u i) (spinN a n) (spinY a y)
      (Sheaf.turn (Loft.wind i) a (x.X i) k) := by
  rw [row_dose hk, Sheaf.turn, Sheaf.act,
    echo_turn (ledger.u_pos i) (soft_day i k)]

theorem row_axial {i k} (hk : IntWord k) (m : Loft.tilt i = 0) (a n y) :
    row (spinN a n) (spinY a y) i k = row n y i k := by
  have h := coast.self_regular.tip i
  rw [m, Sheaf.tilt_zero_iff] at h
  rw [row_dose hk, row_turn hk n y i a, h a]

theorem row_bound {k} (hk : IntWord k) (n) {y} (py : Price 0 y) (i) :
    Price (-(10^7 * budget)) (row n y i k) := by
  have pp : Price 0 (probe n y) :=
    (kOrth_twMove _).price_iff.mpr ⟨(needle_cost n py).1,
      (primary.exactPrice.price.smul (needle_cost n py).2).mono (by zprice [])⟩
  obtain ⟨U, h⟩ := narrow i
  have g : Narrow (10^17 * budget) U (x.u i) :=
    ⟨h.pos, h.exactPrice, (show _ ≤ Vv by zprice []).trans h.3⟩
  have b := (price_optic_self (by zprice []) g (small i k) (small i k)
    (pp.mono (by zprice [])) (x.q i)).re
  rw [KC.smul_re] at b
  rw [row_echo hk]
  exact b

theorem line_bound (n) {y} (py : Price 0 y) (i) :
    Price (-(10^7 * budget)) (line n y i) := by
  rw [← zero_add (-(10^7 * budget))]
  exact price_integralZ_finite mass_readZ
    ((sings.lifts_tone _ _).mono (fun _ => int_readZ))
    (fun _ m => row_bound (int_readZ m) n py i)

/-! ## Tracking angular motion -/

theorem spinY_zero (y) : spinY 0 y = y := by
  rw [spinY, KS3.az_zero, KS3.rotate_one, Matrix.one_mulVec]

theorem spinN_zero (n) : spinN 0 n = n :=
  Subtype.ext (spinY_zero n.val)

theorem spinY_add (a b y) : spinY a (spinY b y) = spinY (a+b) y := by
  simp only [spinY, Matrix.mulVec_mulVec, KS3.az_add, KS3.rotate_mul]

theorem spinN_add (a b n) : spinN a (spinN b n) = spinN (a+b) n :=
  Subtype.ext (spinY_add a b n.val)

theorem period {k} (m : IntK k) (a) :
    KS3.az (-(a + 4*K.pi*k)) = KS3.az (-a) := by
  have g : KC.phase (-(a+4*K.pi*k)/2) = KC.phase (-a/2) := by
    rw [show -(a+4*K.pi*k)/2 = -a/2 + 2*K.pi*(-k) by ring, KC.phase_add,
      ← KC.wave, m.neg.wave_eq_one, mul_one]
  apply Subtype.ext
  rw [KS3.val_az, KS3.val_az]
  simpa using congrArg (fun z : KC => arr4 0 0 z.im z.re) g

theorem lifts_spin {P S : Type} [Reps P S] {s : Set P} {a : P → K}
    (h : LiftsOn a s) (y) : LiftsOn (fun t => spinY (a t) y) s := by
  simp only [spinY, KS3.az_mulVec]
  refine .pi fun i => ?_
  fin_cases i
  · exact (h.cos.mul (.const _)).sub (h.sin.mul (.const _))
  · exact (h.sin.mul (.const _)).add (h.cos.mul (.const _))
  · exact .const _

theorem price_spin (a) {y} (h : Price 0 y) : Price 0 (spinY a y) := by
  rw [spinY, KS3.az_mulVec]
  intro i
  rw [← add_zero (0 : ℝ)]
  fin_cases i
  · exact ((Price.cos a).mul (h _)).sub ((Price.sin a).mul (h _))
  · exact ((Price.sin a).mul (h _)).add ((Price.cos a).mul (h _))
  · rw [add_zero]; exact h _

theorem price_sub_spin {a b : K} {p} (h : Price p (a-b)) {y} (py : Price 0 y) :
    Price p (spinY a y - spinY b y) := by
  intro i
  simp only [spinY, KS3.az_mulVec, Pi.sub_apply]
  rw [← add_zero p]
  fin_cases i <;> simp only [arr3_0, arr3_1, arr3_2, Fin.zero_eta, Fin.isValue,
    Fin.mk_one, Fin.reduceFinMk]
  · rw [sub_sub_sub_comm, ← sub_mul, ← sub_mul]
    exact (h.cos_sub.mul (py _)).sub (h.sin_sub.mul (py _))
  · rw [add_sub_add_comm, ← sub_mul, ← sub_mul]
    exact (h.sin_sub.mul (py _)).add (h.cos_sub.mul (py _))
  · rw [sub_self]; exact .zero

variable [ElemTheory]

theorem arc_spin {a : K → K} (h : Arc a) (p : ∀ t ∈ delta, Price 0 (a t - a 0))
    (y) : Arc (fun t => spinY (a t) y) := by
  simp only [spinY, KS3.az_mulVec]
  intro i
  fin_cases i
  · exact ((h.cos p).mul (.const _)).sub ((h.sin p).mul (.const _))
  · exact ((h.sin p).mul (.const _)).add ((h.cos p).mul (.const _))
  · exact .const _

abbrev spinCost : ℝ := c 73
abbrev rate : ℝ := 0.004 * Jj
abbrev run : ℝ := 0.01 * Jj

theorem path (a n) {y} (py : Price 0 y) :
    Path spinCost (fun t => spinN (-(a + mon rate*t)) n)
      (fun t => spinY (-(a + mon rate*t)) y) := by
  let b := fun t => -(a + mon rate*t)
  have p (t) (ht : t ∈ delta) : Price rate (b t - b 0) := by
    have d := (Price.mon rate).mul (High.price (p := 0) ht)
    rw [add_zero] at d
    simp only [b, mul_zero, add_zero, neg_sub_neg]
    exact (show Price rate (a + mon rate*t - a) by simpa).sub_symm
  have h := arc_spin (a := b) (.neg (.add (.const a) (.mul (.const _) .id)))
    (fun t m => (p t m).mono (by zprice []))
  have le : slack spinCost < rate := by zprice []
  exact ⟨KSph.arc_iff.mpr (h _), h _, price_spin _ py,
    fun t m => (price_sub_spin (p t m) (KSph.price_zero n)).high le,
    fun t m => (price_sub_spin (p t m) py).high le⟩

abbrev moving (i : Site) := Loft.tilt i ≠ 0

def view (n y i a) :=
  line (spinN (-a) n) (spinY (-a) y) i

theorem view_zero (n y i) : view n y i 0 = line n y i := by
  rw [view, neg_zero, spinN_zero, spinY_zero]

theorem view_lifts (n y) : Lifts (Function.uncurry (view n y)) :=
  joint_line (liftsOn_ksph_iff.mpr (lifts_spin ((LiftsOn.snd .id).neg) n.val))
    (lifts_spin ((LiftsOn.snd .id).neg) y) (.fst .id)

theorem view_still (n y) (i) (hi : ¬ moving i) (a) :
    view n y i a = view n y i 0 := by
  rw [view_zero]
  exact integralZ_congr (fun _ m => row_axial (int_readZ m) (not_ne_iff.mp hi) ..)

theorem view_period (n y i a k) (hk : IntK k) :
    view n y i (a + 4*K.pi*k) = view n y i a := by
  simp only [view, spinN, spinY, period hk a]

/-! ## A moving station on its clock -/

def unspun (j : Site) (k : Word) : Rad := j.unturn (x.X j) k

/-- A played clock with margin and retaining band. -/
structure Fly (i : Site) : Prop where
  far : mon (-run) ≤ (i : K) ∧ (i : K) + mon (-run) ≤ Loom.N
  across : Pack.Across spinCost 0 (x.q i)
  plays (n : KS2) {y : YVec} (k) : Price 0 y →
    PlaysAt run i (fun j => echo (x.q j) (x.u j) n y (unspun j k))

theorem Fly.margin {i} (h : Fly i) : Margin spinCost i :=
  ⟨by zprice [], Or.inr ⟨h.across, by zprice []⟩⟩

theorem view_arc (fly : ∀ i, moving i → Fly i)
    (n) {y} (py : Price 0 y) (i a) :
    Arc (fun t => view n y i (a + mon rate * t)) := by
  by_cases m : moving i
  · exact arc_line (path a n py) (fly i m).margin
  · exact (Arc.const _).congr fun _ _ => (view_still n y i m _).symm

theorem Fly.chase_angle {i} (h : Fly i) {d}
    (hd : IntK d) (pd : High (-run) d) (a) :
    -(i.offset d).spin + -(a - turnStep*d) = -i.spin - a := by
  rw [Site.spin, Site.offset_coe_high h.far.1 h.far.2 hd pd, Site.spin]
  ring

/-- The fully divided, unspun row plays; by angle chasing
the sampled optics is exactly the one for a moving probe
and the original row. -/
theorem Fly.chase {i} (h : Fly i) (m : moving i)
    (n) {y} (py : Price 0 y) {k} (hk : IntWord k) (a) :
    Plays run (fun d =>
      row (spinN (-(a - turnStep*d)) n) (spinY (-(a - turnStep*d)) y) (i.offset d) k) := by
  have l : PlaysAt run i x.lam :=
    (coast.self_regular.lam i m).weaken (by zprice [])
  let b := -i.spin - a
  refine ((l.pow (satDeg k)).mul
    (h.plays (spinN b n) k (price_spin b py))).congr fun d hd pd => ?_
  rw [row_turn hk _ _ _ (-(i.offset d).spin), spinN_add, spinY_add, h.chase_angle hd pd]
  rfl

variable [PlayLaw]

theorem Fly.chase_view {i} (h : Fly i) (m : moving i) (n) {y} (py : Price 0 y) (a) :
    Plays run (fun d => view n y (i.offset d) (a - turnStep*d)) :=
  Plays.integralZ (by zprice [])
    (fun _ hk => h.chase m n py (int_readZ hk) a)
    (fun _ _ _ _ hk => row_bound (int_readZ hk) _ (price_spin _ py) _)
    (fun _ _ _ => (sings.lifts_tone _ _).mono (fun _ => int_readZ))

variable [SpinFar]

theorem axial_total (fly : ∀ i, moving i → Fly i)
    (a n) {y} (py : Price 0 y) :
    total (spinN a n) (spinY a y) = total n y := by
  have d := SpinFar.sum moving (view_lifts n y)
    (fun _ _ => line_bound _ (price_spin _ py) _) (view_period n y)
    (view_arc fly n py)
    (view_still n y) (fun i m => (fly i m).far)
    (fun i m => (fly i m).chase_view m n py)
    (-a)
  simp only [view, neg_neg, neg_zero, spinN_zero, spinY_zero] at d
  exact d

/-! ## Clock reading -/

variable [Script] [PlayedAD]

def eyes (i : Site) := i.clock unspun

theorem eyes_band {i} (m : moving i) (k) {t} (ht : t ∈ delta) :
    Band spinCost (eyes i t k) := by
  have h := ((PlayedAD.pane m).bank_clock Room.second.hi_mem X_price deck.fits
    coast.self_regular.spin t ht).1
  have b : i.hood.Buffered false w := (buffered i).rotate (KS3.az (-i.spin))
  have le : 10 ≤ spinCost := by zprice []
  exact ((h.plain b).band k).band.mono le le

theorem fly (i) (m : moving i) : Fly i := by
  have a := coast.waft
  have g : Pack.Across spinCost 0 (x.q i) := by
    apply Pack.Across.symm
    change Low _ (K.sin (x.q i - 0))
    rw [sub_zero]
    exact (a.sin m).mono (by zprice [])
  refine ⟨?_, g, ?_⟩
  · have f := PlayedAD.pane m
    have le : mon (-run) ≤ mon (-Jj + c 69) := by
      by_contra! h
      have d := (Price.mon (-run)).of_abs_le (show |mon (-Jj + c 69)| ≤ |mon (-run)| by
        rw [abs_of_pos (mon_pos _), abs_of_pos (mon_pos _)]
        exact h.le)
      exact (ExactPrice.mon _).low (d.high (by zprice []))
    exact ⟨le.trans f.far₁, (add_le_add le_rfl le).trans f.far₂⟩
  intro n y k py
  have h : Slow unspun := coast.self_regular.spin
  let Q := i.clock x.q
  let V := i.clock x.u
  have q : Q 0 = x.q i := a.q.read_zero m
  have v : V 0 = x.u i := a.u.read_zero m
  have av : Arc V := a.u.arc m
  have aq : Arc Q := a.q.arc m
  have ae : Arc (fun t => eyes i t k) := (h.arc m).apply k
  have pos : 0 < spinCost := by zprice []
  have b : Arc (fun t => echo (Q t) (V t) n y (eyes i t k)) :=
    av.mul (arc_optic_across pos av (.const 0) aq (.const R)
      (by rw [v]; exact ledger.u_pos i)
      (fun _ ht => by rw [v]; exact (a.u_clock m _ ht).high (by zprice []))
      (by rw [q]; exact g)
      (fun _ _ => by rw [sub_self]; exact .zero)
      (fun _ ht => by rw [q]; exact (a.q_clock m _ ht).high (by zprice []))
      (fun _ _ => primary.exactPrice.price.mono (by zprice []))
      (fun _ => eyes_band m k) (fun _ => eyes_band m k) ae ae
      (.const _) ((needle_cost n py).mono (by zprice [])) ((pole_exact n).low.mono pos.le)
      (fun _ _ => by rw [sub_self]; exact .zero)
      (fun _ _ => show twHorizontal (probe n y) from point_pole n y ▸ horizontal _ _)).re
  have plays : PlaysAt slowRate i (fun j => echo (x.q j) (x.u j) n y (unspun j k)) := by
    refine ⟨_, b, fun d hd pd => ?_⟩
    simp only [eyes, Q, V, a.q.read m hd pd, a.u.read m hd pd, h.read m hd pd]
  exact plays.weaken (by zprice [])

/-! ## Final velocity claims -/

theorem clear : ClearView :=
  ⟨reg_total, odd_total, axial_total fly⟩

variable [Book] [Prime] [Mem.Palette] [Lock.Foundry] [LoftLinks]
variable [SingleTheory] [TruncTheory] [MicroTheory] [LaceTheory]
variable [Degree.PairTheory] [PrimeLaws] [Mem.CellarTheory]
variable [Mem.Preset] [WeatherTheory] [ThroughTheory]
variable [KAreaRender] [TurnLaw] [Stencil] [OarTheory]
variable [MomentTheory] [OpticThroughTheory] [SceneRead]

theorem fine : MicroFine where
  avg := angle
  odd := clear.breeze_odd
  spin := clear.breeze_spin
  width := clear.breeze_width
  rough := (velocity clear.arrives).1
  micro := (velocity clear.arrives).2

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Micro.Now.fine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Micro.Now
