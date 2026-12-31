module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncSingle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeGradient
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticePress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemBudOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemFreight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Calculus in a cell

Reflecting proof, ADS hcell. Use the flat single-site mechanics (`SingleTheory`)
and through operators to derive the identities, covariance and bounds for
the occupations, energy, potential, self-gradient, virial and stress in one cell.

* Torque and stress. In particular the axial stress gains the **square**
  of the tilt factor (drift trick).
* Decomposition of the cell gradient.
* Covariance under rotations and compensated dilation (including level shift).
* Ward identities, at and off solutions.

Dollar costs here are coarse powers: just use the total degree in cell variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Cellar

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc SingleTheory
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [FitTheory] [SingleTheory]
variable [Through] [ThroughTheory] [KmanTheory]

-- Internal development at a fixed base of theory assumptions.

set_option linter.unusedSectionVars false

local notation "Vec" => Fin 3 → K
local notation "Sphere" => KS2 → K

variable {q p : ℝ}
variable {A R : Type} [Reps A R] {U : Set A}

/-! ## Torque

Formula for rotation of a field tested against a scalar.
-/

theorem torque (Y : Trio) (a : Vec) (f : Sphere) :
    (Trio.scalar f).pair (Y.rTurn a) =
      -(a ⬝ᵥ (fun i => ∫ᶻ n, f n * kRderiv i Y.first n ∂kProb2)) := by
  rw [Trio.scalar_pair]
  simp only [Trio.rTurn, Trio.mk_first, mul_neg, Finset.mul_sum, integralZ_neg,
    integralZ_sum, mul_left_comm (f _) (a _), integralZ_const_mul, dotProduct]

def axis (i : Fin 3) : (Vec) := Pi.single i 1

theorem torque_unit (Y : Trio) (i) (f : Sphere) :
    (Trio.scalar f).pair (Y.rTurn (axis i)) =
      -∫ᶻ n, f n * kRderiv i Y.first n ∂kProb2 := by
  rw [torque, axis, single_dotProduct, one_mul]

theorem axis_price (i) : Price 0 (axis i) := by
  intro j
  rw [axis, Pi.single_apply]
  split
  · exact .one
  exact .zero

/-- Integration by parts for the angular derivatives. -/
theorem skew (hp : 0 < p) {f g : Sphere} (hf : EvenZ p f) (hg : EvenZ p g) (i) :
    (∫ᶻ n, f n * kRderiv i g n ∂kProb2) = -∫ᶻ n, g n * kRderiv i f n ∂kProb2 := by
  have h := trios.rTurn_pair hp (axis i) (Trio.good_scalar hf) (Trio.good_scalar hg)
  rw [Trio.pair_comm, torque_unit, torque_unit, neg_neg] at h
  exact h.symm

/-- Scalar coupling to one's own through field exerts no torque. -/
theorem no_torque (hp : 0 < p) {Y : Trio} (hy : Y.Good p) (a) :
    (Trio.scalar (Through.val 0 Y.first)).pair (Y.rTurn a) = 0 := by
  have op := Through.smooth_val.good 0
  have h := hy.first.reg
  have zero (i) : (∫ᶻ n, Through.val 0 Y.first n * kRderiv i Y.first n ∂kProb2) = 0 := by
    have e := skew hp (op.evenZ hp.le h) hy.first i
    rw [← op.deriv h.smoothZ, ← op.pair h.smoothZ] at e
    · exact eq_zero_of_neg_eq e.symm
    exact (h.op (kRderiv i) hp.le).smoothZ
  rw [torque, funext zero]
  exact (neg_eq_zero.mpr (dotProduct_zero _))

/-- Constant fields (scalar/time coefficients) exert no torque either. -/
def flat (x t : K) : Trio := fun _ => (x,t,0)

theorem flat_good (p : ℝ) (x t : K) : (flat x t).Good p :=
  ⟨.const _, .const _, fun _ => neg_zero.symm, .const _⟩

theorem flat_act (r : KS3) (x t : K) : (flat x t).act r = flat x t := by
  refine Trio.ext rfl rfl ?_
  exact funext fun _ => Matrix.mulVec_zero r.rotate

theorem scalar_act (r : KS3) (f : Sphere) :
    (Trio.scalar f).act r = Trio.scalar (f ∘ KS2.rotate r⁻¹) := by
  refine Trio.ext rfl rfl ?_
  exact funext fun _ => Matrix.mulVec_zero r.rotate

theorem flat_rTurn (a : Vec) (x t : K) : (flat x t).rTurn a = 0 := by
  have h := trios.act_dif zero_lt_one a (flat_good _ x t)
  simp only [flat_act] at h
  exact h.uniq (.const _)

theorem torque_flat (hp : 0 < p) {Y : Trio} (hy : Y.Good p) (a : Vec) (x t : K) :
    (flat x t).pair (Y.rTurn a) = 0 := by
  have h := trios.rTurn_pair hp a (flat_good p x t) hy
  rw [flat_rTurn, Trio.zero_pair] at h
  exact neg_eq_zero.mp h.symm

/-! ## Stress of moment fields

The stress is torque against a field produced by the impact.
We record this field separately for tilt estimates.
-/

def beacon (Y : Trio) : Trio :=
  Trio.scalar (Through.poisson (Through.gradAdj Y.third))

def sound (Y : Trio) : (Vec) := Through.stressVec Y.first Y.third

theorem scalar_price {f : Sphere} (h : Price q f) : Price q (Trio.scalar f) :=
  Trio.price_iff.mpr ⟨h, .zero, .zero⟩

theorem scalar_joint {f : A → Sphere}
    (h : LiftsOn (Function.uncurry f) {z | z.1 ∈ U}) : Trio.Joint (fun a => Trio.scalar (f a)) U :=
  h.pair ((LiftsOn.const 0).pair (.const 0))

theorem scalar_arc {f : K → Sphere} (h : Arc f) : Arc (fun t => Trio.scalar (f t)) :=
  Trio.arc_iff.mpr ⟨h, .const 0, .const 0⟩

theorem scalar_add (f g : Sphere) :
    Trio.scalar (f+g) = Trio.scalar f + Trio.scalar g :=
  Trio.ext rfl (zero_add _).symm (zero_add _).symm

theorem scalar_sub (f g : Sphere) :
    Trio.scalar (f-g) = Trio.scalar f - Trio.scalar g :=
  Trio.ext rfl (sub_zero _).symm (sub_zero _).symm

theorem scalar_smul (a : K) (f : Sphere) :
    Trio.scalar (a • f) = a • Trio.scalar f :=
  Trio.ext rfl (smul_zero a).symm (smul_zero a).symm

variable {Y Z : Trio}

theorem beacon_good (hp : 0 < p) (hy : Y.Good p) : (beacon Y).Good p :=
  Trio.good_scalar <| (Through.smooth_poisson.good 0).evenZ hp.le
    (Through.gradAdj_regular hp.le hy.third)

theorem beacon_act (hy : Y.Good p) (r : KS3) :
    beacon (Y.act r) = (beacon Y).act r := by
  have e := funext (Through.gradAdj_rotate hy.third.smoothZ r⁻¹)
  rw [KS3.rotate_inv, Matrix.transpose_transpose] at e
  change Through.gradAdj (Y.act r).third = Through.gradAdj Y.third ∘ KS2.rotate r⁻¹ at e
  rw [beacon, e, beacon, scalar_act]
  exact congrArg Trio.scalar ((Through.smooth_poisson.good 0).rotate
    (Through.gradAdj_smooth hy.third.smoothZ) _)

theorem beacon_sub (hp : 0 < p) (hy : Y.Good p) (hz : Z.Good p) :
    beacon (Y-Z) = beacon Y - beacon Z := by
  have op := Through.smooth_poisson.good 0
  have d := ((trios.solid hp).sub hy hz).third.smoothZ
  rw [eq_sub_iff_add_eq, beacon, beacon, beacon, ← scalar_add,
    ← op.add (Through.gradAdj_smooth d) (Through.gradAdj_smooth hz.third.smoothZ),
    ← Through.gradAdj_add d hz.third.smoothZ, ← Trio.add_third, sub_add_cancel]

theorem beacon_price (hp : 0 < p) (hy : Y.Good p) (py : Price q Y) :
    Price (q-p-4*p) (beacon Y) :=
  scalar_price (Through.smooth_poisson.price hp.le 0
    (Through.gradAdj_regular hp.le hy.third)
    (Through.gradAdj_price hp.le hy.third (Trio.price_iff.mp py).2.2))

theorem beacon_joint (hp : 0 < p) {Y : A → Trio} (hy : ∀ a ∈ U, (Y a).Good p)
    (ly : Trio.Joint Y U) :
    Trio.Joint (fun a => beacon (Y a)) U := by
  have hj := Through.gradAdj_lifts hp.le (fun a h => (hy a h).third)
    (ly.snd.snd.mono fun _ h => h.1)
  exact scalar_joint <| (Through.smooth_poisson.lifts (.const 0)
    (fun a h => Through.gradAdj_regular hp.le (hy a h).third) hj).mono fun _ h => ⟨h,trivial⟩

theorem beacon_arc (hp : 0 < p) {Y : K → Trio} (hy : ∀ t ∈ delta, (Y t).Good p)
    (ay : Arc Y) (py : ∀ t ∈ delta, Price q (Y t)) :
    Arc (fun t => beacon (Y t)) :=
  scalar_arc <| Through.smooth_poisson.arc hp.le (.const 0)
    (fun _ _ => by rw [sub_self]; exact .zero)
    (Through.gradAdj_arc hp.le (fun t h => (hy t h).third) (Trio.arc_iff.mp ay).2.2)
    (fun t h => Through.gradAdj_regular hp.le (hy t h).third)
    (fun t h => Through.gradAdj_price hp.le (hy t h).third (Trio.price_iff.mp (py t h)).2.2)

theorem sound_torque (hp : 0 < p) (hy : Y.Good p) (a : Vec) :
    a ⬝ᵥ sound Y = -(beacon Y).pair (Y.rTurn a) := by
  rw [beacon, torque, neg_neg]
  refine congrArg _ (funext fun i => ?_)
  have op := Through.smooth_poisson.good 0
  have h := (hy.first.reg.op (kRderiv i) hp.le).smoothZ
  have j := hy.third.smoothZ
  unfold sound Through.stressVec
  rw [op.pair (Through.gradAdj_smooth j) h, ← Through.gradAdj_pair (op.smooth h) j]
  exact integralZ_congr' fun _ _ => mul_comm ..

theorem sound_formula (hp : 0 < p) (hy : Y.Good p) (i) :
    sound Y i = -(beacon Y).pair (Y.rTurn (axis i)) := by
  rw [← sound_torque hp hy, axis, single_dotProduct, one_mul]

theorem sound_price (hp : 0 < p) (hy : Y.Good p) (py : Price q Y) :
    Price (2*q-6*p) (sound Y) := by
  intro i
  rw [sound_formula hp hy]
  exact (trios.pair_price (beacon_good hp hy).lifts (trios.rTurn_good hp _ hy).lifts
    (beacon_price hp hy py) (trios.rTurn_price hp hy (axis_price i) py)).neg.mono (by price [])

theorem sound_joint (hp : 0 < p) {Y : A → Trio} (hy : ∀ a ∈ U, (Y a).Good p)
    (ly : Trio.Joint Y U) :
    LiftsOn (fun a => sound (Y a)) U :=
  .pi fun i =>
    (trios.pair_joint (beacon_joint hp hy ly) (trios.rTurn_joint hp hy (.const (axis i)) ly)).neg.congr
      fun _ h => (sound_formula hp (hy _ h) i).symm

theorem sound_arc (hp : 0 < p) {Y : K → Trio} (hy : ∀ t ∈ delta, (Y t).Good p)
    (ay : Arc Y) (py : ∀ t ∈ delta, Price q (Y t)) :
    Arc (fun t => sound (Y t)) :=
  fun i =>
    (trios.pair_arc (fun t h => (beacon_good hp (hy t h)).lifts)
      (fun t h => (trios.rTurn_good hp (axis i) (hy t h)).lifts)
      (beacon_arc hp hy ay py) (trios.rTurn_arc hp hy (.const _) ay)).neg.congr
      fun _ h => (sound_formula hp (hy _ h) i).symm

private theorem rTurn_act (hy : Y.Good p) (r : KS3) (a : Vec) :
    ((Y.act r).rTurn (r.rotate *ᵥ a)).first = ((Y.rTurn a).act r).first := by
  funext n
  change -((r.rotate *ᵥ a) ⬝ᵥ
    (fun i => kRderiv i (Y.first ∘ KS2.rotate r⁻¹) n)) = _
  rw [KS2.rotate_kRderiv hy.first.reg.smoothZ, KS3.rotate_inv, Matrix.transpose_transpose,
    KS3.rotate_dot]
  rfl

theorem sound_act (hp : 0 < p) (hy : Y.Good p) (r : KS3) :
    sound (Y.act r) = r.rotate *ᵥ sound Y := by
  have e (a : Vec) :
      (r.rotate *ᵥ a) ⬝ᵥ sound (Y.act r) = (r.rotate *ᵥ a) ⬝ᵥ (r.rotate *ᵥ sound Y) := by
    rw [KS3.rotate_dot, sound_torque hp (trios.act_good hp _ hy), sound_torque hp hy,
      ← trios.act_pair r (beacon_good hp hy).lifts (trios.rTurn_good hp _ hy).lifts,
      ← beacon_act hy, beacon, Trio.scalar_pair, Trio.scalar_pair, rTurn_act hy]
  funext i
  have d := e (r.rotateᵀ *ᵥ axis i)
  rwa [GradCalc.rot_unrot, axis, single_one_dotProduct, single_one_dotProduct] at d

/-! ### Quadratic gain

If the whole rotation orbit of the fields costs `q` relative to the center
(i.e., orbit diameter has that price), the axial stress component costs
`2q` minus a small fee.
-/

private theorem drift [IntegrationTheory] [GenericTheory] {f : K → K} {d : K}
    (hf : Lifts f) (hq : ∀ t, Price q (f t)) (he : ∀ t, Price p (d - (f (t+1) - f t))) :
    Price p d :=
  have ⟨_, hp, e⟩ := PriceTilt.drift hf hq (fun t => ⟨_, he t, (one_smul K _).symm⟩)
  e.trans (one_smul K _) ▸ hp

private abbrev turn (θ) := Trio.act (KS3.az θ)

private theorem axial_drift [IntegrationTheory] [GenericTheory]
    (hp : 0 < p) (hy : Y.Good p) (d : ∀ θ, Price q (turn θ Y - Y)) (θ : K) :
    Price (2*q-5*p) ((beacon Y).pair (turn θ Y) - (beacon Y).pair Y) := by
  obtain ⟨r,py⟩ := (trios.solid hp).priced hy
  have b := (beacon_good hp hy).lifts
  have s t := trios.act_good hp (KS3.az t) hy
  apply drift (f := fun t => (beacon Y).pair (turn (t*θ) Y))
  · have a : Lifts (fun t => KS3.az (t*θ)) :=
      KS3.lifts_az.comp (.mul .id (.const θ)) (fun _ _ => trivial)
    exact trios.pair_joint (b.comp (.snd .id) fun _ _ => trivial)
      (trios.act_joint a (hy.lifts.comp (.snd .id) fun _ _ => trivial))
  · exact fun _ => trios.pair_price b (s _).lifts (beacon_price hp hy py) (trios.act_price _ py)
  intro t
  have e (u) :
      (beacon Y).pair (turn u Y) =
        (beacon (turn (-(t*θ)) Y)).pair (turn (-(t*θ)+u) Y) := by
    unfold turn
    rw [beacon_act hy, azimuth_add, trios.act_mul, trios.act_pair _ b (s u).lifts]
  rw [e ((t+1)*θ), e (t*θ), add_mul, one_mul, neg_add_cancel_left, neg_add_cancel,
    show turn 0 Y = Y from by rw [turn, azimuth_zero, trios.act_one],
    ← Trio.pair_sub, ← Trio.pair_sub, ← Trio.sub_pair, ← beacon_sub hp hy (s _)]
  have g := (trios.solid hp).sub hy (s (-(t*θ)))
  exact (trios.pair_price (beacon_good hp g).lifts ((trios.solid hp).sub (s _) hy).lifts
    (beacon_price hp g (by rw [← neg_sub]; exact (d _).neg)) (d _)).mono (by price [])

theorem axial_sound [IntegrationTheory] [GenericTheory] [KPolarAPI] [ArcTheory]
    (hp : 0 < p) (hy : Y.Good p)
    (d : ∀ θ, Price q (Y.act (KS3.az θ) - Y)) :
    Price (2*q-6*p) (sound Y 2) := by
  let V t := turn (t * mon p) Y
  have dv : HasDifZ V 0 1 (mon p • Y.rTurn (axis 2)) := by
    refine ((trios.act_dif hp (axis 2) hy).dir_smul _).congr_line
      (.of_forall fun t => ?_)
    have e : axis 2 = arr3 0 0 1 := funext fun i => by fin_cases i <;> rfl
    simp only [smul_eq_mul, zero_add, mul_one, e, KS3.exp_az]
    rfl
  have a {t} (h : t ∈ delta) : High p (t * mon p - 0 * mon p) := by
    simpa only [zero_add, zero_mul, sub_zero] using (show High 0 t from h).mul_price (.mon p)
  have av : Arc V :=
    trios.act_arc hp (fun _ _ => hy) (fun _ h => azimuth_high hp.le (a h))
      (azimuth_arc (.mul .id (.const _)) fun _ h => (a h).price.mono hp.le) (.const _)
  have gv t : (V t).Good p := trios.act_good hp _ hy
  have b := beacon_good hp hy
  let f t := (beacon Y).pair (V t) - (beacon Y).pair Y
  have af : Arc f :=
    (trios.pair_arc (fun _ _ => b.lifts) (fun t _ => (gv t).lifts) (.const _) av).sub (.const _)
  have df := trios.pair_dif hp (fun _ _ => b) (fun t _ => gv t) (.const _) av
  rw [(HasDifZ.const (beacon Y)).difZ, Trio.zero_pair, zero_add, dv.difZ,
    Trio.pair_smul] at df
  have df' : HasDifZ f 0 1 _ := df.sub (.const _)
  have cost := af.price_difZ (fun _ _ => axial_drift hp hy d _) zero_mem_delta Price.one
  rw [df'.difZ, sub_zero] at cost
  have h := (Price.mon (-p)).mul cost
  rw [mon_neg, inv_mul_cancel_left₀ (mon_pos p).ne'] at h
  rw [sound_formula hp hy]
  exact h.neg.mono (by price [])

/-! ## Decomposition at width p -/

/-- Three cell moments in one field. -/
def fields (x : Bud) := budTrio x.lam x.X

theorem G_eq (x : Bud) :
    x.G = afG x.lam x.X + (Trio.scalar x.pot).bend x.X - x.X.detune x.w x.nu := by
  funext v
  rw [bends.scalar, Bud.G, Pi.sub_apply, Pi.add_apply, Sheaf.detune, sub_add_eq_sub_sub]

theorem gust_eq (x : Bud) :
    x.gust = (Trio.scalar x.W).bend x.X - x.X.detune x.w 0 := by
  funext v
  rw [bends.scalar, Bud.gust, Pi.sub_apply, Sheaf.detune, dotProduct_zero,
    zero_smul, add_zero]

theorem pot_eq (x : Bud) :
    x.pot = x.W - Through.val 0 x.ρ - fun _ => x.b := rfl

abbrev House := Canopy.Housed

namespace House
variable {C : Canopy} {e : Bool} {x : Bud}
variable (h : House C e p)
include h

theorem pos : 0 < p := (show (0:ℝ) < 0.9 by norm_num).trans_le h.tier.1

theorem good (hx : x.Fits C e p) : (fields x).Good p :=
  moments.fits h (fun n => (hx.lam n).2) hx.X

theorem pot (hx : x.Fits C e p) : EvenZ p x.pot :=
  (hx.W.sub ((Through.smooth_val.good 0).evenZ h.pos.le (h.good hx).first.reg)).sub
    (.const _)

theorem G (hx : x.Fits C e p) : Sheaf.Fits C e p x.G := by
  rw [G_eq]
  exact ((afG.fits h (fun n => (hx.lam n).2) hx.X).add
    (bends.fits h (Trio.good_scalar (h.pot hx)) hx.X)).sub
    ((tunes.maneuver _ _).fits h hx.X)

theorem gust (hx : x.Fits C e p) : Sheaf.Fits C e p x.gust := by
  rw [gust_eq]
  exact (bends.fits h (Trio.good_scalar hx.W) hx.X).sub ((tunes.maneuver _ _).fits h hx.X)

theorem act (hx : x.Fits C e p) (r α) :
    (x.act r α).Fits (C.rotate r) e p :=
  ⟨fun n => ⟨(hx.lam n).1, (hx.lam n).2.rotate r⟩,
    (trios.act_good h.pos r (Trio.good_scalar hx.W)).first, hx.X.act h.buffered r α⟩

end House

abbrev Mild := Bud.Mild

theorem Mild.hundred {a} (ha : Mild a) : Price 100 (a - 1) :=
  Price.mono ha (by norm_num)

theorem House.dil {C e p} (h : House C e p) {x : Bud} (hx : x.Fits C e p)
    {a} (ha : Mild a) :
    (x.dil a).Fits C e p :=
  ⟨hx.lam, hx.W, (moves.dil ha.hundred).fits h hx.X⟩

/-- In some house. Many operations don't require keeping track of which. -/
def Clear (x : Bud) : Prop := ∃ C e p, House C e p ∧ x.Fits C e p

theorem House.clear {C e} (h : House C e p) {x : Bud} (hx : x.Fits C e p) :
    Clear x :=
  ⟨_,_,_,h,hx⟩

theorem clear_of_air {x : Bud} (hx : x.Air) : Clear x :=
  have ⟨_,_,_,_,hd,he,h⟩ := hx
  House.clear (hd.housed he) h

theorem top_pos : (0:ℝ) < 1.1 := by norm_num

namespace Clear

variable {x : Bud} (hx : Clear x)
include hx

theorem act (r α) : Clear (x.act r α) :=
  have ⟨_,_,_,h,k⟩ := hx
  House.clear (h.rotate r) (h.act k r α)

theorem cased : x.X.Cased :=
  have ⟨_,_,_,h,k⟩ := hx
  k.X.cased h

theorem plain : x.X.Plain := hx.cased.plain

theorem plain_G : x.G.Plain :=
  have ⟨_,_,_,h,k⟩ := hx
  ((h.G k).cased h).plain

theorem good : (fields x).Good 1.1 :=
  have ⟨_,_,_,h,k⟩ := hx
  (h.good k).weaken h.tier.2

theorem pot : EvenZ 1.1 x.pot :=
  have ⟨_,_,_,h,k⟩ := hx
  (h.pot k).weaken h.tier.2

theorem W : EvenZ 1.1 x.W :=
  have ⟨_,_,_,h,k⟩ := hx
  k.W.weaken h.tier.2

/-- Ward identities for the cell gradient. In testing against a rotation,
only the common potential and angular detuning need be retained. -/
theorem ward : x.Ward where
  phase i := by
    rw [G_eq, phaseTap_bilinear.sub_left, phaseTap_bilinear.add_left,
      wards.af_tap _ hx.cased, wards.bend_tap _ (Trio.good_scalar hx.pot) hx.cased,
      wards.tune_tap _ _ _ hx.cased, add_zero, sub_zero]
  time := by
    rw [G_eq, budPair_bilinear.sub_left, budPair_bilinear.add_left,
      wards.af_time _ hx.cased, wards.bend_time _ (Trio.good_scalar hx.pot) hx.cased,
      wards.tune_time _ _ _ hx.cased]
    simp only [Trio.scalar_second, Pi.zero_apply, zero_mul, integralZ_zero, add_zero, sub_zero]
  dil := by
    rw [G_eq, budPair_bilinear.sub_left, budPair_bilinear.add_left,
      wards.af_dil _ hx.cased, wards.bend_dil _ (Trio.good_scalar hx.pot) hx.cased,
      wards.tune_dil _ _ _ hx.cased, sub_zero, Trio.scalar_first,
      Bud.virial, Bud.σ, Bud.ρ, neg_add, neg_add, neg_mul, sub_eq_add_neg]
  turn a := by
    rw [G_eq, gust_eq, budPair_bilinear.sub_left, budPair_bilinear.add_left,
      wards.af_turn _ hx.cased, wards.bend_turn _ (Trio.good_scalar hx.pot) hx.cased,
      wards.tune_turn _ _ _ hx.cased, zero_add,
      budPair_bilinear.sub_left, wards.bend_turn _ (Trio.good_scalar hx.W) hx.cased,
      wards.tune_turn _ _ _ hx.cased]
    have q : (Trio.scalar (Through.val 0 x.ρ)).pair ((budTrio x.lam x.X).rTurn a) = 0 :=
      no_torque top_pos hx.good _
    have b : (Trio.scalar (fun _ => x.b)).pair ((budTrio x.lam x.X).rTurn a) = 0 :=
      torque_flat top_pos hx.good a x.b 0
    rw [pot_eq, scalar_sub, scalar_sub, Trio.sub_pair, Trio.sub_pair, q, b,
      sub_zero, sub_zero]

/-! ## Covariance -/

theorem act_fields (r α) : fields (x.act r α) = (fields x).act r :=
  moments.act r α _ hx.plain

theorem act_ρ (r α) : (x.act r α).ρ = x.ρ ∘ KS2.rotate r⁻¹ :=
  congrArg Trio.first (hx.act_fields r α)

theorem act_σ (r α) : (x.act r α).σ = x.σ :=
  moments.mass_act r α _ hx.plain

theorem act_pot (r α) : (x.act r α).pot = x.pot ∘ KS2.rotate r⁻¹ := by
  have h : SmoothZ x.ρ Set.univ := hx.good.first.reg.smoothZ
  rw [pot_eq, hx.act_ρ, (Through.smooth_val.good 0).rotate h]
  rfl

omit hx in
private theorem act_sub (r α) (U V : Sheaf) :
    (U - V).act r α = U.act r α - V.act r α := by
  rw [eq_sub_iff_add_eq, ← Sheaf.act_add, sub_add_cancel]

theorem act_G (r α) : (x.act r α).G = x.G.act r α := by
  rw [G_eq, G_eq, act_sub, Sheaf.act_add, ← afG.act _ _ _ hx.plain,
    ← bends.act _ _ (Trio.good_scalar hx.pot) hx.plain, ← tunes.act _ _ _ _ hx.plain,
    hx.act_pot, scalar_act]
  rfl

theorem act_sound (r α) : sound (fields (x.act r α)) = r.rotate *ᵥ sound (fields x) := by
  rw [hx.act_fields, sound_act top_pos hx.good]

theorem az_stress (θ α) : (x.act (KS3.az θ) α).stress = x.stress := by
  change sound (fields _) 2 = _
  rw [hx.act_sound, KS3.az_mulVec]
  rfl

omit hx in
open Pack in
private theorem act_dil_X (r α a) (X : Sheaf) :
    (X.act r α).dil a = (X.dil a).act r α := by
  funext v z
  have h : spin r⁻¹ (a.sqrt • z) = a.sqrt • spin r⁻¹ z := by
    rw [spin, spin, KSpin.asSpin_smul, Matrix.mulVec_smul, KSpin.asReal_smul]
  simp only [Sheaf.act, Sheaf.dil, rspin, rdil, Pi.smul_apply, h]
  rw [smul_comm a (_ : KC), smul_comm a.sqrt (_ : KC)]

theorem act_dil (r α a) : (x.act r α).dil a = (x.dil a).act r α := by
  rw [Bud.dil, hx.act_σ]
  refine Bud.ext rfl rfl ?_ rfl rfl (act_dil_X r α a x.X)
  exact (Matrix.mulVec_smul r.rotate a⁻¹ x.w).symm

theorem dil_fields {a} (ha : Mild a) :
    fields (x.dil a) = Trio.mk x.ρ (a • x.time) (a • x.impact) :=
  moments.dil ha.hundred _ hx.plain

theorem dil_pot {a} (ha : Mild a) :
    (x.dil a).pot = x.pot + (K.log a * x.σ) • 1 := by
  have e : (x.dil a).ρ = x.ρ := congrArg Trio.first (hx.dil_fields ha)
  rw [pot_eq, e, pot_eq]
  funext n
  simp only [Bud.dil, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one]
  rw [mul_comm, sub_sub_eq_add_sub, add_sub_right_comm]

theorem dil_stress {a} (ha : Mild a) : (x.dil a).stress = a * x.stress := by
  change sound (fields (x.dil a)) 2 = a * Through.stressVec x.ρ x.impact 2
  rw [hx.dil_fields ha, sound, Trio.mk_first, Trio.mk_third, Through.stressVec,
    Through.stressVec, ← integralZ_const_mul]
  simp only [Pi.smul_apply, smul_dotProduct, smul_eq_mul]

omit hx in
open Pack in
private theorem dil_add (a : K) (X Y : Sheaf) :
    (X + Y).dil a = X.dil a + Y.dil a := by
  funext v z
  simp only [Sheaf.dil, rdil, Pi.smul_apply, Pi.add_apply, smul_add]

omit hx in
open Pack in
private theorem dil_smul (a b : K) (X : Sheaf) :
    (b • X).dil a = b • X.dil a := by
  funext v z
  simp only [Sheaf.dil, rdil, Pi.smul_apply]
  rw [smul_comm a b, smul_comm a.sqrt b]

omit hx in
private theorem dil_sub (a : K) (X Y : Sheaf) :
    (X - Y).dil a = X.dil a - Y.dil a := by
  rw [eq_sub_iff_add_eq, ← dil_add, sub_add_cancel]

theorem dil_G {a} (ha : Mild a) : (x.dil a).G = a⁻¹ • x.G.dil a := by
  let z := K.log a * x.σ
  have p := Trio.good_scalar hx.pot
  have e : (Trio.scalar 1).Good 1.1 := Trio.good_scalar (.const 1)
  have ez := (trios.solid top_pos).smul e z
  have k : (Trio.scalar (x.dil a).pot).Good 1.1 := by
    rw [hx.dil_pot ha, scalar_add, scalar_smul]
    exact (trios.solid top_pos).add p ez
  have b := bends.dil ha.hundred k hx.plain
  change _ = ((Trio.scalar (a⁻¹ • (x.dil a).pot)).bend x.X).dil a at b
  rw [scalar_smul, bends.smul_left _ k hx.plain, dil_smul] at b
  rw [G_eq, G_eq]
  change afG x.lam (x.X.dil a) + (Trio.scalar (x.dil a).pot).bend (x.X.dil a)
    - (x.X.dil a).detune (a⁻¹ • x.w) (a⁻¹ • x.nu) = _
  rw [b, afG.dil ha.hundred _ hx.cased, tunes.dil ha.hundred _ _ hx.plain,
    tunes.smul _ _ _ hx.plain, dil_smul, ← smul_add, ← smul_sub,
    ← dil_add, ← dil_sub, hx.dil_pot ha, scalar_add, scalar_smul,
    bends.add_left p ez hx.plain, bends.smul_left _ e hx.plain]
  rw [add_comm _ (z • _), ← add_assoc]
  unfold z Bud.σ
  rw [sub_add_cancel]

end Clear

theorem makePressFrame : Mem.PressFrame where
  act h := (clear_of_air h).act_sound
  frame {x} h r := by
    change sound (fields x) = _
    have e : Through.stressVec (x.ρ ∘ KS2.rotate r)
          (fun n => r.rotateᵀ *ᵥ x.impact (KS2.rotate r n)) =
        sound ((fields x).act r⁻¹) := by
      rw [Trio.act, KS3.rotate_inv, inv_inv]
      rfl
    rw [e, sound_act top_pos (clear_of_air h).good, KS3.rotate_inv, GradCalc.rot_unrot]

/-! ## Costs -/

theorem Mild.exact {a} (ha : Mild a) : ExactPrice 0 a := by
  simpa only [add_sub_cancel] using ExactPrice.one.add (ha.hundred.high (by norm_num))

variable [Degree.PairTheory]

theorem price_pair {lam : K} {X Y : Sheaf} {r} (hx : X.Plain) (hy : Y.Plain)
    (px : Price p X) (py : Price q Y) (hr : r ≤ 0) (pl : Price r lam) :
    Price (2*r+p+q-40) (budPair lam X Y) := by
  have h (w : Word) : Price (2*r) (lam ^ satDeg w) := by
    refine (pl.pow _).mono (mul_le_mul_of_nonpos_right ?_ hr)
    exact_mod_cast satDeg_le w
  simpa only [budPair_inflate_left, one_mul] using
    price_budPair (hx.inflate lam) hy (fun w => (h w).smul (px w)) py .one

structure Cost (q : ℝ) (x : Bud) : Prop where
  fields : Price q (fields x)
  mass : Price q x.σ
  pot : Price q x.pot
  G : Price q x.G
  gust : Price q x.gust
  virial : Price q x.virial
  stress : Price q x.stress
  dil {a} : Mild a → Price q (x.dil a)

open Single (fee)

theorem cost {x} (hx : Clear x) (hq : q ≤ 0) (px : Price q x) :
    Cost (10*q-c 25) x := by
  obtain ⟨l,b,w,W,n,X⟩ := Bud.price_iff.mp px
  have f : Price (2*q+2*q-fee) (fields x) := moments.price hx.plain hq l X
  have m : Price (2*q+2*q-fee) x.σ := moments.mass_price hx.plain hq l X
  have t : Price (4*q-2*fee) x.pot :=
    ((W.mono (by price [hq])).sub
      ((Through.smooth_val.price top_pos.le 0 hx.good.first.reg
        (Trio.price_iff.mp f).1).mono (by price []))).sub (fun _ => b.mono (by price [hq]))
  have g : Price (6*q-3*fee) x.G := by
    rw [G_eq]
    exact (((afG.price hx.plain hq l X).mono (by price [])).add
      ((bends.price (Trio.good_scalar hx.pot) hx.plain (scalar_price t) X).mono (by price [hq]))).sub
      ((tunes.price hx.plain w n X).mono (by price [hq]))
  have le : 10*q-c 25 ≤ 2*q+2*q-fee := by price [hq]
  refine ⟨f.mono le, m.mono le, t.mono (by price [hq]), g.mono (by price [hq]), ?_,?_,?_,?_⟩
  · rw [gust_eq]
    exact ((bends.price (Trio.good_scalar hx.W) hx.plain (scalar_price W) X).mono
      (by price [hq])).sub ((tunes.price hx.plain w .zero X).mono (by price [hq]))
  · rw [← hx.ward.dil]
    exact (price_pair hx.plain_G (moves.rDil.plain hx.plain) g
      (moves.rDil_price hx.plain X) hq l).mono (by price [hq])
  · exact (sound_price top_pos hx.good f 2).mono (by price [hq])
  · intro a ha
    have le' : 10*q-c 25 ≤ q := by price [hq]
    have inv {E} [AddCommGroup E] [Module K E] [Prices E] [PriceSMul K E] {x : E}
        (h : Price q x) : Price (10*q-c 25) (a⁻¹ • x) :=
      (ha.exact.inv.price.smul h).mono (by price [le'])
    exact Bud.price_iff.mpr ⟨l.mono le', (b.mono le').sub
        ((m.mul (Price.log _)).mono (by price [le])),
      inv w, W.mono le', inv n, (moves.dil_price ha.hundred hx.plain X).mono le'⟩

/-! ## Regularity -/

structure Joint (x : A → Bud) (U : Set A) : Prop where
  fields : Trio.Joint (fun t => fields (x t)) U
  mass : LiftsOn (fun t => (x t).σ) U
  pot : LiftsOn (fun z : A × KS2 => (x z.1).pot z.2) {z | z.1 ∈ U}
  G : Sheaf.Joint (fun t => (x t).G) U
  gust : Sheaf.Joint (fun t => (x t).gust) U
  virial : LiftsOn (fun t => (x t).virial) U
  stress : LiftsOn (fun t => (x t).stress) U
  dil {a : A → K} : LiftsOn a U → (∀ t ∈ U, Mild (a t)) →
    Bud.Joint (fun t => (x t).dil (a t)) U

theorem joint {x} (hx : ∀ t ∈ U, Clear (x t)) (lx : Bud.Joint x U) : Joint x U := by
  have p t h := (hx t h).plain
  have f : Trio.Joint (fun t => fields (x t)) U := moments.joint p lx.lam lx.X
  have m := moments.mass_joint p lx.lam lx.X
  have z : LiftsOn (fun z : A × KS2 => (x z.1).pot z.2) {z | z.1 ∈ U} :=
    (lx.W.sub ((Through.smooth_val.lifts (.const 0)
      (fun t h => (hx t h).good.first.reg)
      (f.fst.mono fun _ h => h.1)).mono fun _ h => ⟨h,trivial⟩)).sub
      (lx.b.comp (.fst .id) fun _ h => h)
  have g : Sheaf.Joint (fun t => (x t).G) U := by
    simp only [G_eq]
    exact ((afG.joint p lx.lam lx.X).addJ
      (bends.joint (fun t h => Trio.good_scalar (hx t h).pot) p (scalar_joint z) lx.X)).subJ
      (tunes.joint p lx.w lx.nu lx.X)
  refine ⟨f,m,z,g,?_,?_,?_,?_⟩
  · simp only [gust_eq]
    exact (bends.joint (fun t h => Trio.good_scalar (hx t h).W) p (scalar_joint lx.W) lx.X).subJ
      (tunes.joint p lx.w (.const _) lx.X)
  · exact (liftsOn_budPair (fun t h => (hx t h).plain_G)
      (fun t h => moves.rDil.plain (p t h)) g (moves.rDil_joint p lx.X) lx.lam).congr
      fun t h => (hx t h).ward.dil
  · exact (sound_joint top_pos (fun t h => (hx t h).good) f).apply 2
  · intro a la ha
    have n t h := (ha t h).exact.ne_zero
    exact ⟨lx.lam, lx.b.sub (m.mul (la.log n)), (la.inv n).smul lx.w,
      lx.W, (la.inv n).smul lx.nu,
      moves.dil_joint (fun t h => (ha t h).hundred) p la lx.X⟩

structure Arced (x : K → Bud) : Prop where
  fields : Arc (fun t => fields (x t))
  mass : Arc (fun t => (x t).σ)
  pot : Arc (fun t => (x t).pot)
  G : Arc (fun t => (x t).G)
  gust : Arc (fun t => (x t).gust)
  virial : Arc (fun t => (x t).virial)
  stress : Arc (fun t => (x t).stress)
  dil {a : K → K} : Arc a → (∀ t ∈ delta, Mild (a t)) →
    Arc (fun t => (x t).dil (a t))

theorem arced [ArcTheory] [ElemTheory] {x : K → Bud}
    (hx : ∀ t ∈ delta, Clear (x t)) (ax : Arc x) (px : ∀ t ∈ delta, Price q (x t)) :
    Arced x := by
  have p t h := (hx t h).plain
  obtain ⟨l,b,w,W,n,X⟩ := Bud.arc_iff.mp ax
  have cst t h := (cost (hx t h) (min_le_right q 0)
    ((px t h).mono (min_le_left ..))).fields
  have f : Arc (fun t => fields (x t)) := moments.arc p l X
  have m := moments.mass_arc p l X
  have z : Arc (fun t => (x t).pot) :=
    (W.gsub (Through.smooth_val.arc top_pos.le (.const 0)
      (fun _ _ => by rw [sub_self]; exact .zero) (Trio.arc_iff.mp f).1
      (fun t h => (hx t h).good.first.reg)
      (fun t h => (Trio.price_iff.mp (cst t h)).1))).gsub (fun _ => b)
  have g : Arc (fun t => (x t).G) := by
    simp only [G_eq]
    exact ((afG.arc p l X).gadd
      (bends.arc (fun t h => Trio.good_scalar (hx t h).pot) p (scalar_arc z) X)).gsub
      (tunes.arc p w n X)
  refine ⟨f,m,z,g,?_,?_,?_,?_⟩
  · simp only [gust_eq]
    exact (bends.arc (fun t h => Trio.good_scalar (hx t h).W) p (scalar_arc W) X).gsub
      (tunes.arc p w (.const _) X)
  · exact (arc_budPair (fun t h => (hx t h).plain_G)
      (fun t h => moves.rDil.plain (p t h)) g (moves.rDil_arc p X) l).congr
      fun t h => (hx t h).ward.dil
  · exact sound_arc top_pos (fun t h => (hx t h).good) f cst 2
  · intro a la ha
    have pa t h := (ha t h).exact.price
    have a₀ := (ha _ zero_mem_delta).exact
    have i := la.inv pa a₀.low
    have g := la.log a₀.low fun t h => (pa t h).sub a₀.price
    exact Bud.arc_iff.mpr ⟨l, b.sub (m.mul g), i.smul w, W, i.smul n,
      moves.dil_arc (fun t h => (ha t h).hundred) p la X⟩

/-! ## Solid spaces -/

variable {C : Canopy} {e : Bool}

theorem even_solid (hp : 0 < p) : Solid (EvenZ p) where
  zero := .zero
  add := EvenZ.add
  smul := EvenZ.smul
  priced h :=
    have ⟨_,h⟩ := (trios.solid hp).priced (Trio.good_scalar h)
    ⟨_,(Trio.price_iff.mp h).1⟩
  closed := by
    intro x hx
    suffices (Trio.scalar x).Good p from this.first
    apply (trios.solid hp).closed
    intro a
    obtain ⟨y,h,d⟩ := hx a
    exact ⟨_,Trio.good_scalar h, by rw [← scalar_sub]; exact scalar_price d⟩

private theorem mobile_closed : Pack.ClosedPack (C.Mobile p) := by
  intro x hx n
  obtain ⟨q,h⟩ := exists_exact n
  obtain ⟨y,g,d⟩ := hx (q+1)
  exact g fun z => h.high_iff.not.mpr (lt_irrefl q)
    (by rw [z, sub_zero] at d; exact d.high (lt_add_one q))

theorem House.solid (h : House C e p) : Solid (Bud.Fits C e p) where
  zero := .zero
  add := Bud.Fits.add
  smul := Bud.Fits.smul
  priced {x} hx := by
    obtain ⟨i,f⟩ := exists_price (x.lam, x.b, x.w, x.nu)
    obtain ⟨j,w⟩ := (even_solid h.pos).priced hx.W
    obtain ⟨k,g⟩ := (Sheaf.solid_fits h.buffered).priced hx.X
    obtain ⟨l,b,u,n⟩ := f.mono (min_le_left i (min j k))
    exact ⟨_, l,b,u, w.mono (min_le_of_right_le (min_le_left ..)), n,
      g.mono (min_le_of_right_le (min_le_right ..))⟩
  closed := by
    intro x hx
    refine ⟨mobile_closed ?_, (even_solid h.pos).closed ?_,
      (Sheaf.solid_fits h.buffered).closed ?_⟩ <;>
      intro a <;> obtain ⟨_, f, d⟩ := hx a
    · exact ⟨_, f.lam, d.1⟩
    · exact ⟨_, f.W, d.2.2.2.1⟩
    · exact ⟨_, f.X, d.2.2.2.2.2⟩

namespace House

variable (h : House C e p)

abbrev wallet := h.solid.wallet

abbrev packets := (Sheaf.solid_fits h.buffered).wallet

abbrev events := (even_solid h.pos).wallet

abbrev trifold := (trios.solid h.pos).wallet

theorem ball {x} : x ∈ h.wallet.ball q 0 ↔ Bud.Fits C e p x ∧ Price q x := by
  rw [Wallet.mem_ball, sub_zero]; rfl

end House

variable {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]

/-- A natural operation on all cell variables. It preserves wallet spaces,
with a fixed price and on arcs. This prescription gives automatic Lipschitz,
differentiation, linearity of the differential etc. -/
structure Method (h : House C e p) (V : Wallet E) (f : Bud → E) : Prop where
  on {q : ℝ} : q ≤ 0 → Engine.OnBall h.wallet V q (10*q-c 25) f 0

theorem method_of {h : House C e p} {V : Wallet E} {f : Bud → E}
    (hf : ∀ {x q}, q ≤ 0 → Bud.Fits C e p x → Price q x → V (10*q-c 25) (f x))
    (ha : ∀ {x q}, (∀ t ∈ delta, Bud.Fits C e p (x t)) → Arc x →
      (∀ t ∈ delta, Price q (x t)) → Arc (fun t => f (x t))) :
    Method h V f where
  on hq := by
    refine Engine.OnBall.of_bound ?_ ?_
    · intro x ax xm
      exact ha (fun _ ht => (h.ball.mp (xm ht)).1) ax (fun _ ht => (h.ball.mp (xm ht)).2)
    · exact fun _ hx => hf hq (h.ball.mp hx).1 (h.ball.mp hx).2

variable [ArcTheory] [ElemTheory]

namespace House

variable (h : House C e p)

private theorem prescribe {V : Wallet E} {f : Bud → E}
    (hf : ∀ {x q}, Bud.Fits C e p x → Cost q x → V q (f x))
    (ha : ∀ {x}, Arced x → Arc (fun t => f (x t))) : Method h V f :=
  method_of (fun hq hx px => hf hx (cost (h.clear hx) hq px))
    (fun hx ax px => ha (arced (fun t ht => h.clear (hx t ht)) ax px))

theorem mG : Method h h.packets Bud.G :=
  h.prescribe (fun hx k => ⟨h.G hx, k.G⟩) Arced.G

theorem mFields : Method h h.trifold fields :=
  h.prescribe (fun hx k => ⟨h.good hx, k.fields⟩) Arced.fields

theorem mρ : Method h h.events Bud.ρ :=
  h.prescribe (fun hx k => ⟨(h.good hx).first, (Trio.price_iff.mp k.fields).1⟩)
    (fun a => (Trio.arc_iff.mp a.fields).1)

theorem mTime : Method h h.events Bud.time :=
  h.prescribe (fun hx k => ⟨(h.good hx).second, (Trio.price_iff.mp k.fields).2.1⟩)
    (fun a => (Trio.arc_iff.mp a.fields).2.1)

theorem mImpact : Method h (Wallet.cash _) Bud.impact :=
  h.prescribe (fun _ k => (Trio.price_iff.mp k.fields).2.2) (fun a => (Trio.arc_iff.mp a.fields).2.2)

theorem mσ : Method h (Wallet.cash _) Bud.σ :=
  h.prescribe (fun _ k => k.mass) Arced.mass

theorem mPot : Method h h.events Bud.pot :=
  h.prescribe (fun hx k => ⟨h.pot hx, k.pot⟩) Arced.pot

theorem mStress : Method h (Wallet.cash _) Bud.stress :=
  h.prescribe (fun _ k => k.stress) Arced.stress

theorem mVirial : Method h (Wallet.cash _) Bud.virial :=
  h.prescribe (fun _ k => k.virial) Arced.virial

theorem mGust : Method h h.packets Bud.gust :=
  h.prescribe (fun hx k => ⟨h.gust hx, k.gust⟩) Arced.gust

theorem mDil {a} (ha : Mild a) : Method h h.wallet (Bud.dil a) :=
  h.prescribe (fun hx k => ⟨h.dil hx ha,k.dil ha⟩)
    (fun g => g.dil (.const _) (fun _ _ => ha))

end House

/-! ## Tilt -/

theorem method_lip {h : House C e p} {V : Wallet E} {f : Bud → E} (hf : Method h V f)
    {x y} (hx : Bud.Fits C e p x) (hy : Bud.Fits C e p y)
    (hq : q ≤ 0) (px : Price q x) (py : Price q y)
    {r} (d : Price r (x - y)) :
    Price (10*q-c 25+(r-q)) (f x - f y) :=
  ((hf.on hq).lip (h.ball.mpr ⟨hx,px⟩) (h.ball.mpr ⟨hy,py⟩) ⟨hx.sub hy,d⟩).price

variable {s : K} {wind : Word}

theorem use_tilt {x : E} (hx : PriceTilt q s x) (hs : Price p s) : Price (q+p) x := by
  obtain ⟨_,h,rfl⟩ := hx
  rw [add_comm]
  exact hs.smul h

theorem tilt_of {x : E} (h : ∀ {p}, Price p s → Price (q+p) x) : PriceTilt q s x := by
  by_cases hs : s = 0
  · subst s
    refine priceTilt_zero_iff.mpr (zero_of_price fun r => ?_)
    exact (h (Price.zero (p := r-q))).mono (by price [])
  obtain ⟨p,e⟩ := exists_exact hs
  exact (priceTilt_iff hs).mpr ((e.inv.price.smul (h e.price)).mono (by price []))

private theorem Clear.rot_cost {x} (hx : Clear x) (hq : q ≤ 0) (px : Price q x)
    (t : x.Tilt q s wind) (hs : Price p s) (θ : K) :
    Price (4*q+p-fee) ((fields x).act (KS3.az θ) - fields x) := by
  let y := x.turn wind θ
  have hy : Clear y := hx.act ..
  have py : Price q y := Bud.price_act px ..
  have d : Price (q+p) (y-x) := use_tilt (t θ) hs
  rw [← hx.act_fields _ (θ • wind)]
  exact (moments.price_sub hy.plain hx.plain hq py.1 px.1 py.2.2.2.2.2 px.2.2.2.2.2
    d.1 d.2.2.2.2.2).mono (by price [])

private theorem method_tilt {h : House C e p} {V : Wallet E} {f : Bud → E}
    (hf : Method h V f) (bound : ∀ {z r}, Cost r z → Price r (f z))
    {x} (hx : Bud.Fits C e p x) (hq : q ≤ 0) (px : Price q x) (t : x.Tilt q s wind)
    (ha : High (c 33) s → ∀ θ, Bud.Fits C e p (x.turn wind θ)) (θ : K) :
    PriceTilt (10*q-c 34) s (f (x.turn wind θ) - f x) := by
  refine tilt_of fun {r} hs => ?_
  have ax := h.clear hx
  have py : Price q (x.turn wind θ) := Bud.price_act px ..
  rcases le_or_gt r (c 33) with hr|hr
  · exact ((bound (cost (ax.act _ _) hq py)).sub (bound (cost ax hq px))).mono (by price [hr])
  exact (method_lip hf (ha (hs.high hr) θ) hx hq py px (use_tilt (t θ) hs)).mono (by price [])

theorem Clear.solo {x} (hx : Clear x) : x.Solo where
  price px hq := let k := cost hx hq px; ⟨k.G,k.pot,k.stress⟩
  act_price px := Bud.price_act px
  G_act := hx.act_G
  G_dil := hx.dil_G
  stress_turn _ _ := hx.az_stress ..
  stress_dil := hx.dil_stress
  dil_price px hq := (cost hx hq px).dil

theorem House.sky [IntegrationTheory] [GenericTheory] [KPolarAPI] (h : House C e p) :
    Bud.Sky C e p where
  cash := h.wallet.law
  finite := h.solid.priced
  mono hx _ _ he hp := (hx.extend he).mono hp
  G := h.G
  pot := h.pot
  act := h.act
  dil hx := h.dil hx
  arc hx ax px :=
    let a := arced (fun t ht => h.clear (hx t ht)) ax px
    ⟨a.G,a.pot,a.stress⟩
  arc_dil hx ax px := (arced (fun t ht => h.clear (hx t ht)) ax px).dil
  tilt {x s w q} hq hx px t ha := by
    have ax := h.clear hx
    refine ⟨fun θ => ?_, ?_, fun {a} g θ => ?_⟩
    · rw [Sheaf.turn, ← ax.act_G]
      exact method_tilt h.mG Cost.G hx hq px t ha θ
    · refine tilt_of fun {r} hs => ?_
      have hr : Price (r/2) s := hs.sqrt.of_abs_le (by rw [K.sqrt_sq_eq_abs, abs_abs])
      exact (axial_sound top_pos ax.good (ax.rot_cost hq px t hr)).mono (by price [hq])
    · rw [Bud.turn, ← ax.act_dil]
      exact method_tilt (h.mDil g) (fun k => k.dil g) hx hq px t ha θ

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Cellar.makePressFrame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Cellar
