module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary.Fees
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary.Sector
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncSingle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar

/-!
# Chamber force balance

Reflecting proof, ADS §H. Evaluate the chamber tests, identify
column coefficients, and prove the crossing estimates.

We differentiate the flat cost along chamber motions. For this
comparison with the force it suffices to use very short motions (so
also fixed canopy). The cost estimates themselves use sizeable
motions; see `Fees`.

Also utilities needed for the later linearized analysis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open ZoomCalc Wave Wave.Mem Pack

-- Shared assumptions throughout these internal lemmas.

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Through]
  [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [KmanTheory] [KBridgeTheory]
  [KIPTheory] [FitTheory] [PoseTheory]
  [UniformPair] [Preset] [PresetOK] [WeatherTheory]
variable [QuadTheory] [SobTheory] [CLogTheory]
  [AFTheory] [WeaveTheory] [Kinematics] [TubeTheory] [MomentTheory] [RibbonTheory]
  [SingleTheory] [WardLaw]
open Wave.SingleTheory Pose
variable {p : Pose} {w : ℝ} {x y : Sheaf}

/-! ## Primary packet envelopes -/

def scene (p : Pose) (x : Sheaf) : Setpiece :=
  ⟨p, fun e => (Wrap.atPose p e).unpack (x (poseLabel e))⟩

lemma Here.firm (h : Here p w) : p.can.Firm false w :=
  h.canopy.firm h.width.tier le_top

lemma Test.cased (hx : Test p w x) : x.Cased :=
  hx.tight.cased hx.here.firm

lemma Test.ruling (hx : Test p w x) (e) : Tube w (Wrap.atPose p e).row (x (poseLabel e)) := by
  rw [Wrap.pose_row]; exact Canopy.tube_single.mp (hx.tight.tube _)

namespace Nice
variable (hx : Nice p base x)
include hx

lemma sparse : SparseCopy x := carrier_iff.mp hx.carrier

lemma axial_carrier (e) : (Wrap.atPose p e).Axial (x (poseLabel e)) :=
  Wrap.pose_axial hx.axial p e

lemma fine (e) : (Wrap.atPose p e).Fine 0 (x (poseLabel e)) :=
  .of_norm (Wrap.pose_valid hx.valid e) (hx.ruling e) (hx.axial_carrier e) (by rw [zero_add]; exact hx.norm _)

lemma setpiece : (scene p x).Valid where
  pose := hx.valid
  web e := (hx.fine e).valid.web (hx.ruling e)
  price e := (hx.fine e).price
  const e := (hx.fine e).valid.longitude Wrap.width (hx.ruling e) (hx.axial_carrier e)
end Nice

lemma ideal {V s d} (hp : p.Valid) (h : Posed p V s d) : (scene p s.X).Ideal :=
  fun e j => ⟨_, Toll.near_target hp ((h.web e j).band 0) (h.error e j 0),
    funext (h.const e j)⟩

/-! ## Restricting to one chamber -/

/-- For carrier-only input, its restriction to chamber `i`. -/
def focus (i : Chamber) (x : Sheaf) : Sheaf :=
  fun v => (v (clr (major i)) + v (clr (minor i))) • x v

lemma Test.focus (hx : Test p w x) (i) : Test p w (focus i x) :=
  hx.here.test (Sheaf.fitsAlgebra.scale hx.fits ((LiftsOn.id.apply _).add (LiftsOn.id.apply _)))

lemma label_eq (e d : Side) : poseLabel e (clr d) = if e = d then 1 else 0 := by
  split
  · rename_i h; subst d; exact Wrap.label_clr e
  · rename_i h; exact Wrap.label_off _ (PoseTheory.clr_injective.ne (Ne.symm h))

lemma focus_apply (i) (x) (e) :
    focus i x (poseLabel e) = if e.1 = i then x (poseLabel e) else 0 := by
  rw [focus, label_eq, label_eq]
  rcases e with ⟨j, _|_⟩ <;> by_cases h : j = i <;> simp [major, minor, h]

lemma SparseCopy.cases (hx : SparseCopy x) (i v) :
    focus i x v = x v ∨ focus i x v = 0 := by
  by_cases h : v ∈ Set.range poseLabel
  · obtain ⟨e, rfl⟩ := h
    rw [focus_apply]; split <;> simp
  · right; rw [focus, hx v h, smul_zero]

lemma Nice.focus (hx : Nice p base x) (i) : Nice p base (focus i x) where
  toTest := hx.toTest.focus _
  carrier v hv := hx.carrier v (fun h => hv (by rw [Primary.focus, h, smul_zero]))
  norm v := by
    rcases hx.sparse.cases i v with h|h
    · rw [h]; exact hx.norm v
    rw [h, knorm2_zero]; exact .zero
  axial θ := by
    funext v
    rcases hx.sparse.cases i v with h|h
    · simp only [Sheaf.turn, Sheaf.act, h]
      exact congrFun (hx.axial θ) v
    · simp only [Sheaf.turn, Sheaf.act, h]
      exact congrFun (axial_zero θ) v

/-! ## Comparing derivatives

Motion of a single chamber by time translation or by dilation
about time zero. -/

namespace Motion

def path (x : Sheaf) (i : Chamber) (a r : K) : Sheaf :=
  x - focus i x + fun v => rshift r (rdil a (focus i x v))

lemma initial (x : Sheaf) (i) : path x i 1 0 = x := by
  simp [path, rshift_zero, rdil_one]

lemma empty (r a) : rshift r (rdil a 0) = 0 := by
  funext z; simp [rshift, rdil]

lemma action (hx : Nice p base x) (i) {z} (hz : z ∈ disc 0 0) (r)
    (hr : z.1 = z.2 * p.T i + r) :
    afAction 0 (path x i (1+z.2) r) = (scene p x).cost (Setpiece.spot i z) := by
  have h := Setpiece.spot_valid i hz
  refine hx.setpiece.action h _ (fun v hv => ?_) (fun e => ?_)
  · rw [path, Pi.add_apply, Pi.sub_apply, focus, hx.sparse v hv, smul_zero, sub_zero, zero_add, empty]
  · simp only [path, Pi.add_apply, Pi.sub_apply, focus_apply, Setpiece.ruling, scene]
    split
    · rename_i eq
      rw [h.render hx.valid e r _ (hx.ruling e), sub_self, zero_add]
      · simp [Setpiece.spot, eq]
      · simp [Setpiece.spot, eq, hr, add_mul, add_assoc]
    · rename_i ne
      rw [h.render hx.valid e 0 _ (hx.ruling e), sub_zero, empty, add_zero]
      · simp [Setpiece.spot, ne, rdil_one, rshift_zero]
      · simp [Setpiece.spot, ne]

lemma prod_rule {a : K → K} {b : K} {X : K → Sheaf} {Y}
    (h : HasDifZ a 0 1 b) (k : HasDifZ X 0 1 Y)
    (p : ∃ q, Price q (X 0)) (r : ∃ q, Price q Y) :
    HasDifZ (fun t => a t • X t) 0 1 (b • X 0 + a 0 • Y) := by
  apply hasDifZ_iff_limZ.mpr
  have m := h.limZ.smul_of_price (.const (X 0)) (exists_price b).choose_spec p.choose_spec
  have n := h.limZ_value.smul_of_price k.limZ (exists_price (a 0)).choose_spec r.choose_spec
  refine (m.add n).congr (.of_forall fun t => ?_)
  dsimp only
  rw [smul_assoc, smul_comm (a _), ←smul_add, smul_sub (a _), sub_smul]
  congr 1
  abel

abbrev d := mon 100
lemma dd {t : K} (ht : t ∈ delta) : Price 100 (t*d) := by unfold d; zprice [ht]

lemma transfer (hx : Nice p base x) (i) (v : K × K)
    {X : K → Sheaf} (h0 : X 0 = x)
    (ha : Arc X) (hp : ∀ t ∈ delta, (X t).Plain)
    {Y} (hd : HasDifZ X 0 1 (d • Y))
    (hc : ∀ t ∈ delta,
      afAction 0 (X t) = (scene p x).cost (Setpiece.spot i (t • d • v))) :
    budPair 0 (afG 0 x) Y = (scene p x).force i v := by
  have g := mixedAF.grad 0 hp ha
  rw [h0, hd.difZ, budPair_bilinear.smul_right] at g
  have b := hx.setpiece.has i (d • v)

  rw [hx.setpiece.scale] at b
  have w : delta ∈ nhdsZ 0 := mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)
  apply mul_left_cancel₀ (show d ≠ 0 from (mon_pos _).ne')
  exact (g.congr (Filter.eventually_of_mem w hc)).uniq b

lemma in_disc {v : K × K} {t : K} (hv : Price 0 v) (ht : t ∈ delta) :
    t • d • v ∈ disc 0 0 := by
  change High 0 (_ - _)
  rw [smul_smul, sub_zero]
  exact ((dd ht).smul hv).high (by norm_num)

lemma time (hx : Nice p base x) (i) :
    budPair 0 (afG 0 x) ((focus i x).rTime 0) = (scene p x).force i (1, 0) := by
  let z := focus i x
  have u := (hx.focus i).plain
  refine transfer hx i _ (X := fun t => x-z+z.shift (t*d)) ?_ ?_ ?_ ?_ ?_
  · rw [zero_mul, moves.shift_zero, sub_add_cancel]
  · exact (Arc.const _).gadd (moves.shift_arc (fun _ => dd) (fun _ _ => u)
      (Arc.id.mul (.const d)) (.const z))
  · exact fun _ ht => (hx.plain.sub u).add ((moves.shift (dd ht)).plain u)
  · have g := hasDifZ_line_iff.mpr ((moves.shift_dif u).dir_smul d)
    simpa only [smul_eq_mul, mul_one, zero_add] using (HasDifZ.const (x-z)).add g
  · intro t ht
    have s := action hx i (in_disc (v := (1, 0)) ⟨.one, .zero⟩ ht) (t*d)
      (by simp [Prod.smul_mk])
    simpa [path, rdil_one, z, Prod.smul_mk] using! s

lemma dil_dif (hx : Test p w x) :
    HasDifZ (fun t => (K.sqrt (1+t*d))⁻¹ • x.dil (1+t*d)) 0 1 (d • x.rDil) := by
  have a : HasDifZ (fun t => 1+t*d) 0 1 d := by
    simpa using (HasDifZ.const (1:K)).add
      ((HasDifZ.id (x := 0) (v := (1:K))).mul (.const d))
  have b := hasDifZ_line_iff.mpr ((moves.dil_dif hx.plain).dir_smul d)
  simp only [smul_eq_mul, mul_one] at b
  have s := hx.here.solid
  have y : Test p w x.rDil :=
    hx.here.test (moves.rDil.fits hx.here.firm.housed hx.fits)
  have q := prod_rule ((a.sqrt (by simp)).inv (by simp [K.sqrt_one])) b
    (by rw [zero_mul, add_zero, moves.dil_one]; exact s.priced hx)
    (s.priced ((y.add (hx.smul _)).smul _))
  simp only [zero_mul, add_zero, K.sqrt_one, mul_one, moves.dil_one, inv_one, one_smul] at q
  convert q using 1
  module

lemma stretch (hx : Nice p base x) (i) :
    budPair 0 (afG 0 x) (focus i x).rDil = (scene p x).force i (p.T i, 1) := by
  let z := focus i x
  have h := (hx.focus i).toTest
  let a (t) := 1+t*d
  have ua (t) (ht : t ∈ delta) : Price 100 (a t - 1) := by
    unfold a;rw [add_sub_cancel_left];exact dd ht
  have g (t) (ht : t ∈ delta) : ExactPrice 0 (K.sqrt (a t)) := by
    have hi := (dd ht).high (by norm_num : (0:ℝ)<100)
    have hn := hi.abs_lt_mon
    rw [mon_zero, abs_lt, neg_lt_iff_pos_add] at hn
    simpa using (ExactPrice.one.add hi).sqrt (add_comm (t*d) 1 ▸ hn.1.le)

  have aa : Arc a := (Arc.const _).add (Arc.id.mul (.const _))
  have sr : Arc (fun t => K.sqrt (a t)) :=
    aa.sqrt (p := 0) (by simp [a]; zprice [])
      (fun t ht => by simpa [a] using (ua t ht).mono (by norm_num : (0:ℝ) ≤ 100))
  refine transfer hx i _ (X := fun t => x-z+(K.sqrt (a t))⁻¹ • z.dil (a t)) ?_ ?_ ?_ ?_ ?_
  · simp [a, K.sqrt_one, moves.dil_one]
  · exact (Arc.const _).gadd ((sr.inv (fun t ht => (g t ht).price) (g 0 zero_mem_delta).low).gsmul
      (moves.dil_arc ua (fun _ _ => h.plain) aa (.const z)))
  · exact fun _ ht => (hx.plain.sub h.plain).add (((moves.dil (ua _ ht)).plain h.plain).smul _)
  · simpa only [zero_add] using (HasDifZ.const (x-z)).add (dil_dif h)
  · intro t ht
    have hp : Price 0 (p.T i) := (Wrap.pose_valid hx.valid (major i)).τ
    have s := action hx i (in_disc (v := (p.T i, 1)) ⟨hp, .one⟩ ht) 0
      (by simp [Prod.smul_mk, mul_assoc])
    rw [←s]
    congr 2
    funext v; simp only [Pi.smul_apply, Sheaf.dil, rshift_zero, Prod.smul_mk, smul_eq_mul, mul_one]
    exact inv_smul_smul₀ (g t ht).ne_zero _

end Motion

/-! ## Chamber probes -/

/-- Generator of time translation (`false`) or centered dilation (`true`). -/
def gen (t : K) : Bool → Sheaf → Sheaf
  | false, x => x.rTime 0
  | true, x => x.rDil - t • x.rTime 0

def test (p : Pose) (x : Sheaf) (i) (k) := gen (p.T i) k (focus i x)

/-- Simultaneous probe. -/
def probe (p : Pose) (x : Sheaf) : Sheaf →ₗ[K] Pose where
  toFun y := (fun i => budPair 0 y (test p x i false), fun i => budPair 0 y (test p x i true))
  map_add' := fun _ _ => Prod.ext (funext fun _ => budPair_bilinear.add_left ..)
                                  (funext fun _ => budPair_bilinear.add_left ..)
  map_smul' := fun _ _ => Prod.ext (funext fun _ => budPair_bilinear.smul_left ..)
                                  (funext fun _ => budPair_bilinear.smul_left ..)

lemma probe_fst (p x y i) : (probe p x y).1 i = budPair 0 y (test p x i false) := rfl
lemma probe_snd (p x y i) : (probe p x y).2 i = budPair 0 y (test p x i true) := rfl

lemma gen_congr (t k) {v} (h : x v = y v) : gen t k x v = gen t k y v := by
  cases k <;> simp [gen, Sheaf.rTime, Sheaf.rDil, h]

lemma gen_zero (t k) : gen t k 0 = 0 := by
  have u : Sheaf.rDil 0 = 0 := by simpa using moves.rDil.smul 0 .zero
  cases k <;> simp [gen, u, (Sheaf.linear_rTime _).zero]

lemma gen_empty (t k) {v} (h : x v = 0) : gen t k x v = 0 := by
  rw [gen_congr (y := 0) t k h, gen_zero];rfl

lemma test_apply (p x i k e) :
    test p x i k (poseLabel e) = if e.1 = i then gen (p.T i) k x (poseLabel e) else 0 := by
  split
  · exact gen_congr _ _ (by rw [focus_apply, ite_eq_left (by assumption)])
  exact gen_empty _ _ (by rw [focus_apply, ite_eq_right (by assumption)])

lemma sum_time (hx : SparseCopy x) (p : Pose) (y : Sheaf) :
    ∑ i, (probe p x y).1 i = budPair 0 y (x.rTime 0) := by
  simp_rw [probe_fst]
  rw [← budPair_bilinear.sum_right]
  congr 1
  funext v
  rw [Finset.sum_apply]
  by_cases hv : v ∈ Set.range poseLabel
  · obtain ⟨e, rfl⟩ := hv
    simp [test_apply, gen]
  · rw [Finset.sum_eq_zero]
    · exact (gen_empty 0 false (hx v hv)).symm
    · intro i _; exact gen_empty _ _ (by rw [focus, hx v hv, smul_zero])

lemma test_local (hx : SparseCopy x) (p i k) (F : Sheaf → Sheaf)
    (hF : ∀ a b : Sheaf, ∀ v, a v = b v → F a v = F b v) :
    budPair 0 (F x) (test p x i k) =
      budPair 0 (F (focus i x)) (gen (p.T i) k (focus i x)) := by
  unfold test
  refine integralZ_congr fun v _ => ?_
  rcases hx.cases i v with h|h
  · rw [hF _ _ _ h]
  · rw [gen_empty _ _ h, kip2_zero_right, kip2_zero_right]

namespace Nice
variable (hx : Nice p base x)
include hx

lemma flat :
    probe p x (afG 0 x) =
      (fun i => (scene p x).force i (1, 0), fun i => (scene p x).force i (0, 1)) := by
  refine Prod.ext (funext (Motion.time hx)) (funext fun i => ?_)
  dsimp only
  rw [probe_snd, test, gen, budPair_bilinear.sub_right, budPair_bilinear.smul_right,
      Motion.time hx, Motion.stretch hx]
  exact (hx.setpiece.center ..).symm

lemma detune (ω n) : probe p x (x.detune ω n) = 0 := by
  suffices ∀ i k, budPair 0 (x.detune ω n) (test p x i k) = 0 from
    Prod.ext (funext fun i => this i false) (funext fun i => this i true)
  intro i k
  rw [test_local hx.sparse p i k (Sheaf.detune ω n)
    (fun _ _ _ h => by rw [Sheaf.detune, Sheaf.detune, h])]
  have g := (hx.focus i).cased
  cases k
  · exact wards.tune_time 0 ω n g
  · rw [gen, budPair_bilinear.sub_right, budPair_bilinear.smul_right, wards.tune_dil _ _ _ g,
        wards.tune_time _ _ _ g, mul_zero, sub_zero]

end Nice

/-! ## Sky energy test -/

/-- Sky-energy pairing. -/
def weigh (x : Sheaf) (v : Sky) := ∫ᶻ n, v n * budρ 0 x n ∂kProb2

lemma weigh_zero (x) : weigh x 0 = 0 := by simp [weigh]
lemma weigh_neg (x v) : weigh x (-v) = -weigh x v := by simp [weigh, integralZ_neg]
lemma weigh_add (x u v) : weigh x (u+v) = weigh x u + weigh x v := by simp [weigh, add_mul, integralZ_add]

lemma weigh_sub (x u v) : weigh x (u-v) = weigh x u - weigh x v := by
  rw [sub_eq_add_neg, weigh_add, weigh_neg, sub_eq_add_neg]
lemma weigh_smul (x : Sheaf) (a : K) (v) : weigh x (a • v) = a*weigh x v := by
  simp [weigh, mul_assoc, integralZ_const_mul]

namespace Nice
variable (hx : Nice p base x)
include hx

lemma weigh_const (a) : weigh x (fun _ => a) = a * budMass 0 x :=
  (integralZ_const_mul ..).trans (by rw [moments.mass_eq _ hx.plain])

lemma recoil {y : Trio} (hy : y.Good base) :
    probe p x (y.bend x) =
      (fun i => weigh (Primary.focus i x) y.second,
       fun i => -weigh (Primary.focus i x) y.first - p.T i * weigh (Primary.focus i x) y.second) := by
  have g (i) := (hx.focus i).cased
  have t := hy.weaken range_base.tier.2
  have l (i k) := test_local hx.sparse p i k y.bend
    (fun _ _ _ h => congrArg y.applyRad h)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact (l i false).trans (wards.bend_time 0 t (g i))
  · rw [probe_snd, l, gen, budPair_bilinear.sub_right, budPair_bilinear.smul_right,
        wards.bend_dil 0 t (g i), wards.bend_time 0 t (g i)]
    rfl
end Nice

open KS2 (longitude)
abbrev rim : KS2 := longitude 0 0

lemma lon_turn (φ z) : KS2.rotate (KS3.az φ) (longitude 0 z) = longitude φ z := by
  apply Subtype.ext
  rw [KS2.rotate]
  simp [KS2.longitude_val', KS3.az_mulVec, arr3_0, arr3_1, arr3_2, K.sin_zero, K.cos_zero, mul_comm]

lemma rim_variation {v : Sky} (hv : RawSky v) {z} (hz : Price base z) (φ) :
    Price base (v (longitude φ z) - v rim) := by
  rw [←lon_turn, hv.axial]
  exact (raw_cap hv).equator hv.grad positive_base hz

namespace Nice
open scoped KArith
variable (hx : Nice p base x)
include hx

lemma weigh_price {v : Sky} (hv : EvenZ base v)
    {q} (hq : ∀ φ z, Price base z → Price q (v (longitude φ z))) :
    Price q (weigh x v) := by
  have eq := bends.pair_self 0 (Trio.good_scalar hv) hx.plain
  rw [Trio.scalar_pair, budTrio_first, ←weigh, hx.sparse.pair, bends.scalar, ← Finset.mul_sum] at eq
  rw [←mul_left_cancel₀ two_ne_zero eq]
  refine Price.sum fun e _ => Price.re (price_norm_iff.mp ?_)
  have y := (hx.fine e).dens hv.reg.ofK (fun φ z hz => (hq φ z hz).ofK)
  have py := y.norm
  refine ((hx.norm (poseLabel e)).mul py).mono (by unfold Wrap.scale;karith) |>.of_abs_le ?_
  rw [abs_of_nonneg (KC.abs_nonneg _)]
  exact ((hx.int _).kip2_abs_le y.band.band.integrableZ).trans (le_abs_self _)

lemma weigh_raw {v} (hv : RawSky v) : Price 0 (weigh x v) :=
  hx.weigh_price hv.even (fun _ _ _ => hv.price _)

/-- Equatorial value times energy to natural-width accuracy. -/
lemma weigh_estimate {v} (hv : RawSky v) :
    Price base (weigh x v - v rim * budMass 0 x) := by
  rw [←hx.weigh_const, ←weigh_sub]
  exact hx.weigh_price (hv.even.sub (.const _)) (fun φ _ hz => rim_variation hv hz φ)

end Nice

lemma waveMass_zero : waveMass 0 = 0 := by rw [waveMass, kip2_zero_left, KC.zero_re]

lemma SparseCopy.mass (hx : SparseCopy x) (lam) :
    budMass lam x = ∑ e, waveMass (x (poseLabel e)) := by
  rw [budMass, pose_sum]
  · simp [sat_zero]
  · intro v hv;rw [hx v hv, waveMass_zero, mul_zero]

set_option backward.isDefEq.respectTransparency.types false in
lemma chamber_mass (hx : Nice p base x) (h : ∀ e, waveMass (x (poseLabel e)) = p.energy e) (i) :
    budMass 0 (focus i x) = mass i := by
  rw [(hx.focus i).sparse.mass]
  simp only [focus_apply, apply_ite waveMass, h, waveMass_zero, Fintype.sum_prod_type]
  simp [Finset.sum_ite_irrel, Pose.energy]
  ring

/-! ## Force estimates -/

/-- Test the gradient of a bud with raw (small Lipschitz) potential. -/
structure Trial (p : Pose) (b : Bud) : Prop where
  nice : Nice p base b.X
  lam : b.lam = 0
  pot : RawSky b.pot

namespace Trial
variable {b : Bud} (h : Trial p b)
include h

lemma response :
    probe p b.X b.G =
      probe p b.X (afG 0 b.X) + (0, fun i => -weigh (focus i b.X) b.pot) := by
  have e : b.G = afG 0 b.X + (Trio.scalar b.pot).bend b.X - b.X.detune b.w b.nu := by
    rw [bends.scalar]; funext v
    rw [Bud.G, h.lam, Pi.sub_apply, Pi.add_apply, Sheaf.detune, sub_add_eq_sub_sub]
  rw [e, map_sub, h.nice.detune, sub_zero, map_add, h.nice.recoil (Trio.good_scalar h.pot.even)]
  simp only [Trio.scalar_first, Trio.scalar_second, weigh_zero, mul_zero, sub_zero];rfl

lemma sum : ∑ i, (probe p b.X b.G).1 i = 0 := by
  rw [h.response, Prod.fst_add, add_zero, sum_time h.nice.sparse, wards.af_time _ h.nice.cased]

lemma formula :
    probe p b.X b.G =
     (fun i => (scene p b.X).force i (1, 0),
      fun i => (scene p b.X).force i (0, 1) - weigh (focus i b.X) b.pot) := by
  rw [h.response, h.nice.flat, Prod.mk_add_mk, add_zero]
  simp_rw [sub_eq_add_neg];rfl

/-- Ward bound for nice carriers (no posed-solution hypothesis). -/
lemma price : Price 0 (probe p b.X b.G) := by
  rw [h.formula]
  exact ⟨fun i => h.nice.setpiece.force_price i ⟨.one, .zero⟩,
         fun i => (h.nice.setpiece.force_price i (v := (0, 1)) ⟨.zero, .one⟩).sub
           ((h.nice.focus i).weigh_raw h.pot)⟩

lemma leading (he : ∀ e, waveMass (b.X (poseLabel e)) = p.energy e)
    (hi : (scene p b.X).Ideal)
    (hl : Price 0.8 (-b.pot rim - level p)) :
    CostOK Toll.fee p (probe p b.X b.G) := by
  rw [CostOK, h.formula, Primary.leading]
  constructor
  · intro i
    have r := h.nice.setpiece.leading i hi (v := (1, 0)) ⟨.one, .zero⟩
    simp [Setpiece.spot, Prod.smul_mk] at r
    exact r.mono (by norm_num)
  · intro i
    have r := h.nice.setpiece.leading i hi (v := (0, 1)) ⟨.zero, .one⟩
    simp [Setpiece.spot, Prod.smul_mk] at r
    have w : Price 0.15 (-weigh (focus i b.X) b.pot - mass i * level p) := by
      have g := (h.nice.focus i).weigh_estimate h.pot
      rw [chamber_mass h.nice he] at g
      rw [←show ∀ z : K, -(z-b.pot rim * mass i) + mass i*(-b.pot rim - level p) =
          -z - mass i*level p by intro;ring]
      zprice [g, hl, PoseTheory.mass_price i, lower_base]
    dsimp only [Prod.snd_sub, Pi.sub_apply]

    rw [sub_eq_add_neg _ (weigh ..), add_sub_add_comm]
    exact (r.mono (by norm_num)).add w

end Trial

/-! ## Reading columns -/

def peg (i : Chamber) := clr (major i)

lemma peg_injective : Function.Injective peg :=
  fun _ _ h => congrArg Prod.fst (PoseTheory.clr_injective h)

/-- Ready in the pose. -/
structure Seated (p : Pose) (s : Stem) : Prop where
  can : s.can = p.can
  ready : s.Ready true base

namespace Seated

variable {s : Stem} (h : Seated p s)
include h

lemma pin (i) : s.Pin i ↔ ∃ j, i = peg j := by
  rw [Stem.Pin, Stem.Active, h.can]
  exact PoseTheory.pin ..

lemma peg_pin (i) : s.Pin (peg i) := (h.pin _).mpr ⟨_, rfl⟩
lemma tau (i) : s.can.τ (peg i) = p.T i := h.can ▸ Wrap.tau p (major i)

lemma peg_congr (i k) (he : x (poseLabel (major i)) = y (poseLabel (major i))) :
    budPair 0 (s.geoCol (peg i) k) x = budPair 0 (s.geoCol (peg i) k) y := by
  refine integralZ_congr fun v _ => ?_
  by_cases hv : v = poseLabel (major i)
  · rw [hv, he]
  · rw [Stem.geoCol, ite_eq_left (h.peg_pin _)]
    change v ≠ Stem.car (peg i) at hv
    rw [Pi.single_eq_of_ne hv, kip2_zero_left, kip2_zero_left]

def index : Bool → Fin 4
  | false => 0
  | true => 1

lemma geo_col (i j k b) :
    budPair 0 (s.geoCol j k) (test p s.X i b) =
      if j = peg i then (if k = index b then 1 else 0) else 0 := by
  split
  · rename_i e;subst j
    have tests := WardLaw.tests h.ready le_rfl
    rw [h.peg_congr (y := gen (p.T i) b s.X) i k (by rw [test_apply]; exact ite_eq_left rfl)]
    conv_lhs => rw [←h.ready.lam]
    cases b
    · rw [gen, tests.time (h.peg_pin i)]
      fin_cases k <;> rfl
    · rw [gen, budPair_bilinear.sub_right, budPair_bilinear.smul_right,
          tests.time (h.peg_pin i), tests.dil (h.peg_pin i), h.tau]
      fin_cases k <;> simp [arr4, index]
  · rename_i e
    by_cases hj : s.Pin j
    · obtain ⟨l, rfl⟩ := (h.pin j).mp hj
      have ne : (major l).1 ≠ i := mt (congrArg peg) e
      rw [h.peg_congr (y := 0) l k (by rw [test_apply, ite_eq_right ne];rfl), budPair_bilinear.zero_right]
    rw [Stem.geoCol, ite_eq_right hj, budPair_bilinear.zero_left]

lemma column {a : Aux} (ha : a.phase = 0) :
    probe p s.X (s.cols a) = readKnobs a.geo := by
  suffices g : ∀ i b, budPair 0 (s.cols a) (test p s.X i b) = a.geo (peg i) (index b) from
    Prod.ext (funext fun i => g i false) (funext fun i => g i true)
  intro i b
  simp [Stem.cols, ha, budPair_bilinear.sum_left, budPair_bilinear.smul_left,
       h.geo_col, mul_ite, Finset.sum_ite_irrel]

end Seated

/-! ## Balance for the crossing -/

variable [FrontTheory]

lemma seated (hp : p.Valid) : Seated p (cell p) :=
  ⟨(posed hp).can, (posed hp).ready⟩

lemma trial (hp : p.Valid) : Trial p (cell p).toBud :=
  ⟨nice hp, (posed hp).ready.lam, pot hp ▸ FrontTheory.field (nice hp)⟩

lemma row_formula (hp : p.Valid) :
    row p = probe p (cell p).X (cell p).G := by
  have f := congrArg (probe p (cell p).X) (posed hp).eqn
  rw [map_add, map_zero, (seated hp).column rfl] at f
  exact (eq_neg_of_add_eq_zero_left f).symm

theorem balance : BalanceTheory where
  approx := by
    refine ⟨Toll.fee, Toll.fee_ok, fun p hp => ?_⟩
    rw [row_formula hp]
    refine (trial hp).leading (posed hp).energy (ideal hp (posed hp)) ?_
    rw [pot hp, Pi.neg_apply, neg_neg]
    exact (WeatherTheory.solution hp (sky_raw hp)).1
  sum _ hp := row_formula hp ▸ (trial hp).sum

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Primary.balance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary
