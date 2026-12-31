module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.More
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Refined
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Probe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast

/-!
# Arch placement, clearance, and cap crossings

The clearance geometry at each arch target (ADS rgeo).
We're still working in meridian coordinates. We can abstract
one simple feature of the arch geometry near an endpoint: a cone,
or fan, going from the target with a certain range of slopes
(to tiny errors, and extended a tiny distance backwards).
There'll also be information on velocities and sides for
comparing exposures.

The annulus and arch come with a variety of scales. We use
`rodprobe` for many small checks here.

The first part of this file sets up simpler analytic tools:

* an intermediate value argument for the level, on chords
  (line segments in radius and sine of latitude);
* secant matrices for the pocket coordinate change;
* pulling velocities through the pocket chart at low cost.

The second part (`Pier`) is the geometric model.

Finally we apply the model to the relay.
We use two stages: clearance of the central trajectory as soon as
we know `Drawn`, then also of the needles given `Crafted`.

* First we analyze the path geometry. Prove the fan shape, its
  refinement (sign of deviation from a central slope), and analogous
  velocity slope bounds near the endpoints.
* Transfer clearance and crossing results to the forge; in particular,
  show that cap tests are taking place in our corner region of the chart.
* Verify the quantitative hypotheses for using the model, in the relay
  environment supplied by `Truck`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Azure

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped Probe ZoomCalc.KRing KArith

section

open ZoomCalc AxK T.Glide Set Filter
open ZoomCalc.Cart (size)

open scoped ZoomCalc.Fast

variable [Zoom]

def sine (x : KV 4) : K := x 3 / srad x

def bulb (y r : K) : KV 4 :=
  vec4 0 (r*K.sqrt (1-y^2)) 0 (r*y)

section
variable [AxK.Theory]

lemma sine_polar {q : KV 4} (h : q ∈ polarDom) : sine (polar q) = K.sin (q 3) := by
  rw [sine, srad_polar h, polar_eq]
  exact mul_div_cancel_left₀ _ h.1.ne'

lemma bearing {x : KV 4} (h : 0 < cylrad x) :
    (latitude x).sin = sine x ∧
      (latitude x).cos = cylrad x / srad x := by
  obtain ⟨q,hq,rfl⟩ := exists_polar h
  rw [latitude_polar hq, sine_polar hq, cylrad_polar hq, srad_polar hq]
  exact ⟨rfl,(mul_div_cancel_left₀ _ hq.1.ne').symm⟩

lemma bulb_sound {y r : K} (hy : |y| ≤ 1) (hr : 0 < r) :
    sine (bulb y r) = y ∧ srad (bulb y r) = r := by
  have h := K.sq_sqrt (show 0 ≤ 1-y^2 by
    have ⟨l,u⟩ := abs_le.mp hy; karith [l * u])
  have e : srad (bulb y r) = r := by
    apply (sq_eq_sq₀ (srad_nonneg _) hr.le).mp
    rw [srad_sq]
    change (r * K.sqrt _)^2 + 0^2 + (r*y)^2 = r^2
    karith [h * r^2]
  exact ⟨by rw [sine,e]; exact mul_div_cancel_left₀ _ hr.ne', e⟩

lemma level_bulb {b : Ann K} {w} (B : b.Regular w)
    {x} (hr : 0 < srad x) (hy : |sine x| < 1) :
    b.level (bulb (sine x) (srad x)) = b.level x := by
  have hc : 0 < cylrad x := by
    rw [sine, abs_div, abs_of_pos hr, div_lt_one hr] at hy
    refine lt_of_le_of_ne (cylrad_nonneg _) fun hn => ?_
    have ⟨l,u⟩ := abs_lt.mp hy
    karith [srad_sq' x, hn * (cylrad x), l * u]
  obtain ⟨q,hq,rfl⟩ := exists_polar hc
  rw [srad_polar hq, sine_polar hq]
  have e : shiftT (q 0) (rot (q 1) (bulb ((q 3).sin) (q 2))) = polar q := by
    have h : K.sqrt (1-(q 3).sin^2) = (q 3).cos :=
      K.sqrt_eq (cos_pos hq).le (by karith [K.sin_sq_add_cos_sq (q 3)])
    rw [polar_eq, bulb, h]
    refine ext4 (zero_add _) ?_ ?_ rfl
    · change _ * (q 2 * (q 3).cos) - _ * 0 = _
      rw [mul_zero, sub_zero, mul_comm, mul_assoc]
      rfl
    · change _ * (q 2 * (q 3).cos) + _ * 0 = _
      rw [mul_zero, add_zero, mul_comm, mul_assoc]
      rfl
  rw [←e, Ann.level, Ann.level, B.pitch_time, B.pitch_rot]

variable [IntegrationTheory]

lemma level_between {b : Ann K} {w} (B : b.Regular w)
    {x x'} (hr : 0 < srad x) (hy : |sine x| < 1)
    (kr : 0 < srad x') (ky : |sine x'| < 1)
    {z} (hz : z ∈ uIcc (b.level x) (b.level x')) :
    ∃ t ∈ Icc (0 : K) 1, ∃ y, sine y = sine x + t*(sine x' - sine x) ∧
      srad y = srad x + t*(srad x' - srad x) ∧ b.level y = z := by
  let l t := sine x + t*(sine x' - sine x)
  let r t := srad x + t*(srad x' - srad x)
  have L : LiftsOn l (uIcc 0 1) := (LiftsOn.const _).add (LiftsOn.id.mul (.const _))
  have R : LiftsOn r (uIcc 0 1) := (LiftsOn.const _).add (LiftsOn.id.mul (.const _))
  let f t := bulb (l t) (r t)
  have F : LiftsOn f (uIcc 0 1) := .pi <| by
    intro i
    fin_cases i
    · exact .const 0
    · exact R.mul ((LiftsOn.const _).sub (L.pow 2)).sqrt
    · exact .const 0
    · exact R.mul L
  have G : LiftsOn (fun t => b.level (f t)) (uIcc 0 1) :=
    (LiftsOn.const b.a).mul ((B.pitch_lifts.comp F (mapsTo_univ ..)).sub (.const _))
  rw [← level_bulb B hr hy, ← level_bulb B kr ky] at hz
  obtain ⟨t,ht,e⟩ := intermediate_valueZ G (y := z) (by simpa [f,l,r])
  rw [uIcc_of_le zero_le_one] at ht
  have lr : |l t| ≤ 1 := by
    obtain ⟨xl,xu⟩ := abs_lt.mp hy
    obtain ⟨yl,yu⟩ := abs_lt.mp ky
    exact abs_le.mpr ⟨by unfold l; karith [ht.2*xl, ht.1*yl],
      by unfold l; karith [ht.2*xu, ht.1*yu]⟩
  have rr : 0 < r t := by
    rcases ht.1.eq_or_lt with h | h
    · simpa [← h,r]
    · unfold r
      karith [h * kr, ht.2 * hr]
  exact ⟨t,ht,f t,(bulb_sound lr rr).1,(bulb_sound lr rr).2,e⟩

end

private lemma strictly {ι : Type} {l : Filter ι} {x : K} {f : ι → K}
    (F : LimZ l f x) {r : K} (hr : 0 < r) : ∀ᶠ i in l, |f i - x| < r := by
  obtain ⟨p,h⟩ := exists_low hr.ne'
  exact (F.high p).mono fun _ e => by simpa [abs_of_pos hr] using e.abs_lt h

private lemma triangle (x y : K) : |x| ≤ |x-y|+|y| := by
  simpa using abs_add_le (x-y) y

lemma staysBelow {ι : Type} {l : Filter ι} {x : K} {f : ι → K}
    (F : LimZ l f x) {r : K} (hr : |x| < r) : ∀ᶠ i in l, |f i| < r := by
  refine (strictly F (sub_pos_of_lt hr)).mono fun i hi => ?_
  exact lt_of_le_of_lt (triangle (f i) x) (by karith [hi])

private lemma closes {ι : Type} {l : Filter ι} [l.NeBot] {x : K} {f : ι → K}
    (F : LimZ l f x) {r : K} (hr : ∀ᶠ i in l, |f i| ≤ r) : |x| ≤ r := by
  by_contra! h
  obtain ⟨i,a,b⟩ := (hr.and (strictly F (sub_pos_of_lt h))).exists
  have c := triangle x (f i)
  rw [abs_sub_comm] at c
  karith [a,b,c]

lemma chart_hol {b : Spine K} {w} (B : b.Regular w) {q} (hq : q ∈ b.band) :
    HolAt b.chart q :=
  ⟨_,B.chart_reg.hol q hq⟩

section
variable [ArcTheory]

/-- Cost of pulling a vector through an annular chart, by the
branch-near Lipschitz condition. -/
lemma pull_chart {b : Spine K} {w} (B : b.Regular w) {q} (hq : q ∈ b.band)
    (v : KV 4) {M : K} (hv : ∀ i, |v i| ≤ M) :
    ∃ u : KV 4, HasDifZ b.chart q u v ∧ ∀ i, |u i| ≤ 100*M/b.len := by
  let x := b.chart q
  let c := (q 1,q 3)
  let g := b.unchart c
  have q1 : |q 1 - c.1| < 2 := by simp [c]
  have q3 : |q 3 - c.2| < 2 := by simp [c]
  have eq : g x = q := B.unchart_chart hq q1 q3
  have how : HolAt (Function.uncurry b.unchart) (c,x) :=
    ⟨_,B.unchart_reg.hol (c,x) ⟨q,hq,q1,q3,rfl⟩⟩
  have how' : HolAt g x := how.comp ((HolAt.const c).pair .id)
  have d := how'.hasDifZ v
  have lp := B.len.pos
  have m : 0 ≤ M := (abs_nonneg _).trans (hv 0)
  have e : ∀ᶠ t : K in nhdsZ 0, b.chart (g (x+t • v)) = x+t • v ∧
      ∀ i, |g (x+t • v) i - q i| ≤ |t| * (100*M/b.len) := by
    have margin : 0 < min 1 (b.wide - |q 2 - b.p₀|) := lt_min zero_lt_one (sub_pos.mpr hq)
    have lm : LimZ (nhdsZ (0 : K)) (fun t => t * (100*M/b.len)) 0 := by
      simpa using LimZ.id (x := (0 : K)) |>.mul (.const (100*M/b.len))
    refine (strictly lm margin).mono fun t ht => ?_
    rw [sub_zero, abs_mul, abs_of_nonneg (show 0 ≤ 100*M/b.len by positivity),
      mul_div_assoc', lt_min_iff] at ht
    rw [show |t| *(100*M) = 100*(|t| *M) by karith] at ht
    have hy (i) : |(x+t • v) i - x i| ≤ |t| * M := by
      rw [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg t)
    have htube : x+t • v ∈ b.tube := by
      have s := B.pitch_lip _ _ _ hy
      rw [show b.pitch x = q 2 from B.pitch_chart hq] at s
      exact (abs_sub_le _ _ _).trans_lt ((lt_sub_iff_add_lt).mp (s.trans_lt ht.2))
    obtain ⟨p,hp,ep,cp⟩ := B.branch_near _ hq htube hy ((div_lt_one lp).mp ht.1)
    have hm (i) : |p i - q i| < 2 := (cp i).trans_lt (ht.1.trans (by norm_num))
    rw [show g (x+t • v) = p by rw [←ep]; exact B.unchart_chart hp (hm 1) (hm 3)]
    exact ⟨ep,fun i => (cp i).trans_eq (by kring)⟩
  refine ⟨difZ g x v, ?_, fun i => closes (d.limZ.apply i) ?_⟩
  · have cg := d.comp (show HolAt b.chart (g x) by rw [eq]; exact chart_hol B hq)
    have also : HasDifZ (fun y => b.chart (g y)) x v v :=
      (HasDifZ.id (x := x) (v := v)).congr_line (e.mono fun _ h => h.1.symm)
    have ok := cg.uniq also
    rw [eq] at ok
    exact ((chart_hol B hq).hasDifZ _).congr_value ok
  · filter_upwards [puncturedZ_le e, eventually_ne_puncturedZ] with t ht ht'
    rw [Pi.smul_apply, Pi.sub_apply, eq, smul_eq_mul, abs_mul, abs_inv]
    exact (inv_mul_le_iff₀ (abs_pos.mpr ht')).mpr (ht.2 i)

lemma pocket_hol {b : Ann K} {w} (B : b.Regular w) {q} (hq : q ∈ b.pocketBand) :
    HolAt b.pocketChart q := by
  have H : HolAt b.pocket q := holAt_pi_iff.mpr <| by
    have I := HolAt.id (x := q)
    intro i
    fin_cases i
    · exact ((I.apply 0).mul (.const _)).mul (.const _)
    · exact ((I.apply 1).mul (.const _)).div (.const 3) (by norm_num)
    · exact (HolAt.const _).add ((I.apply 2).div (.const b.a) B.a.pos.ne')
    · exact (I.apply 3).div (.const b.a) B.a.pos.ne'
  exact (chart_hol B.toRegular (q := b.pocket q) hq).comp H

lemma pull_pocket {b : Ann K} {w} (B : b.Regular w) (P : 1 ≤ b.pocketUnit)
    {q} (hq : q ∈ b.pocketBand)
    (v : KV 4) {M : K} (hv : ∀ i, |v i| ≤ M) :
    ∃ u : KV 4, HasDifZ b.pocketChart q u v ∧ ∀ i, |u i| ≤ 3*(100*M/b.len) := by
  obtain ⟨u,d,c⟩ := pull_chart B.toRegular (q := b.pocket q) hq v hv
  have r : 1 ≤ b.red := by
    rw [B.red, ← K.sqrt_one]
    apply K.sqrt_mono; norm_num
  refine ⟨![u 0 / b.red / b.pocketUnit, u 1 * 3 / b.pocketUnit,
    u 2 * b.a, u 3 * b.a], d.congr_line ?_, ?_⟩
  · refine .of_forall fun t => congrArg b.chart ?_
    apply ext4 <;> simp [Ann.pocket, Ann.atDepth] <;>
      kring [B.a.pos.ne', B.pocketUnit_pos.ne', B.red_pos.ne']
  · have far i : |u i| ≤ 3*(100*M/b.len) := by karith [c i, abs_nonneg (u i)]
    have a i : |u i*b.a| ≤ 3*(100*M/b.len) := by
      rw [abs_mul, abs_of_pos B.a.pos]
      exact (mul_le_of_le_one_right (abs_nonneg _) B.a_le).trans (far i)
    intro i
    fin_cases i
    · change |u 0 / _ / _| ≤ _
      rw [abs_div, abs_of_pos B.pocketUnit_pos]
      apply (div_le_self (abs_nonneg _) P).trans
      rw [abs_div, abs_of_pos B.red_pos]
      exact (div_le_self (abs_nonneg _) r).trans (far 0)
    · change |u 1 * 3 / _| ≤ _
      rw [abs_div, abs_of_pos B.pocketUnit_pos]
      apply (div_le_self (abs_nonneg _) P).trans
      rw [abs_mul, abs_of_pos (show (0:K) < 3 by norm_num)]
      karith [c 1]
    · exact a 2
    · exact a 3

end

/-! ## Eastern graph -/

/-- Matrix slope bounds, in pocket steps (depth, pocket angle).
The entry β has a critical **upper** bound (the slope test). -/
def Shear (P h dx dy dY dr : K) : Prop :=
  (∃ α β, (0.5 ≤ α ∧ α ≤ 12) ∧ (-0.25 ≤ β ∧ β ≤ h) ∧
    dr = P*(α*dx + β*dy)) ∧
  (∃ γ δ, |γ| ≤ 0.25 ∧ (0.3 ≤ δ ∧ δ ≤ 0.36) ∧
    dY = P*(γ*dx + δ*dy))

structure East (b : Ann K) (w : ℝ) (h : K) : Prop where
  ann : b.Regular w
  bow : b.toSpine.Bow h
  speed {q} : q ∈ b.band → ∀ i, |T.Glide.jac b.chart q i 2| ≤ 3*b.len

namespace East

private lemma mvt [ArcTheory] [IntegrationTheory] {b : Ann K} {f : K × K → K}
    (L : LiftsOn f {z | b.Near z.1}) (D : ∀ {z}, b.Near z.1 → HolAt f z)
    {z z'} (hz : b.Near z.1) (hz' : b.Near z'.1)
    {x y} (k : z.2 ∈ Icc x y) (k' : z'.2 ∈ Icc x y) :
    ∃ m : K × K, b.Near m.1 ∧ m.2 ∈ Icc x y ∧ f z - f z' = difZ f m (z-z') := by
  let g (t : K) := z' + t • (z-z')
  have near (t) (ht : t ∈ Icc (0:K) 1) : b.Near (g t).1 := by
    obtain ⟨l,r⟩ := abs_lt.mp hz
    obtain ⟨l',r'⟩ := abs_lt.mp hz'
    rcases ht.1.eq_or_lt with h | h
    · simpa [g,←h]
    · change |_ + t*(z.1-z'.1) - _| < _
      exact abs_lt.mpr ⟨by karith [h*l, ht.2*l'], by karith [h*r, ht.2*r']⟩
  have lift : LiftsOn (fun t => f (g t)) (Icc 0 1) :=
    L.comp ((LiftsOn.const _).add (LiftsOn.id.smul (.const _))) near

  have d (t) : HasDifZ g t 1 (z-z') :=
    ((HasDifZ.const z').add (HasDifZ.id.smul (.const (z-z')))).congr_value (by simp)
  obtain ⟨t,ht,e⟩ := mean_valueZ (f' := fun t => difZ f (g t) (z-z')) zero_lt_one lift
    (fun t ht => (d t).comp (D (near t ⟨ht.1.le,ht.2.le⟩)))
  refine ⟨_,near t ⟨ht.1.le,ht.2.le⟩,?_,by simpa [g] using e⟩
  change z'.2 + t*(z.2-z'.2) ∈ Icc x y
  exact ⟨by karith [ht.1*k.1, ht.2*k'.1], by karith [ht.1*k.2, ht.2*k'.2]⟩

private def tab (z : K × K) := vec4 (0 : K) 0 z.1 z.2

variable (b : Ann K)

private def r (z : K × K) : K := b.radius z.1 z.2
private def y (z : K × K) : K := b.lat z.1 z.2
private def Y (z : K × K) : K := K.sin (y b z)

variable {b} {w : ℝ} {h : K} (B : East b w h)

private lemma axes [ArcTheory] {f : K × K → K} {z} (H : HolAt f z) (v : K × K) :
    difZ f z v = difZ (fun t => f (t,z.2)) z.1 1*v.1 + difZ (fun t => f (z.1,t)) z.2 1*v.2 := by
  rw [(((HasDifZ.id (x := z.1) (v := (1:K))).pair (.const z.2)).comp (g := f) H).difZ,
      (((HasDifZ.const z.1).pair (HasDifZ.id (x := z.2) (v := (1:K)))).comp (g := f) H).difZ]
  conv => lhs; arg 3; rw [show v = v.1 • (1,0) + v.2 • (0,1) by ext <;> simp]
  rw [H.difZ_dir_add, H.difZ_dir_smul, H.difZ_dir_smul, smul_eq_mul, smul_eq_mul]
  rw [mul_comm v.1,mul_comm v.2]

variable {z : K × K}
include B

private lemma band (hz : b.Near z.1) : tab z ∈ b.band := B.ann.near_wide hz

private lemma cylinder {q} (hq : q ∈ b.band) : 0 < cylrad (b.chart q) := by
  obtain ⟨c,_⟩ := abs_lt.mp (B.ann.locus (B.ann.toCharted.into hq)).1
  karith [c]

variable [AxK.Theory]

private lemma radial {q} (hq : q ∈ b.band) : 0 < srad (b.chart q) :=
  (B.cylinder hq).trans_le (cylrad_le _)

lemma radius_pos {p} (hp : b.Near p) (u) : 0 < b.radius p u :=
  B.radial (B.band (z := (p,u)) hp)

lemma chart_reads {q} (hq : q ∈ b.band) :
    sine (b.chart q) = (b.lat (q 2) (q 3)).sin ∧
    srad (b.chart q) = b.radius (q 2) (q 3) := by
  let z := tab (q 2,q 3)
  have hz : z ∈ b.band := hq
  have e := B.ann.chart_slide hz (q 0) (q 1)
  have a : slide (q 0) (q 1) z = q :=
    ext4 (zero_add _) (zero_add _) (add_zero _) (add_zero _)
  rw [a] at e
  rw [e, sine, srad_shiftT, srad_rot]
  exact ⟨(bearing (B.cylinder hz)).1.symm,rfl⟩

lemma pocket_reads {q} (hq : q ∈ b.pocketBand) :
    sine (b.pocketChart q) = (b.lat (b.atDepth (q 2)) (q 3 / b.a)).sin ∧
    srad (b.pocketChart q) = b.radius (b.atDepth (q 2)) (q 3 / b.a) :=
  B.chart_reads (q := b.pocket q) hq

private lemma lift :
    LiftsOn (r b) {z | b.Near z.1} ∧ LiftsOn (Y b) {z | b.Near z.1} := by
  let s := {z : K × K | b.Near z.1}
  have H : LiftsOn tab s := .pi <| by
    intro i
    fin_cases i
    · exact .const 0
    · exact .const 0
    · exact LiftsOn.id.fst
    · exact LiftsOn.id.snd
  have C := B.ann.chart_reg.lifts.comp H (fun _ a => B.band a)
  exact ⟨model_srad.lifts.comp C (mapsTo_univ ..),
    (model_latitude.lifts.comp C (fun _ a => B.cylinder (B.band a))).sin⟩

private lemma cosine (hz : b.Near z.1) : 0.95 ≤ K.cos (y b z) := by
  let x := b.chart (tab z)
  have a := B.band hz
  rw [y, Spine.lat]
  change _ ≤ K.cos (latitude x)
  rw [(bearing (B.cylinder a)).2, le_div_iff₀ (B.radial a)]
  obtain ⟨c,g⟩ := B.ann.locus (B.ann.toCharted.into a)
  have k : 2 ≤ cylrad x := by karith [(abs_lt.mp c).1]
  obtain ⟨l,u⟩ := abs_lt.mp g
  apply le_of_sq_le_sq _ (cylrad_nonneg _)
  change (0.95 * srad x)^2 ≤ _
  rw [mul_pow, srad_sq']
  karith [k,k*k,l*u]

variable [ArcTheory]

private lemma smooth (hz : b.Near z.1) : HolAt (r b) z ∧ HolAt (y b) z := by
  have h₀ : HolAt tab z := holAt_pi_iff.mpr <| by
    intro i
    fin_cases i
    · exact .const 0
    · exact .const 0
    · exact HolAt.id.fst
    · exact HolAt.id.snd
  have a := B.band hz
  have e := (chart_hol B.ann.toRegular a).comp h₀
  obtain ⟨p,g⟩ := exists_low (B.radial a).ne'
  obtain ⟨q,j⟩ := exists_low (B.cylinder a).ne'
  exact ⟨HolAt.comp (g := srad) ⟨_, hol_srad g⟩ e,
    HolAt.comp (g := latitude) ⟨_, hol_latitude j⟩ e⟩

private lemma speedR (hz : b.Near z.1) :
    difZ (b.radius · z.2) z.1 1 ≤ 12 * b.len := by
  let e : KV 4 := Pi.single 2 1
  have d : HasDifZ (fun p => tab (p,z.2)) z.1 1 e := hasDifZ_pi_iff.mpr <| by
    intro i
    fin_cases i
    · exact .const 0
    · exact .const 0
    · exact .id
    · exact .const z.2
  have a := B.band hz
  have p := B.radial a
  obtain ⟨q,j⟩ := exists_low p.ne'
  have h := chart_hol B.ann.toRegular a
  have dd := (d.comp (g := b.chart) h).comp (g := srad) ⟨_,hol_srad j⟩
  change HasDifZ (b.radius · z.2) _ _ _ at dd
  rw [dd.difZ, difZ_srad p]
  calc
    _ ≤ ∑ _ : Fin 4, 3*b.len := by
      apply Finset.sum_le_sum
      intro i hi
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      have k : |dr (b.chart (tab z)) i| ≤ 1 := by
        apply le_of_sq_le_sq _ zero_le_one
        rw [sq_abs, one_pow, ← dr_dot_self p, sq]
        exact Finset.single_le_sum (f := fun i => _ * _) (fun _ _ => mul_self_nonneg _) hi
      apply (mul_le_of_le_one_left (abs_nonneg _) k).trans
      rw [← h.difZ_apply]
      exact B.speed a i
    _ = _ := by simp; karith

private lemma drShape (hz : b.Near z.1) (hz' : z.2 ∈ Icc 0 0.2)
    (v : K × K) :
    ∃ α β, (0.5 ≤ α ∧ α ≤ 12) ∧ (-0.25 ≤ β ∧ β ≤ h) ∧
      difZ (r b) z v = b.len*(α*v.1 + β*v.2) := by
  have m := B.ann.len.pos
  have e : |z.2| ≤ 0.2 := by rw [abs_of_nonneg hz'.1]; exact hz'.2
  refine ⟨difZ (b.radius · z.2) z.1 1/b.len, difZ (b.radius z.1) z.2 1/b.len,
    ⟨(le_div_iff₀ m).mpr ?_, (div_le_iff₀ m).mpr (B.speedR hz)⟩,
    ⟨(le_div_iff₀ m).mpr ?_, (div_le_iff₀ m).mpr ?_⟩, ?_⟩
  · karith [B.bow.right hz e]
  · karith [(abs_le.mp (B.bow.radial_speed hz e)).1]
  · rw [mul_comm]
    exact B.bow.slope hz hz'.1 hz'.2
  · rw [axes (B.smooth hz).1]
    unfold r
    kring +merge [m.ne']

variable [ElemTheory]

private lemma sine_smooth (hz : b.Near z.1) : HolAt (Y b) z :=
  HolAt.comp (g := K.sin) ⟨_,hol_sin _⟩ (B.smooth hz).2

private lemma dYShape (hz : b.Near z.1) (hz' : |z.2| ≤ 0.2)
    (v : K × K) :
    ∃ γ δ, |γ| ≤ 0.25 ∧ (0.3 ≤ δ ∧ δ ≤ 0.36) ∧
      difZ (Y b) z v = b.len*(γ*v.1 + δ*v.2) := by
  have m := B.ann.len.pos
  let c := K.cos (y b z)
  refine ⟨c * (difZ (b.lat · z.2) z.1 1/b.len), c * (difZ (b.lat z.1) z.2 1/b.len),
    ?_, ?_, ?_⟩
  · rw [abs_mul, abs_div, abs_of_pos m]
    refine (mul_le_of_le_one_left (by positivity) (K.abs_cos_le_one _)).trans ?_
    exact (div_le_iff₀ m).mpr (by karith [B.bow.lat_p hz hz'])
  · have u : 0.95 ≤ c := B.cosine hz
    have n : 0 ≤ c := by karith [u]
    have v : c ≤ 1 := (abs_le.mp (K.abs_cos_le_one _)).2
    obtain ⟨l,r⟩ := abs_le.mp (B.bow.up hz hz')
    exact ⟨by karith [u,n*l], by karith [v,n*r]⟩
  · unfold Y c
    rw [((B.smooth hz).2.hasDifZ v).sin.difZ, axes (B.smooth hz).2]
    unfold y
    kring +merge [m.ne']

/-- The right-going graph (in the angle variable, with p fixed). -/
lemma equator [IntegrationTheory] {p u} (hp : b.Near p) (hu : |u| ≤ 0.2) :
    ∃ δ ∈ Icc (0.3:K) 0.36, (b.lat p u).sin = b.len*(δ*u) := by
  obtain ⟨m,hm,he,e⟩ := mvt B.lift.2 B.sine_smooth
    (z := (p,u)) (z' := (p,0)) hp hp (abs_le.mp hu) (by constructor <;> norm_num)
  obtain ⟨_,δ,_,hδ,d⟩ := B.dYShape hm (abs_le.mpr he) ((p,u)-(p,0))
  refine ⟨δ,hδ,?_⟩
  rw [d] at e
  simpa [Y,y,B.bow.equator hp] using e

end East

def rr (b : Ann K) (x y : K) := b.radius (b.atDepth x) (y/b.a)
def yy (b : Ann K) (x y : K) := (b.lat (b.atDepth x) (y/b.a)).sin
def Bay (b : Ann K) (x y : K) := b.Near (b.atDepth x) ∧ y/b.a ∈ Icc 0 0.2

namespace East

private lemma reweight {b : Ann K} (α β x y : K) :
    b.len*(α*(x/b.a) + β*(y/b.a)) = b.pocketUnit*(α*x + β*y) := by
  rw [Spine.pocketUnit]
  kring

variable [AxK.Theory] [ArcTheory] [ElemTheory]
  {b : Ann K} {w : ℝ} {h : K} (B : East b w h)
include B

lemma secant [IntegrationTheory] {x y x' y'} (H : Bay b x y) (H' : Bay b x' y') :
    Shear b.pocketUnit h (x-x') (y-y') (yy b x y - yy b x' y') (rr b x y - rr b x' y') := by
  let z := (b.atDepth x,y/b.a)
  let z' := (b.atDepth x',y'/b.a)
  have D : z - z' = ((x-x')/b.a,(y-y')/b.a) := by
    simp [z,z',Ann.atDepth,sub_div]
  constructor
  · obtain ⟨m,hm,he,e⟩ := mvt B.lift.1 (fun a => (B.smooth a).1)
      (z := z) (z' := z') H.1 H'.1 H.2 H'.2
    rw [D] at e
    obtain ⟨α,β,a,f,d⟩ := B.drShape hm he ((x-x')/b.a,(y-y')/b.a)
    exact ⟨_,_,a,f,(e.trans d).trans (reweight ..)⟩
  · obtain ⟨m,hm,he,e⟩ := mvt B.lift.2 B.sine_smooth
      (z := z) (z' := z') H.1 H'.1 H.2 H'.2
    rw [D] at e
    have ee : |m.2| ≤ 0.2 := by rw [abs_of_nonneg he.1]; exact he.2
    obtain ⟨α,β,a,f,d⟩ := B.dYShape hm ee ((x-x')/b.a,(y-y')/b.a)
    exact ⟨_,_,a,f,(e.trans d).trans (reweight ..)⟩

lemma tangent {q} (H : Bay b (q 2) (q 3)) (v : KV 4) :
    ∃ dY dr,
      HasDifZ (fun x => sine (b.pocketChart x)) q v dY ∧
      HasDifZ (fun x => srad (b.pocketChart x)) q v dr ∧
      Shear b.pocketUnit h (v 2) (v 3) dY dr := by
  let z := (b.atDepth (q 2),q 3/b.a)
  let u := (v 2/b.a,v 3/b.a)
  have h : b.Near z.1 := H.1
  have k : z.2 ∈ Icc 0 0.2 := H.2
  have e (t : K) : z+t • u =
      (b.atDepth ((q+t • v) 2), (q+t • v) 3/b.a) := by
    simp only [z,u,Ann.atDepth, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    apply Prod.ext <;> dsimp only <;> kring
  have ev : ∀ᶠ t : K in nhdsZ 0, q+t • v ∈ b.pocketBand := by
    have f : LimZ (nhdsZ (0:K)) (fun t => (z+t • u).1 - b.p₀) (z.1-b.p₀) := by
      simpa only [zero_mul,add_zero] using!
        ((LimZ.const z.1).add ((LimZ.id (x := (0:K))).mul (.const u.1))).sub (.const b.p₀)
    exact (staysBelow f (B.ann.near_wide h)).mono fun t m => by rw [e] at m; exact m
  refine ⟨difZ (Y b) z u,difZ (r b) z u,?_,?_,?_,?_⟩
  · exact ((B.sine_smooth h).hasDifZ u).congr_line (ev.mono fun t m => by
      rw [e]; exact (B.pocket_reads m).1.symm)
  · exact ((B.smooth h).1.hasDifZ u).congr_line (ev.mono fun t m => by
      rw [e]; exact (B.pocket_reads m).2.symm)
  · obtain ⟨_,_,a,c,d⟩ := B.drShape h k u
    exact ⟨_,_,a,c,d.trans (reweight ..)⟩
  · obtain ⟨_,_,a,c,d⟩ := B.dYShape h (by rw [abs_of_nonneg k.1]; exact k.2) u
    exact ⟨_,_,a,c,d.trans (reweight ..)⟩

end East

lemma pocket_level {b : Ann K} {w} (B : b.Regular w) {u} (h : u ∈ b.pocketBand) :
    b.level (b.pocketChart u) = u 2 := by
  rw [Ann.level, Ann.pocketChart, Function.comp_apply,
      B.pitch_chart (q := b.pocket u) h]
  exact b.x_atDepth B.a.pos.ne' _

private lemma one_turn {b : Spine K} {w} (B : b.Regular w) {X}
    (h : X ∈ b.tube) :
    ∃ q ∈ b.band, b.chart q = X ∧ q 3 ∈ Icc (-0.2) (2*K.pi-0.2) := by
  obtain ⟨v,hv,rfl⟩ := B.onto h
  obtain ⟨z,hz,l,r⟩ := IntK.exists_floor ((v 3 + 0.2)/(2*K.pi))
  have p : 0 < 2 * K.pi := mul_pos (by norm_num) K.pi_pos
  rw [le_div_iff₀ p] at l
  rw [div_lt_iff₀ p] at r
  let q := vec4 (v 0) (v 1) (v 2) (v 3 - z*(2*K.pi))
  have hq : q ∈ b.band := hv
  refine ⟨q,hq,((B.chart_eq hv hq).mpr ?_).symm,?_⟩
  · refine ⟨sub_self _,?_,sub_self _,?_⟩
    · change IntK ((v 1-v 1)/_)
      simp
    · change IntK ((v 3-(v 3-z*(2*K.pi)))/_)
      rwa [sub_sub_cancel, mul_div_cancel_right₀ _ p.ne']
  · change v 3-z*(2*K.pi) ∈ _
    exact ⟨by karith [l], by karith [r]⟩

lemma East.go [AxK.Theory] [ArcTheory] [IntegrationTheory] [ElemTheory]
    {b : Ann K} {w : ℝ} {h : K} (B : East b w h)
    {X} (H : b.Near (b.atDepth (b.level X))) (hy : 0 < sine X)
    (hr : rr b (b.level X) 0 - 0.005*b.len < srad X) :
    ∃ u, b.pocketChart u = X ∧ u 2 = b.level X ∧ Bay b (u 2) (u 3) := by
  have a := b.atDepth_x B.ann.a.pos.ne'
  rw [Ann.level, a] at H
  obtain ⟨q,hq,rfl,l,r⟩ := one_turn B.ann.toRegular (B.ann.near_wide H)
  rw [B.ann.pitch_chart hq] at H
  obtain ⟨Y,R⟩ := B.chart_reads hq
  rw [Y] at hy
  rw [R, rr, Ann.level, B.ann.pitch_chart hq, a, zero_div] at hr
  have yr : q 3 ≤ 0.2 := le_of_not_ge (fun g => hr.not_ge (B.bow.away H g r))
  obtain ⟨δ,d,e⟩ := B.equator H (abs_le.mpr ⟨l,yr⟩)
  rw [e] at hy
  have yq : 0 < q 3 :=
    pos_of_mul_pos_right (pos_of_mul_pos_right hy B.ann.len.pos.le)
      (by karith [d.1])
  refine ⟨b.unpocket q, ?_, ?_, ?_, ?_⟩
  · rw [Ann.pocketChart, Function.comp_apply, B.ann.pocket_unpocket]
  · rw [Ann.level, B.ann.pitch_chart hq]
    rfl
  · change b.Near (b.atDepth (b.x (q 2)))
    rwa [a]
  · change q 3 * b.a / b.a ∈ _
    rw [mul_div_cancel_right₀ _ B.ann.a.pos.ne']
    exact ⟨yq.le,yr⟩

/-! ## Reading in either hemisphere -/

def turn (s : Bool) (x : KV 4) := if s then rev x else x

lemma invol (s : Bool) (x : KV 4) : turn s (turn s x) = x := by
  cases s
  · rfl
  · exact ext4 (neg_neg _) rfl (neg_neg _) (neg_neg _)

lemma turn_abs (s : Bool) (x : KV 4) (i) : |turn s x i| = |x i| := by
  cases s
  · rfl
  · fin_cases i
    · exact abs_neg _
    · rfl
    · exact abs_neg _
    · exact abs_neg _

lemma level_turn {b : Ann K} {w} (B : b.Regular w) (s : Bool) (x : KV 4) :
    b.level (turn s x) = b.level x := by
  cases s
  · rfl
  · exact congrArg b.x (B.pitch_rev _)

def wing (b : Ann K) (s : Bool) (x : KV 4) := turn s (b.pocketChart x)
def vector (b : Ann K) (s : Bool) (q v : KV 4) := difZ (wing b s) q v

lemma turn_D {f : KV 4 → KV 4} {q v τ} (h : HasDifZ f q v τ) (s) :
    HasDifZ (fun x => turn s (f x)) q v (turn s τ) := by
  cases s
  · exact h
  · exact hasDifZ_pi_iff.mpr <| by
      intro i
      fin_cases i
      · exact (h.apply 0).neg
      · exact h.apply 1
      · exact (h.apply 2).neg
      · exact (h.apply 3).neg

variable [ArcTheory]

section
variable {b : Ann K} {w} (B : b.Regular w) {s : Bool} {q : KV 4}
include B

lemma vector_eq (hq : q ∈ b.pocketBand) (v) :
    vector b s q v = turn s (difZ b.pocketChart q v) :=
  (turn_D ((pocket_hol B hq).hasDifZ v) s).difZ

lemma vector_der (hq : q ∈ b.pocketBand) (v) :
    HasDifZ (wing b s) q v (vector b s q v) := by
  rw [vector_eq B hq]
  exact turn_D ((pocket_hol B hq).hasDifZ v) s

lemma vector_pull (hq : q ∈ b.pocketBand) (P : 1 ≤ b.pocketUnit) (τ : KV 4)
    {M : K} (ht : ∀ i, |τ i| ≤ M) :
    ∃ u, vector b s q u = τ ∧ ∀ i, |u i| ≤ 3*(100*M/b.len) := by
  obtain ⟨u,d,c⟩ := pull_pocket B P hq (turn s τ) (fun i => by rw [turn_abs]; exact ht i)
  exact ⟨u, by rw [vector_eq B hq,d.difZ,invol], c⟩

lemma vector_bound (hq : q ∈ b.pocketBand) (v : KV 4) {M : K}
    (hv : ∀ i, |v i| ≤ M) (i) :
    |vector b s q v i| ≤ 8*b.pocketUnit*M := by
  have D := pocket_hol B hq
  have E : v = ∑ j, v j • Pi.single j (1:K) := by
    simp [← Pi.single_smul, Finset.univ_sum_single]
  rw [vector_eq B hq,turn_abs,E,D.difZ_dir_sum]
  rw [Finset.sum_apply]
  calc
    _ ≤ ∑ _ : Fin 4, M*(2*b.pocketUnit) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [D.difZ_dir_smul, Pi.smul_apply, smul_eq_mul, abs_mul, ← D.difZ_apply]
      exact mul_le_mul (hv j) (B.pocket_jac hq i j) (abs_nonneg _) ((abs_nonneg _).trans (hv j))
    _ = _ := by simp; karith

end

def pin (s : Bool) (S : K) (X : KV 4) :=
  (sine (turn s X), (srad (turn s X) - 3) / S)

variable [AxK.Theory]

lemma pin_hol {s : Bool} {X} (hx : 0 < srad (turn s X)) {S : K} (hs : S ≠ 0) :
    HolAt (pin s S) X := by
  have t : HolAt (turn s) X := by
    cases s
    · exact .id
    · exact ⟨0,hol_rev.mono (subset_univ _)⟩
  obtain ⟨p,j⟩ := exists_low hx.ne'
  have a : HolAt (fun y => srad (turn s y)) X :=
    HolAt.comp (g := srad) ⟨_,hol_srad j⟩ t
  exact ((t.apply 3).div a hx.ne').pair ((a.sub (.const _)).div (.const _) hs)

lemma East.whistle [ElemTheory] {b : Ann K} {w : ℝ} {h : K} (B : East b w h)
    {q : KV 4} (H : Bay b (q 2) (q 3))
    {s : Bool} {X} (hx : wing b s q = X) (u) {v} (hv : vector b s q u = v)
    {S : K} (hs : S ≠ 0) :
    let d := difZ (pin s S) X v
    Shear b.pocketUnit h (u 2) (u 3) d.1 (d.2*S) := by
  subst X v
  have a : q ∈ b.pocketBand := B.ann.near_wide H.1
  have p : 0 < srad (turn s (wing b s q)) := by
    rw [wing,invol]
    exact B.radial (q := b.pocket q) a
  have d := (vector_der (s := s) B.ann a u).comp (pin_hol p hs)
  simp only [pin, wing, invol] at d
  obtain ⟨dY,dr,dy,r,J⟩ := B.tangent H u
  have e := d.uniq (dy.pair ((r.sub (.const 3)).div (.const S) hs))
  dsimp only
  rw [wing,e]
  dsimp only
  convert J using 1
  kring [hs]

end

/-! ## Cone geometry -/

section

open ZoomCalc AxK T.Glide Set
open ZoomCalc.Cart (size)
open scoped ZoomCalc.Fast

variable [Zoom]

/-- Targeting parameters.

Coordinates are Y (sine latitude) and R (radial offset, divided by S).
The pocket coordinates include depth and latitudinal length; their
unit P may be quite large, and we won't need its exact size for the
main clearance calculations.
-/
structure Pier where
  b : Ann K
  w : ℝ
  d : K
  m : K
  S : K
  mark : Bool → K × K
  off : KV 4 → K

variable [Request] [Design] [Block]

namespace Pier

variable (p : Pier)

local notation "W" q:max => p.d ^ s q
local notation "L" => (W 610)
local notation "P" => p.b.pocketUnit
local notation "h₀" => p.m^1000

def x (i : Bool) : K := L^2 * (p.mark i).1
def y (i : Bool) : K := p.b.a * p.b.offR + L * (p.mark i).2
def corner (i : Bool) : KV 4 := p.b.pocketChart (vec4 0 0 (p.x i) (p.y i))

def R (v : KV 4) : K := (srad v - 3)/p.S

structure Placed : Prop where
  scale : Probe.Scale p.d p.m
  sun : p.S ∈ Icc (h₀/W 299) (p.m^999)
  east : East p.b p.w h₀
  length : p.b.len ∈ Icc (p.m^1001) h₀
  dawn : p.b.offR ∈ Icc (p.m^951) (p.m^949)
  unit : p.b.a = p.m^1900
  depth {z} : |z| ≤ 4*L^2 → p.b.Near (p.b.atDepth z)
  target (i) : (p.mark i).1 ∈ Icc 0.96 0.98 ∧
    |(p.mark i).2 - (if i then 0.25 else -0.25)| ≤ 0.005
  main {v} : p.b.level v ≤ 2*L^2 → |v 3| ≤ h₀ ∧ |p.R v - 0.005| ≤ 1e-13
  satellite {v} : -1 ≤ p.off v →
    |v 3| ≤ h₀ ∧ ∀ u, p.b.level u ≤ 2*L^2 →
      p.m^1050 ≤ |srad u - srad v|

namespace Placed
variable {p} (h : p.Placed)
include h

/-! ### Position of the targets -/

theorem bill : P ∈ Icc (1:K) (p.m^900)⁻¹ := by
  rw [Spine.pocketUnit]
  rodprobe +scalar h.scale [h.length,h.unit]

theorem S_pos : 0 < p.S := by rodprobe +scalar h.scale [h.sun]

theorem L_pos : 0 < L := pow_pos h.scale.small.1 _

theorem x_fit (i) : p.x i ∈ Icc (0.96*L^2) (0.98*L^2) := by
  unfold x
  rodprobe +scalar h.scale [(h.target i).1]

theorem x_near (i) : p.b.Near (p.b.atDepth (p.x i)) :=
  h.depth (by rodprobe +scalar h.scale [h.x_fit i])

theorem y_mark (i) : |(p.mark i).2| ≤ 0.3 := by
  have e := (h.target i).2
  split at e <;> rodprobe +scalar h.scale [e]

theorem y_fit (i) : p.y i ∈ Icc (p.m^2852) (p.m^2848) := by
  unfold y
  rodprobe +scalar h.scale [h.dawn,h.unit,h.y_mark i]

theorem bay (i) : Bay p.b (p.x i) (p.y i) :=
  ⟨h.x_near i, by rodprobe +scalar h.scale [h.y_fit i,h.unit]⟩

theorem level (i) : p.b.level (p.corner i) = p.x i :=
  pocket_level h.east.ann (u := _) (h.east.ann.near_wide (h.x_near i))

theorem corner_fits (i) : p.b.level (p.corner i) ≤ 2*L^2 := by
  rw [h.level]
  rodprobe +scalar h.scale [h.x_fit i]

theorem center (i) : |p.R (p.corner i) - 0.005| ≤ 1e-13 :=
  (h.main (h.corner_fits i)).2

theorem radius (v) : srad v = 3 + p.R v * p.S := by
  rw [R,div_mul_cancel₀ _ h.S_pos.ne']
  abel

theorem band {v} (hv : |p.R v| ≤ 1) : srad v ∈ Icc 2.9 3.1 := by
  rw [h.radius]
  rodprobe +scalar h.scale [hv,h.sun]

variable [AxK.Theory]

theorem read (i) : sine (p.corner i) = yy p.b (p.x i) (p.y i) ∧
    srad (p.corner i) = rr p.b (p.x i) (p.y i) :=
  h.east.pocket_reads (h.east.ann.near_wide (h.x_near i))

variable [ArcTheory] [ElemTheory] [IntegrationTheory]

theorem aim (i) : sine (p.corner i) ∈ Icc (p.m^1955) (p.m^1945) := by
  obtain ⟨δ,r,e⟩ := h.east.equator (h.x_near i)
    ((abs_of_nonneg (h.bay i).2.1).trans_le (h.bay i).2.2)
  rw [(h.read i).1,yy,e]
  rodprobe +scalar h.scale [h.length,r,h.y_fit i,h.unit]

theorem steps :
    let a := p.corner true; let b := p.corner false
    W 610.1 ≤ sine a - sine b ∧
    p.R a - p.R b ≤ 0.001 * (sine a - sine b) ∧
    |sine a - sine b| ≤ W 609.9 ∧ |p.R a - p.R b| ≤ W 609.9 := by
  dsimp only
  have hx : |p.x true - p.x false| ≤ L^2 := by
    rodprobe +scalar h.scale [h.x_fit true,h.x_fit false]
  have hy : p.y true - p.y false ∈ Icc (0.48*L) (0.52*L) := by
    have a : |(p.mark true).2 - 0.25| ≤ 0.005 := (h.target true).2
    have b : |(p.mark false).2 - -0.25| ≤ 0.005 := (h.target false).2
    rw [y,y,add_sub_add_left_eq_sub]
    rodprobe +scalar h.scale [id a,id b]
  obtain ⟨⟨α,β,ha,hb,e⟩,⟨γ,δ,hc,hd,j⟩⟩ := h.east.secant (h.bay true) (h.bay false)
  rw [(h.read true).1,(h.read false).1,j,
    R,R,←sub_div, sub_sub_sub_cancel_right,
    (h.read true).2,(h.read false).2,e, mul_div_assoc,
    mul_left_comm (0.001:K), mul_le_mul_iff_right₀ h.east.ann.pocketUnit_pos]
  rodprobe +scalar h.scale [h.bill,h.sun,id hx,hy,ha,hb,hc,hd]

end Placed

-- Use id on the hints to help resolve any metavariables.

local macro "chip " hs:term:max " [" args:term,* "]" : tactic =>
  `(tactic| rodprobe +scalar (Placed.scale $hs) [$[id ($args)],*])

/-! ### Shear of a secant (or velocity)

Consider increments X,Y in pocket coordinates (just in this section),
and increments u,v in sine and scaled radius. Two useful consequences
of the shear estimates:

1. A step with u > 0 and v = k u has X significantly positive.
   Here's where we use the shear-entry upper bound (a small fraction of
   the requested slope k).
2. A transverse error v − k u is a positive combination of X and -Y.

Both are stated as linear identities with estimates on the coefficients.
-/

def Aim (k : K) := k ∈ Icc 0.02 0.3
def Cost (x : K) := x ∈ Icc (W 600) (W 600)⁻¹

def Reading (X Y u v : K) : Prop :=
  ∀ {k}, Aim k →
    (∃ A B, p.Cost A ∧ p.Cost B ∧ X = A*u+B*(v-k*u)) ∧
    (∃ G H, p.Cost G ∧ p.Cost H ∧ v-k*u = G*X-H*Y)

namespace Placed

variable {p} (h : p.Placed)
include h

theorem reading {X Y u v} (J : Shear P h₀ X Y u (v*p.S)) :
    p.Reading X Y u v := by
  obtain ⟨⟨α,β,ha,hb,vv⟩,⟨γ,δ,hc,hd,uu⟩⟩ := J
  let D := α*δ - β*γ
  intro k hk
  have rhs : v = P*(α*X + β*Y)/p.S := (eq_div_iff h.S_pos.ne').mpr vv
  let n := k*p.S*δ - β
  have bounds : D ∈ Icc 0.08 5 ∧ n ∈ Icc (h₀) 1 ∧ α-k*p.S*γ ∈ Icc 0.4 13 := by
    unfold D n
    chip h [ha,hb,hc,hd,hk,h.sun]
  have c : p.Cost (n/(P*D)) ∧ p.Cost (p.S*δ/(P*D)) ∧
           p.Cost (P/p.S * (α-k*p.S*γ)) ∧ p.Cost (P/p.S * n) := by
    chip h [bounds,h.bill,h.sun,hd]
  refine ⟨⟨_,_,c.1,c.2.1,?_⟩,⟨_,_,c.2.2.1,c.2.2.2,?_⟩⟩
  · rw [rhs,uu]
    have ne : α*δ - β*γ ≠ 0 := ((by norm_num : (0:K) < 0.08).trans_le bounds.1.1).ne'
    unfold D n
    kring [h.S_pos.ne',h.east.ann.pocketUnit_pos.ne',ne]
  · rw [rhs,uu]
    unfold n
    kring [h.S_pos.ne']

end Placed

/-! ### Clearance cone

u and v denote the offsets from the corner in sine and scaled radius.
We will use the cone also on the line segment to the corner.
-/

def cone (u v k : K) : Prop :=
  Aim k ∧ -(W 611.9) ≤ u ∧ |v-k*u| ≤ W 613

def du (i : Bool) (v : KV 4) := sine v - sine (p.corner i)
def dv (i : Bool) (v : KV 4) := p.R v - p.R (p.corner i)

abbrev Fan (i : Bool) (v : KV 4) (k : K) : Prop := p.cone (p.du i v) (p.dv i v) k

def val (q : KV 4) := q 2 / L^2
def z (q : KV 4) := (q 3 - p.b.a * p.b.offR) / L

structure Site (v q : KV 4) : Prop where
  north : p.b.pocketChart q = v
  bay : Bay p.b (q 2) (q 3)

namespace Placed

variable {p} (h : p.Placed)
include h

theorem scale_cone {u v k t} (f : p.cone u v k) (ht : t ∈ Icc (0:K) 1) :
    p.cone (t*u) (t*v) k := by
  refine ⟨f.1, ?_, ?_⟩
  · rodprobe +scalar h.scale [f,ht]
  · rw [mul_left_comm k,←mul_sub]
    rodprobe +scalar h.scale [f,ht]

theorem dv_radius (i v) : srad v - srad (p.corner i) = p.dv i v * p.S := by
  rw [h.radius v,h.radius (p.corner i),dv,sub_mul,add_sub_add_left_eq_sub]

variable {i : Bool} {v q : KV 4} {k : K}

theorem near (s : p.Site v q) : q ∈ p.b.pocketBand :=
  h.east.ann.near_wide s.bay.1

theorem site_level (s : p.Site v q) : p.b.level v = q 2 :=
  s.north ▸ pocket_level h.east.ann (h.near s)

variable [AxK.Theory] [ArcTheory] [ElemTheory] [IntegrationTheory]

theorem site_exists (f : p.Fan i v k) (hx : |p.b.level v| ≤ 4*L^2) :
    ∃ q, p.Site v q := by
  let x := p.b.level v
  have y : 0 < sine v := by
    have : -(W 611.9) ≤ sine v - sine (p.corner i) := f.2.1
    chip h [this,h.aim i]
  have bay : Bay p.b x 0 := ⟨h.depth hx, by rw [zero_div]; constructor <;> norm_num⟩
  have hr : -(W 611) ≤ srad v - srad (p.corner i) := by
    rw [h.dv_radius]
    chip h [f,h.sun]
  have e : rr p.b x 0 - srad (p.corner i) ≤ p.m^1500 := by
    rw [(h.read i).2]
    obtain ⟨α,β,ha,hb,j⟩ := (h.east.secant bay (h.bay i)).1
    rw [j]
    change |x| ≤ _ at hx
    chip h [h.bill,ha,hb,hx,h.x_fit i,h.y_fit i]
  have r : rr p.b x 0 - srad (p.corner i) - (srad v - srad (p.corner i)) <
      0.005*p.b.len := by chip h [e,hr,h.length]
  obtain ⟨q,t,_,a⟩ := h.east.go bay.1 y (by unfold x at r; karith [r])
  exact ⟨q,t,a⟩

theorem measure (s : p.Site v q) (i) :
    p.Reading (q 2-p.x i) (q 3-p.y i) (p.du i v) (p.dv i v) := by
  apply h.reading
  obtain ⟨y,r⟩ := h.east.pocket_reads (h.near s)
  rw [← h.dv_radius,du,(h.read i).1,(h.read i).2,← s.north,y,r]
  exact h.east.secant s.bay (h.bay i)

/-- Shells at the two possible boundary levels are excluded. -/
theorem shell (f : p.Fan i v k) (hx : |p.b.level v| ≤ 4*L^2) :
    0.9*L^2 < p.b.level v ∧ (p.du i v ≤ 0 → p.b.level v < 2*L^2) := by
  obtain ⟨q,s⟩ := h.site_exists f hx
  obtain ⟨A,B,a,b,e⟩ := (h.measure s i f.1).1
  rw [h.site_level s, sub_eq_iff_eq_add.mp e]
  constructor
  · chip h [f,h.x_fit i,a,b]
  · intro g
    chip h [f,h.x_fit i,a,b,g]

omit [AxK.Theory] [ArcTheory] [ElemTheory] [IntegrationTheory] in
theorem offsets (i q) :
    p.val q - (p.mark i).1 = (q 2-p.x i)/L^2 ∧
    p.z q - (p.mark i).2 = (q 3-p.y i)/L := by
  unfold val x z y
  constructor <;> kring +merge [h.L_pos.ne']

/-- When the level is on the shell, the site is also close
laterally. This follows directly from the bound on the transverse
error and the second shear consequence. -/
theorem patch (f : p.Fan i v k) (s : p.Site v q)
    (hx : p.b.level v ∈ Icc 0 (2*L^2)) :
    p.val q ∈ Icc 0 2 ∧ |p.z q| ≤ 3 ∧ |p.z q - (p.mark i).2| ≤ 0.01 := by
  rw [h.site_level s] at hx
  have e : |p.z q - (p.mark i).2| ≤ 0.01 := by
    obtain ⟨G,H,g,k',j⟩ := (h.measure s i f.1).2
    have z : q 3 - p.y i =
        (G*(q 2 - p.x i) - (p.dv i v - k*p.du i v))/H :=
      (eq_div_iff (by chip h [k'])).mpr (by rw [j]; kring +merge)
    rw [(h.offsets i q).2,z]
    chip h [hx,f,h.x_fit i,g,k']
  exact ⟨by unfold val; chip h [hx], by chip h [e,h.y_mark i],e⟩

/-- Just past the target, well within the cap footprint. -/
theorem past (f : p.Fan i v k) (s : p.Site v q) (g : p.du i v ≤ -(W 612.1)) :
    p.val q ≤ (p.mark i).1 - W 630 := by
  obtain ⟨A,B,a,b,e⟩ := (h.measure s i f.1).1
  suffices p.val q - (p.mark i).1 ≤ -(W 630) from by karith [this]
  rw [(h.offsets i q).1,e]
  chip h [f,g,a,b]

/-- Apply IVT along the segment from the corner. -/
theorem shield (f : p.Fan i v k) (r : 0 < srad v) (y : |sine v| < 1) :
    0.9*L^2 ≤ p.b.level v ∧ (p.du i v ≤ 0 → p.b.level v ≤ 2*L^2) := by
  have step (x) (hx : x ∈ uIcc (p.x i) (p.b.level v)) (a : |x| ≤ 4*L^2) :
      0.9*L^2 < x ∧ (p.du i v ≤ 0 → x < 2*L^2) := by
    rw [← h.level] at hx
    have b := h.band (v := p.corner i) (by chip h [h.center i])
    obtain ⟨t,ht,w,j,g,e⟩ := level_between h.east.ann
      (by chip h [b]) (by chip h [h.aim i]) r y hx
    have u : p.du i w = t * p.du i v := by rw [du,j,add_sub_cancel_left,du]
    have v' : p.dv i w = t * p.dv i v := by
      unfold dv R
      rw [g]
      kring
    have ⟨l,U⟩ := h.shell (i := i) (v := w) (k := k)
      (by rw [Fan,u,v']; exact h.scale_cone f ht) (by rwa [e])
    exact e ▸ ⟨l, fun h => U (by rw [u]; exact mul_nonpos_of_nonneg_of_nonpos ht.1 h)⟩
  constructor
  · by_contra! l
    have e := step _ (mem_uIcc_of_ge l.le (by chip h [h.x_fit i])) (by chip h [])
    exact (lt_irrefl _ e.1)
  · intro u
    by_contra! l
    have e := step _ (mem_uIcc_of_le (by chip h [h.x_fit i]) l.le) (by chip h [])
    exact (lt_irrefl _ (e.2 u))

end Placed

/-- Global shape test: band; at low latitudes, the fan. -/
structure Stance (v : KV 4) : Prop where
  y : |sine v| < 1
  r : |p.R v| ≤ 1
  fan : sine v ≤ 0.01 → ∃ i k, p.Fan i v k

namespace Placed
variable {p} (h : p.Placed) {v : KV 4}
include h

theorem low (st : p.Stance v) (x : p.b.level v ≤ 2*L^2) : sine v ≤ 0.01 := by
  rw [sine]
  chip h [(h.main x).1,h.band st.r]

theorem radius_pos (st : p.Stance v) : 0 < srad v := by chip h [h.band st.r]

variable [AxK.Theory] [ArcTheory] [ElemTheory] [IntegrationTheory]

theorem clear (st : p.Stance v) : W 611 ≤ p.b.level v := by
  by_cases x : p.b.level v ≤ 2*L^2
  · obtain ⟨_,_,f⟩ := st.fan (h.low st x)
    chip h [(h.shield f (h.radius_pos st) st.y).1]
  · chip h [le_of_not_ge x]

/-- Clearance of other annuli — even measured at the reversed
point. Uses the coarse fan bounds. -/
theorem far (st : p.Stance v) (s) : p.off (turn s v) ≤ -1 := by
  by_contra! x
  obtain ⟨a,j⟩ := h.satellite x.le
  rw [turn_abs] at a
  have y : |sine v| ≤ h₀ := by
    rw [sine]; chip h [a,h.band st.r]
  obtain ⟨i,k,f⟩ := st.fan (by chip h [y])
  apply (j (p.corner i) (h.corner_fits i)).not_gt
  rw [show srad (turn s v) = srad v from by cases s; rfl; exact srad_rev _,
    abs_sub_comm,h.dv_radius]
  have du : |p.du i v| ≤ p.m^999 := by rw [du]; chip h [y,h.aim i]
  chip h [f,du,h.sun]

end Placed

/-! ### Crossing directions

The velocity calculation can use *another* slope in the same range as k.
Positive time means downward travel; σ (a sign) is negative in that case,
positive for ascent. The two tests to prove:

* A tangent like an outward arch velocity has strictly negative component 2
  in pocket coordinates.
* An arch side is detected by the side of the fan (sign of the transverse
  error). At a corner gap, this determines which side of the corner we're on,
  hence the cap velocity. And that velocity is strictly transverse, in the
  direction needed at that side of the arch.
-/

def Voice (σ : K) (V : K × K) : Prop :=
  |σ| = 1 ∧ σ*V.1 ∈ Icc 0.8 1.1 ∧ σ*V.2 ∈ Icc 0.03 0.2

def cross (v w : K × K) : K := v.2*w.1 - v.1*w.2

def Depth (a z : K) : Prop :=
  0.22 * |z| - W 630 ≤ a ∧ a ≤ 0.28 * |z| + W 630

namespace Placed
variable {p} (h : p.Placed)
include h

theorem slope {σ V} (v : Voice σ V) : ∃ k, Aim k ∧ V.2 = k * V.1 := by
  refine ⟨(σ * V.2)/(σ * V.1), by chip h [v], ?_⟩
  have n : σ*V.1 ≠ 0 := by chip h [v]
  rw [div_mul_eq_mul_div, eq_div_iff n]
  kring

theorem radial {t n σ V} (v : Voice σ V) (ht : σ*t < 0) (nt : 0 < t*n)
    (hn : 0.001 ≤ |n|) : n*V.1 ≤ -0.0007 := by
  have j : σ*n < 0 := by
    rcases mul_neg_iff.mp ht with ⟨a,b⟩ | ⟨a,b⟩
    · exact mul_neg_of_pos_of_neg a
        ((mul_pos_iff.mp nt).resolve_left (fun h => b.not_gt h.1)).2
    · exact mul_neg_of_neg_of_pos a (pos_of_mul_pos_right nt b.le)
  have m : σ*n ≤ -0.001 := by
    rw [← neg_le_neg_iff,neg_neg,← abs_of_neg j,abs_mul,v.1,one_mul]
    exact hn
  rw [show n*V.1 = (σ*n)*(σ*V.1) by
    rcases (abs_eq (by norm_num)).mp v.1 with rfl | rfl <;> kring]
  chip h [v,m]

theorem vertical {X Y U R} (J : p.Reading X Y U R)
    {σ V} (v : Voice σ V) {n : K} (hn : n*V.1 ≤ -0.0007)
    (u : |U - n*V.1| ≤ W 611) (r : |R - n*V.2| ≤ W 611) :
    X ≤ -(W 609) := by
  obtain ⟨k,g,e⟩ := h.slope v
  obtain ⟨A,B,a,b,eq⟩ := (J g).1
  rw [eq,show R-k*U = (R - n*V.2) - k*(U - n*V.1) by rw [e]; kring]
  chip h [a,b,g,hn,u,r]

/-- Wrong side for a corner gap is impossible. ε points in the direction
of the transverse error. -/
theorem gate {ε : K} (he : |ε| = 1) {a z} (hd : p.Depth a z)
    {G H} (g : p.Cost G) (k : p.Cost H)
    (e : W 620.2 ≤ ε*(G*(a*L^2) - H*(z*L))) :
    ε*z ≤ -(W 630) := by
  by_contra! j
  have d : 0 ≤ W 630 := by chip h []
  have dz : |z| ≤ ε*z + 2*(W 630) := by
    calc
      _ = |ε*z| := by rw [abs_mul,he,one_mul]
      _ ≤ _ := abs_le.mpr ⟨by karith [j], by karith [d]⟩
  have da : ε*a - ε*z ≤ 3*(W 630) := by
    have : ε*a ≤ |z| + W 630 := calc
      _ ≤ |ε*a| := le_abs_self _
      _ = |a| := by rw [abs_mul,he,one_mul]
      _ ≤ _ := abs_le.mpr ⟨by karith [hd.1,abs_nonneg z],by karith [hd.2,abs_nonneg z]⟩
    karith [dz,this]
  apply e.not_gt
  rw [show ε*(G*(a*L^2) - H*(z*L)) =
      (G*L^2)*(ε*a - ε*z) + (G*L^2-H*L)*(ε*z) by kring]
  chip h [j,da,g,k]

theorem crossing {σ V} (v : Voice σ V) {δ} (sg : |δ| = 1)
    {X Y U R} (J : p.Reading X Y U R) (x : |X| ≤ 2*L*|Y|)
    (y : 0 < (-σ*δ)*Y) {a} (a0 : 0 < a) (ay : a*|Y| = W 606) :
    δ * cross V (a*U,a*R) ≤ -(W 611) := by
  obtain ⟨k,g,e⟩ := h.slope v
  obtain ⟨G,H,f,l,r⟩ := (J g).2
  let ε := -σ*δ
  have he : |ε| = 1 := by rw [abs_mul,abs_neg,v.1,sg,one_mul]
  have j : a*(ε*Y) = W 606 := by rw [←abs_of_pos y,abs_mul,he,one_mul,ay]
  have i : |a*(ε*X)| ≤ 2*L*(W 606) := by
    rw [abs_mul,abs_mul,he,one_mul,abs_of_pos a0,←ay,mul_left_comm (2*L)]
    exact mul_le_mul_of_nonneg_left x a0.le
  calc
    _ = -δ * V.1 * a * (R-k*U) := by
      change δ * (V.2 * (a*U) - V.1 * (a*R)) = _
      rw [e]
      kring
    _ = (σ*V.1) * (G * (a*(ε*X)) - H * (a*(ε*Y))) := by
      rw [r]
      unfold ε
      rcases (abs_eq zero_le_one).mp v.1 with e' | e' <;> rw [e'] <;> kring
    _ ≤ _ := by chip h [v,f,l,j,i]

variable [AxK.Theory] [ArcTheory] [ElemTheory]
variable {v q : KV 4} {s₀ : Bool} (S : p.Site (turn s₀ v) q)
include S

omit [AxK.Theory] [ArcTheory] [ElemTheory] [Request] [Design] [Block] h in
theorem wings : wing p.b s₀ q = v :=
  (congrArg _ S.north).trans (invol s₀ v)

theorem speed {u τ} (e : vector p.b s₀ q u = τ) :
    let d := difZ (pin s₀ p.S) v τ
    p.Reading (u 2) (u 3) d.1 d.2 :=
  h.reading (h.east.whistle S.bay (wings S) u e h.S_pos.ne')

variable [GenericTheory]
open ZoomCalc.BigZ

theorem hawk {σ t n V} (voice : Voice σ V) (ht : σ*t < 0) (nt : 0 < t*n)
    (hn : 0.001 ≤ |n|) {τ : KV 4} (b : size τ ≤ 100)
    (g : size (difZ (pin s₀ p.S) v τ - n • V) ≤ W 611) :
    ∃ u, vector p.b s₀ q u = τ ∧ size u ≤ (W 605)⁻¹ ∧ u 2 ≤ -(W 609) := by
  obtain ⟨u,e,c⟩ := vector_pull (s := s₀) h.east.ann (h.near S) h.bill.1 τ
    (size_vector_le_iff.mp b)
  rw [size_prod,Cart.size_k,Cart.size_k,max_le_iff] at g
  exact ⟨u,e,(size_vector_le_iff.mpr c).trans (by chip h [h.length]),
    h.vertical (h.speed S e) voice (h.radial voice ht nt hn) g.1 g.2⟩

variable [IntegrationTheory]

theorem dive
    (st : p.Stance (turn s₀ v))
    {i k} (aim : Aim k)
    (hd : p.Depth (p.val q - (p.mark i).1) (p.z q - (p.mark i).2))
    {σ V} (voice : Voice σ V) {δ} (sg : |δ| = 1)
    (e : W 620.2 ≤ (-σ*δ)*(p.dv i (turn s₀ v) - k*p.du i (turn s₀ v)))
    {u τ} (uv : vector p.b s₀ q u = τ)
    (length : W 605 ≤ |u 3|) (width : size u ≤ 3*|u 3|) (x : |u 2| ≤ 2*L*|u 3|)
    (dir : W 630 ≤ |p.z q - (p.mark i).2| → (p.z q - (p.mark i).2) * u 3 < 0) :
    ∃ a ∈ Ioc (0:K) 1, size (a • τ) ≤ 1 ∧
      δ * cross V (difZ (pin s₀ p.S) v (a • τ)) ≤ -(W 611) := by
  let z := p.z q - (p.mark i).2
  let ε := -σ*δ
  have he : |ε| = 1 := by rw [abs_mul,abs_neg,voice.1,sg,one_mul]
  have ze : ε*z ≤ -(W 630) := by
    obtain ⟨G,H,g,j,r⟩ := (h.measure S i aim).2
    refine h.gate he hd g j ?_
    unfold z
    rw [(h.offsets i q).1,(h.offsets i q).2,div_mul_cancel₀ _ (pow_ne_zero _ h.L_pos.ne'),
        div_mul_cancel₀ _ h.L_pos.ne',← r]
    exact e
  have zul : z * u 3 < 0 := by
    apply dir
    calc
      _ ≤ |ε*z| := (le_neg_of_le_neg ze).trans (neg_le_abs _)
      _ = _ := by rw [abs_mul,he,one_mul]
  have yu : 0 < ε * u 3 := by
    have ez : ε*z < 0 := by chip h [ze]
    have pos : 0 < z^2 * (ε * u 3) := by karith [ez*zul]
    exact pos_of_mul_pos_right pos (sq_nonneg _)
  let a := W 606 / |u 3|
  have l : 0 < |u 3| := by chip h [length]
  have small : a ∈ Ioc (0:K) 1 :=
    ⟨div_pos (by chip h []) l,(div_le_one l).mpr (by chip h [length])⟩
  have ay : a*|u 3| = W 606 := div_mul_cancel₀ _ l.ne'
  refine ⟨a,small,?_,?_⟩
  · rw [Cart.size_smul,abs_of_pos small.1,← uv]
    apply (mul_le_mul_of_nonneg_left (size_vector_le_iff.mpr
      (vector_bound h.east.ann (h.near S) u (size_vector_le_iff.mp width))) small.1.le).trans
    rw [← mul_assoc _ 3, mul_left_comm a, ay]
    chip h [h.bill]
  · rw [(pin_hol (h.radius_pos st) h.S_pos.ne').difZ_dir_smul]
    exact h.crossing voice sg (h.speed S uv) x yu small.1 ay

end Placed
end Pier

end

/-! ## Arch paths -/

section

open Ultra Set ZoomCalc AxK Geod ZoomCalc.BigZ
open ZoomCalc.Cart (size)
open scoped ZoomCalc.Fast

variable [Request] [Design] [Block]

section

variable [Zoom] (f : Forge K)

def date (i : Bool) := if i then f.dial.1.1 else f.dial.1.2
def goal (i : Bool) := if i then f.up else f.down
def arrow (i : Bool) : K := if i then 1 else -1
def late (t : K) := t ≤ f.dial.1.1 - f.toe ∨ f.dial.1.2 + f.toe ≤ t

local notation "W" q:max => f.d ^ s q

structure Flight (t x : K) (A V : Spot K) : Prop where
  path : ∃ p, f.Trace p t ∧ V = f.vector p t ∧
    size (A - f.spot p t) ≤ W 640 ∧
    size (f.spot p t - f.spot f.core t - (0,x*Round.sinh t)) ≤
      1e-7 * |x| + 10 * f.δ

structure Tail (t x : K) (A V : Spot K) (i : Bool) (k : K) : Prop where
  far : 1.5 ≤ |t|
  sign : arrow i * t < 0
  voice : Pier.Voice (arrow i) V
  cone : Pier.Aim k ∧
    -(W 611.9) ≤ A.1 - (goal f i).1 ∧
    |A.2 - (goal f i).2 - k*(A.1 - (goal f i).1)| ≤ W 613
  past : late f t → A.1 - (goal f i).1 ≤ -(W 612.1)
  edge {δ : K} : 0.9 * f.w ≤ |x| → |δ| = 1 → δ*x = |x| →
    W 620.2 ≤ (- arrow i * δ)*(A.2 - (goal f i).2 - k*(A.1 - (goal f i).1))

structure Shape (t x : K) (A V : Spot K) : Prop where
  sine : |A.1| < 1
  band : |A.2| ≤ 1
  tail : (late f t ∨ A.1 ≤ 0.01) → ∃ i k, Tail f t x A V i k

namespace Stencil

-- Scales and smallness

structure On : Prop where
  scale : Probe.Scale f.d f.m
  S : 0 < f.S
  drawn : f.Drawn

variable {f} (a : On f)
include a

local macro "strip " arg:term:max " [" hs:term,* "]" : tactic =>
  `(tactic| rodprobe +scalar (unfold := [Forge.w, Forge.breadth, Forge.δ, Forge.toe])
    (On.scale $arg) [$[id ($hs)],*])

lemma crown_fit : crown ∈ Icc (0.99:K) 1 := by
  rw [crown,pitch,pitchWith]
  strip a []

lemma waist {t : K} (g : |t| ≤ 1.5) : 0.03 ≤ t.cos := by
  let x := t/4
  have h : (x+x).cos = 1-2*x.sin^2 := by
    rw [K.cos_add]
    karith [K.sin_sq_add_cos_sq x]
  have j : t.cos = 2*(x+x).cos^2-1 := by
    rw [show t = (x+x)+(x+x) by unfold x; kring, K.cos_add]
    karith [K.sin_sq_add_cos_sq (x+x)]
  have hx : |x| ≤ 0.375 := by unfold x; strip a [g]
  rw [j,h]
  strip a [hx,K.abs_sin_sub_sin_le x 0,K.sin_zero]

lemma dusk {t : K} (g : t ∈ Icc 1.5 1.571) :
    t.sin ∈ Icc 0.9 1 ∧ Round.sinh t ∈ Icc 1.2 5 := by
  have l : (3:K) < K.pi := by simpa only [K.pi,map_ofNat] using K.real_strictMono Real.pi_gt_three
  have r : K.pi < 315/100 := by
    simpa only [K.pi,map_div₀,map_ofNat] using
      K.real_strictMono (show Real.pi < 315/100 from Real.pi_lt_d2.trans_le (by norm_num))
  constructor
  · strip a [l,r,g,K.abs_sin_sub_sin_le t (K.pi/2),K.sin_pi_div_two]
  have e : ExpOK (1:K) := by simpa using ExpOK.real 1
  have c : (1:K).exp < 3 := by
    simpa only [← K.exp_real,map_one,map_ofNat] using K.real_strictMono Real.exp_one_lt_three
  have z : t/2 ≤ 1 := by strip a [g]
  have k := e.of_le z
  have d : t/2+t/2 = t := by kring
  have b : t.exp ∈ Icc 3 9 := by
    rw [← d, K.exp_add k k]
    strip a [K.add_one_le_exp k, K.exp_le_exp e z, c,g]
  rw [Round.sinh, K.exp_neg (d ▸ k.add k) (by strip a [b])]
  strip a [b]

lemma tide {t σ : K} (s : |σ| = 1) (h : σ*t ≤ -1.5) (g : |t| ≤ 1.571) :
    σ*t.sin ∈ Icc (-1) (-0.9) ∧ σ*Round.sinh t ∈ Icc (-5) (-1.2) := by
  rcases (abs_eq zero_le_one).mp s with rfl | rfl
  · have z : -t ∈ Icc 1.5 1.571 := by
      rw [one_mul] at h
      strip a [g,h]
    have j := dusk a z
    rw [K.sin_neg, show Round.sinh (-t) = -Round.sinh t by
      rw [Round.sinh, Round.sinh, neg_neg]; kring +merge] at j
    strip a [j]
  · rw [neg_one_mul] at h
    have z : t ∈ Icc 1.5 1.571 := by strip a [g,h]
    strip a [dusk a z]

lemma pitch {p t σ} (tr : f.Trace p t) (s : |σ| = 1) (h : σ*t ≤ -1.5) :
    σ*f.Y' p t ∈ Icc 0.8 1.1 ∧ σ*f.R' p t ∈ Icc 0.03 0.2 := by
  rw [show σ*f.Y' p t = σ*(f.Y' p t + crown*t.sin) - crown*(σ*t.sin) by kring,
      show σ*f.R' p t = σ*(f.R' p t + 0.02989026115*Round.sinh t)
        - 0.02989026115*(σ*Round.sinh t) by kring]
  strip a [s,tr.y',tr.r',crown_fit a,tide a s h tr.time]

variable [GenericTheory]

lemma dates : f.dial.1.1 ∈ Icc (-1.571) (-1.57) ∧ f.dial.1.2 ∈ Icc 1.57 1.571 := by
  have h := (size_fst_le _).trans a.drawn.box
  rw [size_prod,Cart.size_k,Cart.size_k,max_le_iff] at h
  change |f.dial.1.1 - -1.570796326795| ≤ _ ∧ |f.dial.1.2-1.570796326795| ≤ _ at h
  strip a [h]

lemma bounds (i) : date f i ∈ f.span ∧ arrow i * date f i ≤ -1.5 := by
  have d := dates a
  have t : 0 < 4*f.toe := by strip a []
  cases i
  · exact ⟨⟨by change _ ≤ f.dial.1.2; strip a [d],le_add_of_nonneg_right t.le⟩,
      by change (-1)*f.dial.1.2 ≤ _; strip a [d]⟩
  · exact ⟨⟨sub_le_self _ t.le,by change f.dial.1.1 ≤ _; strip a [d]⟩,
      by change 1*f.dial.1.1 ≤ _; strip a [d]⟩

variable [AxK.Theory] [ArcTheory] [IntegrationTheory]

def Ratio (g : K → K) (lo hi σ t u : K) : Prop :=
  ∃ p ∈ Icc lo hi, g u - g t = p * (σ*(u-t))

omit [GenericTheory] in
lemma mvt_le {t u σ : K} (s : |σ| = 1) (ord : t ≤ u)
    (ht : t ∈ f.span) (hu : u ∈ f.span)
    (st : σ*t ≤ -1.5) (su : σ*u ≤ -1.5) :
    Ratio (f.Y f.core) 0.8 1.1 σ t u ∧ Ratio (f.R f.core) 0.03 0.2 σ t u := by
  rcases ord.eq_or_lt with rfl | l
  · have r (g : K → K) (x y) (h : x ≤ y) : Ratio g x y σ t t :=
      ⟨x,⟨le_rfl,h⟩,by simp⟩
    exact ⟨r _ _ _ (by norm_num),r _ _ _ (by norm_num)⟩
  have lift (v) (h : v ∈ f.span) : LiftsOn (f.pos f.core) (uIcc 0 v) :=
    (FlowZ.toSolvesZ (a.drawn.path _ h).reaches).lifts.fst
  have lp : LiftsOn (f.pos f.core) (Icc t u) := by
    rcases (abs_eq zero_le_one).mp s with rfl | rfl
    · have m : u ≤ 0 := by karith [su]
      exact (lift t ht).mono (by rw [uIcc_of_ge (ord.trans m)]; exact Icc_subset_Icc le_rfl m)
    · have m : 0 ≤ t := by karith [st]
      exact (lift u hu).mono (by rw [uIcc_of_le (m.trans ord)]; exact Icc_subset_Icc m le_rfl)
  have lr := model_srad.lifts.comp lp (mapsTo_univ ..)
  have trace (v) (hv : v ∈ Icc t u) := a.drawn.path _ (Icc_subset_Icc ht.1 hu.2 hv)
  have y : LiftsOn (f.Y f.core) (Icc t u) := (lp.apply 3).div lr (by
    intro v hv
    have c : |srad (f.pos f.core v) - 3| ≤ 0.001 := (trace v hv).frame.band
    change srad (f.pos f.core v) ≠ 0
    strip a [c])
  have r : LiftsOn (f.R f.core) (Icc t u) :=
    (lr.sub (.const 3)).div (.const _) (fun _ _ => a.S.ne')
  have slope (v) (hv : v ∈ Ioo t u) := pitch a (trace v ⟨hv.1.le,hv.2.le⟩) s (by
    rcases le_total σ 0 with e | e
    · exact (mul_le_mul_of_nonpos_left hv.1.le e).trans st
    · exact (mul_le_mul_of_nonneg_left hv.2.le e).trans su)
  have eq (x : K) : x*(u-t) = σ*x*(σ*(u-t)) := by
    rcases (abs_eq zero_le_one).mp s with rfl|rfl <;> kring
  obtain ⟨v,hv,e⟩ := mean_valueZ (f' := f.Y' f.core) l y fun v h =>
    (trace v ⟨h.1.le,h.2.le⟩).hol_Y.hasDifZ 1
  obtain ⟨w,hw,d⟩ := mean_valueZ (f' := f.R' f.core) l r fun w h =>
    (trace w ⟨h.1.le,h.2.le⟩).hol_R.hasDifZ 1
  exact ⟨⟨_,(slope v hv).1,e.trans (eq _)⟩,⟨_,(slope w hw).2,d.trans (eq _)⟩⟩

lemma ray {t i} (ht : t ∈ f.span) (st : arrow i*t ≤ -1.5) :
    ∃ j ∈ Icc (0.8:K) 1.1, ∃ b ∈ Icc (0.03:K) 0.2,
      f.Y f.core t - (goal f i).1 = j * (arrow i*(t-date f i)) ∧
      f.R f.core t - (goal f i).2 = b * (arrow i*(t-date f i)) := by
  have s : |arrow i| = 1 := by cases i <;> simp [arrow]
  rw [show goal f i = f.spot f.core (date f i) by
    cases i; exact a.drawn.ground.symm; exact a.drawn.sky.symm, Alloy.spot]
  dsimp only
  have ⟨d,r⟩ := bounds a i
  rcases le_total (date f i) t with h|h
  · obtain ⟨⟨_,j,e⟩,⟨_,b,k⟩⟩ := mvt_le a s h d ht r st
    exact ⟨_,j,_,b,e,k⟩
  · obtain ⟨⟨_,j,e⟩,⟨_,b,k⟩⟩ := mvt_le a s h ht d st r
    exact ⟨_,j,_,b,by karith [e], by karith [k]⟩

omit [AxK.Theory] [ArcTheory] [IntegrationTheory] [GenericTheory] in
lemma edge_bound {x y r σ h δ k : K} (hx : 0.9*f.w ≤ |x|)
    (s : |σ| = 1) (hh : σ*h ≤ -1.2) (sg : |δ| = 1) (d : δ*x = |x|)
    (g : Pier.Aim k)
    (y' : |y| ≤ 1e-7*|x| + W 620.5)
    (r' : |r - x*h| ≤ 1e-7*|x| + W 620.5) :
    W 620.2 ≤ (-σ*δ)*(r-k*y) := by
  have err : |(-σ*δ)*((r-x*h)-k*y)| ≤ 0.1*|x| := by
    rw [abs_mul,abs_mul,abs_neg,s,sg,one_mul,one_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have l : |k| ≤ 1 := by strip a [g]
    apply (add_le_add r' ((mul_le_of_le_one_left (abs_nonneg _) l).trans y')).trans
    have : W 620.5 ≤ 0.001*|x| := by strip a [hx]
    karith [this,abs_nonneg x]
  calc
    _ ≤ -0.1*|x| - σ*h*|x| := by
        rw [← sub_mul]; strip a [hh,hx]
    _ ≤ (-σ*δ)*((r-x*h)-k*y) - σ*h*|x| := by karith [(abs_le.mp err).1]
    _ = _ := by rw [←d]; kring

omit [AxK.Theory] [ArcTheory] [IntegrationTheory] in
lemma phase {t} (ht : t ∈ f.span) (m : late f t ∨ 1.5 ≤ |t|) :
    1.5 ≤ |t| ∧ ∃ i,
      arrow i*t ≤ -1.5 ∧
      -(4*f.toe) ≤ arrow i*(t-date f i) ∧
      (late f t → arrow i*(t-date f i) ≤ -f.toe) := by
  by_cases h : late f t
  · rcases h with l|r
    · have g : t ≤ -1.5 := by strip a [l,dates a]
      refine ⟨(show 1.5 ≤ -t by karith [g]).trans (neg_le_abs _),true,?_⟩
      simp only [date,arrow,ite_true,one_mul]
      exact ⟨g,by karith [ht.1], fun _ => by karith [l]⟩
    · have g : 1.5 ≤ t := by strip a [r,dates a]
      refine ⟨g.trans (le_abs_self _),false,?_⟩
      simp only [date,arrow,Bool.false_eq_true,ite_false]
      exact ⟨by karith [g],by karith [ht.2],fun _ => by karith [r]⟩
  · have g := m.resolve_left h
    refine ⟨g,?_⟩
    rcases le_abs.mp g with l|r
    · refine ⟨false,?_⟩
      simp only [date,arrow,Bool.false_eq_true,ite_false]
      exact ⟨by karith [l],by karith [ht.2],fun j => (h j).elim⟩
    · refine ⟨true,?_⟩
      simp only [date,arrow,ite_true]
      exact ⟨by karith [r],by karith [ht.1],fun j => (h j).elim⟩

theorem shape {t x A V} (ht : t ∈ f.span) (hx : |x| ≤ f.breadth)
    (path : Flight f t x A V) : Shape f t x A V := by
  obtain ⟨p,tr,rfl,near,off⟩ := path.path
  rw [size_prod,Cart.size_k,Cart.size_k,max_le_iff] at near
  change |A.1 - f.Y p t| ≤ _ ∧ |A.2 - f.R p t| ≤ _ at near
  refine ⟨by strip a [near.1,tr.y_range], by strip a [near.2,tr.r_range], fun m => ?_⟩
  have high : late f t ∨ 1.5 ≤ |t| := m.imp_right fun y => by
    by_contra! e
    exact y.not_gt (by strip a [tr.y,waist a e.le,crown_fit a,near.1])
  obtain ⟨time,i,st,low,past⟩ := phase a ht high
  have s : |arrow i| = 1 := by cases i <;> simp [arrow]
  have h := (tide a s st tr.time).2
  have hs : |Round.sinh t| ≤ 5 := by
    have : |arrow i * Round.sinh t| ≤ 5 := by strip a [h]
    rwa [abs_mul,s,one_mul] at this
  obtain ⟨j,j',b,b',ry,rr⟩ := ray a ht st
  let k := b/j
  have g : Pier.Aim k := by unfold k; strip a [j',b']
  rw [size_prod,Cart.size_k,Cart.size_k,max_le_iff] at off
  change |f.Y p t - f.Y f.core t - 0| ≤ _ ∧
    |f.R p t - f.R f.core t - x*Round.sinh t| ≤ _ at off
  rw [sub_zero] at off
  have e : W 640 + (1e-7 * |x| + 10*f.δ) ≤ 1e-7 * |x| + W 620.5 := by
    rw [add_left_comm]
    exact add_le_add le_rfl (by strip a [])
  have u : |A.1 - f.Y f.core t| ≤ 1e-7 * |x| + W 620.5 :=
    (abs_sub_le ..).trans ((add_le_add near.1 off.1).trans e)
  have v : |A.2 - f.R f.core t - x*Round.sinh t| ≤ 1e-7*|x| + W 620.5 := by
    rw [← sub_add_sub_cancel A.2 (f.R p t) (f.R f.core t), add_sub_assoc]
    exact (abs_add_le ..).trans ((add_le_add near.2 off.2).trans e)
  have eq : (A.2 - (goal f i).2) - k*(A.1 - (goal f i).1) =
      (A.2 - f.R f.core t) - k*(A.1 - f.Y f.core t) := by
    rw [← sub_add_sub_cancel A.2 (f.R f.core t) (goal f i).2,
        ← sub_add_sub_cancel A.1 (f.Y f.core t) (goal f i).1, rr, ry]
    have ne : j ≠ 0 := by strip a [j']
    unfold k
    kring [ne]
  refine ⟨i,k,time, st.trans_lt (by norm_num), ⟨s,pitch a tr s st⟩,
    ⟨g,?_,?_⟩, fun z => ?_, fun hg sg d => ?_⟩
  · strip a [hx,j',low,u,ry]
  · rw [eq]
    strip a [hx,u,v,g,hs]
  · strip a [hx,j',past z,u,ry]
  · rw [eq]
    exact edge_bound a hg s h.2 sg d g u v

theorem core {t} (ht : t ∈ f.span) :
    Shape f t 0 (f.spot f.core t) (f.vector f.core t) := by
  refine shape a ht (by strip a []) ⟨_,a.drawn.path t ht,rfl,?_,?_⟩
  · rw [sub_self,Cart.size_zero]; strip a []
  · rw [sub_self,zero_mul,show ((0,0) : Spot K) = 0 from rfl,sub_zero,Cart.size_zero]
    strip a []

theorem cast {dw} (c : f.Crafted dw) (i : Beam)
    {t x y} (hx : |x| ≤ f.breadth) (ht : t ∈ f.span)
    (e : size (f.folds i y - f.lineSpot i.copy x t) ≤ W 640) :
    Shape f t x (f.folds i y) (f.lineVel i.copy x t) :=
  have j := c.needle (k := i.copy) hx ht
  shape a ht hx ⟨_,j.toTrace,rfl,e,j.offset⟩

end Stencil
end

/-! ## Back to the hall and forge -/

namespace Stitch
variable [Zoom] {h : Hall K} {g : Background K} {w : ℝ}

def loom (h : Hall K) (w : ℝ) : Pier where
  b := h.ann
  w := w
  d := h.d
  m := factor h
  S := h.s
  mark := Rim.targetAt h
  off := h.off

local notation "P" => loom h w
local notation "F" => floor h g
local notation "M" => Rim.stone h
local notation "W" r:max => Pier.d P ^ s r

omit [Request] [Design] [Block] in
lemma rim_turn : Rim.turn = turn := by
  funext s x
  cases s
  · rfl
  · exact ext4 rfl rfl rfl rfl

lemma wing_eq (s) : (M).chart s = wing h.ann s := by
  funext u
  rw [Rim.Stone.chart,rim_turn]
  rfl

lemma vector_eq (a : Rim.Site K) : Rim.vector h a = vector h.ann a.south a.u := by
  unfold Rim.vector
  rw [wing_eq]
  rfl

lemma aim_eq (i) : land h (Rim.targetAt h i) = (P).corner i :=
  congrArg (P).b.pocketChart (ext4 rfl rfl rfl rfl)

def picture (p : Pier) (v : K4) : Spot K := (sine v,p.R v)

lemma goal_eq (i) : goal F i = picture P ((P).corner i) := by
  rw [←aim_eq]
  cases i <;> rfl

variable {t x : K} {V : Spot K} {i : Bool} {k : K} {v : K4}

lemma cone (r : Tail F t x (picture P v) V i k) : (P).Fan i v k := by
  have c := r.cone
  rw [goal_eq (w := w)] at c
  exact c

lemma stance (s : Shape F t x (picture P v) V) : (P).Stance v :=
  ⟨s.sine,s.band,fun j => by
    obtain ⟨_,_,r⟩ := s.tail (.inr j)
    exact ⟨_,_,cone r⟩⟩

def seat (b : Bool) (u : K4) : Rim.Site K := ⟨.east,b,u⟩

lemma sits {b u} (j : (P).Site (turn b v) u) : (M).point (seat b u) = v := by
  change (M).chart b u = v
  rw [wing_eq]
  exact Pier.Placed.wings j

variable (p : (loom h w).Placed)
include p

lemma shallow {u : Rim.Site K} (r : (M).v u ∈ Icc 0 1.1) :
    h.level ((M).point u) ≤ 2 * (W 610)^2 := by
  change u.u 2 / (W 610)^2 ∈ Icc 0 1.1 at r
  have e : u.u 2 = (u.u 2 / (W 610)^2) * (W 610)^2 :=
    (div_mul_cancel₀ _ (pow_ne_zero _ p.L_pos.ne')).symm
  have b : u.u 2 ≤ 2 * (W 610)^2 ∧ |u.u 2| ≤ 4 * (W 610)^2 := by
    rw [e]
    rodprobe +scalar p.scale [r]
  rw [Rim.Stone.point,wing_eq]
  change (P).b.level (turn _ ((P).b.pocketChart _)) ≤ _
  rw [level_turn p.east.ann,pocket_level p.east.ann
      (show u.u ∈ (P).b.pocketBand from p.east.ann.near_wide (p.depth b.2))]
  exact b.1

variable [AxK.Theory] [ArcTheory] [ElemTheory] [IntegrationTheory] {b : Bool}

/-- At low level and with the cone property, we're actually at a patch
near that same corner. -/
lemma anchor
    (st : (P).Stance (turn b v)) (r : Tail F t x (picture P (turn b v)) V i k)
    (low : (P).b.level (turn b v) ≤ 2*(W 610)^2) :
    ∃ u, (P).Site (turn b v) u ∧
      Rim.Patch h v (seat b u) ∧
      0 ≤ (M).v (seat b u) ∧
      |(M).z Rim.pen (seat b u) - (Rim.targetAt h i).2| ≤ 0.01 := by
  have pos : 0 ≤ (P).b.level (turn b v) :=
    (pow_pos p.scale.small.1 _).le.trans (p.clear st)
  obtain ⟨u,j⟩ := p.site_exists (cone r) (by rodprobe +scalar p.scale [id pos,low])
  obtain ⟨⟨l,d⟩,z,f⟩ := p.patch (cone r) j ⟨pos,low⟩
  exact ⟨u,j,⟨sits j, (abs_of_nonneg l).trans_le d,z⟩,l,f⟩

lemma wet
    (s : Shape F t x (picture P (turn b v)) V)
    (z : late F t) : Rim.Wet h v := by
  obtain ⟨i,k,r⟩ := s.tail (.inl z)
  have st := stance s
  have d := r.past z
  rw [goal_eq (w := w)] at d
  have bound := (p.shield (cone r) (p.radius_pos st) st.y).2
    (d.trans (neg_nonpos.mpr (pow_pos p.scale.small.1 _).le))
  obtain ⟨u,j,l,c,e⟩ := anchor p st r bound
  exact ⟨_,l.1,c,.inr ⟨i,rfl,e,p.past (cone r) j d⟩⟩

variable [GenericTheory]
open Zinc

lemma both {B : Beam} {q : Query} {r : Reply} (e : Rim.Response h q r)
    (m : Shape F t x (picture P (turn B.south q.x.2)) ((F).lineVel B.copy x t)) :
    (F).Both h B x t q r := by
  have st := stance m
  have low : (P).b.level (turn B.south q.x.2) ≤ 2*(W 610)^2 := by
    obtain ⟨_,eq,x',_⟩ := e.site
    rw [level_turn p.east.ann,← eq]
    exact shallow p x'
  obtain ⟨i,k,z⟩ := m.tail (.inr (p.low st low))
  obtain ⟨u,j,patch,_,f⟩ := anchor p st z low
  refine ⟨z.far,?_,?_⟩
  · intro n τ hn tn b step d α ad y yd
    refine e.positive d patch ?_ ad yd
    obtain ⟨v,rfl',len,y⟩ := p.hawk j z.voice z.sign tn hn.1 b step
    refine ⟨v,?_,len,.inl y⟩
    rw [show Rim.vector h (seat B.south u) v = τ by rw [vector_eq]; exact rfl',
      sub_self,Cart.size_zero]
    exact (pow_pos p.scale.small.1 _).le
  · intro τ test face
    have gap := e.corner i patch rfl f
    obtain ⟨w',uv,len,width,y,d⟩ := gap.heading test
    rw [vector_eq] at uv
    let δ : K := if 0 < x then 1 else -1
    have sg : |δ| = 1 := by unfold δ; split <;> simp
    have δx : δ*x = |x| := by
      unfold δ
      split
      · next a => rw [abs_of_pos a,one_mul]
      · next a => rw [abs_of_nonpos (le_of_not_gt a),neg_one_mul]
    have edge := z.edge face sg δx
    rw [goal_eq (w := w)] at edge
    obtain ⟨a,b,c,t⟩ := p.dive j st (cone z).1 gap.depth z.voice sg edge uv len width y d
    refine ⟨a,b,c,fun g => ?_,fun g => ?_⟩
    · rw [show δ = 1 by exact ite_eq_left g, one_mul] at t
      exact t
    · rw [show δ = -1 by exact ite_eq_right g.not_gt, neg_one_mul, neg_le_neg_iff] at t
      exact t

omit [AxK.Theory] [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] in
lemma on (d : (F).Drawn) : Stencil.On F := ⟨p.scale,p.S_pos,d⟩

lemma meets {dw} (c : (F).Crafted dw) {B : Beam}
    (hx : |x| ≤ (F).breadth) (ht : t ∈ (F).span)
    (e : size ((F).folds B v - (F).lineSpot B.copy x t) ≤ W 640) :
    (F).Meets h B x t v := by
  have s : Shape F t x (picture P (turn B.south v)) ((F).lineVel B.copy x t) :=
    Stencil.cast (on p c.toDrawn) c B hx ht e
  have st := stance s
  have x' := p.clear st
  have y := p.far st B.south
  rw [level_turn p.east.ann] at x'
  rw [invol] at y
  refine ⟨x',y,wet p s,?_⟩
  rintro q r rfl u
  exact both p u s

lemma center (d : (F).Drawn) (ht : t ∈ (F).span) :
    let v := (F).pos (F).core t
    0 ≤ h.level v ∧ h.off v ≤ -1 := by
  have st := stance (w := w) (v := (F).pos (F).core t)
    (Stencil.core (on p d) ht)
  exact ⟨(pow_pos p.scale.small.1 _).le.trans (p.clear st),p.far st false⟩

lemma targets : (F).Targets := by
  have u : (F).up = _ := goal_eq (w := w) (h := h) (g := g) true
  have v : (F).down = _ := goal_eq (w := w) (h := h) (g := g) false
  obtain ⟨e,j,x,y⟩ := p.steps
  constructor
  · rw [v]; exact (p.aim false).1
  · rw [u]; exact (p.aim true).2
  · rw [u]; exact p.center true
  · rw [v]; exact p.center false
  · rw [u,v]; exact e
  · rw [u,v]; exact j
  · rw [u,v,size_prod,Cart.size_k,Cart.size_k]
    exact max_le x y

end Stitch

/-! ## Supplies -/

open Silo Stitch
variable [Forecast] [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Bell] [RoundTheory]

namespace Supply

variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} (h : p.Depot)
include h

local notation "m" => factor p.hall
local notation "W" q:max => p.hall.d ^ s q
local notation "A" => p.hall.ann

lemma tiny : 0 < p.hall.d ∧ p.hall.d ≤ 0.5 :=
  ⟨h.d_pos,h.d_small.trans (by norm_num)⟩

lemma m_eq : m = season_mh := by
  have e : ∃ z, 0 < z ∧ z^1000 = p.hall.h := ⟨_,season.pos _,h.rd⟩
  have ⟨a,b⟩ : 0 < m ∧ m^1000 = p.hall.h := (factor_def p.hall).symm ▸ Classical.epsilon_spec e
  exact (pow_left_strictMonoOn₀ (by decide : 1000 ≠ 0)).injOn
    a.le (season.pos _).le (b.trans h.rd.symm)

lemma h_eq : m^1000 = season.h := by rw [m_eq h]; exact season.mh_pow

lemma scale : Probe.Scale p.hall.d m :=
  ⟨tiny h, by rw [m_eq h]; exact season.pos _, (h_eq h).trans (h.pow_d _)⟩

lemma power {n : ℕ} {r : ℝ} (e : (n:ℝ)/1000 = r) :
    m^n = season.pow (r*T.hVal) := by
  rw [m_eq h,season_mh,season.pow_nat,←e]
  congr 1
  ring

lemma sun : p.hall.s ∈ Icc (m^1000/W 299) (m^999) := by
  have t : K.sqrt (W 300) = season.pow T.εVal := by
    apply K.sqrt_eq (season.pos _).le
    rw [sq,←season.add, T.εVal,add_halves,h.pow_d]
  have e : p.hall.s = m^1000 / K.sqrt (W 300) := by
    rw [t,eq_div_iff (season.pos _).ne',h.s_eq,h_eq h,T.Magnitude.s,←season.add,
      T.sVal,sub_add_cancel]
  rw [e]
  rodprobe +scalar (scale h)

lemma pad {z} (a : |z| ≤ 4*(W 610)^2) :
    (A).Near ((A).atDepth z) := by
  obtain ⟨_,e⟩ := h.echo
  have b : |z/(A).a| ≤ (A).quiet := by
    rw [abs_div,abs_of_pos e.regular.a.pos,div_le_iff₀ e.regular.a.pos,mul_comm]
    exact (show |z| ≤ W 603*1000 by rodprobe +scalar (tiny h) [a]).trans h.quiet
  rw [T.Glide.Spine.Near,T.Glide.Ann.atDepth,add_sub_right_comm]
  apply (abs_add_le ..).trans_lt
  karith [e.regular.quiet.pos,e.regular.quiet_small,e.regular.pdag,b]

lemma goes : 2*(W 610)^2 ≤ 0.1 * ((A).a * (A).wide) := by
  obtain ⟨_,e⟩ := h.echo
  have r := e.regular
  calc
    _ ≤ W 603*1000 := by rodprobe +scalar (tiny h)
    _ ≤ _ := h.quiet.trans (by
      rw [mul_left_comm (0.1:K)]
      exact mul_le_mul_of_nonneg_left (by
        karith [r.quiet_small,r.quiet.pos,r.near_small]) r.a.pos.le)

local notation "P" => loom p.hall (Calendar.dw * T.Glide.annWidth Stage.Lane.main)

lemma placed (mr : Marked p.hall) : (P).Placed := by
  obtain ⟨_,e⟩ := h.echo
  obtain ⟨_,c,_⟩ := h.sector
  refine
    { scale := scale h
      sun := sun h
      east := ⟨e.regular, ?_, fun a i => e.position.jac a i _ le_rfl⟩
      length := ⟨?_,h.short.trans_eq (h.h_eq.trans (h_eq h).symm)⟩
      dawn := ⟨(power h (by norm_num)).trans_le h.offR.1,
        h.offR.2.trans_eq (power h (by norm_num)).symm⟩
      unit := e.position.depth.trans ((ite_eq_left rfl).trans (power h (by norm_num)).symm)
      depth := pad h
      target := fun i => ⟨?_,(mr i).2⟩
      main := ?_
      satellite := ?_ }
  · change (A).toSpine.Bow (m^1000)
    rw [h_eq h]
    exact h.bow
  · apply le_trans _ h.len.1
    change m^1001 ≤ _
    rw [power h (show (1001:ℕ)/1000=(1.001:ℝ) by norm_num)]
    apply season.anti
    exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  · change (Rim.targetAt p.hall i).1 ∈ _
    rodprobe +scalar (tiny h) [(mr i).1]
  · intro v hv
    exact ⟨(c.main (hv.trans (goes h))).1.2.trans_eq (h_eq h).symm,
      (h.main_tiny' (x := v) (hv.trans (by
        change 2*(W 610)^2 ≤ _
        rodprobe +scalar (tiny h)))).1.trans (by norm_num)⟩
  · intro v hv
    exact ⟨(c.satellite hv).1.2.trans_eq (h_eq h).symm,
      fun u hu => (power h (by norm_num)).trans_le
        (c.radial_gap u v (hu.trans (goes h)) hv)⟩

lemma horizon
    [AxK.Theory] [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
    (mr : Marked p.hall) : (base p).Horizon p.hall Calendar.dw := by
  have s := placed h mr
  refine ⟨targets s, ?_, fun c _ _ _ _ hx ht e => meets s c hx ht e⟩
  obtain ⟨_,g,b⟩ := h.sector
  intro d t ht _
  have ⟨x,y⟩ := center s d ht
  let v := (base p).pos (base p).core t
  have r : |srad v - 3| ≤ 0.386 :=
    (d.path t ht).frame.band.trans (by norm_num)
  change Ell.Orbit.Z p.venue v = 0
  rw [← b]
  exact (g.active r (y.trans (by norm_num))
    ((neg_nonpos.mpr (season.pos _).le).trans x)).2

end Supply

variable [Margin] [Rider] [Province.Trust]

public theorem blue [AxK.Theory] [ArcTheory] [ElemTheory]
    [IntegrationTheory] [GenericTheory] : Blue where
  horizon hy m _ := Supply.horizon hy.depot m

public theorem dry : Dry where
  axis hy m _ :=
    let s := Supply.placed hy.depot m
    ⟨s.east.ann.a.pos.ne',fun i => s.east.ann.near_wide (s.x_near i)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Arch.Azure.blue
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Arch.Azure.dry

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Azure
