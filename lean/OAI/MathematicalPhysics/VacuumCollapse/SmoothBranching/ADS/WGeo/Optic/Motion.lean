module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic.Color

/-!
# Moving return cuts

ADS return observation. Under the comoving hypotheses in
`Sensor.Move` the wall cuts vary along arcs. Picard iteration,
composing the radial argument with the induced univariate change
along each leg. For stationary arguments, motion of the whole graphs.

Second half: proof of the infinitesimal gauge principle. Here is the
argument of `Gauge.transport`. Work on each leg along the arc z at
a fixed stamp. Write G(z,p) for the metric, q=(A,y) for a point of the
graph in polar parameters, C for the peeled conormal and k=G⁻¹C for
its sharp. We differentiate at z=0. The infinitesimal variation of
G is Lie along a field X (modulo conformal). The error

    E = C · (∂z q + X(q))

is regular through the vertex, with common vertex value; at the wall
it is precisely the difference between infinitesimal spin of the cut
and variation of the cut.

Off vertex and wall, pick parameter vectors v,h with

    dq[v]=k, dz[v]=0;   dq[h]+X=−E e₀, dz[h]=1,

where e₀ has time component 1 and zero spatial part. Differentiate
E in v, replacing ∂z by h in its definition (both pair the same
with C by conormality). The dC[v] term drops since dC[v]·e₀=0.
Eliminating the Hessian by differentiating conormality in h gives

    dE[v] = C·dX[k] − dC[h]·k.

Differentiating the null identity in h gives

    2 dC[h]·k = 2 C·dX[k] − E (∂₀G)(k,k),

by Lie form of the variation. Thus dE[v] is linear in E with
tiny coefficient; also k is nearly radial. This transport law yields
an immediate price gain for the radial derivative of E. At the wall
the mean error is zero on the plus leg by normalization and rotational
integration by parts, so integration yields the same gain for E
itself. Thus E vanishes identically.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open Set Matrix ZoomCalc Wave Wave.Lab Screen
open Echo hiding band
open Screen.Channel (Cool Color)
open Echo.Rays (Dir)
open Glass (band)

-- We work internally with the full toolbox as indicated throughout.

set_option linter.unusedSectionVars false
variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [KmanTheory] [KBridgeTheory]
variable [Channel.Theory] [Channel.Transfer]
variable [ElemTheory] [PhasePaletteTheory] [PaletteTheory]

variable [Box.StepTheory]

open Sensor

section Movement

/-- Radial argument after moving. -/
def warp (d : Dir) (f : K → K) (x : K) := (d.val / 2) * f (2*d.val * x)

def factorW (d : Dir) (f : K → K) (x : K) :=
  (d.val / 2) * difZ f (2*d.val * x) (2*d.val)

structure Drift (f : K → K) : Prop where
  step : Box.Step f
  fix : f 0 = 0

variable {d : Dir} {x : K}

namespace Drift
variable {f : K → K} (h : Drift f)
include h

theorem start (d : Dir) : warp d f 0 = 0 := by simp [warp, h.fix]

theorem finish (d : Dir) : warp d f endpt = endpt := by
  have a : K.sin (2*d.val * endpt) = 0 := by
    rw [show 2*d.val * endpt = d.val * K.pi by unfold endpt; ring]
    cases d <;> simp [Dir.val]
  obtain ⟨u, _, e⟩ := h.step.close (2*d.val*endpt) 0
  rw [h.fix, sub_zero, sub_zero, a, zero_mul, add_zero] at e
  rw [warp, e]
  linear_combination endpt * d_sq d

theorem strict (d : Dir) : StrictMono (warp d f) := by
  intro x y l
  cases d
  · exact mul_lt_mul_of_pos_left (h.step.strictMono
      (mul_lt_mul_of_pos_left l (by norm_num [Dir.val]))) (by norm_num [Dir.val])
  · exact mul_lt_mul_of_neg_left (h.step.strictMono
      (mul_lt_mul_of_neg_left l (by norm_num [Dir.val]))) (by norm_num [Dir.val])

theorem maps (d : Dir) : MapsTo (warp d f) band band :=
  fun _ hx => ⟨(h.start d).symm.trans_le ((h.strict d).monotone hx.1),
    ((h.strict d).monotone hx.2).trans_eq (h.finish d)⟩

theorem lifts (d : Dir) : Lifts (warp d f) :=
  (LiftsOn.const _).mul (h.step.lifts.comp ((LiftsOn.const _).mul LiftsOn.id) fun _ _ => trivial)

theorem lifts_factor (d : Dir) : Lifts (factorW d f) :=
  (LiftsOn.const _).mul ((RegularZ.difZ_self h.step.regularZ (.const _)).liftsOn.comp
    ((LiftsOn.const _).mul LiftsOn.id) fun _ _ => trivial)

theorem has (d : Dir) (x : K) : HasDifZ (warp d f) x 1 (factorW d f x) := by
  have a : HasDifZ (fun y => 2*d.val*y) x 1 (2*d.val) := by
    simpa using ((HasDifZ.const (2*d.val)).mul (HasDifZ.id (x := x) (v := 1)))
  simpa using! ((HasDifZ.const (d.val/2)).mul
    (a.comp (((h.step.regularZ.hol _ trivial)).at_disc mem_kBall)))

theorem exact (d : Dir) {p : ℝ} (px : ExactPrice p x) : ExactPrice p (warp d f x) := by
  have d0 : ExactPrice 0 d.val := by cases d <;> simp only [Dir.val] <;> zprice []
  have c := h.step.price_close (show Price p (2*d.val*x - 0) by zprice [d0, px])
  rw [h.fix, sub_zero, sub_zero] at c
  unfold warp
  zprice [c, d0, px]

end Drift

theorem sin_exact (hx : x ∈ band) {p : ℝ} (px : ExactPrice p x) :
    ExactPrice p (K.sin x) := by
  constructor
  · simpa only [K.sin_zero, sub_zero] using
      (show Price p (x-0) by rw [sub_zero]; exact px.price).sin_sub
  · rintro ⟨q, l, c⟩
    exact px.low ⟨q, l, c.of_sin (by rw [abs_of_nonneg hx.1]; exact hx.2)⟩

theorem unit_mul {a : K} (ha : 0 < a) (n : KS2) : KSph.toSph (a • n.val) = n := by
  have h := KSph.krad_smul_toSph (a • n.val)
  rw [krad_smul, abs_of_pos ha, KSph.krad_val, mul_one] at h
  exact Subtype.ext (smul_right_injective _ ha.ne' h)

theorem stereo (t x : K) (n : KS2) :
    KESU.stereo (t, KS3.polar x n) = ktx t (disk x n) := by
  rw [KESU.stereo, show ∀ u, vecT t u = ktx t u by intro; funext i; fin_cases i <;> rfl]
  congr 1
  funext i
  change (1 + 1 * (KS3.polar x n).z)⁻¹ * (KS3.polar x n).xyz i = _
  rw [KS3.xyz_polar, KS3.z_polar, disk, Pi.smul_apply, Pi.smul_apply]
  simp only [Glass.radius, smul_eq_mul, div_eq_mul_inv, one_mul]
  ring

theorem Drift.turn {f : K → K} (h : Drift f) (d : Dir) (hx : x ∈ outer) (n : KS2) :
    Box.turnT f (loc (bare d) x n) = loc (bare d) (warp d f x) n := by
  have hp := K.sin_pos_of_pos_of_lt_pi (hx.1.1.lt_of_ne (Ne.symm hx.2)) (lt_pi hx.1)
  rw [Box.turnT, loc, ← stereo, KESU.unstereo_stereo]
  · simp only [Box.turn, KESU.chi,
      KS3.chi_polar _ hx.1.1 (lt_pi hx.1).le, KS3.xyz_polar, unit_mul hp, bare]
    have e :
        (f (d.val*x - x) + f (d.val*x + x)) / 2 = d.val * warp d f x ∧
        (f (d.val*x + x) - f (d.val*x - x)) / 2 = warp d f x := by
      cases d
      · simp [Dir.val, h.fix, warp, ← two_mul, div_eq_mul_inv, mul_comm]
      · simp [Dir.val, h.fix, warp, show -x - x = -2*x by ring]
        constructor <;> ring
    rw [e.1, e.2, stereo]
    rfl
  · simp only [KESU.z, KS3.z_polar]
    exact (exact_scale hx.1).ne_zero

/-! ## Raising indices along arcs -/

theorem price_det {M : Mat} (p : Price 0 M) : Price 0 M.det := by
  simp only [Matrix.det_apply', Fin.prod_univ_four]
  exact Price.sum fun _ _ => ((Price.intCast _).mul
    ((((p.entry _ _).mul (p.entry _ _)).mul (p.entry _ _)).mul (p.entry _ _))).mono (by price [])

theorem Safe.price_inv {M : Mat} (s : Safe M) : Price 0 M⁻¹ := by
  intro i j
  have p : Price 0 (Pi.single j 1 : KV 4) := by
    intro k
    rw [Pi.single_apply]; split
    · exact .one
    · exact .zero
  have h := s.raised p
  rw [Optic.raised, mulVec_single_one] at h
  exact h.apply i

theorem Safe.low_det {M : Mat} (s : Safe M) : Low 0 M.det := by
  have h := price_det s.price_inv
  rw [det_nonsing_inv, Ring.inverse_eq_inv] at h
  zprice [h, s.det]

theorem arc_det {M : K → Mat} (m : Arc M) : Arc (fun t => (M t).det) := by
  simp only [Matrix.det_apply', Fin.prod_univ_four]
  exact Arc.sum fun _ _ => (Arc.const _).mul
    ((((m.entry _ _).mul (m.entry _ _)).mul (m.entry _ _)).mul (m.entry _ _))

theorem arc_inv {M : K → Mat} (m : Arc M) (p : ∀ t ∈ delta, Price 0 (M t))
    (s : Safe (M 0)) : Arc (fun t => (M t)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, Matrix.adjugate_apply]
  refine ((arc_det m).inv (fun t ht => price_det (p t ht)) s.low_det).smul
    (arc_det (fun k l => ?_))
  rcases eq_or_ne k j with rfl|e
  · simp only [Matrix.updateRow_self]
    exact .const _
  · simp only [Matrix.updateRow_ne e]
    exact m.entry k l

theorem arc_quad {M : K → Mat} (m : Arc M) {v : K → KV 4} (a : Arc v)
    (p : ∀ t ∈ delta, Price 0 (M t)) (s : Safe (M 0)) :
    Arc (fun t => quad (M t) (v t)) :=
  a.kdot (g := fun t => (M t)⁻¹ *ᵥ v t) fun i =>
    Arc.kdot (f := fun t => (M t)⁻¹ i) (fun j => (arc_inv m p s).entry i j) a

theorem Light.price {g : Form} {b : ℝ} (l : Light b g) {q} (hq : q ∈ kTube) :
    Price 0 (g q) := by
  rw [← sub_add_cancel (g q) (kBg q)]
  exact ((l.small _ hq).mono (by price [l.high])).add (price_bg q)

/-! ## Moving metric, moving argument -/

theorem regular_metric {s : Speed} {m : LabTen} (h : Sensor.Good s m) :
    RegularZ fee (Function.uncurry m) (univ ×ˢ kTube) :=
  let ⟨_, _, a⟩ := h
  (radiant a).regular

variable {σ : K → Speed} {g : K → LabTen} {f : K → K → K}
variable (m : Move σ g f)

namespace Moving
include m

theorem drift {z} (hz : z ∈ delta) : Drift (f z) := ⟨m.slide.ok hz, m.center z hz⟩

theorem metric (θ : Phase) {q} (hq : q ∈ kTube)
    {y : K → KV 4}
    (h : ∀ z ∈ delta, y z ∈ kBall fee (Box.turnT (f z) q))
    (a : Arc y) :
    Arc (fun z => g z θ (y z)) := by
  have w : 3*Jj ≤ fee := by price []
  have t z (hz : z ∈ delta) : Hol (g z θ) (kBall fee (Box.turnT (f z) q)) :=
    ((regular_metric (m.good z hz)).right (fun _ h => ⟨trivial, h⟩)).hol _
      ((m.slide.ok hz).turnT_maps hq)
  refine m.slide.walk.arc_from_turnT hq w t
    (((throughSet_tube fee0).through q hq).arc_of (fun z hz => ?_)
      (fun _ hp => m.arc θ _ hp.2)) h a
  have s := m.slide.ok hz
  exact (t z hz).comp
    ((s.regularZ_turnT.weaken w).hol q (subset_kThick hq)) (s.maps_turnT_ball fee0 hq)

theorem stamped (θ : Phase) {q} (hq : q ∈ kTube)
    {y : K → KV 4}
    (h : ∀ z ∈ delta, y z ∈ kBall fee (Box.turnT (f z) q))
    (a : Arc y) (py : ∀ z ∈ delta, Price 0 (y z 0)) :
    Arc (fun z => stamp (σ z).ν (g z) θ (y z)) := by
  let φ z := θ + y z 0 • (σ z).ν
  have u : Arc φ :=
    fun i => (Arc.const (θ i)).add ((a 0).smul (m.speed.2.2 i))
  have l {z} (hz : z ∈ delta) : φ z ∈ kBall fee θ := by
    change High fee ((θ + _) - θ)
    rw [add_sub_cancel_left]
    obtain ⟨_, _, c⟩ := m.good z hz
    exact ((py z hz).smul c.speed.2.2).high (by price [])
  refine arc_diag (fun z t => g z (φ t) (y z)) (fun z hz => ?_)
    (fun t _ => metric m (φ t) hq h a)
  exact without_expected_type (regular_metric (m.good z hz)).hol (θ, Box.turnT (f z) q)
    ⟨trivial, (m.slide.ok hz).turnT_maps hq⟩ (u.pair (.const (y z)))
      (fun _ ht => mem_kBall_prod.mpr ⟨l ht, h z hz⟩)

end Moving

def moving (f : K → K → K) (d : Dir) (x z : K) := warp d (f z) x

def Floats (f : K → K → K) (d : Dir) (A : K → Face) :=
  ∀ x ∈ band, ∀ n, Arc (fun z => A z (moving f d x z) n)

variable {A : K → Face}

theorem arc_cross {u v : K → KV 3} (a : Arc u) (b : Arc v) :
    Arc (fun z => cross3 (u z) (v z)) := by
  intro i
  unfold cross3 arr3
  beta_reduce
  split_ifs <;> exact ((a.apply _).mul (b.apply _)).sub ((a.apply _).mul (b.apply _))

namespace Moving
include m

theorem radial (d : Dir) (x : K) : Arc (moving f d x) :=
  (Arc.const _).mul (m.slide.arc _)

theorem stay (d : Dir) (hx : x ∈ band) {z} (hz : z ∈ delta) : moving f d x z ∈ band :=
  (drift m hz).maps d hx

theorem slow (d : Dir) (hx : x ∈ band) :
    ∀ z ∈ delta, Price 0 (moving f d x z - moving f d x 0) :=
  fun _ hz => (price_x (stay m d hx hz)).sub (price_x (stay m d hx zero_mem_delta))

theorem scales (d : Dir) (hx : x ∈ band) : Arc (fun z => scale (moving f d x z)) :=
  (Arc.const _).add ((radial m d x).cos (slow m d hx))

theorem sines (d : Dir) (hx : x ∈ band) : Arc (fun z => K.sin (moving f d x z)) :=
  (radial m d x).sin (slow m d hx)

theorem locs (a : Floats f d A) (hx : x ∈ band) (n : KS2) :
    Arc (fun z => loc (A z) (moving f d x z) n) := by
  have h {z} (hz : z ∈ delta) := exact_scale (stay m d hx hz)
  unfold loc disk Glass.radius
  simp only [div_eq_mul_inv]
  exact (a x hx n).ktx (((sines m d hx).mul
    ((scales m d hx).inv (fun _ hz => (h hz).price) (h zero_mem_delta).low)).smul (.const _))

theorem conormals (a : Floats f d A) (l : Floats f d (fun z => slope (A z)))
    (s : ∀ z ∈ delta, Smooth (A z)) (hx : x ∈ outer) (n : KS2) :
    Arc (fun z => ξ (A z) (moving f d x z) n) := by
  obtain ⟨p, px⟩ := exists_exact (show x ≠ 0 from hx.2)
  have e {z} (hz : z ∈ delta) := (drift m hz).exact d px
  have v {z} (hz : z ∈ delta) := sin_exact (stay m d hx.1 hz) (e hz)
  have si := (sines m d hx.1).inv (fun _ hz => (v hz).price) (v zero_mem_delta).low
  have g : Arc (fun z i => ang (A z) i (moving f d x z) n) := fun i =>
    (si.smul (WidthOp.arc (D := kRderiv i) (X := KS2) (B := K)
      (f := fun z => A z (moving f d x z)) fee0
      (fun z hz => (s z hz).pol (stay m d hx.1 hz) n)
      (fun _ _ => a x hx.1 _) n mem_kBall)).congr (fun _ hz => (ite_eq_right (e hz).ne_zero).symm)
  have c := scales m d hx.1
  exact (Arc.const _).ktx (((c.mul (l x hx.1 n)).smul (.const _)).add
    (c.smul (arc_cross g (.const _))))

theorem outer_rhs (θ : Phase) (a : Floats f d A) (l : Floats f d (fun z => slope (A z)))
    (s : ∀ z ∈ delta, Fresh strength d (A z)) (hx : x ∈ outer) (n : KS2) :
    Arc (fun z => rhs d (stamp (σ z).ν (g z) θ) (A z) (moving f d x z) n) := by
  have e {z} (hz : z ∈ delta) := stay m d hx.1 hz
  have u := stamped m θ (loc_mem (bare d) hx.1 n)
    (y := fun z => loc (A z) (moving f d x z) n)
    (fun z hz => by
      rw [(drift m hz).turn d hx]
      change High fee (loc (A z) _ _ - loc (bare d) (moving f d x z) n)
      rw [loc, loc, ← ktx_sub]
      rw [sub_self]
      exact ((s z hz).cost _ (e hz) n).high (by price []) |>.ktx High.zero)
    (locs m a hx.1 n) (fun z hz => (s z hz).value (by price []) (e hz) n)
  have r z hz := light (m.good z hz) θ
  have v := arc_quad u (conormals m a l (fun z hz => (s z hz).smooth) hx n)
    (fun z hz => (r z hz).price (loc_mem _ (e hz) n))
    ((r _ zero_mem_delta).safe _ (e zero_mem_delta) n)
  exact (l x hx.1 n).sub ((Arc.const _).mul v)

theorem complete (h : ∀ x ∈ outer, ∀ n, Arc (fun z => A z (moving f d x z) n))
    (s : ∀ z ∈ delta, Smooth (A z)) (c : ∀ z ∈ delta, Cost 0 (A z)) :
    Floats f d A := by
  intro x hx n
  rcases eq_or_ne x 0 with rfl | ne
  · apply arc_of_approx
    intro r hr p
    let w := max p 1 + fee
    have u : fee < w := by unfold w; price []
    have t : mon w ∈ outer :=
      ⟨⟨(mon_pos w).le, by zprice +sign [u, K.pi_pos]⟩, (mon_pos w).ne'⟩
    refine ⟨_, h _ t n, fun z pz => ?_⟩
    have hz := mem_delta.mpr (pz.high hr)
    have v := (drift m hz).exact d (show ExactPrice w (mon w) by zprice [])
    unfold moving
    rw [(drift m hz).start]
    have a : Price w (warp d (f z) (mon w) - 0) := by rw [sub_zero]; exact v.price
    exact (((s z hz).rad start n).price_sub_disc
      (fun _ hy => (c z hz).through (s z hz) ⟨_, start, hy⟩ n)
      (a.high u) mem_kBall a).sub_symm.mono (by unfold w; price [])
  · exact h x ⟨hx, ne⟩ n

theorem change_arc (l : Floats f d (fun z => slope (A z)))
    (s : ∀ z ∈ delta, Smooth (A z))
    (hx : x ∈ band) (n : KS2) :
    Arc (fun z => A z (moving f d x z) n - A z 0 n) := by
  have i : uIcc 0 x ⊆ band := by
    rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2
  let H z y := factorW d (f z) y * slope (A z) (warp d (f z) y) n
  have a : ∀ z ∈ delta, LiftsOn (H z) (uIcc 0 x) := by
    intro z hz
    have v := drift m hz
    have g := RegularZ.difZ_self ((s z hz).radial n) (.const 1)
    exact ((v.lifts_factor d).mono (subset_univ _)).mul
      (g.liftsOn.comp ((v.lifts d).mono (subset_univ _)) fun _ hy => v.maps d (i hy))
  have t : Arc (fun z => ∫ᶻ y in 0..x, H z y) := by
    apply arc_integralZ_finite
    · rw [boxZ_set_k]
      intro y hy
      exact ((Arc.const _).mul (m.slide.walk.arc_dif _ _)).mul (l y (i hy) n)
    · rwa [boxZ_set_k]
  refine t.congr (fun z hz => ?_)
  have v := drift m hz
  have w : LiftsOn (fun y => A z (warp d (f z) y) n) (uIcc 0 x) :=
    ((s z hz).radial n).liftsOn.comp ((v.lifts d).mono (subset_univ _)) fun _ hy => v.maps d (i hy)
  beta_reduce
  rw [integralZ_eq_sub w (a z hz), v.start]
  · rfl
  intro y hy
  have k := ((s z hz).rad (v.maps d (i (uIoo_subset_uIcc_self hy))) n).at_disc mem_kBall
  have r := (v.has d y).comp k
  rw [k.difZ_eq_smul] at r
  exact r

theorem of_slopes {F : K → Pair} {c : K → K}
    (l : ∀ d, Floats f d (fun z => slope (F z d)))
    (s : ∀ z ∈ delta, ∀ d, Smooth (F z d))
    (v : ∀ z ∈ delta, ∀ d n, F z d 0 n = c z)
    (e : ∀ z ∈ delta, mean (F z .plus) = endpt) (d : Dir) :
    Floats f d (fun z => F z d) := by
  have t j {y} (hy : y ∈ band) n :
      Arc (fun z => F z j (moving f j y z) n - c z) :=
    (change_arc m (l j) (fun z hz => s z hz j) hy n).congr
      (fun z hz => congrArg (_ - ·) (v z hz j n))
  have u : Arc (fun z => integralZ kProb2 (fun n => F z .plus endpt n - c z)) :=
    arc_integralZ_finite (fun n _ => (t .plus finish n).congr (fun z hz => by
        simp only [moving, (drift m hz).finish]))
      fun z hz => (((s z hz .plus).angular finish).liftsOn.mono (subset_univ _)).sub (.const _)
  have q : Arc c :=
    ((Arc.const endpt).sub u).congr fun z hz => by
      beta_reduce
      rw [integralZ_sub, prob_const, ← mean, e z hz, sub_sub_cancel]
  exact fun x hx n => ((t d hx n).add q).congr (fun _ _ => sub_add_cancel ..)

theorem iterates (θ : Phase) (i : ℕ) :
    let M z := stamp (σ z).ν (g z) θ
    ∀ d, Floats f d (fun z => iter none (M z) i d) ∧
      Floats f d (fun z => slope (iter none (M z) i d)) := by
  intro M
  induction i with
  | zero =>
    exact fun d =>
      ⟨fun _ _ _ => (Arc.const d.val).mul (radial m d _),
        fun _ _ _ => (Arc.const d.val).congr (fun _ _ => (slope_bare ..).symm)⟩
  | succ i ih =>
    let F z := iter none (M z) i
    have p z hz : Picard strength none (M z) := picard (m.good z hz) θ
    have t z hz : Ready none (M z) (F z) := (p z hz).step i
    have l d : Floats f d (fun z => slope (iter none (M z) (i+1) d)) := by
      have u : Floats f d (fun z => rhs d (M z) (F z d)) := by
        refine complete m (fun _ hx => outer_rhs m θ (ih d).1 (ih d).2
          (fun z hz => (p z hz).new i d) hx) (fun z hz => (t z hz).input d) ?_
        intro z hz x hx n
        rw [← sub_add_cancel (rhs _ _ _ _ _) d.val]
        exact (((p z hz).light.rhs_cost ((p z hz).new i d) hx n).mono (by price [])).add (d_price d)
      exact fun x hx n => (u x hx n).congr fun z hz =>
        ((t z hz).slope_eq d (stay m d hx hz) n).symm
    exact fun d => ⟨of_slopes m l (fun z hz => (t z hz).next)
      (c := fun z => vertex none (M z) (F z)) (fun z hz => (t z hz).start)
      (fun _ _ => mean_advance ..) d, l d⟩

theorem floats (d : Dir) (θ : Phase) :
    Floats f d (fun z => (glass (σ z).ν (g z)).face d θ) := by
  intro x hx n
  apply arc_of_approx
  intro r hr p
  obtain ⟨i, hi⟩ := exists_nat_gt (p-strength)
  refine ⟨_, (iterates m θ i d).1 x hx n, fun z pz => ?_⟩
  have hz := mem_delta.mpr (pz.high hr)
  have h := m.good z hz
  have u := sub_wide (stay m d hx hz)
  beta_reduce
  rw [← identifies h d θ u]
  exact ((picard h θ).approx i d u n).mono (by price [hi])

end Moving

include m in
theorem arc_cut (d : Dir) (n : KS2) : Arc (fun z => (glass (σ z).ν (g z)).cut d n) :=
  ((Moving.floats m d 0 _ finish n).add (Arc.const (delay d))).congr fun z hz => by
    simp only [moving, (Moving.drift m hz).finish]
    exact (cut (adjusted (m.good z hz)).toClose d 0 n).symm

/-- In the fixed-coordinate case motion holds through both endpoints. -/
theorem arc_wide (h : ∀ z ∈ delta, Sensor.Good (σ z) (g z)) (v : Arc σ)
    (a : ∀ θ x, x ∈ kTube → Arc (fun z => g z θ x))
    (d : Dir) (θ : Phase) (hx : x ∈ wide) (n : KS2) :
    Arc (fun z => (glass (σ z).ν (g z)).face d θ x n) := by
  have r : Move σ g (fun _ => id) :=
    ⟨h, ⟨fun _ => .identity, rfl, Arc.const⟩, fun _ _ => rfl, v,
      fun θ y hy => by simp only [Box.turnT_id]; exact a θ y hy⟩
  obtain ⟨u, hu, hy⟩ := hx
  refine (through_band.through u hu).arc_of
    (f := fun z x => (glass (σ z).ν (g z)).face d θ x n)
    (fun z hz => (fresh (adjusted (h z hz)).toClose d θ).smooth.rad hu n)
    (fun y he => ?_) x hy
  refine (Moving.floats r d θ y he.2 n).congr (fun z _ => ?_)
  have e : moving (fun _ => id) d y z = y := by
    simp only [moving, warp, id_eq]
    linear_combination y * d_sq d
  simp only [e]

end Movement

/-! ## Infinitesimal gauge principle -/

open Filter
open Glass (radius)

variable {x : K} {n : KS2}

abbrev sheet := band ×ˢ (univ : Set KS2)

theorem reg_radius : RegularZ fee radius band :=
  ((regularZ_sin.weaken fee0).mono (subset_univ _)).div
    ((RegularZ.const _).add ((regularZ_cos.weaken fee0).mono (subset_univ _)))
    fun _ h => exact_scale_wide h

theorem reg_disk : RegularZ fee (Function.uncurry disk) sheet :=
  (reg_radius.pre_fst fun _ h => h.1).smul
    (((tightZ_ksph_val 2).regularZ fee0).pre_snd fun _ h => h.2)

theorem Smooth.reg_loc {A : Face} (s : Smooth A) :
    RegularZ fee (Function.uncurry (loc A)) sheet :=
  ⟨lift_ktx s.reg.lifts reg_disk.lifts, fun _ h _ a i =>
    (s.reg.hol _ h a i).ktx (reg_disk.hol _ h a i)⟩

theorem radius_has (hx : x ∈ band) (v : K) :
    HasDifZ radius x v (v / scale x) := by
  have h := (exact_scale hx).ne_zero
  refine (HasDifZ.id.sin.div ((HasDifZ.const 1).add HasDifZ.id.cos) h).congr_value ?_
  unfold scale at *
  field_simp
  linear_combination v * K.sin_sq_add_cos_sq x

theorem radius_diff (hx : x ∈ band) {y : K} (h : High fee (y-x)) :
    High fee (radius y - radius x) := by
  obtain ⟨p, l, a⟩ := h
  have u := exact_scale_wide (x := y) ⟨_, hx, p, l, a⟩
  have t := exact_scale hx
  refine ⟨p, l, ?_⟩
  change Price _ (_ / scale y - _ / scale x)
  rw [div_sub_div _ _ u.ne_zero t.ne_zero,
    show K.sin y * scale x - scale y * K.sin x =
      (K.sin y-K.sin x) * scale x - (K.cos y-K.cos x)*K.sin x by unfold scale; ring]
  zprice [u, t, a.sin_sub, a.cos_sub]

theorem Fresh.maps_loc {A : Face} {d : Dir} (a : Fresh strength d A)
    (x) (hx : x ∈ sheet) :
    MapsTo (Function.uncurry (loc A)) (kBall fee x)
      (kBall fee (Function.uncurry (loc A) x)) := by
  obtain ⟨x, n⟩ := x
  rintro ⟨y, m⟩ h
  obtain ⟨hy, hm⟩ := mem_kBall_prod.mp h
  change High fee (y-x) at hy
  change High fee (m.val-n.val) at hm
  have hx' : x ∈ band := hx.1
  have u {z : K} (hz : z ∈ wide) (i : KS2) : High fee (A z i - d.val*z) :=
    (a.cost.through (a.smooth.sub (round_bare d).smooth) hz i).high (by price [])
  change High fee (ktx (A y m) (disk y m) - ktx (A x n) (disk x n))
  rw [← ktx_sub]
  apply High.ktx
  · rw [← sub_add_sub_cancel _ (d.val*y), ← sub_add_sub_cancel (d.val*y) (d.val*x), ← mul_sub]
    zprice [u ⟨_, hx', hy⟩ m, u (sub_wide hx') n, d_price d, hy]
  · rw [disk, disk, ← sub_add_sub_cancel _ (radius x • m.val), ← sub_smul, ← smul_sub]
    have r : Price 0 (radius x) := by
      change Price 0 (_ / scale x)
      zprice [exact_scale hx']
    zprice [r, radius_diff hx' hy, hm, m.exactPrice_val]

/-! ### Polar parameters -/

theorem has_dot {X : Type} [Add X] [SMul K X] {x v : X} {n : ℕ}
    {u w : X → KV n} {a b}
    (h : HasDifZ u x v a) (j : HasDifZ w x v b) :
    HasDifZ (fun t => u t ⬝ᵥ w t) x v (a ⬝ᵥ w x + u x ⬝ᵥ b) :=
  h.bilinear j (dotProductBilin K K)

abbrev Par := K × KV 3

namespace Par
def dir (u : Par) : KS2 := KSph.toSph u.2
def proj (u : Par) := (u.1, u.dir)
def ok (u : Par) := u.1 ∈ inside ∧ ExactPrice 0 u.2
def spatial (u : Par) := disk u.1 u.dir
def time (A : Face) (u : Par) := A u.1 u.dir

variable {u : Par}

def covers (u : Par) := u.1 ∈ outer ∧ ExactPrice 0 u.2
theorem cover (e : ok u) : covers u := ⟨⟨open_closed e.1, e.1.1.ne'⟩, e.2⟩

theorem dir_hol (e : covers u) : Hol dir (disc fee u) :=
  (((tightZ_toSph 2).regularZ fee0).hol _ e.2).comp Hol.id.snd
    fun _ h => (mem_kBall_prod.mp h).2

theorem proj_hol (e : covers u) : Hol proj (disc fee u) := Hol.id.fst.pair (dir_hol e)

theorem projects (e : covers u) : MapsTo proj (disc fee u) (kBall fee u.proj) :=
  fun _ h => mem_kBall_prod.mpr
    ⟨(mem_kBall_prod.mp h).1, (tightZ_toSph 2).mapsTo fee0 _ e.2 (mem_kBall_prod.mp h).2⟩

theorem time_hol (e : covers u) {A : Face} (s : Smooth A) : HolAt (time A) u :=
  ⟨_, (s.reg.hol u.proj ⟨e.1.1, trivial⟩).comp (proj_hol e) (projects e)⟩

def tangent (u : Par) (w : KV 3) := difZ (fun y => (KSph.toSph y).val) u.2 w

theorem tangent_has (e : covers u) (w : KV 3) :
    HasDifZ (fun y => (KSph.toSph y).val) u.2 w (u.tangent w) :=
  have a : Hol (fun y => (KSph.toSph y).val) (disc fee u.2) :=
    fun _ h m => ((tightZ_toSph 2).regularZ fee0).hol _ e.2 h m
  (a.at_disc mem_kBall).hasDifZ w

theorem tangent_dot (e : covers u) (w : KV 3) : u.dir.val ⬝ᵥ tangent u w = 0 := by
  have h := tangent_has e w
  have v := ((has_dot h h).congr (g := fun _ => 1) (Eventually.of_forall fun _ =>
    (KSph.toSph _).property)).difZ
  rw [(HasDifZ.const _).difZ, dotProduct_comm] at v
  unfold dir
  linear_combination - v / 2

theorem spatial_der (e : covers u) (v : Par) :
    HasDifZ spatial u v
      ((v.1 / scale u.1) • u.dir.val + radius u.1 • tangent u v.2) :=
  ((radius_has e.1.1 v.1).congr_line
    (g := fun p : Par => radius p.1) (Eventually.of_forall fun _ => rfl)).smul
      ((tangent_has e _).congr_line (g := fun p : Par => p.dir.val)
        (Eventually.of_forall fun _ => rfl))

theorem key (e : covers u) {A : Face} (s : Smooth A) (v : Par) :
    HasDifZ (time A) u v (normal A u.1 u.dir ⬝ᵥ difZ spatial u v) := by
  have x := e.1.1
  have r := (s.rad x u.dir).at_disc mem_kBall
  have t : HasDifZ (time A) u (v.1, 0) (v.1 * slope A u.1 u.dir) := by
    have k := r.hasDifZ v.1
    rw [r.difZ_eq_smul] at k
    exact k.congr_line (Eventually.of_forall fun _ => by simp [time, dir])
  have n : HasDifZ (time A) u (0, v.2) (KS2.grad (A u.1) u.dir ⬝ᵥ tangent u v.2) := by
    rw [KS2.grad, cross_dot, dotProduct_comm]
    exact ((s.pol x u.dir).hasDifZ_comp_ks2 (tangent_has e v.2)).congr_line
      (Eventually.of_forall fun _ => by simp [time, dir])
  apply ((time_hol e s).hasDifZ _).congr_value
  have h := (time_hol e s).difZ_dir_add (v.1, 0) (0, v.2)
  simp only [t.difZ, n.difZ, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta] at h
  rw [h, (spatial_der e v).difZ, dotProduct_add, dotProduct_smul, normal_dot,
    normal_eq e.1.2, dotProduct_smul, add_dotProduct, smul_dotProduct,
    tangent_dot e, smul_zero, zero_add, smul_dotProduct]
  have a := (radius_pos x e.1.2).ne'
  have b := (exact_scale x).ne_zero
  simp only [smul_eq_mul]
  field_simp

theorem onto (e : covers u) : Function.Surjective (difZ spatial u) := by
  intro b
  have k : krad u.2 ≠ 0 := fun h => e.2.ne_zero
    ((KSph.krad_smul_toSph u.2).symm.trans (by rw [h, zero_smul]))
  let c := radius u.1 / krad u.2
  have cn : c ≠ 0 := div_ne_zero (radius_pos e.1.1 e.1.2).ne' k
  let w := c⁻¹ • b
  refine ⟨(c * difZ krad u.2 w * scale u.1, w), ?_⟩
  have l := ((((tightZ_krad 3).regularZ fee0).hol _ e.2).at_disc mem_kBall).hasDifZ w
  have a := ((l.smul (tangent_has e w)).congr (g := fun x => x)
    (Eventually.of_forall KSph.krad_smul_toSph)).difZ
  rw [HasDifZ.id.difZ] at a
  have t := congrArg (c • ·) a
  rw [show c • w = b from smul_inv_smul₀ cn _, smul_add, smul_smul, smul_smul,
    show c * krad u.2 = radius u.1 from div_mul_cancel₀ _ k] at t
  simpa only [(spatial_der e _).difZ, mul_div_cancel_right₀ _
    (exact_scale e.1.1).ne_zero] using! t.symm

end Par

/-! ### Lie variation -/

open Ext.EE.Spot (lieCov dv dm)

abbrev Space := KV 4

theorem expand {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {p : Space} {G : Space → B} (g : HolAt G p) (v : Space) :
    difZ G p v = ∑ i, v i • difZ G p (Pi.single i 1) := by
  have e : ∑ i, v i • (Pi.single i 1 : Space) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [← e, g.difZ_dir_sum]
  simp only [g.difZ_dir_smul]

theorem dm_eq {G : Form} {p : Space} (g : HolAt G p) (i : Fin 4) :
    dm G p i = difZ G p (Pi.single i 1) := by
  ext j k
  exact (((g.hasDifZ (Pi.single i 1)).apply j).apply k).difZ

def LieLaw (X : Space → Space) (G : Form) (p : Space) (H : Mat) :=
  ∀ k : Space, k ⬝ᵥ G p *ᵥ k = 0 →
    k ⬝ᵥ H *ᵥ k =
      k ⬝ᵥ (difZ G p (X p)) *ᵥ k + 2 * (difZ X p k ⬝ᵥ G p *ᵥ k)

theorem lie_cov {X : Space → Space} {G : Form} {p : Space}
    (s : (G p).IsSymm) (u : HolAt X p) (g : HolAt G p) :
    LieLaw X G p (lieCov X G p) := by
  let D : Mat := Matrix.of (dv X p)
  have a : lieCov X G p = difZ G p (X p) + D * G p + G p * Dᵀ := by
    rw [expand g]
    ext i j
    simp only [lieCov, Ext.EE.lieCov, dm_eq g, Matrix.of_apply, Finset.sum_add_distrib,
      Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, D, Matrix.transpose_apply, mul_comm]
  intro k _
  have b : k ᵥ* D = difZ X p k := by
    rw [expand u]
    funext j
    rw [Finset.sum_apply]
    exact Finset.sum_congr (show Finset.univ = _ from rfl) fun i _ =>
      congrArg (k i * ·) (u.difZ_apply j (Pi.single i 1))
  rw [a, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, ← mulVec_mulVec,
    ← mulVec_mulVec, mulVec_transpose, b, dotProduct_mulVec _ D, b,
    dotProduct_mulVec k (G p), ← mulVec_transpose, s.eq, dotProduct_comm _ (difZ X p k)]
  ring

def spin (b : KV 3) (p : Space) := ktx 0 (cross3 b (space p))

theorem spin_reg (b : KV 3) : RegularZ fee (spin b) kTube :=
  have c := (reg_space.weaken fee0).linear (cross b)
  ⟨lift_ktx (.const _) c.lifts,
    fun _ h _ a i => (Arc.const _).ktx (c.hol _ h a i)⟩

theorem rescale {X : Space → Space} {G : Form} {p : Space}
    (s : (G p).IsSymm) (u : HolAt X p) (g : HolAt G p)
    (h : p ∈ kTube) (z : kZ p ≠ 0) :
    LieLaw X G p (kZ p ^ 2 • lieCov X (fun q => (kZ q ^ 2)⁻¹ • G q) p) := by
  let c q := (kZ q ^ 2)⁻¹
  have z2 := pow_ne_zero 2 z
  have a : HolAt c p :=
    ((((tightZ_kZ.regularZ fee0).hol _ h).at_disc mem_kBall).pow 2).inv z2
  intro k b
  rw [smul_mulVec, dotProduct_smul]
  change _ • (k ⬝ᵥ lieCov X (fun q => c q • G q) p *ᵥ k) = _
  rw [lie_cov _ u (a.smul g) k, a.difZ_smul g]
  · simp only [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, b,
      mul_zero, zero_add, c, smul_eq_mul]
    field_simp
  · rw [smul_mulVec, dotProduct_smul, b, smul_zero]
  · exact s.smul _

structure Gauge where
  σ : Speed
  g : K → LabTen
  Y : TField Space
  b : KV 3
  good (z) : z ∈ delta → Sensor.Good σ (g z)
  arc (θ x) : x ∈ kTube → Arc (fun z => g z θ x)
  regular : RegularZ fee (Function.uncurry Y) (univ ×ˢ kTube)
  vanish (θ x) : x ∈ kTube → kZ x = 0 → Y θ x = 0
  center (θ t) : space (Y θ (ktx t 0)) = 0
  varies (θ x) : x ∈ kTube →
    difZ (fun z => g z θ x) 0 1 =
      shift σ.ν (g 0) Y θ x + axle b (g 0) θ x

namespace Gauge
variable (r : Gauge)

def X (p : Space) := stamp r.σ.ν r.Y 0 p + spin r.b p
def G (z : K) := stamp r.σ.ν (r.g z) 0

theorem light (z) (hz : z ∈ delta) : Light strength (r.G z) :=
  Optic.light (r.good z hz) 0

theorem Y_reg : RegularZ fee (stamp r.σ.ν r.Y 0) kTube :=
  let ⟨_, _, h⟩ := r.good 0 zero_mem_delta
  regular_stamp r.regular (radiant h).rate 0

theorem reg : RegularZ fee r.X kTube := r.Y_reg.add (spin_reg _)

theorem law {p} (hp : p ∈ kTube) (w : kZ p ≠ 0) :
    LieLaw r.X (r.G 0) p (difZ (fun z => r.G z p) 0 1) := by
  let θ := 0 + p 0 • r.σ.ν
  have u := (r.Y_reg.hol _ hp).at_disc mem_kBall
  have s := (r.light 0 zero_mem_delta).sym p hp
  have g := ((r.light 0 zero_mem_delta).hol _ hp).at_disc mem_kBall
  have v := ((spin_reg r.b).hol _ hp).at_disc mem_kBall
  have y : LieLaw (stamp r.σ.ν r.Y 0) (r.G 0) p (shift r.σ.ν (r.g 0) r.Y θ p) := by
    simp only [shift, stamped₂, unstamp, θ, add_sub_cancel_right]
    exact rescale s u g hp w
  have a : HolAt (r.g 0 θ) p :=
    (((regular_metric (r.good 0 zero_mem_delta)).right
      (fun _ h => ⟨trivial, h⟩)).hol _ hp).at_disc mem_kBall
  have e : difZ (r.g 0 θ) p (spin r.b p) = difZ (r.G 0) p (spin r.b p) :=
    difZ_congr_line (Eventually.of_forall fun t => by simp [G, stamp, θ, spin])
  intro k h
  have b := lie_cov (G := r.g 0 θ) s v a k h
  rw [e] at b
  change k ⬝ᵥ (axle r.b (r.g 0) θ p) *ᵥ k =
    _ + 2 * (_ ⬝ᵥ r.G 0 p *ᵥ k) at b
  change _ ⬝ᵥ difZ (fun z => r.g z θ p) 0 1 *ᵥ k = _
  unfold X
  rw [r.varies θ p hp, add_mulVec, dotProduct_add, y k h, b]
  rw [g.difZ_dir_add, u.difZ_add v, add_mulVec, dotProduct_add, add_dotProduct]
  ring

/-! ### The infinitesimal error -/

def A (d : Dir) (z : K) : Face := (glass r.σ.ν (r.g z)).face d 0

variable (d : Dir) {z : K}

theorem fresh (h : z ∈ delta) : Fresh strength d (r.A d z) :=
  Optic.fresh (adjusted (r.good z h)).toClose _ _

def ξz (z : K) := ξ (r.A d z)
def locz (z : K) := loc (r.A d z)

theorem reg_ξ (h : z ∈ delta) :
    RegularZ fee (Function.uncurry (r.ξz d z)) sheet := by
  obtain ⟨_, _, c⟩ := r.good z h
  have w := (radiant c).broad
  have a := cool_ξ w (glass_cool c d) (fun θ =>
    (Optic.fresh (adjusted c.good).toClose d θ).toRound)
  exact (a.closed_regularZ w).right fun _ hm => hm.1

def coef : Face := fun x n => difZ (fun z => r.A d z x n) 0 1

def err : Face := fun x n =>
  -(r.coef d x n) + r.ξz d 0 x n ⬝ᵥ r.X (r.locz d 0 x n)

theorem arcA (h : x ∈ wide) (n : KS2) : Arc (fun z => r.A d z x n) :=
  arc_wide r.good (.const _) r.arc d 0 h _

theorem smooth_coef : Smooth (r.coef d) := by
  apply RegularZ.limit
  intro p
  let t := mon (max p 1)
  have t0 : t ≠ 0 := (mon_pos _).ne'
  have pt : Price (max p 1) t := by unfold t; zprice []
  have ht : t ∈ delta := mem_delta.mpr (pt.high (by price []))
  have s z hz := (r.fresh d (z := z) hz).smooth.reg
  refine ⟨_, (RegularZ.const t⁻¹).smul ((s t ht).sub (s 0 zero_mem_delta)), ?_⟩
  rw [kThick_prod]
  rintro ⟨x, n⟩ ⟨hx, -⟩
  let f z := r.A d z x n
  have a : Arc f := r.arcA d hx n
  have b z (hz : z ∈ delta) : Price 0 (f z) :=
    Cost.through (fun _ h => (r.fresh d hz).value (by price []) h) (s z hz) hx n
  have h := a.shift.price_shift (a.price_shift b) t ht
  change Price p (t⁻¹ • (f t - f 0) - difZ f 0 1)
  rw [← smul_shiftZ f, inv_smul_smul₀ t0,
    ← slopeZ_zero, ← smul_shiftZ (shiftZ f) t]
  exact (pt.smul h).mono (by price [])

theorem smooth : Smooth (r.err d) :=
  have f := r.fresh d zero_mem_delta
  have y := r.reg.comp f.smooth.reg_loc (fun _ h => loc_mem _ h.1 _) f.maps_loc
  (r.smooth_coef d).reg.neg.add ((r.reg_ξ d zero_mem_delta).bilinear y (dotProductBilin K K))

/-! ### Transport identity -/

theorem arc_slope (h : x ∈ band) (n : KS2) : Arc (fun z => slope (r.A d z) x n) := by
  let f z y := r.A d z y n
  have s z hz : Hol (f z) (disc fee x) := (r.fresh d hz).smooth.rad h n
  let v := mon fee
  have p : Price fee v := by unfold v; zprice []
  have a : Arc (fun z => difZ (f z) x v) :=
    arc_difZ (fun z hz => (s z hz).line p)
      fun u hu => r.arcA d ⟨x, h, show High fee (x + u • v - x) by
        rw [add_sub_cancel_left]; zprice [p, mem_delta.mp hu]⟩ n
  refine ((Arc.const v⁻¹).smul a).congr ?_
  intro z hz
  beta_reduce
  rw [((s z hz).at_disc mem_kBall).difZ_eq_smul, inv_smul_smul₀ (mon_pos _).ne']
  rfl

theorem arc_ξ (h : x ∈ inside) (n : KS2) : Arc (fun z => r.ξz d z x n) := by
  have w := open_closed h
  have k : Arc (fun z i => kRderiv i (r.A d z x) n) := fun i =>
    (WidthOp.get (kRderiv i) (B := K)).arc fee0
      (fun z hz => (r.fresh d hz).smooth.pol w _) (fun _ _ => r.arcA d (sub_wide w) _) _ mem_kBall
  simp only [ξz, ξ, normal_eq h.1.ne', KS2.grad]
  exact (Arc.const _).ktx ((((Arc.const _).mul (r.arc_slope d w n)).smul (.const _)).add
    ((Arc.const _).smul (arc_cross k (.const _))))

variable {u : Par}

theorem near_ok (e : u.ok) : NearZ u {v | v.ok} := by
  have a : NearZ u.1 {x | x < endpt} := mem_nhdsZ.mp (eventually_lt e.1.2)
  have b : NearZ u.1 {x | 0 < x} := by
    obtain ⟨p, h⟩ := mem_nhdsZ.mp (eventually_lt (neg_lt_zero.mpr e.1.1))
    exact ⟨p, fun x hx => neg_lt_zero.mp (h
      (show High p (-x - -u.1) by rw [show -x - -u.1 = -(x-u.1) by abel]; exact High.neg hx))⟩
  have c : NearZ u.2 {v | ExactPrice 0 v} :=
    ⟨0, fun v h => add_sub_cancel u.2 v ▸ e.2.add h⟩
  exact (b.inter a).prod c

theorem near_delta : NearZ 0 delta := ⟨0, delta_eq_disc.symm.subset⟩

abbrev Param := K × Par

def q (p : Param) := r.locz d p.1 p.2.1 p.2.dir
def C (p : Param) := r.ξz d p.1 p.2.1 p.2.dir
def M (p : Param) := r.G p.1 (r.q d p)
def k (p : Param) := raised (r.M d p) (r.C d p)

theorem chart_hol {f : K → K × KS2 → Space}
    (s : ∀ z ∈ delta, RegularZ fee (f z) sheet)
    (a : ∀ x ∈ inside, ∀ n, Arc (fun z => f z (x, n)))
    (e : u.ok) :
    HolAt (fun p : Param => f p.1 p.2.proj) (0, u) := by
  have i := near_delta.prod ((near_ok e).inter (show NearZ u (disc fee u) from ⟨_, .rfl⟩))
  refine Hol.atZ ?_ i
  exact hol_prod (fun z h =>
    (((s z h).hol u.proj ⟨open_closed e.1, trivial⟩).comp
      (Par.proj_hol (Par.cover e)) (Par.projects (Par.cover e))).mono inter_subset_right)
    (fun v h => (a _ h.1.1 v.dir).hol)

theorem q_hol (e : u.ok) : HolAt (r.q d) (0, u) :=
  without_expected_type chart_hol (fun _ h => (r.fresh d h).smooth.reg_loc)
    (fun _ h n => (r.arcA d (sub_wide (open_closed h)) n).ktx (.const _)) e

theorem C_hol (e : u.ok) : HolAt (r.C d) (0, u) :=
  without_expected_type chart_hol (fun _ h => r.reg_ξ d h) (fun _ h => r.arc_ξ d h) e

theorem G_hol {p} (hp : p ∈ kTube) : HolAt (Function.uncurry r.G) (0, p) := by
  refine Hol.atZ ?_ (near_delta.prod (show NearZ p (disc fee p) from ⟨_, .rfl⟩))
  have s z hz := (r.light z hz).hol p hp
  exact hol_prod s (fun _ h => (((throughSet_tube fee0).through _ hp).arc_of
    s (fun y hy => r.arc (0 + y 0 • r.σ.ν) y hy.2) _ h).hol)

abbrev valid := delta ×ˢ {u : Par | u.ok}

theorem q_mem {p} (h : p ∈ valid) : r.q d p ∈ kTube :=
  loc_mem _ (open_closed h.2.1) _

theorem M_hol (e : u.ok) : HolAt (r.M d) (0, u) :=
  (r.G_hol (r.q_mem d (p := (0, u)) ⟨zero_mem_delta, e⟩)).comp
    (x := (0, u)) (f := fun p : Param => (p.1, r.q d p)) (HolAt.id.fst.pair (r.q_hol d e))

theorem safe {p} (h : p ∈ valid) : Safe (r.M d p) :=
  (r.light _ h.1).safe _ (open_closed h.2.1) _

theorem lower {p} (h : p ∈ valid) : r.M d p *ᵥ r.k d p = r.C d p :=
  (r.safe d h).lower _

theorem null {p} (h : p ∈ valid) : r.C d p ⬝ᵥ r.k d p = 0 :=
  have x := open_closed h.2.1
  (defect h.2.1.1.ne').symm.trans ((adjusted (r.good _ h.1)).eikonal d _ _ _ x h.2.1.1.ne')

theorem valid_near (e : u.ok) : NearZ (0, u) valid := near_delta.prod (near_ok e)

theorem k_hol (e : u.ok) : HolAt (r.k d) (0, u) := by
  have i : HolAt (fun p => (r.M d p)⁻¹) (0, u) := by
    obtain ⟨l, h⟩ := r.M_hol d e
    refine Hol.atZ ?_ ((valid_near e).inter (show NearZ (0, u) (disc l (0, u)) from ⟨_, .rfl⟩))
    intro y a j
    have t z hz := (j (x := z) hz).1
    exact arc_inv (h a (fun _ hz => (j hz).2))
      (fun z hz => (r.light _ (t z hz).1).price (r.q_mem d (t z hz)))
      (r.safe d (t _ zero_mem_delta))
  exact i.bilinear (r.C_hol d e) (Matrix.mulVecBilin K K)

theorem differentiated (e : u.ok) (h : Param) :
    2 * (difZ (r.C d) (0, u) h ⬝ᵥ r.k d (0, u)) =
    r.k d (0, u) ⬝ᵥ (difZ (r.M d) (0, u) h) *ᵥ r.k d (0, u) := by
  have s : (0, u) ∈ valid := ⟨zero_mem_delta, e⟩
  have sym : (r.M d (0, u)).IsSymm := (r.light _ s.1).sym _ (r.q_mem d s)
  have i := mem_nhdsZ.mpr (valid_near e)
  have t := (r.k_hol d e).hasDifZ h
  have a := ((has_dot ((r.C_hol d e).hasDifZ h) t).congr
    (eventually_of_mem i fun _ => r.null d)).difZ

  have b : HasDifZ (fun p => r.M d p *ᵥ r.k d p) (0, u) h
      ((difZ (r.M d) (0, u) h) *ᵥ r.k d (0, u) + r.M d (0, u) *ᵥ difZ (r.k d) (0, u) h) :=
    ((r.M_hol d e).hasDifZ h).bilinear t (Matrix.mulVecBilin K K)
  have c := congrArg (r.k d (0, u) ⬝ᵥ ·)
    (b.congr (eventually_of_mem i fun _ => r.lower d)).difZ
  rw [(HasDifZ.const _).difZ] at a
  rw [dotProduct_comm, dotProduct_add, dotProduct_mulVec _ (r.M d (0, u)),
    ← mulVec_transpose, sym.eq, r.lower d s] at c
  linear_combination c - a

def assemble : K × KV 3 →ₗ[K] Space where
  toFun p := ktx p.1 p.2
  map_add' _ _ := ktx_add ..
  map_smul' _ _ := ktx_smul ..

theorem spatial {p} (e : p ∈ valid) (v : Par) :
    difZ (r.q d) p (0, v) = ktx
      (normal (r.A d p.1) p.2.1 p.2.dir ⬝ᵥ difZ Par.spatial p.2 v)
      (difZ Par.spatial p.2 v) := by
  have a := Par.spatial_der (Par.cover e.2) v
  have b := (Par.key (Par.cover e.2) (r.fresh d e.1).smooth v).pair (a.congr_value a.difZ.symm)
  refine ((b.linear assemble).congr_line (Eventually.of_forall fun t => ?_)).difZ
  simp only [q, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
  rfl

theorem conormal {p} (e : p ∈ valid) (v : Par) :
    r.C d p ⬝ᵥ difZ (r.q d) p (0, v) = 0 := by
  rw [r.spatial d e, C, ξz, ξ, ktx_dotProduct]
  ring

theorem vertical (e : u.ok) :
    difZ (r.q d) (0, u) (1, 0) = ktx (r.coef d u.1 u.dir) 0 := by
  have a := ((r.arcA d (sub_wide (open_closed e.1)) u.dir).hasDifZ zero_mem_delta 1).pair
    (HasDifZ.const u.spatial)
  refine ((a.linear assemble).congr_line (Eventually.of_forall fun t => ?_)).difZ
  simp only [q, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]
  rfl

theorem split (e : u.ok) (h : Par) :
    difZ (r.q d) (0, u) (1, h) =
      ktx (r.coef d u.1 u.dir) 0 + difZ (r.q d) (0, u) (0, h) := by
  rw [← r.vertical d e, ← (r.q_hol d e).difZ_dir_add]
  simp

def defect (h : Par) (p : Param) :=
  difZ (r.q d) p (1, h) + r.X (r.q d p)

theorem error (e : u.ok) (h : Par) :
    r.C d (0, u) ⬝ᵥ r.defect d h (0, u) = r.err d u.1 u.dir := by
  rw [defect, r.split d e, dotProduct_add, dotProduct_add,
    r.conormal d (p := (0, u)) ⟨zero_mem_delta, e⟩, C, ξz, ξ, ktx_dotProduct,
    dotProduct_zero, add_zero, add_zero, neg_one_mul]
  rfl

theorem pure_time {q : Space} {v : KV 3} (h : ksp q = 0) :
    q = ktx (-(ktx (-1) v ⬝ᵥ q)) 0 := by
  conv => lhs; rw [← ktx_ksp q]
  conv => rhs; rw [← ktx_ksp q, ktx_dotProduct]
  simp [h]

theorem chooseH (e : u.ok) :
    ∃ h, r.defect d h (0, u) = ktx (-(r.err d u.1 u.dir)) 0 := by
  obtain ⟨h, l⟩ := Par.onto (Par.cover e) (-(ksp (r.X (r.q d (0, u)))))
  refine ⟨h, ?_⟩
  rw [← r.error d e h, C, ξz, ξ]
  apply pure_time
  rw [defect, r.split d e, r.spatial d (p := (0, u)) ⟨zero_mem_delta, e⟩,
    ksp_add, ksp_add, ksp_ktx, ksp_ktx]
  simp [l]

theorem chooseV (e : u.ok) :
    ∃ v, difZ (r.q d) (0, u) (0, v) = r.k d (0, u) ∧
      difZ Par.spatial u v = ksp (r.k d (0, u)) := by
  obtain ⟨v, l⟩ := Par.onto (Par.cover e) (ksp (r.k d (0, u)))
  refine ⟨v, ?_, l⟩
  have a : (0, u) ∈ valid := ⟨zero_mem_delta, e⟩
  have n := r.null d a
  rw [C, ξz, ξ, ← ktx_ksp (r.k d (0, u)), ktx_dotProduct, ← l,
    neg_one_mul, neg_add_eq_zero] at n
  rw [r.spatial d a, ← n]
  exact l.symm ▸ ktx_ksp _

theorem hess (e : u.ok) (h v : Par) :
    difZ (r.C d) (0, u) (1, h) ⬝ᵥ difZ (r.q d) (0, u) (0, v) +
      r.C d (0, u) ⬝ᵥ difZ (fun p => difZ (r.q d) p (1, h)) (0, u) (0, v) = 0 := by
  have g := r.q_hol d e
  have a := ((has_dot ((r.C_hol d e).hasDifZ (1, h))
    ((g.holAt_difZ_const (0, v)).hasDifZ _)).congr
      (eventually_of_mem (mem_nhdsZ.mpr (valid_near e))
        fun _ b => r.conormal d b v)).difZ
  rw [(HasDifZ.const _).difZ, g.difZ_comm] at a
  exact a.symm

theorem no_time (e : u.ok) (v : Param) (t : K) :
    difZ (r.C d) (0, u) v ⬝ᵥ ktx t 0 = 0 := by
  have a := (((r.C_hol d e).hasDifZ v).apply 0).difZ
  change difZ (fun _ => -1 : Param → K) _ _ = _ at a
  rw [(HasDifZ.const _).difZ] at a
  rw [← ktx_ksp (difZ (r.C d) _ _), ktx_dotProduct, ← a]
  simp

/-- Differentiate the scalar error, expressed as a displacement
against conormal (using an arbitrary variation vector h). Pick v
whose pushforward is the null velocity. -/
theorem tangential (e : u.ok) {h : Par}
    (hh : r.defect d h (0, u) = ktx (-(r.err d u.1 u.dir)) 0) :
    normal (r.err d) u.1 u.dir ⬝ᵥ ksp (r.k d (0, u)) =
      r.C d (0, u) ⬝ᵥ difZ r.X (r.q d (0, u)) (r.k d (0, u)) -
        difZ (r.C d) (0, u) (1, h) ⬝ᵥ r.k d (0, u) := by
  obtain ⟨v, a, b⟩ := r.chooseV d e
  have g := r.q_hol d e
  have s : (0, u) ∈ valid := ⟨zero_mem_delta, e⟩
  have w := (g.hasDifZ (0, v)).comp ((r.reg.hol _ (r.q_mem d s)).at_disc mem_kBall)
  have z : HasDifZ (r.defect d h) (0, u) (0, v) _ :=
    ((g.holAt_difZ_const (1, h)).hasDifZ _).add w
  have l := has_dot ((r.C_hol d e).hasDifZ _) z
  rw [hh, r.no_time d e, zero_add] at l
  have i := l.congr_line (y := u) (w := v)
    (g := fun u => r.C d (0, u) ⬝ᵥ r.defect d h (0, u)) (Eventually.of_forall fun _ => by simp)
  have j := (i.congr (g := Par.time (r.err d))
    (eventually_of_mem (mem_nhdsZ.mpr (near_ok e)) fun _ h' => r.error d h' h)).difZ
  rw [(Par.key (Par.cover e) (r.smooth d) v).difZ, b, dotProduct_add] at j
  rw [j, ← a]
  linear_combination r.hess d e h v

theorem pair_dif {z t : K} {p v : Space} {F : K × Space → Mat}
    (s : HolAt F (z, p)) :
    difZ F (z, p) (t, v) = difZ (fun y => F (y, p)) z t + difZ (fun y => F (z, y)) p v := by
  have w := s.difZ_dir_add (t, 0) (0, v)
  rw [Prod.mk_add_mk, add_zero, zero_add] at w
  refine w.trans (congrArg₂ (· + ·) (difZ_congr_line ?_) (difZ_congr_line ?_))
  all_goals exact Eventually.of_forall fun _ => by simp

/-- Chain rule corresponding to the two terms in the Lie derivative. -/
theorem chain (e : u.ok) (h : Par) :
    difZ (r.M d) (0, u) (1, h) =
      difZ (fun z => r.G z (r.q d (0, u))) 0 1 +
        difZ (r.G 0) (r.q d (0, u)) (difZ (r.q d) (0, u) (1, h)) := by
  have s : (0, u) ∈ valid := ⟨zero_mem_delta, e⟩
  have g := r.G_hol (r.q_mem d s)
  have a : HasDifZ (fun p : Param => p) (0, u) (1, h) (1, h) := .id
  have t := a.fst.pair ((r.q_hol d e).hasDifZ (1, h))
  exact (t.comp (g := Function.uncurry r.G) g).difZ.trans (pair_dif g)

theorem interior (e : u.ok) : kZ (r.q d (0, u)) ≠ 0 := by
  rw [kZ, q, locz, space_loc, factor (open_closed e.1), scale, add_sub_cancel_left]
  have x := open_closed e.1
  exact (K.cos_pi_div_two.symm.trans_lt (K.strictAntiOn_cos ⟨x.1, (lt_pi x).le⟩
    K.pi_div_two_mem_Icc e.1.2)).ne'

theorem transport (e : u.ok) :
    let p := r.q d (0, u)
    let v := r.k d (0, u)
    2 * (normal (r.err d) u.1 u.dir ⬝ᵥ ksp v) =
      -(v ⬝ᵥ (difZ (r.G 0) p (ktx (-(r.err d u.1 u.dir)) 0)) *ᵥ v) := by
  obtain ⟨h, hh⟩ := r.chooseH d e
  intro p v
  have s : (0, u) ∈ valid := ⟨zero_mem_delta, e⟩
  have m := r.q_mem d s
  have low : r.G 0 p *ᵥ v = r.C d (0, u) := r.lower d s
  have b := r.law m (r.interior d e) v (by rw [low, dotProduct_comm]; exact r.null d s)
  rw [low, dotProduct_comm _ (r.C d _)] at b
  have g := ((r.light 0 zero_mem_delta).hol p m).at_disc mem_kBall
  have a := r.differentiated d e (1, h)
  rw [r.chain d e, add_mulVec, dotProduct_add, b] at a
  rw [r.tangential d e hh, ← hh, defect, g.difZ_dir_add, add_mulVec, dotProduct_add]
  linear_combination - a

/-! ### Normalization at the two ends -/

def spinCut (b : KV 3) (f : KS2 → K) (n : KS2) :=
  KS2.grad f n ⬝ᵥ cross3 b n.val

theorem spin_has (b : KV 3) {f : KS2 → K} (s : Hol f (kBall fee n)) :
    HasDifZ (fun u => f (KSph.toSph u)) n.val (cross3 b n.val) (spinCut b f n) := by
  rw [spinCut, KS2.grad, cross_dot, dotProduct_comm]
  exact hasDifZ_pull_ks2 s _

theorem spin_sum (b : KV 3) {f : KS2 → K} (s : Hol f (kBall fee n)) :
    spinCut b f n = ∑ i, b i • kRderiv i f n := by
  have a i : kRderiv i f n = spinCut (Pi.single i 1) f n :=
    (spin_has (Pi.single i 1) s).difZ
  have e c : spinCut c f n = c ⬝ᵥ cross3 n.val (KS2.grad f n) := by
    rw [spinCut, dotProduct_comm, cross_dot]
  simp only [a, e, single_dotProduct, one_mul, smul_eq_mul]
  rfl

theorem spin_mean (b : KV 3) {f : KS2 → K} (s : RegularZ fee f univ) :
    integralZ kProb2 (spinCut b f) = 0 := by
  rw [show spinCut b f = _ from funext (fun n => spin_sum b (s.hol n trivial))]
  rw [integralZ_sum _ _ (fun i n => b i • kRderiv i f n)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integralZ_smul, kProb_integral (s.op _ fee0).liftsOn,
    kArea2_kRderiv i s.smoothZ, smul_zero, smul_zero]

theorem wall (n : KS2) :
    r.err d endpt n = -r.coef d endpt n + spinCut r.b (r.A d 0 endpt) n := by
  let q := r.locz d 0 endpt n
  have h : q ∈ kTube := loc_mem _ finish n
  have w : kZ q = 0 := by
    simp [q, kZ, locz, space_loc, factor finish, scale, endpt]
  have e : r.X q = ktx 0 (cross3 r.b n.val) := by
    rw [X, stamp, r.vanish _ q h w, zero_add, spin]
    simp [q, locz, space_loc, disk]
  rw [err, e, ξz, ξ, ktx_dotProduct, normal_eq (half_pos K.pi_pos).ne', radius_end, inv_one,
    one_smul, add_dotProduct, smul_dotProduct,
    dotProduct_comm n.val, cross_dot, cross_self]
  simp [spinCut]

theorem mean_zero : mean (r.err .plus) = 0 := by
  let f z := r.A .plus z endpt
  have s z hz : RegularZ fee (f z) univ :=
    (r.fresh .plus hz).smooth.angular finish
  have e z (hz : z ∈ delta) : integralZ kProb2 (f z) = endpt := by
    have a := adjusted (r.good z hz)
    rw [show f z = _ from funext (a.plus 0)]
    exact a.mean
  have i := hasDifZ_integralZ_arc (μ := kProb2) (f := f) 1
    (fun _ _ => r.arcA .plus (sub_wide finish) _)
    (fun z hz => ((s z hz).liftsOn.mono (subset_univ _)).integrableZ) zero_mem_delta
  have v : 0 = integralZ kProb2 (r.coef .plus endpt) := by
    have h := (i.congr (eventually_of_mem (mem_nhdsZ.mpr near_delta)
      (show ∀ z ∈ delta, _ from e))).difZ
    rw [(HasDifZ.const _).difZ] at h
    exact h
  rw [mean, funext (r.wall .plus), integralZ_add, integralZ_neg, ← v,
    spin_mean r.b (s _ zero_mem_delta), neg_zero, add_zero]

def V (z : K) := (glass r.σ.ν (r.g z)).vertex

def origin :=
  -(difZ r.V 0 1) - r.X (ktx (r.V 0) 0) 0

theorem start (n : KS2) : r.err d 0 n = r.origin := by
  have a z hz : r.A d z 0 n = r.V z :=
    (adjusted (r.good z hz)).start d 0 n
  have c : r.coef d 0 n = difZ r.V 0 1 :=
    difZ_congr (eventually_of_mem (mem_nhdsZ.mpr near_delta) a) _
  have x : ksp (r.X (ktx (r.V 0) 0)) = 0 := by
    rw [X, stamp, spin, ksp_add, ksp_ktx]
    change _ + cross3 _ (ksp _) = _
    rw [ksp_ktx, as_cross, map_zero, add_zero]
    exact r.center _ _
  rw [err, c, locz, loc, a _ zero_mem_delta, disk, radius_zero, zero_smul,
    ξz, ξ, ← ktx_ksp (r.X _), ktx_dotProduct, x, dotProduct_zero, add_zero, neg_one_mul]
  rw [origin, sub_eq_add_neg]

/-! ### Bootstrap the error -/

theorem time_price {g : Form} (h : Light strength g)
    {w : ℝ} {v : K} (pv : Price w v) (B : Face) (hx : x ∈ band) (n : KS2) :
    Price (strength+w-fee) (difZ g (loc B x n) (ktx v 0)) := by
  have a := ((h.hol _ (loc_mem B hx n)).at_disc mem_kBall).hasDifZ (ktx v 0)
  have z : HasDifZ (fun t => g (ktx t (disk x n))) (B x n) v _ :=
    a.congr_line (Eventually.of_forall fun t => by simp only [loc, ← ktx_smul, smul_zero,
      ← ktx_add, add_zero, smul_eq_mul])
  have e := (z.sub (HasDifZ.const (vacuum x))).difZ
  rw [sub_zero] at e
  rw [← e]
  exact (h.column hx n _).price_difZ_disc
    (fun t _ => h.small_at (fun _ _ => t) hx n) mem_kBall pv

theorem improve {w : ℝ} (h : Cost w (r.err d))
    (hx : x ∈ inside) (n : KS2) :
    Price (w+1) (slope (r.err d) x n) := by
  have y := open_closed hx
  let A' := r.A d 0
  let v := velocity (r.G 0) A' x n
  have l := r.light 0 zero_mem_delta
  have f := r.fresh d zero_mem_delta
  have tr := r.transport d (u := (x, n.val)) ⟨hx, n.exactPrice_val⟩
  simp only [k, M, q, C, Par.dir, KSph.toSph_val_self] at tr
  have a : Price (w+1) (2 * (normal (r.err d) x n ⬝ᵥ ksp v)) := by
    have p := time_price l (h _ y n).neg A' y n
    have m := l.velocity_cost f y n
    change 2 * (normal (r.err d) x n ⬝ᵥ ksp v) = _ at tr
    rw [tr]
    exact ((m.kdot (p.mulVec m)).neg.mono (by price []))
  have round : Round (r.err d) :=
    ⟨r.smooth d, fun i j => by rw [r.start, r.start]⟩
  have b : Price (w+1) (normal (r.err d) x n ⬝ᵥ ksp (ray d x n)) := by
    rw [← sub_sub_cancel v (ray d x n), ksp_sub, dotProduct_sub]
    refine Price.sub (by zprice [a])
      (((h.normal round y n).kdot (l.velocity_diff f y n).ksp).mono (by price []))
  rw [ray, ksp_ktx, dotProduct_smul, normal_dot, smul_eq_mul] at b
  have e : ExactPrice 0 d.val := by cases d <;> simp only [Dir.val] <;> zprice []
  zprice [b, e, exact_scale y]

theorem error_zero (hx : x ∈ band) (n : KS2) : r.err d x n = 0 := by
  have c : CompactZ sheet := (KModel.compactZ_Icc ..).prod (compactZ_ksph 2)
  have base i : ∃ w, Cost w (r.err i) :=
    let ⟨_, p⟩ := (c.image (r.smooth i).reg.liftsOn).exists_price
    ⟨_, fun y h m => p _ ⟨(y, m), ⟨h, trivial⟩, rfl⟩⟩
  obtain ⟨a, ha⟩ := base .plus
  obtain ⟨b, hb⟩ := base .minus
  have s (j : ℕ) (i : Dir) : Cost (min a b + j) (r.err i) := by
    induction j generalizing i with
    | zero =>
      cases i
      · exact fun _ h _ => (ha _ h _).mono (by simp)
      · exact fun _ h _ => (hb _ h _).mono (by simp)
    | succ j ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact pair_cost r.smooth r.start (.inr (by rw [r.mean_zero]; exact .zero))
        (fun i _ h => r.improve i (ih i) h) i
  apply zero_of_price
  intro w
  obtain ⟨j, l⟩ := exists_nat_gt (w-min a b)
  exact (s j d x hx n).mono (by price [l])

theorem gauge (n : KS2) :
    difZ (fun z => sensor r.σ.ν (r.g z) n) 0 1 =
      spinCut r.b (sensor r.σ.ν (r.g 0)) n := by
  let c := (mon (s 600))⁻¹
  let f i z := r.A i z endpt
  let S z m := (f .plus z m - f .minus z m - K.pi) * c
  have e z (hz : z ∈ delta) : sensor r.σ.ν (r.g z) = S z := by
    have h := (adjusted (r.good z hz)).toClose
    funext m
    rw [sensor, cut h _ 0, cut h _ 0, div_eq_mul_inv, delay, delay, add_zero, ← sub_sub]
    rfl
  have u i : HasDifZ (fun z => f i z n) 0 1 (spinCut r.b (f i 0) n) :=
    ((r.arcA i (sub_wide finish) n).hasDifZ zero_mem_delta 1).congr_value
      (neg_add_eq_zero.mp ((r.wall i n).symm.trans (r.error_zero i finish n)))
  have t i : Hol (f i 0) (kBall fee n) :=
    (r.fresh i zero_mem_delta).smooth.pol finish n
  have v i := spin_has r.b (t i)
  rw [difZ_congr (g := fun z => S z n)
    (eventually_of_mem (mem_nhdsZ.mpr near_delta) fun z h => congrFun (e z h) n),
    e 0 zero_mem_delta]
  refine ((((u .plus).sub (u .minus)).sub (.const _)).mul (.const _)).difZ.trans ?_
  have w : Hol (S 0) (kBall fee n) := (((t _).sub (t _)).sub (.const _)).mul (.const _)
  rw [← (spin_has r.b w).difZ]
  simpa using ((((v .plus).sub (v .minus)).sub (.const K.pi)).mul (.const c)).difZ.symm

end Gauge

/-! ## Assembly -/

theorem sensorTheory : SensorTheory where
  adjusted := adjusted
  nice := nice
  mended := mended
  orb := orb
  lip := lip
  joint := joint
  arc_cut := arc_cut
  arc_face h v a d θ _ _ hx := arc_wide h v a d θ (tube_sub hx) _
  gauge {σ g} Y b h a w e i t n := Gauge.gauge ⟨σ, g, Y, b, h, a, w, e, i, t⟩ n

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Optic.sensorTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Optic
