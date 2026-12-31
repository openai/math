module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Exterior.FarExterior
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCritter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref.Tools
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Fold
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.OneWay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRFoldAPI

/-!
# Preparing the reference construction

`Station` records the features of the local model we use in [V] Q5
and at the starting cut of Q4. This file also develops a radial inverse
(`Station.point`), a clock (`Station.μ`) and joining estimates (`Passage.port`).
Always use exterior station coordinates `(t, spatial)`, even when
extending the overlap back to station inner radius .45.

The two main phases of the construction are separated by `Passage`,
a double null (DN) exterior equipped with a local join to the station.
See `Entry`, `Regauge` and `API` for its construction, and `Box` and `Data`
for its use in building a reference datum and middle piece.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref

set_option autoImplicit false
open scoped Accelerate
open SmoothStep

open scoped Est Price

open Set Filter Topology Cyl

/-- Local input. The regularity thresholds serve different purposes:
`J` for the launch data and its high-regularity collar, the fixed orders for the
construction of the middle piece and end.
`f` is the radial certificate function; `c` is its speed constant, unrelated
to the model scaling rate `m.c`. -/
structure Station where
  m : Model
  J : ℕ
  high : 2010000 ≤ J
  dss : DSS m (J + 10)
  null : IsHorizon 200500 .outer (m.g .outer) univ m.H
  growth : HorGrowth .outer (m.g .outer) m.H m.c
  f : X 4 → ℝ
  c : ℝ
  cert : Cert 200000 .outer (m.g .outer) univ m.H f c

/-- Pointwise conditions for the map from DN to station coordinates near the joining cut.
Metric agreement required on the pre side (through the horizon) of the station target. -/
structure JoinAt (S : Station) (h : GField) (t : ℝ) (join : X 4 → X 4) (x : X 4) :
    Prop where
  reg : CAt 4000 join x
  horizon : ret x = -1 → gap S.m.H (join x) = 0
  time : ret x = -1 → join x 0 = t + 1 - uncY x
  agree : 0 ≤ gap S.m.H (join x) → Opt.phys h x = pullMetric join (S.m.phys .outer) x

/-- A DN exterior, matching near a cut. Also, a path unbranding
the angles: `beta (0,·)` sends each angle n to the angular label
at the DN cut corresponding to actual angle n on the station cut;
`beta (1,·)` is identity. Only need local isomorphisms along the path. -/
structure Passage extends Station, AnglePath where
  e : Exterior
  ready : e.Ready
  tCut : ℝ
  join : X 4 → X 4
  joins {n} : len n = 1 → ∀ᶠ x in 𝓝 (cut n), JoinAt toStation e.h tCut join x
  beta_zero {n} : len n = 1 → Opt.dir (join (cut (beta (0, n)))) = n

/-! ## Station calculus -/

section Calculus

variable {k : ℕ∞} {x : X 4}
variable {a b t : ℝ}

lemma ret_eq (x : X 4) : ret x = -rad x := rfl

lemma ret_neg (hx : 0 < rad x) : ret x < 0 := neg_neg_of_pos hx

attribute [scoped est] rad_cAt

@[scoped est] lemma rad_moves (hx : 0 < rad x) (v : X 4) :
    Moves rad x v (rad x) (Opt.dir x ⬝ᵥ X.tail v) :=
  ⟨(rad_cAt hx).diff1, rfl, fderiv_rad hx v⟩

lemma dir_unit (hx : 0 < rad x) : len (Opt.dir x) = 1 := Opt.len_dir (ret_neg hx)

lemma rad_dir (x : X 4) : rad x • Opt.dir x = X.tail x :=
  len_smul_ang _

@[scoped est] lemma dir_C (hx : 0 < rad x) : CAt k Opt.dir x :=
  Opt.contDiffAt_dir (ret_neg hx)

/-- Rectangular point with given time, radius, direction. -/
def pt (t R : ℝ) (n : X 3) : X 4 := X.cons t (R • n)

variable {R : ℝ} {n : X 3}

@[simp] lemma pt_time : pt t R n 0 = t := X.cons_zero ..

lemma tail_pt : X.tail (pt t R n) = R • n := X.tail_cons ..

lemma rad_pt (hR : 0 ≤ R) (hn : len n = 1) : rad (pt t R n) = R := by
  rw [rad, tail_pt, len_smul, abs_of_nonneg hR, hn, mul_one]

lemma dir_pt (hR : 0 < R) (hn : len n = 1) : Opt.dir (pt t R n) = n := by
  rw [Opt.dir, tail_pt, ang_smul hR, ang_of_mem hn]

lemma pt_self (x : X 4) : pt (x 0) (rad x) (Opt.dir x) = x := by
  rw [pt, rad_dir, X.cons_tail]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable {f g : E → ℝ} {b : E → X 3} {x v : E}

@[scoped est] lemma pt_C (hf : CAt k f x) (hg : CAt k g x) (hb : CAt k b x) :
    CAt k (fun y => pt (f y) (g y) (b y)) x := by
  unfold pt; est

@[scoped est] lemma pt_moves {u w : ℝ} {d : X 3}
    (hf : Moves f x v t u) (hg : Moves g x v R w) (hb : Moves b x v n d) :
    Moves (fun y => pt (f y) (g y) (b y)) x v (pt t R n) (X.cons u (R • d + w • n)) :=
  hf.cons (hg.smul hb)

end

/-! ### Scalar roots -/

/-- A smooth solution germ capturing every root (above `a`) in the slice at `x`. -/
structure Finds (k : ℕ∞) (F : E × ℝ → ℝ) (a : ℝ) (f : E → ℝ) (x : E) : Prop where
  reg : CAt k f x
  solves : ∀ᶠ y in 𝓝 x, a < f y ∧ F (y, f y) = 0
  captures : ∀ t, a ≤ t → F (x, t) = 0 → ∀ᶠ z in 𝓝 (x, t), F z = 0 → f z.1 = z.2

/-- If all roots are strict upcrossings, the first root is the only one
and tracks the root-germ. Used both for station coordinates and middle-piece graphs. -/
lemma finds_firstZero [CompleteSpace E] {F : E × ℝ → ℝ} {x : E}
    (hk : 1 ≤ k) (hab : a ≤ b) (ha : F (x, a) < 0) (hb : 0 ≤ F (x, b))
    (hd : ∀ t, CAt k F (x, t))
    (hp : ∀ t, a < t → F (x, t) = 0 → 0 < fderiv ℝ F (x, t) (0, 1)) :
    Finds k F a (fun y => firstZero a (fun t => F (y, t))) x := by
  have df (s : ℝ) : HasDerivAt (fun t => F (x, t)) (fderiv ℝ F (x, s) (0, 1)) s :=
    (((Moves.const s 1 x).pair (Moves.id s 1)).trans (Moves.of_diff ((hd s).diff hk))).to_deriv
  obtain ⟨t, -, h⟩ := exists_firstZero_ivt hab
    (fun z _ => (df z).continuousAt.continuousWithinAt) ha hb
  obtain ⟨hg, hr, huz⟩ := h.stable_graph (f := fun y s => F (y, s)) continuousAt_const
    (fun s _ => (hd s).continuousAt)
    (by exact_mod_cast (zero_lt_one.trans_le hk).ne') (hd t) (hp t h.lt h.zero).ne'
  refine ⟨hr, huz.mono (fun _ h => ⟨h.lt, h.zero⟩), fun s hs e => ?_⟩
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact (h.first s ⟨hs, hst⟩ e).elim
  · exact hg
  · exact (e.not_gt (OneWay.deriv_up hts (fun r _ => df r)
      (fun r hr => hp r (h.lt.trans_le hr.1)) h.zero.ge)).elim

/-- Make a local assertion uniform when one variable runs over a compact
set; the guard `A` (closed) can vary with both variables. -/
lemma uniform_guard {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {s : Set F} {A B : E → F → Prop} {x : E} (hs : IsCompact s)
    (ha : IsClosed {p : E × F | A p.1 p.2})
    (hb : ∀ y ∈ s, A x y → ∀ᶠ p in 𝓝 (x, y), B p.1 p.2) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ s, A z y → B z y := by
  apply hs.eventually_forall_of_forall_eventually
  intro y hy
  by_cases h : A x y
  · exact (hb y hy h).mono (fun _ h _ => h)
  · have he : (x, y) ∈ {p : E × F | A p.1 p.2}ᶜ := h
    exact (ha.isOpen_compl.eventually_mem he).mono (fun _ hn ha => (hn ha).elim)

end Calculus

/-!
## Station radial/time coordinates on an extended cylinder

Extend the station metric and defining function q in exterior
coordinates across the overlap via the inner chart.
Invert q on the pre side. Retain margin for both clocks.
-/

namespace Station
open scoped EO

variable (S : Station) {x : X 4} {k : ℕ∞}

lemma phys_good : Good (S.J + 10) S.m.phys :=
  S.dss.good.phys (S.dss.scale.of_le le_top)

/-- Extended metric (physical). -/
def G (x : X 4) : Mat 4 :=
  if rad x ≤ 1 then S.m.phys .outer x
  else pullMetric (cross .outer) (S.m.phys .inner) x

lemma G_outer (hx : rad x ≤ 1) : S.G x = S.m.phys .outer x := ite_eq_left hx

lemma G_inner (hx : 0.5 ≤ rad x) :
    S.G x = pullMetric (cross .outer) (S.m.phys .inner) x := by
  unfold G
  split
  · exact S.phys_good.agree_side .outer (over_mem.mpr ⟨hx, ‹_›⟩)
  · rfl

lemma G_near (hx : rad x < 1) : S.G =ᶠ[𝓝 x] S.m.phys .outer :=
  (continuous_rad.continuousAt.eventually (gt_mem_nhds hx)).mono (fun _ h => S.G_outer h.le)

lemma G_inner_near (hx : 0.5 < rad x) :
    S.G =ᶠ[𝓝 x] pullMetric (cross .outer) (S.m.phys .inner) :=
  (continuous_rad.continuousAt.eventually (lt_mem_nhds hx)).mono (fun _ h => S.G_inner h.le)

private lemma in_cross (hx : rad x ∈ Icc 0.5 1.05) :
    rad (cross .outer x) ∈ Icc 0.45 1 := by
  rw [rad_cross (by price)]
  price

private lemma G_cross (hx : rad x ∈ Icc 0.5 1.05) :
    GoodAt (S.J + 10) (pullMetric (cross .outer) (S.m.phys .inner)) x ∧
      SwitchTime S.G .outer x := by
  have h := in_cross hx
  unfold SwitchTime
  rw [S.G_inner hx.1]
  exact (S.phys_good.both _ h.2 h.1).pull (s := .outer) (by price)
    (S.phys_good.good .inner _ h.2)

lemma G_good (hx : rad x ≤ 1.05) : GoodAt (S.J + 10) S.G x := by
  by_cases h : rad x < 1
  · exact (S.phys_good.good .outer _ h.le).congr (S.G_near h)
  · exact (S.G_cross (by price)).1.congr (S.G_inner_near (by price))

lemma G_vac (hx : rad x ≤ 1.05) (hg : 0 ≤ gap S.m.H x) : ric S.G x = 0 := by
  by_cases h : rad x < 1
  · exact vac_congr (S.G_near h) (S.dss.vacuum .outer _ h.le (fun _ => hg))
  have hc := (in_cross (x := x) (by price)).2
  exact vac_congr (S.G_inner_near (by price)) <|
    vac_pull ((S.phys_good.good .inner _ hc).of_le (by enat_omega)).metricAt
      (cross_cAt (by price)) (cross_det (by price))
      (S.dss.vacuum .inner _ hc (fun e => by cases e))

/-- Where the second clock is temporal. Gain a margin on one fundamental domain. -/
lemma margin :
    ∃ a ∈ Ioo (0.49 : ℝ) 0.5,
      ∀ x ∈ slab (Icc 0 S.m.L), a ≤ rad x → SwitchTime S.G .outer x := by
  refine ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (by price))).and
    (Eventually.filter_mono nhdsWithin_le_nhds ?_)).exists
  apply uniform_guard (A := fun a x => a ≤ rad x) (slab_compact isCompact_Icc)
    (isClosed_le continuous_fst (continuous_rad.comp continuous_snd))
  intro x hx ha
  have hr : rad x ≤ 1 := hx.1
  have hg := (S.G_good (x := x) (by price)).smooth.continuousAt
  have hc := jac_reg (k := 0) (cross_cAt (s := .outer) (x := x) (by price))
  have hd := (S.G_cross (x := x) (by price)).2
  exact continuousAt_snd.eventually
    ((hg.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (continuousAt_pi.mp hc.continuousAt 0))).eventually (IsTime.eventually hd))

/-- Lower bound in the both-clocks margin, in outer spatial radius. -/
def lo : ℝ := S.margin.choose

lemma lo_bounds : S.lo ∈ Ioo 0.49 0.5 := S.margin.choose_spec.1

private lemma G_future (hx : rad x ≤ 1) (v : X 4) :
    Future (S.G x) dtCov v ↔ Future (S.m.g .outer x) dtCov v :=
  S.G_outer hx ▸ future_smul (Real.exp_pos _)

lemma G_speed (hx : rad x ∈ Icc S.lo 1.05) {v : X 4}
    (hv : Future (S.G x) dtCov v) (hn : v ≠ 0) :
    v 0 < -fderiv ℝ rad x v := by
  have hp : 0 < rad x := by price [S.lo_bounds]
  suffices ∃ y, X.tail y = X.tail x ∧ SwitchTime S.G .outer y ∧ Future (S.G y) dtCov v by
    obtain ⟨y, hy, sw, hv⟩ := this
    have hr : rad y = rad x := congrArg len hy
    have hp' := hr.symm ▸ hp
    have h := sw.speed hp' (S.G_good (hr.trans_le hx.2)).temporal hv hn
    simpa only [fderiv_r hp', Side.sign, neg_one_mul, fderiv_rad hp', fderiv_rad hp, hy] using h
  by_cases hr : rad x ≤ 1
  · obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ico S.dss.pos (x 0) 0).exists
    let y := echo .inner (m * S.m.L) x
    have ry : rad y = rad x := rad_echo ..
    have hy : y ∈ slab (Icc 0 S.m.L) := by
      refine ⟨ry.trans_le hr, ?_⟩
      simpa only [y, echo_time, Side.sign, neg_one_mul, sub_neg_eq_add,
        zsmul_eq_mul, zero_add] using Ico_subset_Icc_self hm
    refine ⟨y, echo_tail .., S.margin.choose_spec.2 y hy (ry.symm ▸ hx.1), ?_⟩
    rwa [S.G_future hy.1, ((S.dss.periodic .outer).int_mul m).echo, ← S.G_future hr]
  · exact ⟨x, rfl, (S.G_cross (by price)).2, hv⟩

/-! ### Defining function -/

/-- The certified radial coordinate, vanishing at the horizon. -/
def q (x : X 4) : ℝ :=
  (if rad x ≤ 1 then S.f x else rad x) - 0.25

lemma q_cert (hx : rad x ≤ 1) : S.q x = S.f x - 0.25 := by rw [q, ite_eq_left hx]

lemma q_rim (hx : 0.49 ≤ rad x) : S.q x = rad x - 0.25 := by
  unfold q
  split
  · rw [S.cert.rim x trivial (tube_mem.mpr ‹_›) hx]
  · rfl

lemma q_near (hx : rad x < 1) : S.q =ᶠ[𝓝 x] fun y => S.f y - 0.25 :=
  (continuous_rad.continuousAt.eventually (gt_mem_nhds hx)).mono (fun _ h => S.q_cert h.le)

lemma q_rim_near (hx : 0.49 < rad x) : S.q =ᶠ[𝓝 x] fun y => rad y - 0.25 :=
  (continuous_rad.continuousAt.eventually (lt_mem_nhds hx)).mono (fun _ h => S.q_rim h.le)

@[scoped est] lemma q_C (x : X 4) : CAt 200000 S.q x := by
  by_cases h : rad x < 1
  · have hf := S.cert.reg _ trivial h.le
    exact (hf.sub contDiffAt_const).congr_of_eventuallyEq (S.q_near h)
  · exact ((rad_cAt (by price)).sub contDiffAt_const).congr_of_eventuallyEq (S.q_rim_near (by price))

lemma H_bounds (x : X 4) : S.m.H x ∈ Ioo 0.24 0.26 := S.null.range _ trivial

lemma q_zero : S.q x = 0 ↔ gap S.m.H x = 0 := by
  by_cases h : rad x ≤ 1
  · rw [S.q_cert h, sub_eq_zero]
    exact S.cert.eq _ trivial h
  rw [S.q_rim (by price), gap]
  constructor <;> intro <;> price [S.H_bounds x]

lemma q_ge : 0 ≤ S.q x ↔ 0 ≤ gap S.m.H x := by
  by_cases h : rad x ≤ 1
  · rw [S.q_cert h, sub_nonneg, ← not_lt, S.cert.lt _ trivial h, not_lt]
  rw [S.q_rim (by price), gap]
  constructor <;> intro <;> price [S.H_bounds x]

lemma q_fderiv (hx : rad x < 1) : fderiv ℝ S.q x = fderiv ℝ S.f x := by
  rw [(S.q_near hx).fderiv_eq, fderiv_sub_const]

lemma q_rim_fderiv (hx : 0.49 < rad x) : fderiv ℝ S.q x = fderiv ℝ rad x := by
  rw [(S.q_rim_near hx).fderiv_eq, fderiv_sub_const]

lemma q_slope (hq : 0 ≤ S.q x) : 0 < fderiv ℝ S.q x (radial x) := by
  by_cases h : rad x < 1
  · rw [S.q_fderiv h]
    exact S.cert.pos.trans_le (S.cert.slope _ trivial h.le (S.q_ge.mp hq))
  have hp : 0 < rad x := by price
  rw [S.q_rim_fderiv (by price), (rad_moves hp _).velocity]
  change 0 < Opt.dir x ⬝ᵥ X.tail (X.cons 0 (Opt.dir x))
  rw [X.tail_cons, Opt.dot_dir (ret_neg hp)]
  exact zero_lt_one

lemma G_time_pos (hx : rad x ≤ 1.05) {v : X 4}
    (hv : Future (S.G x) dtCov v) (hn : v ≠ 0) : 0 < v 0 := by
  rw [← dtCov_dot v]
  exact (S.G_good hx).temporal.dot_pos hv hn

lemma q_speed (hx : rad x < 1) (hq : 0 ≤ S.q x) {v : X 4}
    (hv : Future (S.G x) dtCov v) :
    S.c * S.q x * v 0 ≤ -fderiv ℝ S.q x v := by
  by_cases hn : v = 0
  · subst v; simp
  have hp := S.G_time_pos (by price) hv hn
  have hv' := (S.G_future hx.le v).mp hv
  have h := S.cert.speed _ trivial hx.le (S.q_ge.mp hq) ((v 0)⁻¹ • v)
    (by rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hp.ne'])
    (hv'.smul (inv_nonneg.mpr hp.le))
  rw [Side.sign, ContinuousLinearMap.map_smul, smul_eq_mul, neg_one_mul,
    ← div_eq_inv_mul, ← neg_div] at h
  rw [S.q_cert hx.le, S.q_fderiv hx]
  exact (le_div_iff₀ hp).mp h

/-! ### Inverting q -/

abbrev Input := ℝ × ℝ × X 3

def F (p : Input × ℝ) := S.q (pt p.1.1 p.2 p.1.2.2) - p.1.2.1

def root (p : Input) := firstZero 0 (fun r => S.F (p, r))

/-- Invert the coordinates `(t, q, angle)`: see `coords_near` and `point_near`.
Valid for `q ≥ 0`, and the inversion is local on the other side too. -/
def point (p : Input) := pt p.1 (S.root p) p.2.2

private lemma F_C (v) : CAt 200000 S.F v := by unfold F; est

variable {n : X 3} {t Q R : ℝ}

private lemma F_velocity (hn : len n = 1) (hR : 0 < R) :
    fderiv ℝ S.F ((t, Q, n), R) (0, 1) =
      fderiv ℝ S.q (pt t R n) (radial (pt t R n)) := by
  unfold F
  rw [(variation _ ((t, Q, n), R) (0, 1)).velocity]
  simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, one_smul, zero_add, sub_zero]
  rw [show radial (pt t R n) = X.cons 0 (Opt.dir (pt t R n)) from rfl, dir_pt hR hn]

private lemma finds (t : ℝ) (hQ : 0 ≤ Q) (hn : len n = 1) :
    Finds 200000 S.F 0 S.root (t, Q, n) := by
  apply finds_firstZero (b := Q+1) (by enat_omega) (by price)
  · change S.q (pt t 0 n) - Q < 0
    apply sub_neg.mpr
    refine lt_of_lt_of_le (not_le.mp (mt S.q_ge.mp ?_)) hQ
    rw [gap, rad_pt le_rfl hn]
    price [S.H_bounds (pt t 0 n)]
  · change 0 ≤ S.q (pt t (Q+1) n) - Q
    have hr := rad_pt (t := t) (R := Q+1) (by price) hn
    rw [S.q_rim (by price), hr]
    price
  · exact fun _ => S.F_C _
  · intro r hr h
    rw [S.F_velocity hn hr]
    exact S.q_slope ((sub_eq_zero.mp h).symm ▸ hQ)

@[scoped est] lemma point_C (t : ℝ) (hQ : 0 ≤ Q) (hn : len n = 1) :
    CAt 200000 S.point (t, Q, n) := by
  unfold point; est [(S.finds t hQ hn).reg]

lemma coords_near (t : ℝ) (hQ : 0 ≤ Q) (hn : len n = 1) :
    ∀ᶠ p in 𝓝 (t, Q, n), len p.2.2 = 1 →
      (S.point p 0, S.q (S.point p), Opt.dir (S.point p)) = p :=
  (S.finds t hQ hn).solves.mono fun _ h hu =>
    Prod.ext rfl (Prod.ext (sub_eq_zero.mp h.2) (dir_pt h.1 hu))

lemma rad_pos (hq : 0 ≤ S.q x) : 0 < rad x := by
  have h := S.q_ge.mp hq
  rw [gap] at h
  price [S.H_bounds x]

lemma rad_le {B : ℝ} (hB : 0.49 ≤ B) (hq : S.q x ≤ B - 0.25) : rad x ≤ B := by
  by_contra! h
  price [S.q_rim (hB.trans h.le)]

private lemma F_self (x : X 4) : S.F ((x 0, S.q x, Opt.dir x), rad x) = 0 := by
  change S.q (pt (x 0) (rad x) (Opt.dir x)) - S.q x = 0
  rw [pt_self, sub_self]

lemma point_near (hq : 0 ≤ S.q x) :
    ∀ᶠ y in 𝓝 x, S.point (y 0, S.q y, Opt.dir y) = y := by
  have hp := S.rad_pos hq
  have un := (S.finds (x 0) hq (dir_unit hp)).captures _ hp.le (S.F_self x)
  filter_upwards [(near (fun y => ((y 0, S.q y, Opt.dir y), rad y)) x).eventually un] with y hy
  have ey : S.root (y 0, S.q y, Opt.dir y) = rad y := hy (S.F_self y)
  simp only [point, ey, pt_self]

lemma point_self (hq : 0 ≤ S.q x) : S.point (x 0, S.q x, Opt.dir x) = x :=
  (S.point_near hq).self_of_nhds

/-- For spatial radius ≥ .49, `q=1.25−r`; a q value in that range
implies we're there. -/
lemma rad_eq (hq : 0.24 ≤ S.q x) : rad x = S.q x + 0.25 := by
  have hge : 0 ≤ S.q x := by price
  let R := S.q x + 0.25
  let y := pt (x 0) R (Opt.dir x)
  have hp : 0 < R := by unfold R; price
  have hn := dir_unit (S.rad_pos hge)
  have ry : rad y = S.q x + 0.25 := rad_pt hp.le hn
  have qy : S.q y = S.q x := by
    rw [S.q_rim (by price), ry, add_sub_cancel_right]
  have e := S.point_self (qy.symm ▸ hge)
  rw [qy, show Opt.dir y = _ from dir_pt hp hn, show y 0 = x 0 from rfl,
    S.point_self hge] at e
  exact (congrArg rad e).trans ry

/-! ### The prolonged inner clock

On the overlap, transform the clock by `τ = r − t`, with
`r = 1.5 − rad`. Replace r by a function Z(q) agreeing
when rad is between 0.5 and 1.05 (even going slightly below 0.5),
to continue the inner clock all the way up to (not including)
the horizon.

Traveling towards the horizon (decreasing q), increase the
budget above `1.25 − q` in the both-clocks margin, where slope
even -1 already works. From then on, `−Z′ q c` is large,
so use the certificate speed.
-/

def a := S.lo - 0.25
def b := (S.a + 0.25)/2
def K := 1 + 10 / S.c

lemma cuts : 0.24 < S.a ∧ S.a < S.b ∧ S.b < 0.25 := by
  unfold b a
  price [S.lo_bounds]

lemma K_gt : 1 < S.K := by
  unfold K
  price only [S.cert.pos]

def Z (Q : ℝ) :=
  1.25 - Q + (1 - step S.a S.b Q) * S.K / Q

@[scoped est] lemma Z_C (hp : 0 < Q) : CAt k S.Z Q := by
  have : Q ≠ 0 := hp.ne'
  unfold Z; est

@[scoped est] lemma Z_moves (hp : 0 < Q) (v : ℝ) :
    Moves S.Z Q v (S.Z Q) (v * deriv S.Z Q) :=
  Moves.of_has (S.Z_C hp).diff1.hasDerivAt.hasFDerivAt

lemma Z_eq (h : S.b ≤ Q) : S.Z Q = 1.25 - Q := by
  simp only [Z, step_one S.cuts.2.1 h, sub_self, zero_mul, zero_div, add_zero]

private lemma Z_deriv (hp : 0 < Q) :
    -1 - (1 - step S.a S.b Q) * S.K / Q^2 ≥ deriv S.Z Q := by
  unfold Z
  have : Q ≠ 0 := hp.ne'
  rw [(variation _ Q 1).to_deriv.deriv]
  price only [hp, step_deriv S.cuts.2.1 Q, S.K_gt]

lemma Z_slope (hp : 0 < Q) : 1 ≤ -deriv S.Z Q := by
  price only [hp, step_le S.a S.b Q, S.K_gt, S.Z_deriv hp]

lemma Z_fast (hp : 0 < Q) (ha : Q ≤ S.a) :
    S.K ≤ -deriv S.Z Q * Q := by
  have h := S.Z_deriv hp
  rw [step_zero S.cuts.2.1 ha, sub_zero, one_mul] at h
  have h1 : Q ≤ 1 := by price [S.cuts]
  price only [hp, h1, h, S.K_gt]

lemma Z_cert (hp : 0 < Q) (ha : Q ≤ S.a) :
    10 ≤ -deriv S.Z Q * Q * S.c := by
  have h := S.Z_fast hp ha
  unfold K at h
  price only [h, S.cert.pos]

lemma Z_budget (hp : 0 < Q) : 0.1 < -deriv S.Z Q * Q := by
  by_cases ha : Q ≤ S.a
  · price [S.Z_fast hp ha, S.K_gt]
  have : 0.1 < Q := by price [S.cuts]
  price only [this, S.Z_slope hp]

lemma Z_lower (hp : 0 < Q) : 1.25 - Q ≤ S.Z Q := by
  unfold Z
  price only [hp, step_le S.a S.b Q, S.K_gt]

/-- Rounded minimum of exterior fold gap and prolonged inner clock.
Input (t+N,q), with N the echo offset. -/
def μ (p : ℝ × ℝ) :=
  if 0 < p.2 then Fold.height p.1 (S.Z p.2 - p.1) else p.1 - 0.47

lemma μ_le (t Q : ℝ) : S.μ (t, Q) ≤ t - 0.47 := by
  unfold μ; split
  · exact Fold.height_le_left ..
  · exact le_rfl

lemma μ_pos_eq (t : ℝ) (hp : 0 < Q) : S.μ (t, Q) = Fold.height t (S.Z Q - t) := by
  rw [μ, ite_eq_left hp]

lemma μ_inner (t : ℝ) (hp : 0 < Q) : S.μ (t, Q) ≤ S.Z Q - t := by
  rw [S.μ_pos_eq _ hp]; exact Fold.height_le_right ..

private lemma μ_pos_near (t : ℝ) (hp : 0 < Q) :
    S.μ =ᶠ[𝓝 (t, Q)] fun p => Fold.height p.1 (S.Z p.2 - p.1) :=
  (continuousAt_snd.eventually (lt_mem_nhds hp)).mono (fun _ h => S.μ_pos_eq _ h)

lemma μ_nonpos_near (t : ℝ) (h : Q ≤ 0) :
    S.μ =ᶠ[𝓝 (t, Q)] fun p => p.1 - 0.47 := by
  have ha : Q < S.a := by price [S.cuts]
  have hc : ContinuousAt (fun p : ℝ × ℝ => |2*p.1| * p.2) (t, Q) := by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds (show |2*t| * Q < S.K by price [S.K_gt])),
    continuousAt_snd.eventually (gt_mem_nhds ha)] with ⟨u, q⟩ hu hq
  unfold μ
  by_cases hp : 0 < q
  · rw [ite_eq_left hp]
    apply Fold.height_eq_left.mpr
    rw [Fold.r0, Fold.width, Z, step_zero S.cuts.2.1 hq.le, sub_zero, one_mul]
    have : 2*u < S.K/q := (le_abs_self _).trans_lt ((lt_div_iff₀ hp).mpr hu)
    dsimp only
    price only [this, show q < S.a from hq, S.cuts]
  rw [ite_eq_right hp]

@[scoped est] lemma ramp_C (t : ℝ) : CAt k Fold.ramp t :=
  (Fold.ramp_smooth.of_le (by exact_mod_cast (le_top : k ≤ ⊤))).contDiffAt

@[scoped est] lemma ramp_moves (t v : ℝ) :
    Moves Fold.ramp t v (Fold.ramp t) (v * deriv Fold.ramp t) :=
  Moves.of_has (ramp_C t).diff1.hasDerivAt.hasFDerivAt

@[scoped est] lemma μ_C (p : ℝ × ℝ) : CAt k S.μ p := by
  obtain ⟨t, q⟩ := p
  rcases le_or_gt q 0 with h | h
  · exact (smooth k _ _).congr_of_eventuallyEq (S.μ_nonpos_near _ h)
  · refine (smooth k _ _ ?_).congr_of_eventuallyEq (S.μ_pos_near _ h)
    unfold Fold.height; est

private lemma convex_gap {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : s ∈ Icc 0 1) :
    0 < a - (a-b) * s := by
  rcases hs.1.eq_or_lt with e | h <;> price

lemma μ_incr {dt dQ : ℝ} (t : ℝ) (ht : 0 < dt)
    (h : 0 < Q → dt < dQ * deriv S.Z Q) :
    0 < fderiv ℝ S.μ (t, Q) (dt, dQ) := by
  rcases le_or_gt Q 0 with hq | hq
  · rw [(S.μ_nonpos_near t hq).fderiv_eq, (variation _ (t, Q) (dt, dQ)).velocity, sub_zero]
    exact ht
  rw [(S.μ_pos_near t hq).fderiv_eq]
  unfold Fold.height
  rw [(variation _ (t, Q) (dt, dQ)).velocity]
  simp only [sub_zero]
  exact convex_gap ht (sub_pos.mpr (h hq)) (Fold.deriv_ramp_mem _)

/-- Station clock gradient test along future causal vectors, valid with any echo offset. -/
lemma μ_time {v : X 4} (hx : rad x ≤ 1.05)
    (hv : Future (S.G x) dtCov v) (hn : v ≠ 0) (t : ℝ) :
    0 < fderiv ℝ S.μ (t, S.q x) (v 0, fderiv ℝ S.q x v) := by
  have ht := S.G_time_pos hx hv hn
  apply S.μ_incr t ht
  intro hp
  have hs := S.Z_slope hp
  rcases lt_or_ge (S.q x) S.a with ha | ha
  · have hr := S.rad_le (B := 0.9) (x := x) (by price) (by price [S.cuts])
    have hq := S.q_speed (by price) hp.le hv
    have h₁ := mul_le_mul_of_nonneg_left hq (zero_le_one.trans hs)
    have h₂ := mul_le_mul_of_nonneg_right (S.Z_cert hp ha.le) ht.le
    price only [ht, h₁, h₂]
  · have hr := S.rad_eq (S.cuts.1.le.trans ha)
    unfold a at ha
    rw [S.q_rim_fderiv (by price [S.lo_bounds])]
    have hd := S.G_speed (by price) hv hn
    price only [hd, ht, hs]

lemma μ_blend {dt dQ : ℝ} (t : ℝ) (ht : dt ∈ Ioo 0 2) (ha : Q ≤ S.a)
    (hd : dQ ≤ -(S.c/2) * Q) :
    0 < fderiv ℝ S.μ (t, Q) (dt, dQ) := by
  apply S.μ_incr t ht.1
  intro hp
  have h := mul_le_mul_of_nonneg_right hd (zero_le_one.trans (S.Z_slope hp))
  price only [ht, h, S.Z_cert hp ha]

lemma μ_plain {C : ℝ} (t Q : ℝ) (h : 10 ≤ C) :
    0 < fderiv ℝ S.μ (t, Q) (1, -C * Q) := by
  apply S.μ_incr t zero_lt_one
  intro hp
  price only [h, S.Z_budget hp]

lemma q_safe (h : -0.001 ≤ S.μ (t, Q)) : Q ≤ 0.79 := by
  by_contra! hq
  have ht := S.μ_le t Q
  have hi := S.μ_inner t (Q := Q) (by price)
  rw [S.Z_eq (by price [S.cuts])] at hi
  price

end Station

/-!
## The joining strip

Use intermediate coordinates `p=(z,x)`, `w=|x|−1`; these read in DN
as `y=1−z`, `u=−1−w`. Express the station join in terms of w:
`time=tCut+z+w error` and `q=w coef`. Extract signs needed to
prolong the strip backwards in station coordinates.
-/

open scoped Station

variable {k : ℕ∞} {p v : X 4}

/-- Comparing orientations in two charts on sample space. -/
lemma compare_future {F G : X 4 → X 4} {g h : Mat 4} {τ σ : X 4}
    (e : g.pull (jac F p) = h.pull (jac G p))
    (hg : Oriented g τ) (hh : Oriented h σ)
    (df : (jac F p).det ≠ 0) (dg : (jac G p).det ≠ 0)
    (test : Future g τ (fderiv ℝ F p v)) (pos : 0 < σ ⬝ᵥ fderiv ℝ G p v)
    {u : X 4} :
    Future g τ (fderiv ℝ F p u) ↔ Future h σ (fderiv ℝ G p u) := by
  rw [← jac_mv, ← jac_mv, ← future_pull, ← future_pull, ← e]
  apply (hg.pull df).future_iff
  apply (hg.pull df).isTime_of_pos (v := v)
  · rw [e]; exact hh.pull dg
  · rwa [future_pull, jac_mv]
  · rwa [dotProduct_comm, Mat.dot_tp_mv, jac_mv]

/-! ### Intermediate coordinates -/

def w (p : X 4) := rad p - 1

/-- z coordinate vector. -/
def vert : X 4 := X.cons 1 0

@[simp] lemma vert_head : vert 0 = 1 := rfl
@[simp] lemma vert_tail : X.tail vert = 0 := rfl

@[scoped est] lemma w_C (hp : 0 < rad p) : CAt k w p := by
  unfold w; est

@[scoped est] lemma w_vert (hp : 0 < rad p) : Moves w p vert (w p) 0 := by
  refine ((rad_moves hp vert).sub (.const _ _ 1)).change rfl ?_
  simp

/-- Read intermediate coordinates in DN. -/
def dn (p : X 4) : X 4 := X.cons ((p 0 - 1) * rad p) (X.tail p)

@[scoped est] lemma dn_C (hp : 0 < rad p) : CAt k dn p := by
  unfold dn; est

lemma rad_dn (p : X 4) : rad (dn p) = rad p := rfl

lemma ret_dn (p : X 4) : ret (dn p) = -1 - w p := by
  rw [ret_eq, rad_dn, w]; price

lemma uncY_dn (hp : 0 < rad p) : uncY (dn p) = 1 - p 0 := by
  change ((p 0 - 1) * rad p) / (-rad p) = _
  rw [div_neg, mul_div_cancel_right₀ _ hp.ne', neg_sub]

lemma dn_det (hp : 0 < rad p) : (jac dn p).det ≠ 0 := by
  apply det_of_kernel
  intro v h
  unfold dn at h
  rw [(variation _ p v).velocity] at h
  have ht := congrArg X.tail h
  simp only [X.tail_cons, X.tail_zero] at ht
  have h0 := congrFun h 0
  rw [X.cons_zero, ht, dotProduct_zero, mul_zero, zero_add, sub_zero, Pi.zero_apply] at h0
  exact X.ext_tail ((mul_eq_zero.mp h0).resolve_right hp.ne') ht

lemma dn_vert (hp : 0 < rad p) : fderiv ℝ dn p vert = Opt.L (dn p) := by
  unfold dn
  rw [(variation _ p vert).velocity]
  change _ = X.cons (- -rad p) 0
  simp

lemma w_velocity (hp : 0 < rad p) (v : X 4) :
    Opt.du (dn p) ⬝ᵥ fderiv ℝ dn p v = -fderiv ℝ w p v := by
  have hn := ret_neg (show 0 < rad (dn p) from hp)
  have h := variation_eq (x := p) (Eventually.of_forall ret_dn) v
  simpa only [zero_sub] using h

/-! ### Dividing by w -/

def pole (p : X 4) := pt (p 0) 1 (Opt.dir p)

@[scoped est] lemma pole_C (hp : 0 < rad p) : CAt k pole p := by
  unfold pole; est

@[scoped est] lemma radial_C (hp : 0 < rad p) : CAt k radial p := by
  change CAt k (fun p => X.cons 0 (Opt.dir p)) p
  est

lemma w_pole (hp : 0 < rad p) : w (pole p) = 0 := by
  rw [w, pole, rad_pt zero_le_one (dir_unit hp), sub_self]

lemma pole_self (h : w p = 0) : pole p = p := by
  rw [pole, ← sub_eq_zero.mp h, pt_self]

lemma pole_sub (p : X 4) : pole p + w p • radial p = p := by
  change pt (p 0) 1 (Opt.dir p) + w p • X.cons 0 (Opt.dir p) = _
  rw [pt, w, ← X.cons_smul, mul_zero, ← X.cons_add, ← add_smul, add_sub_cancel,
    rad_dir, add_zero, X.cons_tail]

def quotient (f : X 4 → ℝ) (p : X 4) :=
  slopeAt f (pole p) (radial p) (w p)

lemma quotient_eq (f : X 4 → ℝ) (p : X 4) :
    w p * quotient f p = f p - f (pole p) := by
  rw [quotient, ← smul_eq_mul, smul_slopeAt, pole_sub]

lemma quotient_C {f : X 4 → ℝ} (hw : w p = 0)
    (hf : CAt (k+1) f p) : CAt k (quotient f) p := by
  have hp : 0 < rad p := (sub_eq_zero.mp hw).symm ▸ zero_lt_one
  apply contDiffAt_slopeAt (pole_C hp) (radial_C hp) (w_C hp)
  · rw [pole_self hw]; exact hf
  · rw [pole_sub]; exact hf

namespace Passage

variable (P : Passage)

/-- The station chart on intermediate coordinates. -/
def bridge := P.join ∘ dn

def coef := quotient (fun p => P.q (P.bridge p))

def err := quotient (fun p => P.bridge p 0)

def az (p : X 4) := Opt.dir (P.bridge p)

/-- DN physical metric. -/
def g := Opt.phys P.e.h

/-- Points seeing the physical end (off Scri). -/
structure OnEnd (p : X 4) : Prop where
  off : 0 < uncY (dn p)
  mem : (ret (dn p), uncY (dn p)) ∈ P.e.shape

namespace OnEnd

variable {P} (h : P.OnEnd p)
include h

private lemma dnAt : Opt.DNAt 4000 P.e.h (dn p) := P.ready.dn _ h.mem

lemma form : Opt.Form (dn p) (P.g (dn p)) :=
  h.dnAt.form.phys h.off

lemma vac : ric P.g (dn p) = 0 := h.dnAt.vac h.off

lemma metric : MetricAt 4000 P.g (dn p) := phys_metric h.form.ret_neg h.off h.dnAt.metric

end OnEnd

/-- The good overlap. First-stage conclusions (before knowing the
signs of the transverse and mixed variations). -/
structure Aligned (p : X 4) : Prop extends P.OnEnd p where
  pos : 0 < rad p
  rad_mem : rad (P.bridge p) ∈ Ioo 0 1
  reg : CAt 4000 P.bridge p
  coef_reg : CAt 3999 P.coef p
  err_reg : CAt 3999 P.err p
  q_near : (fun y => P.q (P.bridge y)) =ᶠ[𝓝 p] fun y => w y * P.coef y
  t_near : (fun y => P.bridge y 0) =ᶠ[𝓝 p] fun y => P.tCut + y 0 + w y * P.err y
  agree : 0 ≤ P.q (P.bridge p) → pullMetric dn P.g p = pullMetric P.bridge P.G p

namespace Aligned

variable {P} (h : P.Aligned p)
include h

lemma q_eq : P.q (P.bridge p) = w p * P.coef p := h.q_near.self_of_nhds

lemma dq (v : X 4) :
    fderiv ℝ P.q (P.bridge p) (fderiv ℝ P.bridge p v) =
      w p * fderiv ℝ P.coef p v + fderiv ℝ w p v * P.coef p := by
  have hr := h.reg
  have hc := h.coef_reg
  have hp := h.pos
  exact variation_eq h.q_near v

lemma dq_vert :
    fderiv ℝ P.q (P.bridge p) (fderiv ℝ P.bridge p vert) =
      w p * fderiv ℝ P.coef p vert := by
  rw [h.dq, (w_vert h.pos).velocity, zero_mul, add_zero]

lemma dt (v : X 4) :
    fderiv ℝ P.bridge p v 0 =
      v 0 + (w p * fderiv ℝ P.err p v + fderiv ℝ w p v * P.err p) := by
  have hr := h.reg
  have he := h.err_reg
  have hp := h.pos
  have e := variation_eq h.t_near v
  simpa only [zero_add] using e

lemma dt_vert (hw : w p = 0) : fderiv ℝ P.bridge p vert 0 = 1 := by
  rw [h.dt, (w_vert h.pos).velocity, hw]
  simp

lemma det (hq : 0 ≤ P.q (P.bridge p)) : (jac P.bridge p).det ≠ 0 := by
  have hd : (pullMetric P.bridge P.G p).det ≠ 0 :=
    (h.agree hq) ▸ (h.form.lorentz.pull (dn_det h.pos)).det
  intro hz
  exact hd (by rw [pullMetric, Mat.det_pull, hz, sq, zero_mul, mul_zero])

lemma future (hq : 0 ≤ P.q (P.bridge p)) (ht : 0 < fderiv ℝ P.bridge p vert 0) (v : X 4) :
    Future (P.g (dn p)) (Opt.τ (dn p)) (fderiv ℝ dn p v) ↔
      Future (P.G (P.bridge p)) dtCov (fderiv ℝ P.bridge p v) := by
  have hg := (P.G_good (h.rad_mem.2.le.trans (by price))).temporal
  apply compare_future (v := vert) (h.agree hq) h.form.oriented hg (dn_det h.pos) (h.det hq)
  · rw [dn_vert h.pos]; exact h.form.lightlike_L.future
  · rwa [dtCov_dot]

lemma q_zero (hw : w p = 0) : P.q (P.bridge p) = 0 := by
  rw [h.q_eq, hw, zero_mul]

/-- `dq` is nonzero and a scalar multiple of `dw` on the horizon,
positive multiple by testing on N. -/
lemma coef_pos_horizon (hw : w p = 0) : 0 < P.coef p := by
  have hq := (h.q_zero hw).ge
  have hn : P.coef p ≠ 0 := by
    obtain ⟨v, hv⟩ := surj_of_det (h.det hq) (radial (P.bridge p))
    intro hz
    have hp := P.q_slope hq
    rw [← hv, h.dq, hw, hz, zero_mul, mul_zero, add_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨v, hv⟩ := surj_of_det (dn_det h.pos) (Opt.N (dn p) (P.g (dn p)))
  have hs := P.q_speed h.rad_mem.2 hq
    ((h.future hq ((h.dt_vert hw).symm ▸ zero_lt_one) v).mp
      (by rw [hv]; exact h.form.lightlike_N.future))
  rw [h.q_zero hw, mul_zero, zero_mul, h.dq, hw, zero_mul, zero_add] at hs
  have hvp : 0 < -fderiv ℝ w p v := by
    rw [← w_velocity h.pos, hv, h.form.du_N]
    exact inv_pos.mpr h.form.f_pos
  price only [hvp, hs, hn]

lemma az_reg : CAt 4000 P.az p := by
  have : 0 < rad (P.bridge p) := h.rad_mem.1
  unfold az; est [h.reg]

/-- Angular injectivity on the horizon; variations in time and gap are
zero as well, so use the station coordinate inversion. -/
lemma az_rank (hw : w p = 0) (hv : v 0 = 0) (hd : fderiv ℝ w p v = 0)
    (he : fderiv ℝ P.az p v = 0) : v = 0 := by
  let y := P.bridge p
  have hp := h.rad_mem.1
  have hq := (h.q_zero hw).ge
  have ea : fderiv ℝ Opt.dir y (fderiv ℝ P.bridge p v) = 0 := by
    have m := h.reg
    unfold az at he
    rwa [(variation _ p v).velocity] at he
  apply kernel_of_det (h.det hq)
  have hn := dir_unit hp
  have e := variation_eq (P.point_near hq) (fderiv ℝ P.bridge p v)
  rw [h.dt, h.dq, hw, hd, hv, ea] at e
  simp only [zero_mul, add_zero] at e
  exact e.symm.trans (ContinuousLinearMap.map_zero _)

end Aligned

/-- The good overlap with signs and bounds. -/
structure Valid (d : ℝ) (p : X 4) : Prop extends P.Aligned p where
  coef_pos : 0 < P.coef p
  upper : d * P.coef p < 1
  speed : 0.5 < fderiv ℝ P.bridge p vert 0

namespace Valid

variable {P} {d : ℝ} (h : P.Valid d p)
include h

lemma pre (hw : 0 ≤ w p) : 0 ≤ P.q (P.bridge p) :=
  h.q_eq.ge.trans' (mul_nonneg hw h.coef_pos.le)

lemma dt_pos : 0 < fderiv ℝ P.bridge p vert 0 := by price [h.speed]

/-- Log slope bound on the pre side by testing certificate speed on L. -/
lemma slope (hw : 0 < w p) : fderiv ℝ P.coef p vert ≤ -(P.c/2) * P.coef p := by
  have hq := h.pre hw.le
  have hs := P.q_speed h.rad_mem.2 hq
    ((h.future hq h.dt_pos vert).mp (by rw [dn_vert h.pos]; exact h.form.lightlike_L.future))
  rw [h.dq_vert, h.q_eq] at hs
  rw [← mul_le_mul_iff_right₀ hw]
  price only [hs, mul_le_mul_of_nonneg_left h.speed.le (mul_nonneg P.cert.pos.le
    (mul_nonneg hw.le h.coef_pos.le))]

end Valid

/-! ### Getting a uniform strip -/

private lemma onEnd (hp : 0 < rad p) (hz : |p 0| ≤ P.e.width) (hw : |w p| ≤ P.e.width) :
    P.OnEnd p := by
  have hs := P.ready.width_lt
  constructor
  · rw [uncY_dn hp]; price
  · rw [ret_dn, uncY_dn hp]
    exact Or.inl (Or.inl (show -1 - w p ∈ _ ∧ 1 - p 0 ∈ _ from by price))

private lemma agree (hj : JoinAt P.toStation P.e.h P.tCut P.join (dn p))
    (hp : 0 < rad p) (hx : rad (P.bridge p) < 1) (hq : 0 ≤ P.q (P.bridge p)) :
    pullMetric dn P.g p = pullMetric P.bridge P.G p := by
  have hr := hj.reg
  rw [bridge, pullMetric_comp _ (by est) (by est)]
  unfold pullMetric g
  change rad (P.join (dn p)) < _ at hx
  rw [hj.agree (P.q_ge.mp hq), P.G_outer hx.le]
  rfl

private lemma pole_data (hp : 0 < rad p)
    (hj : JoinAt P.toStation P.e.h P.tCut P.join (dn (pole p))) :
    P.q (P.bridge p) = w p * P.coef p ∧ P.bridge p 0 = P.tCut + p 0 + w p * P.err p := by
  have hu : ret (dn (pole p)) = -1 := by rw [ret_dn, w_pole hp, sub_zero]
  have hq : P.q (P.bridge (pole p)) = 0 := P.q_zero.mpr (hj.horizon hu)
  have ht : P.bridge (pole p) 0 = P.tCut + p 0 := by
    have hr : 0 < rad (pole p) := (sub_eq_zero.mp (w_pole hp)).symm ▸ zero_lt_one
    change P.join _ 0 = _
    rw [hj.time hu, uncY_dn hr, show pole p 0 = p 0 from rfl]
    price
  rw [coef, err, quotient_eq, quotient_eq, hq, ht]
  constructor
  · rw [sub_zero]
  · rw [add_sub_cancel]

lemma dn_cut (hw : w p = 0) (hz : p 0 = 0) : dn p = cut (Opt.dir p) := by
  rw [dn, hz, cut, projectBasic, ← rad_dir p, sub_eq_zero.mp hw]
  simp

private lemma aligned_cut (hw : w p = 0) (hz : p 0 = 0) : ∀ᶠ y in 𝓝 p, P.Aligned y := by
  have hp : 0 < rad p := (sub_eq_zero.mp hw).symm ▸ zero_lt_one
  have hj := (near dn p).eventually ((dn_cut hw hz).symm ▸ P.joins (dir_unit hp))
  have h := hj.self_of_nhds
  have hr : CAt 4000 P.bridge p := by
    unfold bridge; est [h.reg]
  have hd := near pole p
  rw [pole_self hw] at hd
  have hp' := continuous_rad.continuousAt.eventually (lt_mem_nhds hp)
  have he := (hp'.and (hd.eventually hj)).mono (fun _ hy => P.pole_data hy.1 hy.2)
  have hc : CAt 3999 P.coef p := quotient_C hw (by est)
  have ht : CAt 3999 P.err p := quotient_C hw (by est)
  have hm : rad (P.bridge p) ∈ Ioo 0 1 := by
    have e : gap P.m.H (P.bridge p) = 0 := h.horizon (by rw [ret_dn, hw, sub_zero])
    rw [sub_eq_zero.mp e]
    price [P.H_bounds (P.bridge p)]
  have hm' := (continuous_rad.continuousAt.comp hr.continuousAt).eventually
    (isOpen_Ioo.eventually_mem hm)
  have hs {f : X 4 → ℝ} (hh : ContinuousAt f p) (e : f p = 0) :
      ∀ᶠ y in 𝓝 p, |f y| < P.e.width :=
    hh.abs.eventually (gt_mem_nhds (by dsimp only; rw [e, abs_zero]; exact P.ready.width_pos))
  filter_upwards [hp', hj, hr.eventually (by simp), hc.eventually (by simp),
    ht.eventually (by simp), he.eventually_nhds, hm', hs (by est) hw,
    hs (f := fun p => p 0) (by est) hz] with y hy hjy ry cy ty ey my sw sz
  exact ⟨P.onEnd hy sz.le sw.le, hy, my, ry, cy, ty, ey.mono (fun _ h => h.1),
    ey.mono (fun _ h => h.2), P.agree hjy hy my.2⟩

end Passage

lemma w_cont : Continuous w := continuous_rad.sub continuous_const

/-- Compactness in intermediate coordinates. -/
lemma compact_rect {I J : Set ℝ} (hi : IsCompact I) (hj : IsCompact J) :
    IsCompact {p : X 4 | p 0 ∈ I ∧ w p ∈ J} := by
  have hs : IsCompact {x : X 3 | len x - 1 ∈ J} := by
    obtain ⟨b, hb⟩ := hj.bddAbove
    exact (isCompact_len_le _ (b+1)).of_isClosed_subset
      (hj.isClosed.preimage (continuous_len.sub continuous_const))
      (fun _ h => sub_le_iff_le_add.mp (hb h))
  exact (X.consEquiv 3).symm.toHomeomorph.isCompact_preimage.mpr (hi.prod hs)

/-- DN passage with joining strip size d fixed. -/
structure Port extends Passage where
  d : ℝ
  pos : 0 < d
  small : d < 0.001
  width : 10*d < e.width
  valid {p : X 4} : |p 0| ≤ 10*d → |w p| ≤ 10*d → toPassage.Valid d p

private lemma Passage.valid_cut (P : Passage) (hz : p 0 = 0) (hw : w p = 0) :
    ∀ᶠ x in 𝓝 (0, p), P.Valid x.1 x.2 := by
  have e := P.aligned_cut hw hz
  have h := e.self_of_nhds
  have hs : ContinuousAt Prod.snd ((0:ℝ), p) := continuousAt_snd
  have hc := h.coef_reg.continuousAt.comp hs
  have ht : 0.5 < fderiv ℝ P.bridge p vert 0 := by rw [h.dt_vert hw]; price
  have hdt := (near (fun y => fderiv ℝ P.bridge y vert 0) p (by est [h.reg])).eventually
    (lt_mem_nhds ht)
  filter_upwards [hs.eventually e, hc.eventually (lt_mem_nhds (h.coef_pos_horizon hw)),
    (continuousAt_fst.mul hc).eventually (gt_mem_nhds (show _ < (1:ℝ) from by simp)),
    hs.eventually hdt] with x h pos hi speed
  exact ⟨h, pos, hi, speed⟩

theorem Passage.port (P : Passage) : ∃ U : Port, U.toPassage = P := by
  have hs := compact_rect (I := Icc (-1) 1) (J := Icc (-0.5) 0.5)
    isCompact_Icc isCompact_Icc
  let A (d : ℝ) (p : X 4) := |p 0| ≤ 10*d ∧ |w p| ≤ 10*d
  have hc : IsClosed {x : ℝ × X 4 | A x.1 x.2} := by
    have c₁ : Continuous (fun x : ℝ × X 4 => |x.2 0|) := by fun_prop
    have c₂ : Continuous (fun x : ℝ × X 4 => 10*x.1) := by fun_prop
    exact (isClosed_le c₁ c₂).inter (isClosed_le ((w_cont.comp continuous_snd).abs) c₂)
  have ev := uniform_guard (B := P.Valid) (x := 0) hs hc (by
    intro p _ h
    unfold A at h
    exact P.valid_cut (by price) (by price))
  have hd : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioo 0 (min 0.001 (P.e.width/10)) :=
    Ioo_mem_nhdsGT (by price [P.ready.width_pos])
  obtain ⟨d, hd, v⟩ := (hd.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨⟨P, d, hd.1, by price, by price, ?_⟩, rfl⟩
  intro p hz hw
  exact v p ⟨by price, by price⟩ ⟨hz, hw⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref
