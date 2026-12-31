module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Compass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Boosted Einstein operators at one frequency

Proof of `Axis.Booster`. For `z` in a WKB window we consider the linearized
operator transformed to boosted coordinates and stripped of the representative phase.
We show:

* an exact formula as a polynomial in the large frequency, of orders 2, 1, 0;
* the analogous formula for the divergence of a residual;
* for model geometry, a transport identity for the order-one coefficient;
* error bounds justifying principal and subprincipal inversion;
* recovery prices from tested residual and divergence.

This realizes the local parametrix mechanism of ADS bchirp. We do not need an approximate
inverse as a symbol on every possible source here. We need the oscillator iteration
to push errors to higher price (`Site.calibrate` is the key step; also need the driver
test of `Tracks`). And we need the equation error to be recoverable with bounded loss
(`Site.recover`).

One point in the proof is the choice of weight (see the definition in `Window`). In a
secular window the complementary part of a field is required to be cheaper than the
whole field by more than a derivative. This lets us use the TT transport formula on
just the TT part, without first-order gauge calculations on sources in the complementary
block. Recovering the TT part to better price than we started with only requires a small
gain; the complementary part is recovered even to better price than its stricter
starting price.

Price slack is generous in fixed multiples of the fee, but it is important that:

* The premium of the complementary block exceeds the derivative cost.
* In the virtual case the speed absorbs one derivative cost. In the secular case
  it absorbs two, since transport is already down an order.
* In the secular case principal symbols have to match to better than inverse frequency.
  (In the virtual case we allow much bigger errors.)

These estimates are local, applying on one region of full disc-width; no global price
constraints on the data are needed. We work with qualitative holomorphicity (for the
stripped fields, at specified widths). On these classes each derivative costs just
the width rate, and this replaces explicit estimates on mode sums. The estimates
on the background metric can instead be pointwise, testing only two-jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped RealArith

section
namespace Window
open ZoomCalc Raw SW
open scoped Matrix
section
variable [Zoom]

/-- A point of estimation. -/
structure Site (w : Window) (z : K4) : Prop extends w.Good where
  here : z ∈ w.S

namespace Site
open Filter Cal EE.Spot

/-! ## Stripped rates and TT -/

variable {w : Window} {y g f : MF} {Λ : KC}

private theorem hol_pull (hy : w.SoftM y) {z} (hz : z ∈ w.S) :
    Hol (fun t => (w.e t)⁻¹ • y (w.chart t)) (disc w.rate z) := by
  intro c hc hm i j
  exact hy i j z hz hc hm

/-- TT projection of the stripped field (zero in the virtual case). -/
def Z (w : Window) (y : MF) (z : K4) : KM :=
  if w.secular then w.render z (w.label y z) else 0

theorem Y_sub_Z (w : Window) (y : MF) (z : K4) : w.Y y z - Z w y z = w.rest y z := by
  unfold Z rest
  split
  · rfl
  · rw [sub_zero]

variable {z : K4} (s : Site w z)
include s

theorem hol_Y (hy : w.SoftM y) : Hol (w.Y y) (disc w.rate z) := by
  have a := s.jac.thick _ s.here
  refine ((Hol.const w.scale).smul' ((a.transposeZ.mul (hol_pull hy s.here)).mul a)).congr ?_
  intro t _
  dsimp only
  rw [Y, metric, mul_smul_comm, smul_mul_assoc, smul_comm]

theorem hol_F (hf : w.SoftM f) : Hol (w.F f) (disc w.rate z) := by
  have a := (s.jac.thick _ s.here).detZ
  have b := s.jac_inv.thick _ s.here
  refine (a.smul' ((b.mul (hol_pull hf s.here)).mul b.transposeZ)).congr ?_
  intro t _
  dsimp only
  rw [F, mul_smul_comm, smul_mul_assoc, smul_comm, mul_smul]

theorem hol_label (hs : w.secular = true) (hy : w.SoftM y) :
    Hol (w.label y) (disc w.rate z) := by
  apply ((s.inv_amp hs).thick _ s.here).smul'
  apply hol_pi_iff.mpr
  intro i
  have a := s.u _ s.here
  have b := ((s.h hs).thick _ s.here).apply i
  have c := (a.mul b).mul a
  apply (Hol.const _).mul
  apply Hol.sum
  intro j _
  apply Hol.sum
  intro k _
  exact (c.entryZ j k).mul ((s.hol_Y hy).entryZ j k)

theorem hol_Z (hy : w.SoftM y) : Hol (Z w y) (disc w.rate z) := by
  unfold Z
  split
  · rename_i hs
    apply (s.amp hs _ s.here).smul'
    apply Hol.sum
    intro i _
    exact ((s.hol_label hs hy).apply i).smul' (((s.h hs).thick _ s.here).apply i)
  · exact .const 0

/-! ## Expansion at one frequency -/

theorem eventually : ∀ᶠ t in hood z, Site w t := by
  show ∃ p, disc p z ⊆ _
  exact ⟨_, fun _ ht => ⟨s.toGood, s.wide z s.here ht⟩⟩

private theorem spot_e : nice w.e z := s.hol_e z s.here
private theorem spot_k : niceV w.k z := niceV_zoom.mpr ⟨_, s.k z s.here⟩
private theorem spot_chart : IsChartAt w.chart z := by
  refine ⟨niceV_zoom.mpr ⟨_, s.chart.thick z s.here⟩, ?_⟩
  intro h
  have hd : (EE.Spot.jac KC w.chart z).det ≠ 0 := s.jac_good z s.here
  rw [det_jac, h, map_zero] at hd
  exact hd rfl

variable [Cal.ZoomTheory]

omit s [Cal.ZoomTheory] in
private theorem spot_g (hg : Regular g) (x : K4) : IsMetricAt g x := by
  obtain ⟨r,hr⟩ := hg.regular
  exact ⟨niceM_zoom.mpr ⟨_,hr.hol x⟩, Eventually.of_forall hg.symm, hg.det x⟩

theorem spot_metric (hg : Regular g) : IsMetricAt (w.metric g) z :=
  ((spot_g hg _).pull s.spot_chart).smul (nice_const _) s.scale

local notation "τ" => KC.I * w.n

private theorem DDe (i j : Fin 4) :
    Cal.D i (Cal.D j w.e) z =
      τ * w.e z * (dv w.k z i j + τ * (w.k z i * w.k z j)) := by
  have h : Cal.D j w.e =ᶠ[hood z] (fun t => τ * w.k t j * w.e t) :=
    s.eventually.mono fun _ t => t.d_e _ t.here j
  rw [D_congr (s.spot_e.diff j) h, D_mul ((nice_const _).mul (s.spot_k j)) s.spot_e,
    D_const_mul _ (s.spot_k j), s.d_e z s.here, dv_apply]
  ring

private theorem closed_k (i j : Fin 4) : dv w.k z i j = dv w.k z j i := by
  have h := D_comm s.spot_e i j
  rw [s.DDe, s.DDe, mul_comm (w.k z i)] at h
  exact add_right_cancel (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero KC.I_ne_zero s.n)
    (s.e _ s.here)) h)

private theorem dm_modulate (hy : niceM y z) :
    dm (fun t => w.e t • y t) z =
      fun i => w.e z • (dm y z i + (τ * w.k z i) • y z) := by
  funext i
  rw [dm_smul s.spot_e hy, s.d_e _ s.here, smul_add, add_comm,
    mul_comm (τ * _) (w.e z), mul_smul]

private theorem ddm_modulate (hy : niceM y z) :
    ddm (fun t => w.e t • y t) z =
      fun i j => w.e z • (ddm y z i j +
        (τ) • (dv w.k z i j • y z + w.k z i • dm y z j + w.k z j • dm y z i) +
        ((τ)^2 * w.k z i * w.k z j) • y z) := by
  funext i j
  have h : (fun t => dm (fun u => w.e u • y u) t j) =ᶠ[hood z]
      (fun t => Cal.D j w.e t • y t + w.e t • dm y t j) :=
    (s.spot_e.eventually.and hy.eventually).mono fun _ h => dm_smul h.1 h.2 _
  rw [ddm, ddm, dm_congr (nice_dm (hy.smul s.spot_e) _) h,
    dm_add (hy.smul (s.spot_e.diff j)) ((nice_dm hy j).smul s.spot_e), Pi.add_apply,
    dm_smul (s.spot_e.diff j) hy, dm_smul s.spot_e (nice_dm hy _),
    s.DDe, s.d_e z s.here, s.d_e z s.here]
  module

/-- The coefficient of $n^2$. -/
def leading (g u : MF) (μ : Scalar) (p : Vector) (y : MF) (z : K4) : KM :=
  μ z • EE.symbol (g z) (u z) (p z) (y z)

/-- The coefficient of $in$. -/
def middle (g u : MF) (μ : Scalar) (p : Vector) (y : MF) (z : K4) : KM :=
  μ z • mid (g z) (u z) (dm g z) (p z) (dv p z) (y z) (dm y z)

private theorem lin_modulate [SW.Theory] (Λ : KC) (μ : Scalar)
    (hg : IsMetricAt g z) (hy : niceM y z) (hs : (y z).IsSymm) :
    linDensity Λ μ g (fun t => w.e t • y t) z =
      w.e z • (linDensity Λ μ g y z + (τ) • middle g (fun t => (g t)⁻¹) μ w.k y z +
        w.n ^ 2 • leading g (fun t => (g t)⁻¹) μ w.k y z) := by
  have hg' := Matrix.mul_nonsing_inv _ hg.det_ne.isUnit
  rw [linDensity, s.dm_modulate hy, s.ddm_modulate hy,
    SW.Theory.expanding Λ _ hg.isSymm hg' _ _ _ _ s.closed_k hs,
    mul_pow, KC.I_sq, neg_one_mul, neg_mul, neg_smul, sub_neg_eq_add,
    mul_smul (τ), mul_smul (w.n ^ 2)]
  rfl

omit s [Cal.ZoomTheory] in
private theorem F_eq (w : Window) (f : MF) (z : K4) :
    w.F f z = (w.e z)⁻¹ • pullDen w.chart f z := by
  rw [F, mul_smul]
  rfl

private theorem lin_pull [EE.Theory] (Λ : KC)
    (hg : Regular g) (hy : IsSymmAt y (w.chart z)) :
    linDensity (Λ / w.scale) (w.volume g) (w.metric g) (w.metric y) z =
      pullDen w.chart (L Λ g y) z := by
  let μ : Scalar := fun z => (w.jac z).det * Raw.vol g (w.chart z)
  have he : w.volume g z = w.scale ^ 2 * μ z := mul_assoc ..
  have h := spot_g hg (w.chart z)
  have he' := s.spot_chart.linDensity_pull h hy Λ (Raw.vol g) (ν := μ) rfl
  rw [div_eq_inv_mul]
  exact (linDensity_smul_metric s.scale (nice_pull s.spot_chart.nice h.nice)
    Λ μ (nice_pull s.spot_chart.nice hy.nice) he).trans he'

def actualU (w : Window) (g : MF) (z : K4) : KM := (w.metric g z)⁻¹
def leadA (w : Window) (g y : MF) : MF :=
  leading (w.metric g) (actualU w g) (w.volume g) w.k (w.Y y)
def midA (w : Window) (g y : MF) : MF :=
  middle (w.metric g) (actualU w g) (w.volume g) w.k (w.Y y)
def tailA (w : Window) (Λ : KC) (g y : MF) : MF :=
  linDensity (Λ / w.scale) (w.volume g) (w.metric g) (w.Y y)

omit s [Cal.ZoomTheory] in
theorem Y_symm (hy : (y (w.chart z)).IsSymm) : (w.Y y z).IsSymm :=
  ((pull_isSymm hy).smul _).smul _

/-- Exact WKB expansion after boost. -/
theorem lin_expansion [EE.Theory] [SW.Theory] (Λ : KC) (hg : Regular g)
    {r} (hy : UniformZ r y) (hs : ∀ x, (y x).IsSymm) (h : w.SoftM y) :
    w.F (L Λ g y) z = tailA w Λ g y z + (τ) • midA w g y z +
      w.n ^ 2 • leadA w g y z := by
  have h0 : IsSymmAt y (w.chart z) :=
    ⟨niceM_zoom.mpr ⟨_, hy.hol _⟩, Eventually.of_forall hs⟩
  have h1 := niceM_zoom.mpr ⟨_, s.hol_Y h⟩
  have h2 : (fun t => w.e t • w.Y y t) =ᶠ[hood z] w.metric y :=
    s.eventually.mono fun _ t => smul_inv_smul₀ (t.e _ t.here) _
  rw [F_eq, ← s.lin_pull Λ hg h0, ← (linDensity_linear ..).congr (h1.smul s.spot_e) h2,
    s.lin_modulate _ _ (s.spot_metric hg) h1 (Y_symm (hs _)),
    inv_smul_smul₀ (s.e _ s.here)]
  rfl

omit s [Cal.ZoomTheory] in
theorem F_symm (hf : (f (w.chart z)).IsSymm) : (w.F f z).IsSymm := by
  apply Matrix.IsSymm.smul
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
    mul_assoc, hf.eq]

private theorem div_modulate (g : MF) (hf : niceM f z) (hs : (f z).IsSymm) :
    divDen g (fun t => w.e t • f t) z =
      w.e z • (divDen g f z + (τ) • (f z *ᵥ w.k z)) := by
  funext i
  rw [divDen, s.dm_modulate hf, divDen]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, EE.divDen, Matrix.smul_apply,
    Matrix.add_apply, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_right_comm]
  congr 2
  · simp only [mul_left_comm]
  · funext a
    rw [hs.apply i a]
    ring

theorem div_expansion [EE.Theory] (hg : Regular g)
    {r} (hf : UniformZ r f) (hs : ∀ x, (f x).IsSymm) (h : w.SoftM f) :
    divDen (w.metric g) (w.F f) z + (τ) • (w.F f z *ᵥ w.k z) =
      (w.e z)⁻¹ • (w.jac z).det • ((w.jac z)⁻¹ *ᵥ Raw.div g f (w.chart z)) := by
  have h0 := niceM_zoom.mpr ⟨_, hf.hol (w.chart z)⟩
  have h1 := niceM_zoom.mpr ⟨_, s.hol_F h⟩
  have h2 : (fun t => w.e t • w.F f t) =ᶠ[hood z] pullDen w.chart f := by
    filter_upwards [s.eventually] with t st
    rw [F_eq, smul_inv_smul₀ (st.e _ st.here)]
  rw [eq_inv_smul_iff₀ (s.e _ s.here), ← s.div_modulate _ h1 (F_symm (hs _)),
    (divDen_linear _).congr (h1.smul s.spot_e) h2]
  exact (divDen_smul_metric s.scale ((spot_g hg _).pull s.spot_chart).nice _).trans
    (s.spot_chart.divDen_pull (spot_g hg _) h0)

/-! ## Model transport -/

def leadB (w : Window) (y : MF) : MF :=
  leading w.m w.u w.vol w.p (w.Y y)

def midB (w : Window) (y : MF) : MF :=
  middle w.m w.u w.vol w.p (Z w y)

omit [Cal.ZoomTheory] in
theorem setup_at : Setup (w.m z) (w.u z) (w.p z) (w.v z) := s.setup _ s.here

omit [Cal.ZoomTheory] in
theorem TT_Z (hs : w.secular = true) (y : MF) :
    TT (w.u z) (w.p z) (w.v z) (Z w y z) := by
  rw [Z, ite_eq_left hs]
  exact s.toGood.render_tt s.here hs _

private theorem stays_Z (hs : w.secular = true) (hy : w.SoftM y) :
    stays (w.u z) (dm w.m z) (w.p z) (dv w.p z) (Z w y z) (dm (Z w y) z) := by
  intro i
  have hu := niceM_zoom.mpr ⟨_, s.u _ s.here⟩
  have hm := niceM_zoom.mpr ⟨_, s.m _ s.here⟩
  have hp := niceV_zoom.mpr ⟨_, s.p _ s.here⟩
  have hd := (Matrix.isUnit_det_of_right_inverse s.setup_at.inv).ne_zero
  have h : w.u =ᶠ[hood z] (fun t => (w.m t)⁻¹) :=
    s.eventually.mono fun _ t => (Matrix.inv_eq_right_inv t.setup_at.inv).symm
  have h' : dm w.u z i = EE.linInv (w.u z) (dm w.m z i) := by
    rw [dm_congr hu h, dm_inv hm hd, Matrix.inv_eq_right_inv s.setup_at.inv]
  have hx : (fun t => Z w y t *ᵥ (w.u t *ᵥ w.p t)) =ᶠ[hood z] (fun _ => 0) :=
    s.eventually.mono fun _ t => (t.TT_Z hs y).2.1
  have hz := niceM_zoom.mpr ⟨_, s.hol_Z hy⟩
  have hc := congrFun (dv_congr (hz.mulVec (hu.mulVec hp)) hx) i
  rw [dv_mulVec hz (hu.mulVec hp), dv_mulVec hu hp, h', dv_const] at hc
  exact hc

private theorem dm_Z (hs : w.secular = true) (hy : w.SoftM y) (i : Fin 4) :
    dm (Z w y) z i = Cal.D i w.amp z • writeTT (w.h z) (w.label y z) +
      w.amp z • (writeTT (fun j => dm (fun z => w.h z j) z i) (w.label y z) +
        writeTT (w.h z) (dv (w.label y) z i)) := by
  let f := fun (j : Fin 2) t => w.label y t j • w.h t j
  have hh := fun j => niceM_zoom.mpr ⟨_, ((s.h hs).thick _ s.here).apply j⟩
  have hd := niceV_zoom.mpr ⟨_, s.hol_label hs hy⟩
  have ha : nice w.amp z := ⟨_, s.amp hs _ s.here⟩
  have hf : ∀ j ∈ Finset.univ, niceM (f j) z := fun j _ => (hh j).smul (hd j)
  have eq : Z w y = fun t => w.amp t • (∑ j, f j t) := by
    funext t
    rw [Z, ite_eq_left hs]
    rfl
  rw [eq, dm_smul ha (nice_sumM hf), dm_linear.sum hf]
  congr 2
  rw [Finset.sum_apply, writeTT, writeTT, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact (dm_smul (hd j) (hh j) i).trans (add_comm _ _)

/-- The model subprincipal term reads off transport exactly. -/
theorem drive_eq [SW.Theory] (hs : w.secular = true) (hy : w.SoftM y) (j : Fin 2) :
    w.drive y z j =
      (-(EE.half * EE.half) * (w.amp z)⁻¹ * w.b z) *
        ((w.vol z)⁻¹ * EE.pair (w.h z j) (midB w y z)) := by
  have dm_symm := dm_isSymm (niceM_zoom.mpr ⟨_, s.m _ s.here⟩)
    (s.eventually.mono fun _ t => t.setup_at.g_symm)
  have dz_symm := dm_isSymm (niceM_zoom.mpr ⟨_, s.hol_Z hy⟩)
    (s.eventually.mono fun _ t => (t.TT_Z hs y).slice.1)
  have ht : Z w y z = w.amp z • writeTT (w.h z) (w.label y z) := by
    rw [Z, ite_eq_left hs]
    rfl
  rw [midB, middle, (lin_pair _).map_smul, smul_eq_mul, inv_mul_cancel_left₀ (s.vol _ s.here),
    drive, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  exact (SW.Theory.mid_conn s.setup_at (s.null hs _ s.here) (s.frame hs _ s.here) dm_symm
    (s.TT_Z hs y) dz_symm (s.stays_Z hs hy) (inv_mul_cancel₀ (s.amp_ne hs _ s.here))
    _ _ _ _ ht (s.dm_Z hs hy) _ _).symm

end Site
end

namespace Site

/-! ## Filtered polynomial estimates

We allow a relative bonus on differences. This is useful for comparing model and actual
coefficients without re-analyzing the linearization one term at a time.
-/

structure Close {A : Type} [Prices A] [Sub A] (b p : ℝ) (x y : A) : Prop where
  left : Price p x
  right : Price p y
  diff : Price (p+b) (x - y)

namespace Close

variable {A : Type} [Prices A] {p q b b' : ℝ}

section
variable [Sub A]

theorem relax {x y : A} (h : Close b p x y) (hb : b' ≤ b) : Close b' p x y :=
  ⟨h.left, h.right, h.diff.mono (by gcongr)⟩

theorem mono {x y : A} (h : Close b p x y) (hq : q ≤ p) : Close b q x y :=
  ⟨h.left.mono hq, h.right.mono hq, h.diff.mono (by gcongr)⟩

variable {ι : Type} {x y : ι → A}

theorem app (h : Close b p x y) (i : ι) : Close b p (x i) (y i) :=
  ⟨h.left i, h.right i, h.diff i⟩

theorem pi (h : ∀ i, Close b p (x i) (y i)) : Close b p x y :=
  ⟨fun i => (h i).left, fun i => (h i).right, fun i => (h i).diff⟩

end

variable [AddCommGroup A] [PriceGroup A] {x y : A}

theorem same (hx : Price p x) : Close b p x x :=
  ⟨hx, hx, by rw [sub_self]; exact Price.zero⟩

theorem zero : Close b p (0 : A) 0 := same Price.zero

theorem add {u v : A} (h : Close b p x y) (g : Close b p u v) :
    Close b p (x + u) (y + v) :=
  ⟨h.left.add g.left, h.right.add g.right,
    by rw [add_sub_add_comm]; exact h.diff.add g.diff⟩

theorem neg (h : Close b p x y) : Close b p (-x) (-y) :=
  ⟨h.left.neg, h.right.neg, by rw [neg_sub_neg]; exact h.diff.sub_symm⟩

variable [Zoom]

theorem smul [Module KC A] [PriceSMul KC A] {a c : KC}
    (h : Close b p a c) (g : Close b q x y) : Close b (p+q) (a • x) (c • y) := by
  refine ⟨h.left.smul g.left, h.right.smul g.right, ?_⟩
  have : a • x - c • y = a • (x - y) + (a - c) • y := by
    rw [smul_sub, sub_smul, sub_add_sub_cancel]
  rw [this]
  exact ((h.left.smul g.diff).mono (by rarith)).add ((h.diff.smul g.right).mono (by rarith))

theorem mul {a c x y : KC} (h : Close b p a c) (g : Close b q x y) :
    Close b (p+q) (a*x) (c*y) := h.smul g

end Close

variable [Zoom]

theorem price_half : Price 0 (EE.half : KC) := by
  simpa only [EE.half, map_inv₀, map_ofNat] using Price.complex 2⁻¹

namespace Close

variable {b f p : ℝ}

def rel (b : ℝ) (hf : 0 ≤ f) : EE.Rel KC KC where
  r n := Close b (-(n * f))
  mono h e := h.mono (by gcongr)
  add := add
  mul h g := (h.mul g).mono (by push_cast; rarith)
  neg := neg
  zero := zero
  one := by simp only [Nat.cast_zero, zero_mul, neg_zero]; exact same Price.one
  half := by simp only [Nat.cast_zero, zero_mul, neg_zero]; exact same price_half

variable {Λ Λ' μ μ' : KC} {g g' u u' h h' : KM} {dg dg' dh dh' : Fin 4 → KM}
  {ddg ddg' ddh ddh' : Fin 4 → Fin 4 → KM}

private theorem entry (e : Close b p h h') (i j : Fin 4) : Close b p (h i j) (h' i j) :=
  ⟨e.left i j, e.right i j, e.diff i j⟩

private theorem viaRel (hf : 0 ≤ f)
    (hΛ : Close b (-f) Λ Λ') (hμ : Close b (-f) μ μ') (hg : Close b (-f) g g')
    (hu : Close b (-f) u u') (hdg : Close b (-f) dg dg') (hddg : Close b (-f) ddg ddg')
    (hh : Close b (-f) h h') (hdh : Close b (-f) dh dh') (hddh : Close b (-f) ddh ddh') :
    Close b (-(11*f)) (EE.linDensity Λ μ g u dg ddg h dh ddh)
      (EE.linDensity Λ' μ' g' u' dg' ddg' h' dh' ddh') := by
  have e : -f = -(((1 : ℕ) : ℝ) * f) := by simp
  rw [e] at hΛ hμ hg hu hdg hddg hh hdh hddh
  have h0 := (rel b hf).linDensity (p := 1) hΛ hμ hg.entry hu.entry
    (fun i => (hdg.app i).entry) (fun i j => ((hddg.app i).app j).entry)
    hh.entry (fun i => (hdh.app i).entry) (fun i j => ((hddh.app i).app j).entry)
  rw [show (11 : ℝ) = ((11*1 : ℕ) : ℝ) by norm_num]
  exact ⟨fun i j => (h0 i j).left, fun i j => (h0 i j).right, fun i j => (h0 i j).diff⟩

private theorem rescale (c a : KC) :
    EE.linDensity (c ^ 2 * Λ) μ g u (c • dg) (c ^ 2 • ddg)
      (a • h) (a • c • dh) (a • c ^ 2 • ddh) =
    (a * c ^ 2) • EE.linDensity Λ μ g u dg ddg h dh ddh := by
  have h0 := EE.linDensity_rescale (one_mul _) c 1 Λ μ g u dg ddg h dh ddh
  simp only [one_mul, one_smul, one_pow] at h0
  rw [(EE.linDensity_linear ..).smul, h0, mul_smul]

/-- Two derivative costs suffice, even when paying for input derivatives.
We rescale to derivative cost zero and field price zero, and use the polynomial fee. -/
theorem lin (hf : 0 ≤ f) (r p : ℝ)
    (hΛ : Close b (-2*r-f) Λ Λ') (hμ : Close b (-f) μ μ') (hg : Close b (-f) g g')
    (hu : Close b (-f) u u') (hdg : Close b (-r-f) dg dg') (hddg : Close b (-2*r-f) ddg ddg')
    (hh : Close b (p-f) h h') (hdh : Close b (p-r-f) dh dh')
    (hddh : Close b (p-2*r-f) ddh ddh') :
    Close b (p-2*r-11*f) (EE.linDensity Λ μ g u dg ddg h dh ddh)
      (EE.linDensity Λ' μ' g' u' dg' ddg' h' dh' ddh') := by
  have a := (ExactPrice.mon (-p)).ofK
  have c := (ExactPrice.mon r).ofK
  have d := c.pow 2
  norm_num only [Nat.cast_ofNat] at d
  have ha := same (b := b) a.price
  have hc := same (b := b) c.price
  have hd := same (b := b) d.price
  have h0 := viaRel hf ((hd.mul hΛ).mono (by rarith)) hμ hg hu
    ((hc.smul hdg).mono (by rarith)) ((hd.smul hddg).mono (by rarith))
    ((ha.smul hh).mono (by rarith)) ((ha.smul (hc.smul hdh)).mono (by rarith))
    ((ha.smul (hd.smul hddh)).mono (by rarith))
  have hs := a.mul d
  have h1 := (same hs.inv.price).smul h0
  rw [rescale, rescale, inv_smul_smul₀ hs.ne_zero, inv_smul_smul₀ hs.ne_zero] at h1
  exact h1.mono (by rarith)

variable {g₁ g₂ u₁ u₂ y y' : MF} {μ₁ μ₂ : Scalar} {k k' : Vector} {z : K4}

theorem lead (hf : 0 ≤ f)
    (hg : Close b (-f) (g₁ z) (g₂ z)) (hu : Close b (-f) (u₁ z) (u₂ z))
    (hμ : Close b (-f) (μ₁ z) (μ₂ z)) (hk : Close b (-f) (k z) (k' z))
    (hy : Price p (y z)) (hs : (y z).IsSymm)
    (hu₁ : (u₁ z).IsSymm) (hu₂ : (u₂ z).IsSymm) :
    Close b (p-12*f) (leading g₁ u₁ μ₁ k y z) (leading g₂ u₂ μ₂ k' y z) := by
  rw [leading, leading, ← EE.linDensity_plane 0 _ _ hu₁ 0 0 _ hs,
    ← EE.linDensity_plane 0 _ _ hu₂ 0 0 _ hs]
  rw [show p-12*f = (p-f)-2*0-11*f by rarith]
  refine lin hf _ _ zero hμ hg hu zero zero zero zero (pi fun i => pi fun j => ?_)
  exact (((hk.app i).mul (hk.app j)).neg.smul (same hy)).mono (by rarith)

open EE.Spot in
theorem transportCoeff (hf : 0 ≤ f) (r : ℝ)
    (hg : Close b (-f) (g₁ z) (g₂ z)) (hu : Close b (-f) (u₁ z) (u₂ z))
    (hμ : Close b (-f) (μ₁ z) (μ₂ z)) (hk : Close b (-f) (k z) (k' z))
    (hdg : Close b (-r-f) (dm g₁ z) (dm g₂ z))
    (hdk : Close b (-r-f) (dv k z) (dv k' z))
    (hy : Close b p (y z) (y' z)) (hdy : Close b (p-r) (dm y z) (dm y' z)) :
    Close b (p-r-12*f) (middle g₁ u₁ μ₁ k y z) (middle g₂ u₂ μ₂ k' y' z) := by
  rw [show p-r-12*f = -f + ((p+r)-2*r-11*f) by rarith]
  refine hμ.smul (lin hf r (p+r) zero ((same Price.one).mono (by rarith [hf]))
    hg hu hdg zero zero (pi fun i => ?_) (pi fun i => pi fun j => ?_))
  · exact ((hk.app i).smul hy).mono (by rarith)
  · exact ((((hdk.app j).app i).smul hy).mono (by rarith)).add
      (((hk.app i).smul (hdy.app j)).mono (by rarith)) |>.add
      (((hk.app j).smul (hdy.app i)).mono (by rarith))

end Close

open EE.Spot

section Width

variable [ArcTheory] {p b r : ℝ} {z : K4}

private theorem price_D {f : Scalar} (hf : Hol f (disc r z))
    (h : PriceOn (disc r z) p f) (i : Fin 4) :
    PriceOn (disc r z) (p-r) (Cal.D i f) := by
  have h0 : Price 0 (Pi.single i 1 : K4) := by
    intro j
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  intro x hx
  exact (hf.price_difZ_disc h hx h0).mono (by rarith)

theorem price_dm {f : MF} (hf : Hol f (disc r z)) (h : PriceOn (disc r z) p f) :
    Price (p-r) (dm f z) :=
  fun i j k => price_D (hf.entryZ j k) (fun x hx => h x hx j k) i z mem_disc_self

theorem price_dv {f : Vector} (hf : Hol f (disc r z)) (h : PriceOn (disc r z) p f) :
    Price (p-r) (dv f z) :=
  fun i j => price_D (hf.apply j) (fun x hx => h x hx j) i z mem_disc_self

theorem price_ddm {f : MF} (hf : Hol f (disc r z)) (h : PriceOn (disc r z) p f) :
    Price (p-2*r) (ddm f z) := by
  rw [show p-2*r = p-r-r by rarith]
  intro i j k l
  have a := hf.entryZ k l
  have d := price_D a (fun x hx => h x hx k l) j
  exact price_D (a.hol_difZ_const (.disc ..) _) d i z mem_disc_self

variable [Cal.ZoomTheory]

theorem close_dm {f g : MF} (hf : Hol f (disc r z)) (hg : Hol g (disc r z))
    (h : ∀ x ∈ disc r z, Close b p (f x) (g x)) :
    Close b (p-r) (dm f z) (dm g z) := by
  refine ⟨price_dm hf (fun x hx => (h x hx).left), price_dm hg (fun x hx => (h x hx).right), ?_⟩
  rw [← dm_sub (Cal.niceM_zoom.mpr ⟨_, hf⟩) (Cal.niceM_zoom.mpr ⟨_, hg⟩)]
  exact (price_dm (hf.sub hg) (fun x hx => (h x hx).diff)).mono (by rarith)

theorem close_dv {f g : Vector} (hf : Hol f (disc r z)) (hg : Hol g (disc r z))
    (h : ∀ x ∈ disc r z, Close b p (f x) (g x)) :
    Close b (p-r) (dv f z) (dv g z) := by
  refine ⟨price_dv hf (fun x hx => (h x hx).left), price_dv hg (fun x hx => (h x hx).right), ?_⟩
  rw [← dv_sub (Cal.niceV_zoom.mpr ⟨_, hf⟩) (Cal.niceV_zoom.mpr ⟨_, hg⟩)]
  exact (price_dv (hf.sub hg) (fun x hx => (h x hx).diff)).mono (by rarith)

end Width

/-! ## Using metric fits -/

variable {w : Window} {z : K4} {g : MF} {Λ : KC}

def bonus (w : Window) : ℝ := if w.secular then w.premium else 0

variable (s : Site w z)
include s

theorem premium_nonneg : 0 ≤ w.premium := by
  rw [premium]
  rarith [s.rate, s.fee]

theorem bonus_nonneg : 0 ≤ bonus w := by
  unfold bonus
  split
  · exact s.premium_nonneg
  · exact le_rfl

theorem speed_floor : w.rate + 10^9*w.fee ≤ w.speed := s.toGood.speed_ge

theorem speed_sec (hs : w.secular = true) :
    2*w.rate + 10^9*w.fee ≤ w.speed :=
  by simpa only [ite_eq_left hs, slack] using s.speed

theorem premium_le : w.premium ≤ w.speed := by
  rw [premium]
  rarith [s.speed_floor, s.fee]

theorem slack_le : 10^9*w.fee ≤ w.target := by
  unfold target slack
  split
  · rarith [s.toGood.speed_pos]
  · exact le_rfl

theorem target_floor : bonus w + 10^8*w.fee ≤ w.target := by
  unfold target slack bonus
  split
  · rarith [s.premium_le, s.fee]
  · rarith [s.fee]

theorem bonus_le : bonus w ≤ w.target := by rarith [s.target_floor, s.fee]

theorem room : bonus w + w.rate + 10^8*w.fee ≤ w.speed := by
  unfold bonus premium
  split
  · rename_i hs
    rarith [s.speed_sec hs, s.fee]
  · rarith [s.speed_floor, s.fee]

private theorem close_of_diff {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
    {x y : A} (hy : Price (-w.fee) y) (hd : Price w.target (x - y)) :
    Close w.target (-w.fee) x y := by
  refine ⟨?_, hy, hd.mono (by rarith [s.fee])⟩
  rw [← sub_add_cancel x y]
  exact (hd.mono (by rarith [s.slack_le, s.fee])).add hy

theorem close_k_at : Close w.target (-w.fee) (w.k z) (w.p z) :=
  s.close_of_diff (s.light_p _ s.here) (s.close_k _ s.here)

theorem close_metric (hf : w.Fits Λ g) :
    Close w.target (-w.fee) (w.metric g z) (w.m z) :=
  s.close_of_diff (s.light_m _ s.here) (hf.value _ s.here)

theorem close_volume (hf : w.Fits Λ g) :
    Close w.target (-w.fee) (w.volume g z) (w.vol z) :=
  s.close_of_diff (s.light_vol _ s.here) (hf.volume _ s.here)

theorem close_u [Cal.ZoomTheory] (hg : Regular g) (hf : w.Fits Λ g) :
    Close w.target (-2*w.fee) (actualU w g z) (w.u z) := by
  have e : actualU w g z - w.u z = actualU w g z * (w.m z - w.metric g z) * w.u z := by
    rw [actualU, mul_sub, Matrix.nonsing_inv_mul _ (s.spot_metric hg).det_ne.isUnit, sub_mul,
      one_mul, mul_assoc, s.setup_at.inv, mul_one]
  have hu := s.light_u z s.here
  have hd {p} (ha : Price p (actualU w g z)) :
      Price (p + w.target - w.fee) (actualU w g z - w.u z) := by
    rw [e, sub_eq_add_neg (_ + w.target)]
    exact (ha.mul (Price.sub_symm (hf.value _ s.here))).mul hu
  have ha : Price (-w.fee) (actualU w g z) := by
    by_cases hz : actualU w g z = 0
    · rw [hz]; exact Price.zero
    obtain ⟨p,hp⟩ := exists_exact hz
    have ht := hp.sub ((hd hp.price).high (by rarith [s.slack_le, s.fee]))
    rw [sub_sub_cancel] at ht
    exact hp.price.mono (hu.le ht.low)
  exact ⟨ha.mono (by rarith [s.fee]), hu.mono (by rarith [s.fee]), (hd ha).mono (by rarith)⟩

theorem close_first [ArcTheory] (hf : w.Fits Λ g) :
    Close (bonus w) (-w.rate-w.fee) (dm (w.metric g) z) (dm w.m z) := by
  have h := hf.first _ s.here
  have hm : Price (-w.rate-w.fee) (dm w.m z) :=
    (price_dm (s.m _ s.here) (s.light_m.subset (s.wide _ s.here))).mono (by rarith)
  refine ⟨h,hm,?_⟩
  unfold bonus premium
  split
  · rename_i hs
    exact (hf.dg hs _ s.here).mono (by rw [slack]; rarith [s.fee])
  · rw [add_zero]
    exact h.sub hm

theorem close_dk [ArcTheory] [Cal.ZoomTheory] :
    Close w.target (-w.rate-w.fee) (dv w.k z) (dv w.p z) := by
  rw [show -w.rate-w.fee = -w.fee-w.rate by rarith]
  refine close_dv (s.k _ s.here) (s.p _ s.here) fun x hx => ?_
  exact close_k_at ⟨s.toGood, s.wide _ s.here hx⟩

variable {y : MF} {D : Set K4} {p : ℝ}

omit s in
theorem rest_bonus (hz : z ∈ D) (hy : w.Weight D p y) :
    Price (p + bonus w) (w.rest y z) := by
  unfold bonus
  split
  · rename_i hs
    exact hy.rest hs z hz
  · rename_i hs
    rw [add_zero, rest, ite_eq_right hs]
    exact hy.main z hz

theorem close_Y (hy : w.Weight D p y) (x : K4) (hx : x ∈ D) :
    Close (bonus w) p (w.Y y x) (Z w y x) := by
  have h := hy.main x hx
  have hr := rest_bonus hx hy
  rw [← Y_sub_Z] at hr
  refine ⟨h, ?_, hr⟩
  simpa only [sub_sub_cancel] using h.sub (hr.mono (by rarith [s.bonus_nonneg]))

private theorem fee_relax : -(2*w.fee) ≤ -w.fee := by rarith [s.fee]

variable [Cal.ZoomTheory]

theorem close_lead (hg : Regular g) (hf : w.Fits Λ g) (hz : z ∈ D)
    (hs : (y (w.chart z)).IsSymm) (hy : w.Weight D p y) :
    Close w.target (p - 24*w.fee) (leadA w g y z) (leadB w y z) := by
  have hm : (w.u z).IsSymm := (Matrix.inv_eq_right_inv s.setup_at.inv) ▸ s.setup_at.g_symm.inv
  rw [show 24*w.fee = 12*(2*w.fee) by rarith]
  exact Close.lead (by rarith [s.fee]) ((s.close_metric hf).mono s.fee_relax)
    ((s.close_u hg hf).mono (by rarith)) ((s.close_volume hf).mono s.fee_relax)
    (s.close_k_at.mono s.fee_relax) (hy.main z hz) (Y_symm hs) (s.spot_metric hg).isSymm.inv hm

variable [ArcTheory]

theorem close_mid (hg : Regular g) (hf : w.Fits Λ g) (hz : z ∈ D) (hw : w.Wide D)
    (h : w.SoftM y) (hy : w.Weight D p y) :
    Close (bonus w) (p-w.rate-24*w.fee) (midA w g y z) (midB w y z) := by
  rw [show 24*w.fee = 12*(2*w.fee) by rarith]
  have hq := close_dm (s.hol_Y h) (s.hol_Z h) (fun x hx => s.close_Y hy x (hw _ hz hx))
  exact Close.transportCoeff (by rarith [s.fee]) _
    (((s.close_metric hf).mono s.fee_relax).relax s.bonus_le)
    (((s.close_u hg hf).mono (by rarith)).relax s.bonus_le)
    (((s.close_volume hf).mono s.fee_relax).relax s.bonus_le)
    ((s.close_k_at.mono s.fee_relax).relax s.bonus_le)
    ((s.close_first hf).mono (by rarith [s.fee]))
    ((s.close_dk.mono (by rarith [s.fee])).relax s.bonus_le)
    (s.close_Y hy z hz) hq

theorem price_tail (hg : Regular g) (hf : w.Fits Λ g) (hz : z ∈ D) (hw : w.Wide D)
    (h : w.SoftM y) (hy : w.Weight D p y) :
    Price (p-2*w.rate-22*w.fee) (tailA w Λ g y z) := by
  rw [show 22*w.fee = 11*(2*w.fee) by rarith]
  have hy' := hy.main.subset (hw _ hz)
  have hol := s.hol_Y h
  exact (Close.lin (b := 0) (f := 2*w.fee) (by rarith [s.fee]) w.rate p
    (.same (hf.lambda.mono (by rarith [s.fee])))
    (.same ((s.close_volume hf).left.mono s.fee_relax))
    (.same ((s.close_metric hf).left.mono s.fee_relax))
    (.same ((s.close_u hg hf).left.mono (by rarith)))
    (.same ((hf.first z s.here).mono (by rarith [s.fee])))
    (.same ((hf.second z s.here).mono (by rarith [s.fee])))
    (.same ((hy.main z hz).mono (by rarith [s.fee])))
    (.same ((price_dm hol hy').mono (by rarith [s.fee])))
    (.same ((price_ddm hol hy').mono (by rarith [s.fee])))).left

/-- The actual driven RHS in the window is approximated to leading order.
In the secular case we also need the approximation through the middle order. -/
structure Approx (w : Window) (z : K4) (p : ℝ) (y f : MF) : Prop where
  lead : Price (p - 2*w.speed + bonus w + 10^6*w.fee)
    (w.F f z - w.n ^ 2 • leadB w y z)
  price_mid : Price (p - w.rate - 24*w.fee) (midB w y z)
  through_mid : w.secular = true →
    Price (p - w.speed + 10^6*w.fee)
      (w.F f z - w.n ^ 2 • leadB w y z - (KC.I * w.n) • midB w y z)

theorem approx [EE.Theory] [SW.Theory]
    (hg : Regular g) (hf : w.Fits Λ g) (hz : z ∈ D) (hw : w.Wide D)
    {r} (hr : UniformZ r y) (hs : ∀ x, (y x).IsSymm)
    (h : w.SoftM y) (hy : w.Weight D p y) :
    Approx w z p y (L Λ g y) := by
  have ht := s.price_tail hg hf hz hw h hy
  have hm := s.close_mid hg hf hz hw h hy
  have hl := s.close_lead hg hf hz (hs _) hy
  have hn := s.price_n.pow 2
  norm_num only [Nat.cast_ofNat] at hn
  have hτ := Price.I.mul s.price_n
  have hL := hn.smul hl.diff
  refine ⟨?_,hm.right,?_⟩
  · rw [s.lin_expansion Λ hg hr hs h, add_sub_assoc, ← smul_sub]
    exact ((ht.mono (by rarith [s.room, s.bonus_nonneg, s.fee])).add
      ((hτ.smul hm.left).mono (by rarith [s.room,s.fee]))).add
      (hL.mono (by rarith [s.target_floor,s.fee]))
  · intro hs'
    have hb : bonus w = w.rate + 10^7*w.fee := ite_eq_left hs'
    have hd : w.target = w.speed + 10^9*w.fee := ite_eq_left hs'
    rw [s.lin_expansion Λ hg hr hs h, add_sub_assoc, ← smul_sub, add_sub_right_comm,
      add_sub_assoc, ← smul_sub]
    exact ((ht.mono (by rarith [s.speed_sec hs', s.fee])).add
      ((hτ.smul hm.diff).mono (by rarith [hb,s.fee]))).add
      (hL.mono (by rarith [hd,s.fee]))

end Site

/-! ## Inverting the blocks -/

namespace Site

variable [Zoom] {w : Window} {z : K4} {p q : ℝ} {x : KM}

theorem price_pair {y : KM} (hx : Price p x) (hy : Price q y) :
    Price (p+q) (EE.pair x y) :=
  Price.sum fun i _ => Price.sum fun j _ => (hx.entry i j).mul (hy.entry i j)

theorem price_outer {u v : Vec KC} (hu : Price p u) (hv : Price q v) :
    Price (p+q) (Matrix.vecMulVec u v) :=
  fun i j => Price.mul (hu i) (hv j)

theorem price_sym {u v : Vec KC} (hu : Price p u) (hv : Price q v) :
    Price (p+q) (EE.sym u v) := by
  intro i j
  exact (Price.mul (hu i) (hv j)).add ((Price.mul (hv i) (hu j)).mono (by rarith))

private theorem price_symm (hx : Price p x) : Price p (SW.symm x) :=
  (price_half.smul (hx.add hx.transposeZ)).mono (by rarith)

variable (s : Site w z)
include s

private theorem price_proj : Price (-2*w.fee) (proj (w.p z) (w.v z)) :=
  (Price.one.mono (by rarith [s.fee])).sub
    ((price_outer (s.light_v z s.here) (s.light_p z s.here)).mono (by rarith))

private theorem price_test (hx : Price p x) :
    Price (p-4*w.fee) (test (w.p z) (w.v z) x) :=
  ((s.price_proj.mul (price_symm hx)).mul s.price_proj.transposeZ).mono (by rarith)

private theorem price_cut (hx : Price p x) :
    Price (p-4*w.fee) (cut (w.p z) (w.v z) x) :=
  ((s.price_proj.transposeZ.mul (price_symm hx)).mul s.price_proj).mono (by rarith)

private theorem price_virtual (hs : w.secular = false) (hx : Price p x) :
    Price (p-11*w.fee) (virtual (w.m z) (w.p z) (w.v z) (w.q z)⁻¹ x) := by
  have ht := s.price_test hx
  have hm := s.light_m z s.here
  have hh := ((hm.mul ht).mul hm).sub
    (((price_half.mul (price_pair hm ht)).smul hm).mono (by rarith))
  exact ((s.light_inv_q hs z s.here).smul (s.price_cut hh)).mono (by rarith)

private theorem price_complement (hx : Price p x) :
    Price (p-21*w.fee) (complement (w.m z) (w.p z) (w.v z) x) := by
  have hp := s.light_p z s.here
  have hv := s.light_v z s.here
  have hm := s.light_m z s.here
  have hr : Price (-4*w.fee) (partner (w.m z) (w.p z) (w.v z)) :=
    ((hm.mulVec hv).mono (by rarith [s.fee])).sub
      (((price_half.mul (hv.dotZ (hm.mulVec hv))).smul hp).mono (by rarith))
  have he : Price (-5*w.fee) (screen (w.m z) (w.p z) (w.v z)) :=
    (hm.mono (by rarith [s.fee])).sub ((price_sym hp hr).mono (by rarith))
  have ht := s.price_test hx
  have h1 := (price_half.mul (price_pair he ht)).smul (price_outer hr hr)
  have h2 := price_sym hr (he.mulVec (ht.mulVec hr))
  have h3 := (price_half.mul (hr.dotZ (ht.mulVec hr))).smul he
  have hh := (h1.sub (h2.mono (by rarith))).add (h3.mono (by rarith))
  exact (s.price_cut hh).mono (by rarith)

/-- Principal block inverse at a point. -/
def P₂ (w : Window) (z : K4) (x : KM) : KM :=
  (w.fine z * (w.n ^ 2 * w.vol z)⁻¹) •
    (if w.secular then complement (w.m z) (w.p z) (w.v z) x
      else virtual (w.m z) (w.p z) (w.v z) (w.q z)⁻¹ x)

/-- Read TT source at a point. -/
def P₁ (w : Window) (z : K4) (x : KM) : SW.Lane KC :=
  fun j => w.fineTT z * (KC.I / 4) * (w.amp z)⁻¹ * w.b z *
    (w.n * w.vol z)⁻¹ * EE.pair (w.h z j) x

omit s in
theorem P₂_sub (w : Window) (z : K4) (a b : KM) :
    P₂ w z (a-b) = P₂ w z a - P₂ w z b := by
  unfold P₂
  split
  · rw [(lin_complement (R := KC) _ _ _).map_sub, smul_sub]
  · rw [(lin_virtual (R := KC) _ _ _ _).map_sub, smul_sub]

omit s in
theorem P₁_sub (w : Window) (z : K4) (a b : KM) :
    P₁ w z (a-b) = P₁ w z a - P₁ w z b := by
  funext j
  simp only [P₁, Pi.sub_apply, (lin_pair (R := KC) _).map_sub, mul_sub]

theorem price_P₂ (hx : Price p x) : Price (p + 2*w.speed - 22*w.fee) (P₂ w z x) := by
  have hd := s.price_inv_n.pow 2
  norm_num only [Nat.cast_ofNat] at hd
  rw [P₂, mul_inv, ← inv_pow]
  have h := (s.toGood.fine_exact s.here).price.mul (hd.mul (s.light_inv_vol z s.here))
  split
  · exact (h.smul (s.price_complement hx)).mono (by rarith)
  · rename_i hs
    exact (h.smul (s.price_virtual (Bool.eq_false_iff.mpr hs) hx)).mono (by rarith [s.fee])

omit s in
theorem price_factor : ExactPrice 0 (KC.I / 4) := by
  have h := ExactPrice.I.div (ExactPrice.complex (c := 4) (by norm_num))
  rwa [map_ofNat, sub_zero] at h

theorem price_P₁ (hs : w.secular = true) (hx : Price p x) :
    Price (p + w.speed - 4*w.fee) (P₁ w z x) := by
  intro j
  have hd := s.price_inv_n.mul (s.light_inv_vol z s.here)
  have hh : Price _ (w.h z j) := s.light_h hs z s.here j
  have h := ((s.toGood.fineTT_exact s.here hs).price.mul price_factor.price).mul
    (s.light_inv_amp hs z s.here)
  rw [P₁, mul_inv]
  exact (((h.mul (s.light_b hs z s.here)).mul hd).mul (price_pair hh hx)).mono (by rarith)

theorem price_principal {f : MF} (hf : Price p (w.F f z)) :
    Price (p + 2*w.speed - 22*w.fee) (w.principal f z) :=
  s.price_P₂ hf

theorem price_make (hs : w.secular = true) {f : MF} (hf : Price p (w.F f z)) :
    Price (p + w.speed - 4*w.fee) (w.make f z) :=
  s.price_P₁ hs hf

variable [SW.Theory] {y f : MF}

theorem P₂_lead (hy : w.Sliced y) :
    P₂ w z (w.n ^ 2 • leadB w y z) = w.fine z • w.rest y z := by
  have hu := s.setup_at
  have ht := hy z s.here
  have hd := mul_ne_zero (pow_ne_zero 2 s.n) (s.vol z s.here)
  rw [P₂, leadB, leading, mul_smul (w.fine z), smul_smul (w.n^2)]
  split
  · rename_i hs
    rw [(lin_complement _ _ _).map_smul, inv_smul_smul₀ hd,
      SW.Theory.complement_symbol hu (s.null hs z s.here) (s.frame hs z s.here) ht.1,
      SW.Theory.cut_slice _ ht, rest, ite_eq_left hs, label_eq, s.toGood.render_mark s.here hs]
  · rename_i hs
    have hq := s.virtual (Bool.eq_false_iff.mpr hs) z s.here
    rw [(lin_virtual _ _ _ _).map_smul, inv_smul_smul₀ hd, Window.q,
      SW.Theory.virtual_symbol hu (inv_mul_cancel₀ hq) ht.1,
      SW.Theory.cut_slice _ ht, rest, ite_eq_right hs]

theorem approx_principal (ha : Approx w z p y f) (hy : w.Sliced y)
    (hr : Price (p + bonus w) (w.rest y z)) :
    Price (p + bonus w + 10^5*w.fee) (w.principal f z - w.rest y z) := by
  have h := s.price_P₂ ha.lead
  rw [P₂_sub, s.P₂_lead hy] at h
  have h' := (s.fine _ s.here).smul hr
  rw [sub_smul, one_smul] at h'
  exact (h.mono (by rarith [s.fee])).sub_trans (h'.mono (by rarith [s.fee]))

theorem P₁_lead (hs : w.secular = true) (hy : w.Sliced y) :
    P₁ w z (w.n ^ 2 • leadB w y z) = 0 := by
  funext j
  rw [P₁, leadB, leading, smul_smul, (lin_pair _).map_smul,
    SW.Theory.pair_tt_symbol s.setup_at (s.null hs _ s.here)
      ((s.frame hs _ s.here).tt j) (hy z s.here).1, smul_zero, mul_zero]
  rfl

variable [Cal.ZoomTheory]

theorem P₁_mid (hs : w.secular = true) (hy : w.SoftM y) :
    P₁ w z ((KC.I * w.n) • midB w y z) = w.fineTT z • w.drive y z := by
  funext j
  rw [P₁, (lin_pair _).map_smul, Pi.smul_apply, s.drive_eq hs hy, smul_eq_mul, smul_eq_mul,
    EE.half, map_inv₀, map_ofNat]
  have := s.n
  have := s.vol z s.here
  field_simp
  rw [KC.I_sq]
  ring

theorem approx_make (hs : w.secular = true) (ha : Approx w z p y f)
    (hy : w.Sliced y) (hy' : w.SoftM y) :
    Price (p + 10^5*w.fee) (w.make f z - w.drive y z) := by
  have h := s.price_P₁ hs (ha.through_mid hs)
  rw [P₁_sub, P₁_sub, s.P₁_lead hs hy, sub_zero, s.P₁_mid hs hy'] at h
  have hf := s.toGood.fineTT_exact s.here hs
  have hm := (Price.I.mul s.price_n).smul ha.price_mid
  have hd := hf.inv.price.smul (s.price_P₁ hs hm)
  rw [s.P₁_mid hs hy', inv_smul_smul₀ hf.ne_zero] at hd
  have h' := (s.fineTT hs _ s.here).smul hd
  rw [sub_smul, one_smul] at h'
  exact (h.mono (by rarith [s.fee])).sub_trans (h'.mono (by rarith [s.fee]))

variable [ArcTheory] [EE.Theory]

omit s in
theorem calibrate (h : w.Good) {Λ : KC} {g : MF} (hg : Regular g) (hf : w.Fits Λ g)
    {D : Set K4} (hd : D ⊆ w.S) (hw : w.Wide D)
    {r} (hr : UniformZ r y) (hs : ∀ x, (y x).IsSymm)
    (ho : w.SoftM y) (hy : w.Sliced y) (hwgt : w.Weight D p y) :
    PriceOn D (p + bonus w + 10^5*w.fee) (w.principal (L Λ g y) - w.rest y) ∧
    (w.secular = true → PriceOn D (p + 10^5*w.fee) (w.make (L Λ g y) - w.drive y)) := by
  have s z (hz : z ∈ D) : Site w z := ⟨h,hd hz⟩
  have ha z hz := (s z hz).approx hg hf hz hw hr hs ho hwgt
  exact ⟨fun z hz => (s z hz).approx_principal (ha z hz) hy (rest_bonus hz hwgt),
    fun he z hz => (s z hz).approx_make he (ha z hz) hy ho⟩

end Site

/-! ## Conversion to and from boosted variables -/

namespace Site
variable [Zoom] {w : Window} {z : K4} (s : Site w z) {c p : ℝ} {y f : MF}
include s

theorem price_render (hs : w.secular = true) {t : SW.Lane KC} (h : Price p t) :
    Price (p-2*w.fee) (w.render z t) := by
  have hh : Price (p + -w.fee) (writeTT (w.h z) t) :=
    Price.sum fun j _ => Price.smul (h j) (s.light_h hs z s.here j)
  exact ((s.light_amp hs z s.here).smul hh).mono (by rarith)

theorem price_label (hs : w.secular = true) (hy : Price p (w.Y y z)) :
    Price (p-4*w.fee) (w.label y z) := by
  intro j
  have hu := s.light_u z s.here
  have hh := (hu.mul (s.light_h hs z s.here j)).mul hu
  exact ((s.light_inv_amp hs z s.here).mul
    (price_half.mul (price_pair hh hy))).mono (by rarith)

/-- Control the whole field from complementary part and labels. -/
theorem price_Y (hr : Price p (w.rest y z))
    (ht : w.secular = true → Price (p + 2*w.fee) (w.label y z)) :
    Price p (w.Y y z) := by
  rw [rest] at hr
  split at hr
  · rename_i hs
    simpa only [sub_add_cancel] using hr.add ((s.price_render hs (ht hs)).mono (by rarith))
  · exact hr

theorem price_rest (hy : Price p (w.Y y z)) : Price (p-6*w.fee) (w.rest y z) := by
  have h := hy.mono (show p-6*w.fee ≤ p by rarith [s.fee])
  rw [rest]
  split
  · rename_i hs
    exact h.sub ((s.price_render hs (s.price_label hs hy)).mono (by rarith))
  · exact h

variable (hb : w.Bounds c)
include hb

theorem fee_le : w.fee ≤ c := by rarith [hb.speed, s.speed_floor, s.fee, s.rate]

theorem c_pos : 0 < c := s.toGood.speed_pos.trans_le hb.speed

theorem Y_in (hy : Price p (y (w.chart z))) : Price (p-4*c) (w.Y y z) :=
  let hj := hb.jac z s.here
  ((hb.e_inv z s.here).smul (hb.scale.smul ((hj.transposeZ.mul hy).mul hj))).mono (by rarith)

theorem Y_out (hy : Price p (w.Y y z)) : Price (p-4*c) (y (w.chart z)) := by
  have hj := hb.jac_inv z s.here
  have hd := Matrix.mul_nonsing_inv _ (s.jac_good _ s.here).isUnit
  have h := hb.scale_inv.smul ((hb.e z s.here).smul hy)
  rw [Y, smul_inv_smul₀ (s.e _ s.here), metric, inv_smul_smul₀ s.scale] at h
  have k := (hj.transposeZ.mul h).mul hj
  rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, hd, Matrix.transpose_one, one_mul,
    mul_assoc, hd, mul_one] at k
  exact k.mono (by rarith)

theorem price_det : Price (-4*c) (w.jac z).det :=
  (hb.jac z s.here).detZ.mono (by rw [Fintype.card_fin]; norm_num)

theorem F_in (hf : Price p (f (w.chart z))) : Price (p-7*c) (w.F f z) :=
  let hj := hb.jac_inv z s.here
  (((hb.e_inv z s.here).mul (s.price_det hb)).smul
    ((hj.mul hf).mul hj.transposeZ)).mono (by rarith)

theorem F_out (hf : Price p (w.F f z)) : Price (p-7*c) (f (w.chart z)) := by
  have hj := hb.jac z s.here
  have hd := Matrix.mul_nonsing_inv _ (s.jac_good _ s.here).isUnit
  have hdet : Price (-4*c) ((w.jac z).det)⁻¹ := by
    simpa using (hb.jac_inv z s.here).detZ
  have h := hdet.smul ((hb.e z s.here).smul hf)
  rw [F, mul_smul, smul_inv_smul₀ (s.e _ s.here), inv_smul_smul₀ (s.jac_good _ s.here)] at h
  have k := (hj.mul h).mul hj.transposeZ
  rw [← mul_assoc, ← mul_assoc, hd, one_mul, mul_assoc, ← Matrix.transpose_mul, hd,
    Matrix.transpose_one, mul_one] at k
  exact k.mono (by rarith)

omit s hb
variable (h : w.Good) {D : Set K4}
include h

theorem weight_in (hb : w.Bounds c) (hd : D ⊆ w.S)
    (hp : PriceOn D (p + 100*c) (fun z => y (w.chart z))) :
    w.Weight D p y := by
  have s z (hz : z ∈ D) : Site w z := ⟨h, hd hz⟩
  have hy z hz := (s z hz).Y_in hb (hp z hz)
  refine ⟨fun z hz => (hy z hz).mono (by rarith [(s z hz).c_pos hb]), ?_⟩
  intro _ z hz
  have t := s z hz
  exact (t.price_rest (hy z hz)).mono (by rarith [t.premium_le,hb.speed,t.fee_le hb,t.c_pos hb])

theorem weight_out (hb : w.Bounds c) (hd : D ⊆ w.S) (hy : w.Weight D p y) :
    PriceOn D (p - 100*c) (fun z => y (w.chart z)) :=
  fun z hz =>
    have t : Site w z := ⟨h, hd hz⟩
    (t.Y_out hb (hy.main z hz)).mono (by rarith [t.c_pos hb])

theorem price_F (hb : w.Bounds c) (hd : D ⊆ w.S)
    (hf : PriceOn D (p + 100*c) (fun z => f (w.chart z))) :
    PriceOn D p (w.F f) :=
  fun z hz =>
    have t : Site w z := ⟨h, hd hz⟩
    (t.F_in hb (hf z hz)).mono (by rarith [t.c_pos hb])

end Site

/-! ## Recovery via the divergence constraint -/

namespace Site

open EE.Spot
variable [Zoom] {w : Window} {z : K4} {c p q : ℝ} {g f : MF} {Λ : KC} {D : Set K4}

section
variable [Cal.ZoomTheory] (s : Site w z) (hg : Regular g) (hf : w.Fits Λ g)
include s hg hf

private theorem price_christ : Price (-w.rate-3*w.fee) (christ (w.metric g) z) := by
  have hu := (s.close_u hg hf).left
  have hd := hf.first z s.here
  intro i j k
  rw [show -w.rate-3*w.fee = 0 + (-2*w.fee + (-w.rate-w.fee)) by rarith]
  exact price_half.mul (Price.sum fun a _ => (hu.entry i a).mul
    ((Price.add (hd j k a) (hd k j a)).sub (hd a j k)))

variable [ArcTheory]

private theorem price_div (hz : z ∈ D) (hw : w.Wide D)
    (h : w.SoftM f) (hp : PriceOn D p (w.F f)) :
    Price (p-w.rate-3*w.fee) (divDen (w.metric g) (w.F f) z) := by
  have hc := s.price_christ hg hf
  have hd := price_dm (s.hol_F h) (hp.subset (hw _ hz))
  intro i
  refine Price.add (Price.sum fun a _ => (Price.mono (hd a a i) (by rarith [s.fee])))
    (Price.sum fun a _ => Price.sum fun b _ => ?_)
  exact (Price.mul (hc i a b) (hp z hz a b)).mono (by rarith)

variable [EE.Theory] (hb : w.Bounds c)
    (hz : z ∈ D) (hw : w.Wide D)
    {r : ℝ} (hr : UniformZ r f) (hs : ∀ x, (f x).IsSymm) (h : w.SoftM f)
    (hd : Price p (Raw.div g f (w.chart z)))
    (hq : PriceOn D q (w.F f)) (hle : q ≤ p - 6*c)
include hb hz hw hr hs h hd hq hle

private theorem price_flux :
    Price (q + 100*w.fee) (w.F f z *ᵥ w.p z) := by
  have h0 := (hb.e_inv z s.here).smul
    ((s.price_det hb).smul ((hb.jac_inv z s.here).mulVec hd))
  rw [← s.div_expansion hg hr hs h] at h0
  have h1 := (h0.mono (by rarith [hle, s.rate, s.fee])).sub (s.price_div hg hf hz hw h hq)
  rw [add_sub_cancel_left] at h1
  have h2 := (ExactPrice.I.inv.price.mul s.price_inv_n).smul h1
  rw [← mul_inv, inv_smul_smul₀ (mul_ne_zero KC.I_ne_zero s.n)] at h2
  have he : Price _ (w.F f z *ᵥ (w.k z - w.p z)) :=
    (hq z hz).mulVec (s.close_k z s.here)
  rw [Matrix.mulVec_sub] at he
  have ht : Price (q + 100*w.fee) (w.F f z *ᵥ w.k z) :=
    h2.mono (by rarith [s.speed_floor, s.fee])
  simpa only [sub_sub_cancel] using ht.sub (he.mono (by rarith [s.slack_le, s.fee]))

private theorem improve [SW.Theory] (ht : Price p (w.tested f z)) :
    Price (q+w.fee) (w.F f z) := by
  have hp := s.light_p z s.here
  have hv := s.light_v z s.here
  have h0 := s.price_flux hg hf hb hz hw hr hs h hd hq hle
  have h1 := (price_half.mul (hp.dotZ h0)).smul hv
  have h2 := price_sym hv ((h0.mono (by rarith [s.fee])).sub h1)
  rw [← SW.Theory.test_decomp (w.p z) (w.v z) _ (F_symm (hs _))]
  exact (ht.mono (by rarith [hle, s.fee_le hb, s.c_pos hb])).add
    (h2.mono (by rarith [s.fee]))

end

theorem recover [Cal.ZoomTheory] [ArcTheory] [EE.Theory] [SW.Theory]
    (hw : w.Good) (hg : Regular g) (hf : w.Fits Λ g)
    (hb : w.Bounds c) (hd : D ⊆ w.S) (hw' : w.Wide D)
    {r} (hr : UniformZ r f) (hs : ∀ x, (f x).IsSymm) (h : w.SoftM f)
    (h0 : ∃ p, PriceOn D p (fun z => f (w.chart z)))
    (ht : PriceOn D p (w.tested f)) (hdiv : PriceOn D p (fun z => Raw.div g f (w.chart z))) :
    PriceOn D (p - 100*c) (fun z => f (w.chart z)) := by
  have s z (hz : z ∈ D) : Site w z := ⟨hw,hd hz⟩
  have hp : PriceOn D (p - 6*c) (w.F f) := by
    obtain ⟨a,ha⟩ := h0
    apply bootstrap (fun q => PriceOn D q (w.F f)) hw.fee
    · exact ⟨a-7*c, fun z hz => (s z hz).F_in hb (ha z hz)⟩
    intro q hq
    rcases le_total (p - 6*c) q with hle | hle
    · exact hq.mono ((min_le_left ..).trans hle)
    intro z hz
    exact ((s z hz).improve hg hf hb hz hw' hr hs h (hdiv z hz) hq hle (ht z hz)).mono
      (min_le_right ..)
  exact fun z hz => ((s z hz).F_out hb (hp z hz)).mono (by rarith [(s z hz).c_pos hb])

end Site

end Window
end

/-!
# WKB oscillator inversion

Proof of `Axis.Booster`. The calibration estimates for the local operator are
above; we now use these in the one-dimensional inverse. In the resonant
case using actual paths the primitive transports TT data; the averaging term
is important for recovering the input (hence contraction). And it works
without any price bound on derivatives of switches.

Recovery of the tested equations is exact from an exact fixed point;
in the version with small TT data it gives a price estimate. Here we need
the formulas for the answer in a germ along the ruling to get the derivative
but we need the equations with the seed and the slice condition only
in that same window.
-/

open ZoomCalc Raw SW

/-! ## One-dimensional calculus -/

namespace Rail.Good

variable [Zoom] {r : Rail} {fee : ℝ} {D : Set K4} {z : K4} (h : r.Good fee D z)
  {f g : K → SW.Lane KC}
include h

omit h in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis.Rail.take_sub (r : Rail)
    (f g : K → SW.Lane KC) (t : K) :
    r.take (f - g) t = r.take f t - r.take g t := by
  simp only [take, Pi.sub_apply, smul_sub, integralZ_sub]
  rw [sub_add_sub_comm]

private theorem switch' : LiftsOn (fun t => 1 - r.switch t) r.domain :=
  (LiftsOn.const 1).sub h.switch

variable [IntegrationTheory]

theorem hasDifZ_take (hf : LiftsOn f r.domain) :
    HasDifZ (r.take f) r.now 1 (f r.now) := by
  have s := (hasDifZ_primitive (h.switch.smul hf) h.left h.near).add
    (hasDifZ_primitive (h.switch'.smul hf) h.right h.near)
  rwa [← add_smul, add_sub_cancel, one_smul] at s

/-- Primitive of derivative, via integration by parts. -/
theorem take_d (hf : LiftsOn f r.domain) (hg : LiftsOn g r.domain)
    (hd : ∀ t ∈ r.domain, HasDifZ f t 1 (g t)) :
    r.take g r.now = f r.now - r.average f := by
  have hu : Set.uIcc r.left r.right ⊆ r.domain :=
    Set.uIcc_subset_uIcc_union_uIcc.trans (Set.union_subset h.left (by rw [Set.uIcc_comm]; exact h.right))
  have hr := integralZ_eq_sub (hf.mono h.right) (hg.mono h.right)
    (fun t ht => hd t (h.right (Set.uIoo_subset_uIcc_self ht)))
  have hs := h.switch.smul hg
  have hk := integralZ_eq_sub ((h.switch.smul hf).mono hu)
    (((h.slope.smul hf).add hs).mono hu) (fun t ht =>
      let e := hu (Set.uIoo_subset_uIcc_self ht)
      (h.hasDifZ t e).smul (hd t e))
  rw [integralZ_add, ← eq_sub_iff_add_eq'] at hk
  rw [take, ← boxZ_add_k (hs.mono (Set.union_subset hu h.right)), hk]
  simp only [average, sub_smul, one_smul, integralZ_sub, hr]
  abel

theorem price_take [GenericTheory] (hfee : 0 ≤ fee) (hf : LiftsOn f r.domain)
    {p} (hp : PriceOn r.samples p f) : Price (p - 2*fee) (r.take f r.now) := by
  rw [show p - 2*fee = -fee + (-fee + p) by rarith]
  apply Price.add
  · apply price_integralZ_finite
    · rw [boxZ_mass_k]; exact h.price_left
    · rw [boxZ_set_k]; exact (h.switch.smul hf).mono h.left
    rw [boxZ_set_k]
    intro t ht
    by_cases hz : r.switch t = 0
    · rw [hz, zero_smul]; exact Price.zero
    exact (h.price_switch t (h.left ht)).smul (hp t (.inl ⟨ht,hz⟩))
  · apply price_integralZ_finite
    · rw [boxZ_mass_k]; exact h.price_right
    · rw [boxZ_set_k]; exact (h.switch'.smul hf).mono h.right
    rw [boxZ_set_k]
    intro t ht
    by_cases hz : r.switch t = 1
    · rw [hz, sub_self, zero_smul]; exact Price.zero
    exact ((Price.one.mono (neg_nonpos.mpr hfee)).sub
      (h.price_switch t (h.right ht))).smul (hp t (.inr ⟨ht,hz⟩))

end Rail.Good

namespace Window

variable [Zoom] {w : Window} {z : K4} {y f a seed : MF} {r : Rail}

/-! ## Liftability on rails -/

namespace Good

open scoped Matrix

private theorem lift_trans {S} (hy : LiftsOn y S) : LiftsOn (fun t => (y t)ᵀ) S :=
  .matrix fun i j => hy.entry j i

private theorem lift_pair {S} (hy : LiftsOn y S) (hf : LiftsOn f S) :
    LiftsOn (fun t => EE.pair (y t) (f t)) S :=
  .sum fun i _ => .sum fun j _ => (hy.entry i j).mul (hf.entry i j)

variable (h : w.Good)
include h

theorem lifts_Y (hy : Lifts y) : LiftsOn (w.Y y) w.S :=
  let hj := h.jac.lifts
  let he := hy.comp h.chart.lifts (fun _ _ => trivial)
  h.lifts_inv_e.smul ((LiftsOn.const w.scale).smul (((lift_trans hj).mul he).mul hj))

theorem lifts_F (hf : Lifts f) : LiftsOn (w.F f) w.S := by
  have hd : LiftsOn (fun z => (w.jac z).det) w.S := by
    obtain ⟨g,hg⟩ := h.jac.lifts
    exact ⟨fun t => (g t).det, fun _ hz _ ht => (hg hz ht).det⟩
  have hj := h.jac_inv.lifts
  have he := hf.comp h.chart.lifts (fun _ _ => trivial)
  exact (h.lifts_inv_e.mul hd).smul ((hj.mul he).mul (lift_trans hj))

theorem lifts_label (hs : w.secular = true) (hy : Lifts y) :
    LiftsOn (w.label y) w.S :=
  let hu := h.lifts_u hs
  (h.inv_amp hs).lifts.smul (.pi fun j => (LiftsOn.const EE.half).mul
    (lift_pair ((hu.mul ((h.h hs).lifts.apply j)).mul hu) (h.lifts_Y hy)))

theorem lifts_make (hs : w.secular = true) (hf : Lifts f) :
    LiftsOn (w.make f) w.S := by
  have hv : LiftsOn (fun z => (w.n * w.vol z)⁻¹) w.S := by
    simp only [mul_inv]
    exact (LiftsOn.const _).mul (h.lifts_inv_vol hs)
  have ha := ((h.lifts_fineTT hs).mul (.const (KC.I / 4))).mul (h.inv_amp hs).lifts
  exact .pi fun j => ((ha.mul (h.lifts_b hs)).mul hv).mul
    (lift_pair ((h.h hs).lifts.apply j) (h.lifts_F hf))

end Good

/-! ## TT formulas -/

namespace Good

variable [SW.Theory] (h : w.Good) (hz : z ∈ w.S) (hy : w.Sliced y)
    (ha : w.Answers y f a) (hs : w.secular = true)
include h hz hy hs

private theorem answer_label {t}
    (he : w.Y a z = w.taper z • (w.algebraic y f z - w.render z t)) :
    w.label a z = w.taper z • (w.label y z - t) := by
  rw [label_eq, he, algebraic, slice_eq (hy z hz), (w.lin_mark z).map_smul,
    (w.lin_mark z).map_sub, (w.lin_mark z).map_sub, h.mark_render hz hs,
    h.mark_principal hz hs, sub_zero, label_eq]

include ha

theorem label_plugged (hr : w.rail z = none) :
    w.label a z = w.taper z • (w.label y z - w.socket z • w.make f z) :=
  h.answer_label hz hy hs (ha.plugged hs z hz hr)

theorem label_along (hr : w.rail z = some r) :
    w.label a z = w.taper z •
      (w.label y z - r.average (fun t => w.label y (r.curve t)) -
        r.take (fun t => w.make f (r.curve t)) r.now) := by
  rw [h.answer_label hz hy hs (h.answers_along ha hz hs hr), sub_add_eq_sub_sub]

end Good

/-! ## Price estimates on the step -/

namespace Good

open Site

variable {D : Set K4} {p : ℝ}
    [SW.Theory] [IntegrationTheory] [GenericTheory] (h : w.Good)
include h

omit [IntegrationTheory] [GenericTheory] in
theorem estimate_rest (hd : D ⊆ w.S) (ha : w.Answers y f a) (hy : w.Sliced y)
    (hp : PriceOn D (p + w.fee) (w.principal f - w.rest y)) :
    PriceOn D p (w.rest a) := by
  intro z hz
  have he := hd hz
  have hh := (hp z hz).neg
  rw [Pi.sub_apply, neg_sub] at hh
  rw [h.answers_rest_of_slice ha he (hy z he)]
  exact ((h.light_taper z he).smul hh).mono (by rarith)

/-- If the TT block is inverted to the requisite accuracy on the paths,
the label has requisite price. The derivative test involves prices only
on points sampled by the primitive. -/
theorem estimate_label (hd : D ⊆ w.S) (ha : w.Answers y f a)
    (ly : Lifts y) (hy : w.Sliced y) (lf : Lifts f)
    (hb : w.secular = true → ∀ z ∈ D, w.rail z = none →
      Price (p + 3*w.fee) (w.label y z - w.socket z • w.make f z))
    (hc : w.secular = true → ∀ z ∈ D, ∀ r, w.rail z = some r →
      ∃ d, LiftsOn d r.domain ∧
        (∀ t ∈ r.domain, HasDifZ (fun t => w.label y (r.curve t)) t 1 (d t)) ∧
        PriceOn r.samples (p + 5*w.fee) (fun t => d t - w.make f (r.curve t))) :
    w.secular = true → PriceOn D (p + 2*w.fee) (w.label a) := by
  intro hs z hz
  have he := hd hz
  have ht := h.light_taper z he
  cases ho : w.rail z with
  | none =>
    rw [h.label_plugged he hy ha hs ho]
    exact (ht.smul (hb hs z hz ho)).mono (by rarith)
  | some r =>
    have hg := h.rail hs z he r ho
    obtain ⟨d, ld, hder, hd⟩ := hc hs z hz r ho
    have hk := hg.take_d ((h.lifts_label hs ly).comp hg.curve hg.maps) ld hder
    rw [hg.here] at hk
    rw [h.label_along he hy ha hs ho, ← hk, ← Rail.take_sub]
    exact (ht.smul (hg.price_take h.fee.le
      (ld.sub ((h.lifts_make hs lf).comp hg.curve hg.maps)) hd)).mono (by rarith)

theorem bound_label (hd : D ⊆ w.S) (hc : w.Closed D)
    (ha : w.Answers 0 f a) (lf : Lifts f)
    (hm : w.secular = true → PriceOn D (p + 5*w.fee) (w.make f)) :
    w.secular = true → PriceOn D (p + 2*w.fee) (w.label a) := by
  apply h.estimate_label hd ha (LiftsOn.const 0) .zero lf
  · rw [w.lin_label.map_zero]
    intro hs z hz ho
    rw [Pi.zero_apply, zero_sub]
    exact ((h.socket hs z (hd hz) ho).2.smul (hm hs z hz)).neg.mono (by rarith [h.fee])
  · rw [w.lin_label.map_zero]
    intro hs z hz r ho
    refine ⟨_, LiftsOn.const 0, fun _ _ => HasDifZ.const 0, ?_⟩
    intro t ht
    simp only [zero_sub]
    exact (hm hs _ (hc hs z hz r ho ht)).neg

theorem unweighted (hd : D ⊆ w.S) (hc : w.Closed D) (ha : w.Answers 0 f a) (lf : Lifts f)
    (hp : PriceOn D p (w.principal f)) (hm : w.secular = true → PriceOn D p (w.make f)) :
    PriceOn D (p - 6*w.fee) (w.Y a) := by
  have hr : PriceOn D (p - 6*w.fee) (w.rest a) := by
    apply h.estimate_rest hd ha .zero
    rw [w.lin_rest.map_zero, sub_zero]
    exact hp.mono (by rarith [h.fee])
  intro z hz
  have s : Site w z := ⟨h,hd hz⟩
  apply s.price_Y (hr z hz)
  exact fun hs => h.bound_label hd hc ha lf (fun hs => (hm hs).mono (by rarith [h.fee])) hs z hz

omit [IntegrationTheory] [GenericTheory] in
theorem estimate (hd : D ⊆ w.S) (ha : w.Answers y f a) (hy : w.Sliced y)
    (hp : PriceOn D (p + bonus w + w.fee) (w.principal f - w.rest y))
    (ht : w.secular = true → PriceOn D (p + 2*w.fee) (w.label a)) :
    w.Weight D p a := by
  have hr := h.estimate_rest hd ha hy hp
  refine ⟨?_, fun hs => by simpa only [bonus, ite_eq_left hs] using hr⟩
  intro z hz
  have he := hd hz
  have s : Site w z := ⟨h,he⟩
  apply s.price_Y ((hr z hz).mono (by rarith [s.bonus_nonneg]))
  exact fun hs => ht hs z hz

theorem bound (hd : D ⊆ w.S) (hc : w.Closed D)
    (ha : w.Answers 0 f a) (lf : Lifts f) (hp : PriceOn D p (w.F f)) :
    w.Weight D p a := by
  have s z (hz : z ∈ D) : Site w z := ⟨h, hd hz⟩
  have hm (hs : w.secular = true) : PriceOn D (p + 5*w.fee) (w.make f) := by
    intro z hz
    exact ((s z hz).price_make hs (hp z hz)).mono (by rarith [(s z hz).speed_floor,h.rate,h.fee])
  apply h.estimate hd ha .zero
  · rw [w.lin_rest.map_zero, sub_zero]
    intro z hz
    have t := s z hz
    exact (t.price_principal (hp z hz)).mono (by rarith [t.room,h.rate,h.fee,t.bonus_nonneg])
  exact h.bound_label hd hc ha lf hm

theorem contract [Cal.ZoomTheory] [ArcTheory] [EE.Theory]
    {Λ : KC} {g : MF} (hg : Regular g) (hf : w.Fits Λ g)
    (hd : D ⊆ w.S) (hw : w.Wide D) (hc : w.Closed D)
    (ha : w.Answers y (L Λ g y) a) (lf : Lifts (L Λ g y))
    {r} (hr : UniformZ r y) (hs : ∀ x, (y x).IsSymm) (ho : w.SoftM y) (hy : w.Sliced y)
    (hp : w.Weight D p y) (ht : w.Tracks D p y) :
    w.Weight D (p + w.fee) a := by
  obtain ⟨hp',hm⟩ := calibrate h hg hf hd hw hr hs ho hy hp
  apply h.estimate hd ha hy (hp'.mono (by rarith [h.fee]))
  apply h.estimate_label hd ha hr.lifts hy lf
  · intro hs z hz hn
    have hb := ht.socket hs z hz hn
    have he := (h.socket hs z (hd hz) hn).2.smul (hm hs z hz)
    rw [Pi.sub_apply, smul_sub] at he
    have he' := ((he.mono (by rarith [h.fee])).add hb).neg
    rw [sub_add_sub_cancel, neg_sub] at he'
    exact he'.mono (by rarith [h.fee])
  · intro hs z hz r hn
    obtain ⟨d, ld, hder, hd⟩ := ht.along hs z hz r hn
    refine ⟨d, ld, hder, ?_⟩
    intro t ht
    have he := hm hs _ (hc hs z hz r hn ht)
    have he' := (hd t ht).sub (he.mono (by rarith [h.fee]))
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right] at he'
    exact he'.mono (by rarith [h.fee])

end Good

/-! ## Testing at a fixed point -/

namespace Good

variable [SW.Theory] (h : w.Good) (ha : w.Answers y f a) (hy : w.Sliced y)
    (lf : Lifts f) (he : y = seed + a) (hz : z ∈ w.S)
include h ha hy he hz

theorem principal_eq (ht : w.taper z = 1) : w.principal f z = w.rest seed z :=
  h.answers_principal ha hz (hy z hz) ht (by rw [he,w.lin_rest.map_add,Pi.add_apply])

omit ha in
private theorem seed_label (hs : w.secular = true) {u}
    (hu : w.Y a z = w.taper z • (w.algebraic y f z - w.render z u))
    (ht : w.taper z = 1) : u = w.label seed z := by
  have ha := h.answer_label hz hy hs hu
  rw [ht, one_smul, he, w.lin_label.map_add, Pi.add_apply, eq_sub_iff_add_eq] at ha
  exact add_left_cancel (ha.trans (add_comm ..))

variable [IntegrationTheory]
include lf

/-- TT transport is imposed exactly, by differentiating in a ruling germ. -/
theorem derivative (hs : w.secular = true) (hr : w.rail z = some r)
    (ht : NearZ r.now {t | w.taper (r.curve t) = 1}) :
    HasDifZ (fun t => w.label seed (r.curve t)) r.now 1 (w.make f z) := by
  have hg := h.rail hs z hz r hr
  have hd := (HasDifZ.const (r.average (fun t => w.label y (r.curve t)))).add
    (hg.hasDifZ_take ((h.lifts_make hs lf).comp hg.curve hg.maps))
  rw [zero_add, hg.here] at hd
  apply hd.congr
  exact (hg.near.inter (ht.inter (ha.along hs z hz r hr))).mono
    (fun _ h0 => h.seed_label hy he (hg.maps h0.1) hs h0.2.2 h0.2.1)

theorem price_make_of_pale (hs : w.secular = true) {p} (hp : w.Pale z seed p) :
    Price (p + 4*w.speed) ((w.b z)⁻¹ • w.make f z) := by
  obtain ⟨d,hc,hp⟩ := hp
  cases hr : w.rail z with
  | none =>
    have hh := h.seed_label hy he hz hs (ha.plugged hs z hz hr) hc.taper
    rw [hc.socket hs hr] at hh
    rw [(smul_eq_zero.mp hh).resolve_left (h.socket hs z hz hr).1, smul_zero]
    exact Price.zero
  | some r =>
    obtain ⟨ht,hd⟩ := hc.along hs r hr
    rwa [← (h.derivative ha hy lf he hz hs hr ht).difZ, hd.difZ]

omit [SW.Theory] ha hy lf he [IntegrationTheory] in
private theorem unmake (hs : w.secular = true) (f : MF) (j : Fin 2) :
    EE.pair (w.h z j) (w.F f z) =
      (w.n * w.vol z) * w.amp z * (w.fineTT z * (KC.I / 4))⁻¹ *
        ((w.b z)⁻¹ • w.make f z) j := by
  have h1 := h.n
  have h2 := h.vol z hz
  have h3 := h.amp_ne hs z hz
  have h4 := h.b_ne hs z hz
  have h5 := (h.fineTT_exact hz hs).ne_zero
  have h6 := KC.I_ne_zero
  rw [Pi.smul_apply, smul_eq_mul, make]
  field_simp

theorem tested_small {p} (hp : w.Pale z seed p) : Price p (w.tested f z) := by
  have h0 : w.principal f z = 0 := by
    obtain ⟨_,hc,_⟩ := hp
    rw [h.principal_eq ha hy he hz hc.taper, hc.rest]
  refine (h.price_tested_of_principal hz h0 (p := p + 3*w.fee) ?_).mono (by rarith)
  intro hs j
  have hm := h.price_make_of_pale ha hy lf he hz hs hp
  have hn := (h.price_n.mul (h.light_vol z hz)).mul (h.light_amp hs z hz)
  have ht := ((h.fineTT_exact hz hs).mul Site.price_factor).inv.price
  have s : Site w z := ⟨h,hz⟩
  rw [h.unmake hz hs]
  exact ((hn.mul ht).mul (hm j)).mono (by rarith [s.speed_floor,h.fee,h.rate])

theorem tested_zero (hc : w.Clear z seed) : w.tested f z = 0 :=
  zero_of_price fun p => h.tested_small ha hy lf he hz (hc.pale p)

end Good
end Window

/-! ## Provider -/

theorem makeBooster [ArcTheory] [GenericTheory] [IntegrationTheory]
    [Cal.ZoomTheory] [EE.Theory] [SW.Theory] : Booster where
  calibrate h _ _ g f _ d w _ _ _ r s o y p :=
    Window.Site.calibrate h g f d w r s o y p
  sliced h _ _ _ a := h.answers_sliced a
  contract h _ _ g f _ d w c _ _ a l _ r s o y _ p t :=
    h.contract g f d w c a l r s o y p t
  bound h _ d c _ _ a l _ p := h.bound d c a l p
  tested_zero h _ _ _ _ a y l e _ z c := h.tested_zero a y l e z c
  tested_small h _ _ _ _ a y l e _ z _ p := h.tested_small a y l e z p
  principal_eq h _ _ _ _ a y e _ z t := h.principal_eq a y e z t
  derivative h _ _ _ _ a y l e _ z s _ r t := h.derivative a y l e z s r t
  recover h _ _ g f _ b _ d w _ _ r s o p _ t v :=
    Window.Site.recover h g f b d w r s o p t v
  weight_in h _ b _ d _ _ p := Window.Site.weight_in h b d p
  weight_out h _ b _ d _ _ p := Window.Site.weight_out h b d p
  price_F h _ b _ d _ _ p := Window.Site.price_F h b d p

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Axis.makeBooster

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis
