module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Osc.Paths
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Wave.Cycle
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleSystem
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Symplectic

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Wave
open Osc ReturnMap
open Set Filter Triple Geographic Symp NC
open scoped Topology Real FastNormed FastBox FastBoxCLM FastCoord FastExterior

set_option maxSynthPendingDepth 3

-- Treat several substantial formulas through their API; avoid unfolding
-- them when comparing by definitional equality during elaboration.
attribute [local irreducible] Osc.rays Kepler.osc Kepler.Point.dilate RegSys.join

/-! ## Radial equation -/

namespace Radial

/-- Data for the scaled radius equation: (δ and η, length ℓ, target). -/
abbrev Input := Small × ℝ × ℝ

def equation (x : ℝ × Input) :=
  let y := x.2
  let ℓ := y.2.1
  x.1 - y.2.2 - ℓ * (y.1.2 + y.1.1 * Real.log (x.1 / ℓ))

def solve (y : Input) := rootNear (fun r => equation (r, y)) y.2.2

lemma at_zero (x ℓ t : ℝ) : equation (x, 0, ℓ, t) = x - t := by
  change x - t - ℓ * (0 + 0 * _) = _
  rw [zero_mul, add_zero, mul_zero, sub_zero]

lemma solves {ℓ t : ℝ} (hl : 0 < ℓ) (ht : 0 < t) :
    Solves equation solve (0, ℓ, t) t := by
  refine solves_near ?_ (continuous_snd.snd.tendsto _) ?_ ?_
  · have h := NCAt.id (x := (t, (0 : Small), ℓ, t))
    have hg := (h.oscFst.div h.oscSnd.oscSnd.oscFst hl.ne').log (div_pos ht hl).ne'
    have hp := h.oscSnd.oscFst
    exact (h.oscFst.sub h.oscSnd.oscSnd.oscSnd).sub
      (h.oscSnd.oscSnd.oscFst.mul (hp.oscSnd.add (hp.oscFst.mul hg)))
  · rw [at_zero, sub_self]
  · simp only [at_zero]
    rw [((hasDerivAt_id' _).sub_const t).deriv]
    exact one_ne_zero

end Radial

/-! ## New canonical variables -/

/-- (((j,β),z),(T,b)). j is an action; β, a transverse phase; z,
geographic variables; T, a clock variable; b, minus energy. -/
abbrev Y := Peel.Ext Z

def Y.mapZ (f : Z → Z) (y : Y) : Y :=
  ((y.1.1, f y.1.2), y.2)

def Y.setT (T : ℝ) (y : Y) : Y :=
  (y.1, T, y.2.2)

/-- Unit clock direction. -/
def unitT : Y := (0, 1, 0)

/-- Unit phase direction. -/
def unitβ : Y := (((0, 1), 0), 0)

/-- Masses plus canonical coordinates. -/
abbrev State := M × Y

namespace State

abbrev m (x : State) := x.1
abbrev j (x : State) := x.2.1.1.1
abbrev β (x : State) := x.2.1.1.2
abbrev z (x : State) := x.2.1.2
abbrev T (x : State) := x.2.2.1
abbrev b (x : State) := x.2.2.2

lemma nc_m {x : State} : NCAt m x := NCAt.id.oscFst
lemma nc_j {x : State} : NCAt j x := NCAt.id.oscSnd.oscFst.oscFst.oscFst
lemma nc_β {x : State} : NCAt β x := NCAt.id.oscSnd.oscFst.oscFst.oscSnd
lemma nc_z {x : State} : NCAt z x := NCAt.id.oscSnd.oscFst.oscSnd
lemma nc_T {x : State} : NCAt T x := NCAt.id.oscSnd.oscSnd.oscFst
lemma nc_b {x : State} : NCAt b x := NCAt.id.oscSnd.oscSnd.oscSnd

def mapZ (f : Z → Z) (x : State) : State := (x.m, x.2.mapZ f)

def setT (t : ℝ) (x : State) : State := (x.m, x.2.setT t)
def setβ (a : ℝ) (x : State) : State := (x.m, ((x.j, a), x.z), x.T, x.b)

variable (s : Split) (x : State)

def k := s.k x.m
def κ := s.kappa x.m
def freq := (pole s).freq x.m x.j
def e := (pole s).e x.m x.j
def w := √(-2 * (x.e s + x.b))
/-- Outer length scale (not a binary angular momentum). -/
def ℓ := x.κ s / (x.w s) ^ 2
def shape : Shape := (x.m, x.w s, x.j, x.z, x.b)

/-- Open range for the asymptotic data. -/
structure Valid (x : State) : Prop where
  shape : (x.shape s).Valid
  speed : 0 < x.w s

namespace Valid

variable {s : Split} {x : State} (hx : x.Valid s)
include hx

lemma mass : x.m.Pos := hx.shape.mass

lemma k : 0 < x.k s := s.k_pos hx.mass

lemma κ : 0 < x.κ s := s.kappa_pos hx.mass

lemma j : 0 < x.j := (norm_nonneg _).trans_lt hx.shape.momentum

lemma sq : 0 < -2 * (x.e s + x.b) := Real.sqrt_pos.mp hx.speed

lemma freq : 0 < x.freq s := div_pos (pow_pos hx.k _) (pow_pos hx.j _)

lemma ℓ : 0 < x.ℓ s := div_pos hx.κ (pow_pos hx.speed _)

lemma w_sq : (x.w s) ^ 2 = -2 * (x.e s + x.b) :=
  Real.sq_sqrt hx.sq.le

lemma limit : (x.shape s).Limit s where
  toValid := hx.shape
  energy := by
    change x.e s = -x.b - (x.w s) ^ 2 / 2
    rw [hx.w_sq]
    est

lemma nc_k : NCAt (State.k s) x := nc_m.oscPost (s.ncAt_k hx.mass)
lemma nc_κ : NCAt (State.κ s) x := nc_m.oscPost (s.ncAt_kappa hx.mass)

lemma nc_freq : NCAt (State.freq s) x :=
  (hx.nc_k.pow 2).div (nc_j.pow 3) (pow_ne_zero _ hx.j.ne')

lemma nc_e : NCAt (e s) x :=
  have ht : NCAt (fun _ => (2 : ℝ)) x := by nc
  (hx.nc_k.pow 2).neg.div (ht.mul (nc_j.pow 2))
    (mul_ne_zero two_ne_zero (pow_ne_zero _ hx.j.ne'))

lemma nc_w : NCAt (w s) x :=
  have ht : NCAt (fun _ => (-2 : ℝ)) x := by nc
  (ht.mul (hx.nc_e.add nc_b)).sqrt hx.sq.ne'

lemma nc_ℓ : NCAt (State.ℓ s) x :=
  hx.nc_κ.div (hx.nc_w.pow 2) (pow_ne_zero _ hx.speed.ne')

lemma nc_shape : NCAt (State.shape s) x :=
  nc_m.oscPair (hx.nc_w.oscPair (nc_j.oscPair (nc_z.oscPair nc_b)))

lemma eventually : ∀ᶠ y in 𝓝 x, y.Valid s := by
  filter_upwards [hx.nc_shape.continuousAt.eventually hx.shape.eventually,
    hx.nc_w.continuousAt.eventually (lt_mem_nhds hx.speed)]
  exact fun _ => Valid.mk

end Valid
end State

/-! ## Compactified chart -/

/-- Arguments in the compactified chart.
`(((δ,η),u,m),y)` where `θ = n·period + u`. -/
abbrev Chart := Args M Y

def packet (p : Small) (u : ℝ) (x : State) : Chart := ((p, u, x.m), x.2)
def edge (u : ℝ) (x : State) : Chart := packet 0 u x

namespace Chart

abbrev δ (a : Chart) := a.1.1.1
abbrev u (a : Chart) := a.1.2.1
abbrev x (a : Chart) : State := (a.1.2.2, a.2)

variable (s : Split) (a : Chart)

def target := (period + a.δ * (a.u + a.x.β)) * (a.x.w s / a.x.freq s)
def input : Radial.Input := (a.1.1, a.x.ℓ s, a.target s)

/-- Scaled radius. -/
def R := Radial.solve (a.input s)

/-- Inverse radius. -/
def σ := a.δ / a.R s

/-- Radial momentum. -/
def p := a.x.w s + a.σ s * (a.x.κ s / a.x.w s)

def temp (s : Split) (q : ℝ × Chart) : Core :=
  let a := q.2
  (a.σ s, (a.x.m, a.p s, q.1, a.x.z, a.x.b), trig a.u)

def constraint (s : Split) (q : ℝ × Chart) := (temp s q).K s

/-- Solved action. -/
def L := rootNear (fun l => constraint s (l, a)) a.x.j

/-- Lift to compactified oscillator variables. -/
def point := temp s (a.L s, a)

/-- Reciprocal divided difference of e between j and L. -/
def factor := 2 * (a.x.j * a.L s) ^ 2 / ((a.x.k s) ^ 2 * (a.x.j + a.L s))

def rem := (a.x.κ s / a.x.w s) ^ 2 / 2 + (a.point s).F s

/-- Regular part: for Hamiltonian j – L we have j – L = δ² H. -/
def H := a.factor s * a.rem s / (a.R s) ^ 2

/-- Open domain through the radial solve. -/
structure Ready (a : Chart) : Prop where
  valid : a.x.Valid s
  radial : Solves Radial.equation Radial.solve (a.input s) (a.R s)
  pos : 0 < a.R s
  large : a.δ * a.x.ℓ s < a.R s

/-- Open domain through both solves (radius, action). -/
structure Good (a : Chart) : Prop extends Ready s a where
  solves : Solves (constraint s) (L s) a (a.L s)
  nice : (a.point s).Nice s

/-! ### Regularity -/

variable {s a}

lemma nc_x : NCAt x a := NCAt.id.oscFst.oscSnd.oscSnd.oscPair NCAt.id.oscSnd
lemma nc_δ : NCAt δ a := NCAt.id.oscFst.oscFst.oscFst
lemma nc_u : NCAt u a := NCAt.id.oscFst.oscSnd.oscFst
lemma nc_j : NCAt (fun a => a.x.j) a := nc_x.oscPost State.nc_j

namespace Ready

variable (ha : a.Ready s)
include ha

lemma nc_ℓ : NCAt (fun a => a.x.ℓ s) a := nc_x.oscPost ha.valid.nc_ℓ
lemma nc_w : NCAt (fun a => a.x.w s) a := nc_x.oscPost ha.valid.nc_w
lemma nc_freq : NCAt (fun a => a.x.freq s) a := nc_x.oscPost ha.valid.nc_freq

lemma nc_target : NCAt (target s) a :=
  ((NCAt.const nc_period).add (nc_δ.mul (nc_u.add (nc_x.oscPost State.nc_β)))).mul
    (ha.nc_w.div ha.nc_freq ha.valid.freq.ne')

lemma nc_input : NCAt (input s) a :=
  NCAt.id.oscFst.oscFst.oscPair (ha.nc_ℓ.oscPair ha.nc_target)

lemma nc_R : NCAt (R s) a :=
  ha.nc_input.oscPost ha.radial.nc

lemma nc_σ : NCAt (σ s) a := nc_δ.div ha.nc_R ha.pos.ne'

lemma nc_ratio : NCAt (fun a => a.x.κ s / a.x.w s) a :=
  (nc_x.oscPost ha.valid.nc_κ).div ha.nc_w ha.valid.speed.ne'

lemma nc_p : NCAt (p s) a := ha.nc_w.add (ha.nc_σ.mul ha.nc_ratio)

lemma nc_temp (l) : NCAt (temp s) (l, a) := by
  have h := NCAt.id (x := (l, a))
  have hx := h.oscSnd.oscPost nc_x
  have hz := (hx.oscPost State.nc_z).oscPair (hx.oscPost State.nc_b)
  have hs := hx.oscFst.oscPair ((h.oscSnd.oscPost ha.nc_p).oscPair (h.oscFst.oscPair hz))
  exact (h.oscSnd.oscPost ha.nc_σ).oscPair
    (hs.oscPair ((h.oscSnd.oscPost nc_u).oscPost nc_trig))

lemma eventually : ∀ᶠ a in 𝓝 a, a.Ready s := by
  filter_upwards [nc_x.continuousAt.eventually ha.valid.eventually,
    ha.nc_input.continuousAt.eventually ha.radial.eventually,
    ha.nc_R.continuousAt.eventually (lt_mem_nhds ha.pos),
    (nc_δ.mul ha.nc_ℓ).continuousAt.eventually_lt ha.nc_R.continuousAt ha.large]
  exact fun _ => Ready.mk

end Ready

private lemma nc_two : NCAt (fun _ => (2 : ℝ)) a := by nc

namespace Good

variable (ha : a.Good s)
include ha

lemma K : (a.point s).K s = 0 := ha.solves.eqn.self_of_nhds

lemma L_pos : 0 < a.L s := ha.nice.toValid.L_pos

lemma nc_L : NCAt (L s) a := ha.solves.nc

lemma nc_point : NCAt (point s) a :=
  (ha.nc_L.oscPair NCAt.id).oscPost (ha.nc_temp _)

lemma nc_factor : NCAt (factor s) a :=
  (nc_two.mul ((nc_j.mul ha.nc_L).pow 2)).div
    (((nc_x.oscPost ha.valid.nc_k).pow 2).mul (nc_j.add ha.nc_L))
    (mul_pos (pow_pos ha.valid.k _) (add_pos ha.valid.j ha.L_pos)).ne'

lemma nc_rem : NCAt (rem s) a :=
  ((ha.nc_ratio.pow 2).div_const nc_two).add
    (ha.nc_point.oscPost ha.nice.toValid.nc_F)

lemma nc_H : NCAt (H s) a :=
  (ha.nc_factor.mul ha.nc_rem).div (ha.nc_R.pow 2) (pow_pos ha.pos _).ne'

lemma eventually : ∀ᶠ a in 𝓝 a, a.Good s := by
  filter_upwards [ha.toReady.eventually, ha.solves.eventually,
    ha.nc_point.continuousAt.eventually ha.nice.eventually]
  exact fun _ => Good.mk

/-! ### Energy gap -/

lemma gap :
    (pole s).e a.x.m (a.L s) - a.x.e s + (a.σ s) ^ 2 * a.rem s = 0 := by
  let eL := (pole s).e a.x.m (a.L s)
  let c := a.x.κ s / a.x.w s
  have hk := ha.K
  change (a.x.w s + a.σ s * c) ^ 2 / 2 + (eL + a.x.b) -
    a.x.κ s * a.σ s + (a.σ s) ^ 2 * (a.point s).F s = 0 at hk
  change eL - a.x.e s + (a.σ s) ^ 2 * (c ^ 2 / 2 + (a.point s).F s) = 0
  have hc : a.x.w s * c = a.x.κ s := mul_div_cancel₀ _ ha.valid.speed.ne'
  linear_combination hk - ha.valid.w_sq / 2 - (a.σ s) * hc

lemma diff_mul_factor :
    a.factor s * ((pole s).e a.x.m (a.L s) - a.x.e s) = a.L s - a.x.j := by
  change _ * (-(a.x.k s) ^ 2 / (2 * (a.L s) ^ 2) - (-(a.x.k s) ^ 2 / (2 * a.x.j ^ 2))) = _
  rw [factor]
  have hk := ha.valid.k
  have hj := ha.valid.j
  have hl := ha.L_pos
  field_simp
  ring

/-- Small Hamiltonian identity. -/
lemma action : a.δ ^ 2 * a.H s = a.x.j - a.L s := by
  have h := congrArg (a.factor s * ·) ha.gap
  rw [mul_add, ha.diff_mul_factor, mul_zero, σ] at h
  rw [H]
  est [h]

end Good

end Chart

/-! ### At the edge -/

lemma input_edge (s : Split) (u : ℝ) (x : State) :
    (edge u x).input s = (0, x.ℓ s, period * (x.w s / x.freq s)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (period + 0 * _) * _ = _
  rw [zero_mul, add_zero]
  rfl

lemma σ_edge (s : Split) (u : ℝ) (x : State) : (edge u x).σ s = 0 := zero_div _

lemma p_edge (s : Split) (u : ℝ) (x : State) : (edge u x).p s = x.w s := by
  rw [Chart.p, σ_edge, zero_mul, add_zero]
  rfl

lemma temp_edge (s : Split) (u : ℝ) (x : State) :
    Chart.temp s (x.j, edge u x) = (x.shape s).edge (trig u) :=
  Prod.ext (σ_edge ..) (Prod.ext (Prod.ext rfl (Prod.ext (p_edge ..) rfl)) rfl)

namespace State.Valid
variable {s : Split} {x : State} (hx : x.Valid s)
include hx

lemma target_pos : 0 < period * (x.w s / x.freq s) :=
  mul_pos period_pos (div_pos hx.speed hx.freq)

lemma R_edge (u) : (edge u x).R s = period * (x.w s / x.freq s) := by
  rw [Chart.R, input_edge]
  exact (Radial.solves hx.ℓ hx.target_pos).center

lemma ready (u) : (edge u x).Ready s where
  valid := hx
  radial := by rw [hx.R_edge, input_edge]; exact Radial.solves hx.ℓ hx.target_pos
  pos := by rw [hx.R_edge]; exact hx.target_pos
  large := by
    change 0 * _ < _
    rw [hx.R_edge, zero_mul]
    exact hx.target_pos

lemma nice_edge (u) : (Chart.temp s (x.j, edge u x)).Nice s := by
  rw [temp_edge]
  exact hx.shape.nice s _

lemma solves (u) :
    Solves (Chart.constraint s) (Chart.L s) (edge u x) x.j := by
  have hn := hx.nice_edge u
  refine solves_near (((hx.ready u).nc_temp x.j).oscPost hn.toValid.nc_K)
    Chart.nc_j.continuousAt ?_ hn.dL_pos.ne'
  rw [Chart.constraint, temp_edge]
  exact hx.limit.K _

lemma L_edge (u) : (edge u x).L s = x.j := (hx.solves u).center

lemma point_edge (u) : (edge u x).point s = (x.shape s).edge (trig u) := by
  rw [Chart.point, hx.L_edge, temp_edge]

/-- Regular through the edge. -/
lemma good (u) : (edge u x).Good s where
  toReady := hx.ready u
  solves := by rw [hx.L_edge]; exact hx.solves u
  nice := by rw [hx.point_edge]; exact hx.shape.nice s _

end State.Valid

lemma constraint_edge (s : Split) (u : ℝ) (x : State) (l : ℝ) :
    Chart.constraint s (l, edge u x) =
      (x.w s) ^ 2 / 2 + ((pole s).e x.m l + x.b) := by
  rw [Chart.constraint, Core.K_zero (σ_edge s u x)]
  change ((edge u x).p s) ^ 2 / _ + _ = _
  rw [p_edge]
  rfl

lemma rem_edge (s : Split) (u : ℝ) (x : State) :
    (edge u x).rem s =
      (x.κ s / x.w s) ^ 2 / 2 + ‖(rays x.z).1.2‖^2 / 2 := by
  rw [Chart.rem, Core.F_zero (σ_edge s u x)]
  rfl

/-- The leading Hamiltonian does not depend on u or β. -/
lemma H_edge (s : Split) (u v : ℝ) (x : State) (β : ℝ) :
    (edge u (x.setβ β)).H s = (edge v x).H s := by
  have he : (edge u (x.setβ β)).L s = (edge v x).L s := by
    simp only [Chart.L, constraint_edge]
    rfl
  simp only [Chart.H, Chart.factor, he, rem_edge, Chart.R, input_edge]
  rfl

/-! ### Symmetries -/

namespace Chart

def mapZ (f : Z → Z) (a : Chart) : Chart := (a.1, a.2.mapZ f)
def setT (t : ℝ) (a : Chart) : Chart := (a.1, a.2.setT t)

variable (s : Split) (a : Chart)

lemma H_setT (t) : (a.setT t).H s = a.H s := by rfl

variable {i : V 3 →L[ℝ] V 3} {f : Z → Z} (h : Acts i f a.x.z)
include h

lemma L_map : (a.mapZ f).L s = a.L s := by
  have he : (fun l => constraint s (l, a.mapZ f)) = (fun l => constraint s (l, a)) :=
    funext fun l => (temp s (l, a)).K_map s h
  rw [L, L, he]
  rfl

lemma point_map : (a.mapZ f).point s = (a.point s).mapZ f := by
  rw [point, L_map s a h]
  rfl

lemma H_map : (a.mapZ f).H s = a.H s := by
  rw [H, factor, rem, L_map s a h, point_map s a h, Core.F_map _ _ h]
  rfl

end Chart

/-! ## The compactified cycle -/

/-- Our return cycle. -/
def cycle (s : Split) : Cycle M Y where
  form := Peel.extForm Osc.form
  symp := Raw.ext_symp
  H := Chart.H s

lemma nc_form (s) : NCConst (cycle s).form := by
  simp only [cycle, Peel.extForm, Peel.stateForm, Osc.form, centerForm_three]
  have h := NCConst.canon ℝ
  have hc := h.prodForm h
  exact (h.prodForm (hc.prodForm hc)).prodForm h

variable {s : Split} {x : State}

lemma Chart.Good.cycle_good {a : Chart} (ha : a.Good s) :
    (cycle s).Good a := Cycle.good_of_nc ha.nc_H (nc_form s)

lemma State.Valid.base (hx : x.Valid s) : (cycle s).Base x := by
  refine ⟨fun u _ => (hx.good u).cycle_good, fun u _ => ?_⟩
  have he : (fun y => (cycle s).H ((0, u, x.m), y)) =
      (fun y => (cycle s).H ((0, 0, x.m), y)) :=
    funext fun y => H_edge s u 0 (x.m, y) y.1.1.2
  rw [Cycle.field, Cycle.field, he]

lemma add_unitT (y : Y) (t : ℝ) : y + t • unitT = y.setT (y.2.1 + t) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (congrArg _ (smul_zero t)).trans (add_zero _)
  · exact congrArg (_ + ·) (mul_one t)
  · exact (congrArg _ (smul_zero t)).trans (add_zero _)

lemma add_unitβ (x : State) (b : ℝ) :
    (x.m, x.2 + b • unitβ) = x.setβ (x.β + b) := by
  refine Prod.ext rfl (Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_)
  · exact (congrArg _ (smul_zero b)).trans (add_zero _)
  · exact congrArg (_ + ·) (mul_one b)
  · exact (congrArg _ (smul_zero b)).trans (add_zero _)
  · exact (congrArg _ (smul_zero b)).trans (add_zero _)

private lemma clock_shift (s : Split) (b) (y : Y) (t : ℝ) :
    (cycle s).H (b, y + t • unitT) = (cycle s).H (b, y) := by
  rw [add_unitT]
  exact Chart.H_setT s (b, y) _

/-- Clock shift symmetry gives energy conservation. -/
lemma Cycle.Time.energy {a : Data M Y} {t}
    (ht : (cycle s).Time a t) :
    ((cycle s).path a t).2.2 = a.2.2.2.2 := by
  have he (y : Y) : (cycle s).form unitT y = y.2.2 := by
    rw [(cycle s).symp.skew]
    simp only [cycle, Peel.extForm, unitT]
    rw [prodForm_apply_inr, canon_real_apply]
    change -(_ * 0 - 1 * _) = _
    rw [mul_zero, one_mul, zero_sub, neg_neg]
  rw [← he, ← he]
  exact ht.shift_moment unitT (clock_shift s)

/-- Key for the phase-label derivative estimate. -/
lemma State.Valid.invisible (hx : x.Valid s) :
    fderiv ℝ (cycle s).coeff (0, x) (0, 0, unitβ) = 0 := by
  refine Cycle.invisible (hx.eventually.mono fun _ h => h.base) (fun b y => ?_)
    hx.base.nc_coeff.oscDiff
  let x' : State := (x.m, y)
  change (edge 0 (x'.m, x'.2 + b • unitβ)).H s = (edge 0 x').H s
  rw [add_unitβ]
  exact H_edge ..

/-! ## Transport to wave limits -/

/-- Limiting data solver (provided by the return-map lemma). -/
abbrev Solver (s : Split) := Solution (cycle s).coeff

namespace State.Valid

variable (hx : x.Valid s) (S : Solver s)
include hx

lemma laws : Local (cycle s).coeff S.A S.B x :=
  S.valid _ hx.base.nc_coeff

omit hx in
private lemma step_m :
    ∀ᶠ p in late x, (step (cycle s).coeff p.1 p.2).1 = p.2.1 :=
  .of_forall fun _ => by rw [Cycle.step_eq]

lemma B_m : ∀ᶠ p in late x, (S.B p.1 p.2).1 = p.2.1 :=
  S.invariant hx.base.nc_coeff (.of_forall fun _ => continuous_fst.continuousAt) step_m

lemma B_b : ∀ᶠ p in late x, b (S.B p.1 p.2) = b p.2 := by
  refine S.invariant hx.base.nc_coeff (.of_forall fun _ => nc_b.continuousAt)
    (hx.base.late_time.mono fun p hp => ?_)
  rw [Cycle.step_eq]
  exact hp.energy

/-- Canonicity on mass fibers. -/
lemma B_canon :
    ∀ᶠ p in late x, Canon (cycle s).form (cycle s).form (fiber (S.B p.1) p.2.1) p.2.2 := by
  filter_upwards [(hx.laws S).laws, S.preserves hx.base.nc_coeff step_m hx.base.preserves]
    with p hp hs
  exact ⟨(fiber_diff hp.nc_B.oscDiff).1, hs⟩

lemma B_yaw :
    ∀ᶠ p in late ((0 : ℝ), x),
      S.B p.1 (mapZ (yaw p.2.1) p.2.2) = mapZ (yaw p.2.1) (S.B p.1 p.2.2) := by
  refine hx.base.equiv_translate S (fun p => Y.mapZ (yaw p.1) p.2)
    (fun t => ((0, (((t, 0), 0), 0)), 0)) ?_ rfl ?_ ?_
  · exact (continuous_const.prodMk (((continuous_id.prodMk continuous_const).prodMk
      continuous_const).prodMk continuous_const)).prodMk continuous_const
  · exact funext fun _ => Prod.ext (Prod.ext (add_zero _).symm rfl) (add_zero _).symm
  · exact fun a t => Chart.H_map s a (acts_yaw _ t)

lemma B_shift :
    ∀ᶠ p in late ((0 : ℝ), x),
      S.B p.1 (setT (T p.2.2 + p.2.1) p.2.2) =
        setT (T (S.B p.1 p.2.2) + p.2.1) (S.B p.1 p.2.2) :=
  hx.base.equiv_translate S (fun p => Y.setT (p.2.2.1 + p.1) p.2)
    (fun t => t • unitT) (continuous_id.smul continuous_const) (zero_smul ℝ unitT)
    (funext fun _ => (add_unitT ..).symm) (fun a _ => Chart.H_setT s a _)

private lemma equiv_reflect (i : Z ≃ₗᵢ[ℝ] Z) (hz : x.z = 0)
    (hp : ∀ a b, Osc.form (i a) (i b) = Osc.form a b)
    {R : V 3 →L[ℝ] V 3} (h : ∀ z, Acts R i z) :
    ∀ᶠ p in late x,
      S.B p.1 (mapZ i p.2) = mapZ i (S.B p.1 p.2) ∧
      (z (S.B p.1 p.2) = 0 → i (z p.2) = z p.2) := by
  let j := i.toContinuousLinearEquiv.toContinuousLinearMap
  let e := ContinuousLinearMap.id ℝ (ℝ × ℝ)
  let L : Y →L[ℝ] Y := (e.prodMap j).prodMap e
  have hl : Preserves (cycle s).form (cycle s).form L := by
    have he : Preserves (canon _) (canon _) e := preserves_id _
    have hj : Preserves Osc.form Osc.form j := hp
    simp only [cycle, Peel.extForm, Peel.stateForm]
    exact (he.prodMap hj).prodMap he
  have fixed {w : State} (hw : w.z = 0) : mapZ i w = w :=
    Prod.ext rfl (Prod.ext (Prod.ext rfl (show i w.z = w.z by rw [hw, map_zero])) rfl)
  filter_upwards [hx.base.equiv_linear S L (mapZ i) rfl (fixed hz) hl
    (fun b y => Chart.H_map s (b, y) (h _))] with p he
  exact ⟨he.1, fun h0 => congrArg z (he.2 (fixed h0))⟩

lemma B_reflect (hz : x.z = 0) :
    ∀ᶠ p in late x,
      S.B p.1 (mapZ equator p.2) = mapZ equator (S.B p.1 p.2) ∧
      S.B p.1 (mapZ meridian p.2) = mapZ meridian (S.B p.1 p.2) ∧
      (z (S.B p.1 p.2) = 0 → z p.2 = 0) := by
  filter_upwards [hx.equiv_reflect S equator hz form_equator acts_equator,
    hx.equiv_reflect S meridian hz form_meridian acts_meridian] with p he hm
  exact ⟨he.1, hm.1, fun h => eq_zero_of_fixed (he.2 h) (hm.2 h)⟩

end State.Valid
end OAI.MathematicalPhysics.NewtonianGravity.Two.Wave
