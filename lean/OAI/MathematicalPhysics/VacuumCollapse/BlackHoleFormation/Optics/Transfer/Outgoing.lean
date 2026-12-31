module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusCoframe
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusSign
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalRegular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorMatrixTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Static

/-!
# Outgoing Kerr and markers
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer

set_option autoImplicit false
noncomputable section
@[expose] public section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Kerr
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## The outgoing cylinder: metric

Like the cylinder used in the construction, this covers the exterior from
horizon radius to scri and extends a little further in. But we use an
*exact* Kerr metric, and outgoing coordinates: it is the past horizon
included as opposed to the future horizon. The radial variable is
again inverse radius; we will work usually with the mass scaled to one.
The gauge is that used in the Kerr splitting lemma.
-/

/-- Radial rotation profile. -/
structure Gauge where
  G : ℝ → ℝ
  cd : ∀ r : ℝ, -1/10 < r → ContDiffAt ℝ ∞ G r
  val : G 0 = -1

namespace Gauge

variable (σ : Gauge) (p z : V 4)

/-- Shear from cylinder slicing and radial rotation to standard outgoing form. -/
def lift : Mat 4 4 :=
  1 + Matrix.vecMulVec
    (dpolar z 1 0 ((-σ.G (x z)) • Model.v p z))
    (covX z)

def metric : Mat 4 4 := pull (Model.gShift p z 1 0) (σ.lift p z)

lemma symm_metric : (σ.metric p z).IsSymm :=
  (Model.symm_gShift ..).pull _

lemma bil_metric (u w : V 4) :
    bil (σ.metric p z) u w =
      Model.gForm p z 1 0 (σ.lift p z *ᵥ u) (σ.lift p z *ᵥ w) := by
  rw [metric, bil_pull, Model.bil_gShift]

lemma lift_mulVec (u : V 4) :
    σ.lift p z *ᵥ u =
      u + fderiv ℝ x z u • dpolar z 1 0 ((-σ.G (x z)) • Model.v p z) := by
  rw [lift, Matrix.add_mulVec, Matrix.one_mulVec, vecMulVec_mulVec_real, covX_dot]

lemma lift_of_tangent (u : V 4) (hu : fderiv ℝ x z u = 0) :
    σ.lift p z *ᵥ u = u := by
  rw [lift_mulVec, hu, zero_smul, add_zero]

lemma lift_time (u : V 4) : (σ.lift p z *ᵥ u) 0 = u 0 + fderiv ℝ x z u := by
  rw [lift_mulVec, Pi.add_apply, Pi.smul_apply, dpolar_time, smul_eq_mul, mul_one]

variable {z}

lemma x_lift (hz : x z < 2) (u : V 4) :
    fderiv ℝ x z (σ.lift p z *ᵥ u) = fderiv ℝ x z u := by
  rw [lift_mulVec, map_add, map_smul, fderiv_x_dpolar hz, smul_zero, add_zero]
  rw [dotProduct_smul, Model.v, dot_cross_self, smul_zero]

lemma ang_lift (hz : x z < 2) (u : V 4) :
    fderiv ℝ ang z (σ.lift p z *ᵥ u) =
      fderiv ℝ ang z u - (σ.G (x z) * fderiv ℝ x z u) • Model.v p z := by
  rw [lift_mulVec, map_add, map_smul, fderiv_ang_dpolar hz, smul_smul, mul_neg, neg_smul,
    mul_comm, sub_eq_add_neg]
  rw [dotProduct_smul, Model.v, dot_cross_self, smul_zero]

lemma metric_stationary {w : V 4} (h : sp z = sp w) : σ.metric p z = σ.metric p w := by
  simp only [metric, Model.gShift_eq_of_sp_eq p h, lift, dpolar, Model.v,
    Model.x_eq h, Model.ang_eq h]
  rw [show covX z = covX w by unfold covX pd; rw [Model.fderiv_eq_of_sp_eq Model.x_eq h]]

lemma cd_metric_joint (hz : x z ∈ Model.band) :
    ContDiffAt ℝ ∞ (Function.uncurry σ.metric) (p, z) := by
  have h : Model.Family Prod.fst Prod.snd (p, z) :=
    ⟨contDiffAt_fst, contDiffAt_snd, Model.band_lt hz⟩
  refine (h.cgShift (contDiffAt_const (c := 1)) (contDiffAt_const (c := 0))).pull ?_
  have hv : ContDiffAt ℝ ∞
      (fun i => dpolar i.2 1 0 ((-σ.G (x i.2)) • Model.v i.1 i.2)) (p, z) :=
    contDiffAt_const.tx (((contDiffAt_const.sub h.cx).smul
      (((σ.cd _ hz.1).comp (p, z) h.cx).neg.smul h.cv)).sub
      ((contDiffAt_const (c := (0 : ℝ))).smul h.cn))
  have hw : ContDiffAt ℝ ∞ (fun i => covX i.2) (p, z) :=
    (contDiffAt_covX h.hz).comp _ h.cz
  exact contDiffAt_const.add (contDiffAt_pi.mpr fun i =>
    contDiffAt_pi.mpr fun j => (contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hw j))

lemma cd_metric (hz : x z ∈ Model.band) :
    ContDiffAt ℝ ∞ (σ.metric p) z :=
  Model.Family.via_joint contDiffAt_const contDiffAt_id (σ.cd_metric_joint p hz)

lemma lift_surjective (hz : x z < 2) : Function.Surjective (σ.lift p z).mulVec := by
  intro u
  refine ⟨u + u - σ.lift p z *ᵥ u, ?_⟩
  rw [lift_mulVec, map_sub, x_lift σ p hz, map_add, add_sub_cancel_right,
    lift_mulVec]
  abel

/-- At scri the gauge normalization removes angular-radial cross terms. -/
lemma bil_scri (hz : x z = 0) (u w : V 4) :
    bil (σ.metric p z) u w =
    u 0 * fderiv ℝ x z w + w 0 * fderiv ℝ x z u +
      (2 - Model.v p z ⬝ᵥ Model.v p z) * fderiv ℝ x z u * fderiv ℝ x z w +
      fderiv ℝ ang z u ⬝ᵥ fderiv ℝ ang z w := by
  have hx : x z < 2 := hz ▸ zero_lt_two
  rw [bil_metric, Model.gForm]
  simp only [Model.δ, Model.θ, Model.P, Model.q, Model.c,
    lift_time, x_lift _ _ hx, ang_lift _ _ hx, hz, σ.val, neg_mul, one_mul, mul_one,
    zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, div_one, zero_smul, sub_zero,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm (fderiv ℝ ang z u) (Model.v p z)]
  ring

end Gauge

/-!
## Sliced outgoing geometry

The outgoing chart metric is sliced on the whole band. Beyond the horizon
(`P < 0`) all nonzero future causal vectors point towards smaller
inverse radius.
-/

namespace Gauge
open scoped SmoothBranching.RealArith
open Kerr.Model

variable (σ : Gauge) {p z u : V 4} (hp : ‖p‖ < 1/100) (hz : x z ∈ band)
include hz

private lemma bil_negative : ∃ w, bil (σ.metric p z) w w < 0 := by
  have hx := band_lt hz
  obtain ⟨w, hw⟩ := σ.lift_surjective p hx
    (frameVec p z 1 (P p (x z) / q p z / 2 - 1) 0)
  refine ⟨w, ?_⟩
  rw [bil_metric, hw, gForm, θ_frameVec hx (dotProduct_zero _),
    dx_frameVec hx (dotProduct_zero _), δ_frameVec hx (dotProduct_zero _), dotProduct_zero]
  rarith

include hp

private lemma coerce (hu : bil (σ.metric p z) u u ≤ 0)
    (ht : θ p z (σ.lift p z *ᵥ u) * u 0 ≤ 0) :
    θ p z (σ.lift p z *ᵥ u) = 0 ∧ δ p z (σ.lift p z *ᵥ u) = 0 ∧
      fderiv ℝ x z u = -u 0 := by
  have hx := band_lt hz
  set t := θ p z (σ.lift p z *ᵥ u)
  set d := δ p z (σ.lift p z *ᵥ u)
  have hu' : -(P p (x z) / q p z) * t * t +
      1 * (t * fderiv ℝ x z u + t * fderiv ℝ x z u) +
      q p z * (d ⬝ᵥ d) ≤ 0 := by
    rw [bil_metric, gForm, x_lift σ p hx, zero_mul, zero_mul, zero_mul, add_zero] at hu
    exact hu
  have a : u 0 + fderiv ℝ x z u = A p (x z) / q p z * t + v p z ⬝ᵥ d := by
    rw [← lift_time σ p z]
    exact time_eq_θ_δ hx p _
  have b : 0 < 2 * A p (x z) - P p (x z) - v p z ⬝ᵥ v p z := by
    rw [v_sq hx]
    rarith [one_le_A p (x z), P_lt_one hp hz, spinSq_lt hp, sq_nonneg (μ p z)]
  have hq := q_pos p z
  have ht' : t = 0 := by
    by_contra hn
    -- Complete the square after eliminating dx.
    have c := sq_nonneg (rad (q p z • d + t • v p z))
    rw [rad_sq] at c
    simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul] at c
    rw [dotProduct_comm d (v p z)] at c
    rarith [hq * hu', hq * ht, a * (q p z * t), b * (sq_pos_of_ne_zero hn), c,
      (div_mul_cancel₀ (P p (x z)) hq.ne') * (t*t), (div_mul_cancel₀ (A p (x z)) hq.ne') * (t*t)]
  rw [ht', ← rad_sq] at hu'
  have hd : d = 0 := by
    by_contra hn
    rarith [hu', hq * (sq_pos_of_pos (rad_pos_iff.mpr hn))]
  rw [ht', hd, dotProduct_zero] at a
  exact ⟨ht', hd, by rarith [a]⟩

lemma sliced : Sliced (σ.metric p z) := by
  obtain ⟨w, hw⟩ := σ.bil_negative (p := p) hz
  refine sliced_of_pos (σ.symm_metric ..) hw fun u ht hne => ?_
  by_contra! h
  obtain ⟨hθ, hδ, hd⟩ := σ.coerce hp hz h (by rw [ht, mul_zero])
  rw [ht, neg_zero] at hd
  rw [lift_of_tangent _ _ _ _ hd] at hθ hδ
  exact hne (by rw [← frameVec_repr (band_lt hz) p u, hθ, hd, hδ, frameVec_zero])

lemma inward (hP : P p (x z) < 0) (hu : bil (σ.metric p z) u u ≤ 0)
    (ht : 0 < u 0) : fderiv ℝ x z u < 0 := by
  rcases le_or_gt (θ p z (σ.lift p z *ᵥ u)) 0 with h|h
  · rw [(σ.coerce hp hz hu (mul_nonpos_of_nonpos_of_nonneg h ht.le)).2.2]
    exact neg_lt_zero.mpr ht
  by_contra! hn
  rw [bil_metric, gForm, x_lift _ _ (band_lt hz), ← rad_sq] at hu
  have hq := q_pos p z
  rarith [hu, h * hn, (div_neg_of_neg_of_pos hP hq) * h * h,
    hq * (sq_nonneg (rad (δ p z (σ.lift p z *ᵥ u))))]

end Gauge

/-!
## Hovering vector

This future pointing field (null on the horizon and scri, timelike
between) lets us check orientation for both charts; also its restriction
to the horizon integrates to the co-rotation curves.
-/

section
open Kerr.Model

variable (p z : V 4)

def hover : V 4 := frameVec p z (q p z / A p (x z)) 0 0

lemma hover_time : hover p z 0 = 1 := by
  rw [hover, frameVec_time, dotProduct_zero, add_zero, div_mul_div_cancel₀,
    div_self (A_pos ..).ne']
  exact (q_pos ..).ne'

lemma hover_eq :
    hover p z = dpolar z 1 0 ((x z ^ 2 / A p (x z)) • v p z) := by
  rw [hover, frameVec, dotProduct_zero, add_zero, zero_add,
    div_mul_div_cancel₀, div_self (A_pos ..).ne', div_mul_div_cancel₀]
  all_goals exact (q_pos ..).ne'

variable {z} (hz : x z < 2)
include hz

lemma hover_x : fderiv ℝ x z (hover p z) = 0 := dx_frameVec hz (dotProduct_zero _) ..

private lemma hover_nonpos (h : 0 ≤ P p (x z)) (s₀ b₀ : ℝ) :
    gForm p z s₀ b₀ (hover p z) (hover p z) ≤ 0 := by
  rw [gForm, hover_x _ hz, hover, δ_frameVec hz (dotProduct_zero _), dotProduct_zero]
  simp only [mul_zero, add_zero]
  rw [mul_assoc, ← sq]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg h (q_pos ..).le))
    (sq_nonneg _)

lemma bil_hover_in (h : 0 ≤ P p (x z)) :
    bil (g p z) (hover p z) (hover p z) ≤ 0 := by
  rw [bil_g]
  exact hover_nonpos p hz h ..

lemma Gauge.bil_hover (σ : Gauge) (h : 0 ≤ P p (x z)) :
    bil (σ.metric p z) (hover p z) (hover p z) ≤ 0 := by
  rw [σ.bil_metric, σ.lift_of_tangent _ _ _ (hover_x _ hz)]
  exact hover_nonpos p hz h ..
end

/-!
## Outgoing cylinder regularity
-/

namespace Gauge
open Kerr.Model

abbrev width : ℝ := 3/5
lemma width_lt : width < 2 := by norm_num [width]
lemma band_of_mem {r : ℝ} (hr : r ∈ Icc 0 width) : r ∈ band :=
  ⟨lt_of_lt_of_le (by norm_num) hr.1, hr.2.trans_lt (by norm_num [width])⟩

abbrev cyl (σ : Gauge) (p : V 4) : Cyl :=
  ⟨σ.metric p, width, univ⟩

variable (σ : Gauge) {p z : V 4}

lemma bil_time (hz : x z = 0) (v : V 4) :
    bil (σ.metric p z) v (tx 1 0) = fderiv ℝ x z v := by
  have h := hz.trans_lt zero_lt_two
  rw [σ.bil_scri _ hz, tx_zero, tx_single_zero, ← pd, pd_zero_x h,
    ← pd, pd_zero_ang h]
  simp only [mul_zero, one_mul, zero_add, add_zero, dotProduct_zero]

variable (hp : ‖p‖ < 1/100)
include hp

lemma plus_lt_width : xPlus p < width :=
  (xPlus_bounds hp).2.trans (by norm_num [width])

lemma normal (hz : x z = 0) : Scri.normal (σ.metric p) z = tx 1 0 := by
  have h : x z ∈ band := by rw [hz]; constructor <;> norm_num
  exact Scri.normal_of_bil (σ.sliced hp h).toLorentz.det_ne (σ.bil_time hz)

lemma gen (hz : x z = 0) : (σ.cyl p).gen z = tx 1 0 :=
  Scri.gen_vertical (σ.normal hp hz)

lemma inflow : (σ.cyl p).Inflow := by
  intro z hz e v hc hv
  have hb := band_of_mem hz.2
  have hs := σ.sliced hp hb
  rw [neg_dotProduct, neg_pos]
  change covX z ⬝ᵥ v < 0
  rw [covX_dot]
  exact σ.inward hp hb (P_neg_inner hp (band_lt hb) (e.symm ▸ plus_lt_width hp))
    (hs.causal_iff.mp hc).1 (hs.causal_pos hc hv)

lemma good : (σ.cyl p).Good 2 2 where
  order := le_rfl
  pos := by decide
  even := even_two
  closed := isClosed_univ
  up := isUpperSet_univ
  w_pos := by change 0 < (3:ℝ)/5; positivity
  w_lt := width_lt
  sliced_near _ hz :=
    (continuous_x.continuousAt.eventually (isOpen_Ioo.eventually_mem (band_of_mem hz.2))).mono
      fun _ h => σ.sliced hp h
  smooth _ hz := Scri.Co.of_smooth _
    ((σ.cd_metric p (band_of_mem hz.2)).of_le (by decide))
  forward _ _ hz := by
    change 0 < Scri.normal (σ.metric p) _ 0
    rw [σ.normal hp hz, tx_zero]; exact zero_lt_one
  null z _ hz := by
    change fderiv ℝ x z (Scri.normal (σ.metric p) _) = 0
    rw [σ.normal hp hz, tx_single_zero, ← pd, pd_zero_x (hz.trans_lt zero_lt_two)]
  wall := Or.inr (σ.inflow hp)

lemma face (s t : ℝ) {n : V 3} (hn : rad n = 1) :
    (σ.cyl p).face s t n = polar t 0 n :=
  (σ.good hp).air.toFace_vertical (fun _ _ => σ.gen hp) (mem_univ _) (mem_univ _) hn

end Gauge

/-!
## Axial test

Continuous linear observable on end covectors to detect the gap. Up to
sign it is their pairing with the rotation field on scri.
-/

section
variable (e : V 3) {z : V 4}

def axis (z : V 4) : V 4 := tx 0 (e ⨯₃ sp z)

def mark (z p : V 4) : ℝ := p ⬝ᵥ (-axis e z)

lemma axis_time (z : V 4) : axis e z 0 = 0 := rfl

lemma axis_polar (z : V 4) : axis e z = dpolar z 0 0 (e ⨯₃ ang z) := by
  rw [axis, dpolar, zero_smul, sub_zero, ← map_smul, sub_x_smul_ang]

lemma dx_axis (hz : x z < 2) : fderiv ℝ x z (axis e z) = 0 := by
  rw [axis_polar, fderiv_x_dpolar hz (dot_cross_self ..)]

lemma dn_axis (hz : x z < 2) : fderiv ℝ ang z (axis e z) = e ⨯₃ ang z := by
  rw [axis_polar, fderiv_ang_dpolar hz (dot_cross_self ..)]

lemma grad_neg_axis (hz : x z < 2) : grad x z ⬝ᵥ (-axis e z) = 0 := by
  change covX z ⬝ᵥ _ = 0
  rw [dotProduct_neg, covX_dot, dx_axis _ hz, neg_zero]

lemma continuous_axis : Continuous (axis e) :=
  continuous_const.tx ((crossProduct e).continuous_of_finiteDimensional.comp continuous_sp)

lemma tendsto_mark {ι : Type*} {l : Filter ι} {zs ps : ι → V 4} {p : V 4}
    (hz : Tendsto zs l (𝓝 z)) (hp : Tendsto ps l (𝓝 p)) :
    Tendsto (fun i => mark e (zs i) (ps i)) l (𝓝 (mark e z p)) :=
  hp.dotProduct (((continuous_axis e).tendsto z).comp hz).neg

/-- Normalized terminal covector from end velocity. -/
abbrev terminal (c : Cyl) (Q v : V 4) : V 4 :=
  (bil (c.g Q) v (c.gen Q))⁻¹ • (c.g Q *ᵥ v)

lemma mark_terminal (c : Cyl) (Q v : V 4) :
    mark e Q (terminal c Q v) =
      bil (c.g Q) (axis e Q) v / (- bil (c.g Q) v (c.gen Q)) := by
  rw [mark, terminal, dotProduct_neg, dotProduct_comm, dotProduct_smul, smul_eq_mul,
    mul_comm, div_neg, div_eq_mul_inv]
  rfl
end

/-!
## Polarity and lens property
-/

/-- Parameter range for the lens test path. -/
abbrev route : Set ℝ := Icc (-1) 1

/-- Strict sign condition with signs prescribed at the route ends. -/
structure Polarity (s r : ℝ) : Prop where
  ne : r ≠ 0
  left : s = -1 → 0 < r
  right : s = 1 → r < 0

theorem Polarity.eventually {s r : ℝ} (h : Polarity s r)
    {ι : Type} {l : Filter ι} {ss rs : ι → ℝ}
    (hs : Tendsto ss l (𝓝 s)) (hr : Tendsto rs l (𝓝 r)) :
    ∀ᶠ i in l, Polarity (ss i) (rs i) := by
  have l' : ∀ᶠ i in l, ss i = -1 → 0 < rs i := by
    obtain rfl|ne := eq_or_ne s (-1)
    · exact (hr.eventually (lt_mem_nhds (h.left rfl))).mono fun _ h _ => h
    · exact (hs.eventually (eventually_ne_nhds ne)).mono fun _ h e => (h e).elim
  have r' : ∀ᶠ i in l, ss i = 1 → rs i < 0 := by
    obtain rfl|ne := eq_or_ne s 1
    · exact (hr.eventually (gt_mem_nhds (h.right rfl))).mono fun _ h _ => h
    · exact (hs.eventually (eventually_ne_nhds ne)).mono fun _ h e => (h e).elim
  filter_upwards [hr.eventually (eventually_ne_nhds h.ne), l', r'] with _ h l r
  exact ⟨h, l, r⟩

lemma Polarity.of_div {s r m : ℝ} (h : Polarity s (r / m)) (hm : 0 < m) :
    Polarity s r :=
  ⟨(div_ne_zero_iff.mp h.ne).1,
    fun hs => (div_pos_iff_of_pos_right hm).mp (h.left hs),
    fun hs => ((div_lt_iff₀ hm).mp (h.right hs)).trans_eq (zero_mul _)⟩

/-- Polarity along some route of targets on scri, for each given
horizon source in the belt (away from both poles). Universally
quantified over winning rays to each target. -/
def Gauge.Lens (σ : Gauge) (p : V 4) (e : V 3) : Prop :=
  ∀ P, x P = Model.xPlus p → |e ⬝ᵥ ang P| ≤ 1/2 →
    ∃ z : ℝ → V 3, Continuous z ∧ (∀ s, rad (z s) = 1) ∧
      ∀ s ∈ route, ∀ Q k, ang Q = z s → (σ.cyl p).Active {P} Q k →
        Polarity s (mark e Q k)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer
