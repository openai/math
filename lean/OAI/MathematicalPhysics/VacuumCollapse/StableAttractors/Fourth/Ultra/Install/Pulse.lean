module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Install.Installation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicCoordNull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cushion
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Infinitesimal action along rays

The last input to the `Installation`: `beats`. This transfers the
triangular transport bound (from `Action.drift`) into estimates
on the slice-time setup, adapted for use in the high frequency
energy estimates (via `Tiles.HeartOk`). Cf. ERays.5 → EUltra/EXUltra.
We need the transfer robust to very small perturbations of the
setup medium away from the canonical one. The canonical medium
comes from the actual background so we have damping everywhere
we need it, but it can still have very expensive derivatives.

* Lift the slice-time phase space to the cone of null covectors in
  the actual metric; this intertwines the corresponding ray fields.
  Pull back the weights from `Action.form`. The rate in
  `Action.drift` is dominated by a derivative of our explicit
  potential (`pot_ride`). Its increments have already been dealt
  with in `Installation` (telescope, using frequency control).
* Bound costs. Here it suffices that coefficients and their
  single derivatives cost `k ^ (0.01 + o(1))`; in particular we
  check Lipschitz bounds on the frequency scale, needed to absorb
  the errors in following a ray.
* Compare the matrix generators and velocities with those for the
  canonical medium. The `Touch` hypothesis of `Site` guarantees
  that the relevant jets differ by at most `k ^ (-5000 + o(1))`.
  Compare at normalized frequency, where all denominators are regular.
* Close `Tiles.Drift`. The controlled errors allow us to use the
  bound for the canonical medium, with a small additive error
  in the `Tiles.Drift` tolerance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Install

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open StableAttractors.Extensions
open scoped Dominance Est Price

open Slab Cyl ER Region
open scoped Real
open Ep (K)

open Scan (Node)
open Wave
open scoped Matrix Matrix.Norms.Elementwise
open Action (Block)

-- Prefer the norm-induced path for matrix topology to avoid a defeq diamond.

attribute [-instance] instTopologicalSpaceMatrix

/-! ## Lift along the actual ray -/

def pt : Node →L[ℝ] X 4 where
  toFun z := z.pt
  map_add' _ _ := X.cons_add ..
  map_smul' _ _ := X.cons_smul ..
  cont := continuous_fst.xcons continuous_snd.fst

lemma pt_line (z w : Node) : HasDerivAt (fun t : ℝ => (z + t • w).pt) w.pt 0 :=
  pt.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_affine ..)

def ride (g : TenF) (z : Node) : Node :=
  (1, Ray.rhs (tensor g) 0 z.t z.z)

def lift (g : TenF) (z : Node) :=
  (z.pt, Ray.momentum (tensor g) 0 z.t z.z)

lemma tail_lift (g) (z) : X.tail (lift g z).2 = z.p :=
  X.tail_cons ..

lemma cone {g : Ten ℝ} (h : Temporal (unpack g)) {p : X 3} (hp : p ≠ 0) :
    Action.Cone g (Ray.cov (unpack g) 0 p) := by
  refine Action.cone_iff.mpr ⟨h, ?_, fun hz => hp ?_⟩
  · rw [Ray.inv_bil_cov h (Ray.radicand_nonneg h le_rfl p), neg_zero]
  · rw [Ray.cov] at hz
    rw [← X.tail_cons (-(Ray.ham (unpack g) 0 p)) p, hz]; rfl

section
variable {g : TenF} {z : Node}

lemma lift_diff (h : Ray.Good (tensor g) 0 z.t z.z) :
    DifferentiableAt ℝ (lift g) z :=
  pt.differentiableAt.prodMk (h.reg_momentum.diff (by decide))

lemma deriv_velocity (h : Ray.Good (tensor g) 0 z.t z.z) :
    Ray.tick (tensor g) 0 z.t z.z • Coord.fullRhs (tensor g) (lift g z) =
      Action.v g z.pt (lift g z).2 := by
  rw [Action.v, h.tick_eq]
  let ξ := (lift g z).2
  have hv : Raw.mv (invTen (g z.pt)) ξ = (tensor g z.pt).inv.mv ξ := by
    change Mat.mv (unpack _) ξ = _
    rw [invTen_unpack]; rfl
  rw [hv]
  congr 1
  refine Prod.ext rfl ?_
  change (Coord.fullRhs (tensor g) (z.pt, ξ)).2 =
    Raw.freqDrift (invTen (g z.pt)) (grad4 g z.pt) ξ
  funext i
  have hm : MetricAt 1 (tensor g) z.pt := (h.metric.of_le (by decide)).metricAt
  rw [Coord.fullRhs_snd hm, Raw.freqDrift, hv, pd_tensor, half, map_div₀, map_one,
    map_ofNat, one_div, inv_mul_eq_div]
  rfl

lemma lift_ride (h : Ray.Good (tensor g) 0 z.t z.z) :
    HasDerivAt (fun t : ℝ => lift g (z + t • ride g z))
      (Action.v g z.pt (lift g z).2) 0 := by
  let c (t : ℝ) := z + t • ride g z
  have hc0 : c 0 = z := by simp [c]
  have hc' : HasDerivAt c (ride g z) 0 := hasDerivAt_affine ..
  have ha : Ray.AlongAt (tensor g) 0 (fun t => (c t).1) (fun t => (c t).2) 1 Set.univ 0 :=
    ⟨by rw [hc0]; exact h, hc'.hasDerivWithinAt.fst, by
      rw [one_smul, hc0]
      exact hc'.hasDerivWithinAt.snd⟩
  have hb := Coord.hamAt_iff.mp ha.nullAt.toHamAt
  rw [one_mul, hasDerivWithinAt_univ, hc0] at hb
  rw [← deriv_velocity h]
  exact hb

lemma projected (h : Ray.Good (tensor g) 0 z.t z.z) :
    (Action.v g z.pt (lift g z).2).1 = pt (ride g z) := by
  rw [← deriv_velocity h]
  exact h.base.symm

end

lemma lf_ride {g : TenF} {z : Node} (h : Ray.Good (tensor g) 0 z.t z.z) :
    HasDerivAt (fun t : ℝ => (z + t • ride g z).lf)
      (Action.logRate g z.pt (lift g z).2) 0 := by
  let f (ξ : X 4) := Real.log (Action.freq ξ)
  have he : Scan.Node.lf = f ∘ Prod.snd ∘ lift g := by
    funext x
    change _ = Real.log (len (X.tail (lift g x).2))
    rw [tail_lift]; rfl
  have hd : DifferentiableAt ℝ f (lift g z).2 := by
    have hn : X.tail (lift g z).2 ≠ 0 := by rw [tail_lift]; exact h.snd_ne
    exact ((differentiableAt_len hn).log (len_pos.mpr hn).ne').comp _ (X.tailL _).differentiableAt
  rw [he]
  exact hd.along_path (lift_ride h).snd_val (by simp)

/-! ## Form and potential -/

section
variable [Epoch] [Cur] {R : Region} {j : Shape}

def form4 (R : Region) (j : Shape) (b : Block) (p : Ray.Phase 4) :=
  Action.form j b (R.actual p.1) (R.norms p.1) p.2

/-- Our choice of forms and potential for the estimate along approximate rays. -/
def pulse (R : Region) (j : Shape) : Tiles.Heart j.Idx :=
  ⟨fun b => form4 R j b ∘ lift R.actual, potential R j⟩

structure Entry (R : Region) (z : Node) : Prop where
  good : Ray.Good (tensor R.actual) 0 z.t z.z
  actual : CAt 2 R.actual z.pt
  aux : CAt 0 R.aux z.pt
  norms : CAt 1 R.norms z.pt
  rho : DifferentiableAt ℝ R.rho z.pt
  pos : 0 < R.rho z.pt
  drho : ∀ i, pd i R.rho z.pt = R.rho z.pt *
    (Raw.z (R.aux z.pt) i + if i = 0 then Shape.red.rate R else 0)
  decay : Action.Decay R.frozen R.actual R.norms z.pt (-100)

namespace Entry
variable {z : Node} (h : Entry R z)
include h

lemma temporal : Temporal (unpack (R.actual z.pt)) := h.good.metric.temporal

lemma pne : z.p ≠ 0 := h.good.snd_ne

lemma ok : z.ok := len_pos.mpr h.pne

lemma cone_lift : Action.Cone (R.actual z.pt) (lift R.actual z).2 := cone h.temporal h.pne

lemma form4_diff (j) (b) : DifferentiableAt ℝ (form4 R j b) (lift R.actual z) :=
  ((Action.form_smooth j b h.cone_lift (R.norms z.pt)).diff le_top).comp
    (f := fun p : Ray.Phase 4 => (R.actual p.1, R.norms p.1, p.2)) (lift R.actual z)
    (((h.actual.diff (by decide)).comp (f := Prod.fst)
      (lift R.actual z) differentiableAt_fst).prodMk
      (((h.norms.diff le_rfl).comp (f := Prod.fst)
        (lift R.actual z) differentiableAt_fst).prodMk differentiableAt_snd))

lemma form_diff (j) (b) : DifferentiableAt ℝ ((pulse R j).form b) z :=
  (h.form4_diff j b).comp z (lift_diff h.good)

lemma form_ride (j) (b) :
    fderiv ℝ ((pulse R j).form b) z (ride R.actual z) =
      fderiv ℝ (form4 R j b) (lift R.actual z) (Action.v R.actual z.pt (lift R.actual z).2) := by
  exact ((h.form_diff j b).along_line _).unique
    ((h.form4_diff j b).along_path (lift_ride h.good) (by simp))

lemma pot_diff (j) (b) : DifferentiableAt ℝ (potential R j b) z :=
  have hr := (h.rho.comp z pt.differentiableAt).log h.pos.ne'
  have hf := ((differentiableAt_len h.pne).log h.ok.pos.ne').comp z differentiableAt_snd.snd
  ((differentiableAt_fst.const_mul _).sub hr).add (hf.const_mul _)

lemma pot_deriv (j) (b) (w : Node) {a : ℝ}
    (ha : HasDerivAt (fun t : ℝ => (z + t • w).lf) a 0) :
    fderiv ℝ (potential R j b) z w =
      1/4*w.t - Raw.z (R.aux z.pt) ⬝ᵥ w.pt + Action.power j b * a := by
  have line := hasDerivAt_affine z w 0
  have r := h.rho.along_path (pt_line z w) (by simp)
  have dr := r.log (by simp only [zero_smul, add_zero]; exact h.pos.ne')
  refine (((h.pot_diff j b).along_line w).unique
    (((line.fst_val.const_mul _).sub dr).add (ha.const_mul _))).trans ?_
  simp only [zero_smul, add_zero]
  have e : fderiv ℝ R.rho z.pt w.pt / R.rho z.pt =
      Raw.z (R.aux z.pt) ⬝ᵥ w.pt + Shape.red.rate R * w.t := by
    rw [fderiv_eq_sum, Finset.sum_div]
    simp only [smul_eq_mul, h.drho, mul_div_assoc, mul_div_cancel_left₀ _ h.pos.ne']
    simp_rw [mul_add, mul_ite, mul_zero]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [ite_eq_left (Finset.mem_univ _), dotProduct_comm, mul_comm (Shape.red.rate R)]
    rfl
  rw [e]
  ring

lemma pot_ride (j) (b) :
    Action.rate j b R.frozen R.actual z.pt (lift R.actual z).2 (-100) + 1/4 ≤
      fderiv ℝ ((pulse R j).pot b) z (ride R.actual z) := by
  change _ ≤ fderiv ℝ (potential R j b) z _
  rw [h.pot_deriv _ _ _ (lf_ride h.good), Action.rate, Action.scaleRate, projected h.good]
  change -(Raw.z (R.aux z.pt) ⬝ᵥ (ride R.actual z).pt) + _ + _ + _ ≤
    1/4*1 - _ + _
  have hd : Action.damp j b (-100) ≤ 0 := by unfold Action.damp; split <;> norm_num
  linarith only [hd]

lemma nonneg (j) (b) (u) : 0 ≤ (pulse R j).q b z u :=
  Action.q_nonneg j b h.cone_lift h.decay.pos u

end Entry
end

/-! ## Derivatives on a frequency scale -/

open Tiles (rz)

def model (j : Shape) (b : Block) (d : Ten ℝ × Norms × X 3) :=
  Action.form j b d.1 d.2.1 (Ray.cov (unpack d.1) 0 d.2.2)

/-- Frequency normalization will put us on a compact subset of
this smooth regime. -/
lemma model_smooth (j) (b) {g : Ten ℝ} (ht : Temporal (unpack g)) (n : Norms)
    {p : X 3} (hp : p ≠ 0) :
    CAt ⊤ (model j b) (g, n, p) := by
  have hd : CAt ⊤ (fun d : Ten ℝ × Norms × X 3 => (unpackCLM d.1, (0:ℝ), d.2.2)) (g, n, p) :=
    (unpackCLM.contDiff.comp contDiff_fst).contDiffAt.prodMk
      (contDiffAt_const.prodMk contDiffAt_snd.snd)
  have hc := (Ray.cov_reg ht ((Ray.radicand_zero_pos ht).mpr hp)).comp (g, n, p) hd
  exact (Action.form_smooth j b (cone ht hp) n).comp
    (f := fun d => (d.1, d.2.1, Ray.cov (unpack d.1) 0 d.2.2)) (g, n, p)
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk hc))

lemma model_smul (j) (b) (g) (n) (p) {a : ℝ} (ha : 0 < a) :
    model j b (g, n, a • p) = model j b (g, n, p) := by
  have he := Ray.cov_dil (unpack g) 0 ha.le p
  rw [mul_zero] at he
  unfold model
  rw [he, Action.form_smul j b _ _ _ ha.ne']

lemma dir_ne {z : Node} (hz : z.ok) : z.dir ≠ 0 :=
  len_pos.mp ((Scan.Node.len_dir hz).symm ▸ zero_lt_one)

lemma lf_deriv {z : Node} (hz : z.ok) (w : Node) :
    HasDerivAt (fun t : ℝ => (z + t • rz z.freq w).lf) (z.dir ⬝ᵥ w.p) 0 := by
  have ne := len_pos.mp hz
  have d := (differentiableAt_len ne).along_path (hasDerivAt_affine z (rz z.freq w) 0).snd_val.snd_val
    (by simp)
  have hd := d.log (by simp only [zero_smul, add_zero]; exact hz.pos.ne')
  rw [fderiv_len ne] at hd
  simp only [zero_smul, add_zero] at hd
  change HasDerivAt _ (z.p ⬝ᵥ (z.freq • w.p) / z.freq / z.freq) _ at hd
  unfold Scan.Node.dir
  rw [smul_dotProduct, smul_eq_mul, ← div_eq_inv_mul]
  rwa [dotProduct_smul, smul_eq_mul, mul_div_cancel_left₀ _ hz.pos.ne'] at hd

/-- Use degree-zero homogeneity to differentiate the form at normalized
frequency. The input tangent also uses normalized frequency, so the
frequency factors cancel. -/
lemma Entry.model_deriv [Epoch] [Cur] {R} {z : Node} (h : Entry R z) (j) (b) (w : Node) :
    fderiv ℝ ((pulse R j).form b) z (rz z.freq w) =
      fderiv ℝ (model j b) (R.actual z.pt, R.norms z.pt, z.dir)
        (fderiv ℝ R.actual z.pt w.pt, fderiv ℝ R.norms z.pt w.pt, w.p) := by
  refine ((h.form_diff j b).along_line _).unique ?_
  have l := hasDerivAt_affine z (rz z.freq w) 0
  have x := pt_line z (rz z.freq w)
  have p := l.snd_val.snd_val.const_smul z.freq⁻¹
  change HasDerivAt _ (_ • z.freq • w.p) _ at p
  rw [inv_smul_smul₀ h.ok.pos.ne'] at p
  have a := (h.actual.diff (by decide)).along_path x (by simp)
  have n := (h.norms.diff le_rfl).along_path x (by simp)
  have sm := model_smooth j b h.temporal (R.norms z.pt) (dir_ne h.ok)
  have d := (sm.diff le_top).along_path (a.prodMk (n.prodMk p)) (by
    simp only [Pi.smul_apply, zero_smul, add_zero]
    rfl)
  refine d.congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun _ =>
    (model_smul j b _ _ _ (inv_pos.mpr h.ok)).symm

/-! ## Bounds at a site -/

variable {k : Scale} {r a : ℝ} {z : ℋ Node} {R : Region} {j : Shape} {S : ℋ (Setup j.Idx)}

lemma unit_cv (hz : Ev z.ok) :
    ∃ p, Cv z.dir p ∧ p ≠ 0 := by
  have hb : ordinary.Dom z.dir 1 := by
    refine .of_le ?_
    evt [hz]
    exact (norm_le_len _).trans ((Scan.Node.len_dir hz).le.trans (le_abs_self _))
  obtain ⟨p, hp⟩ := hb.exists_cv
  have he : len p = 1 :=
    hp.mem_closed (isClosed_eq continuous_len continuous_const) (hz.mono fun h => Scan.Node.len_dir h)
  exact ⟨p, hp, len_pos.mp (by rw [he]; norm_num)⟩

lemma bd_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} {x v : ℋ (X 4)} {b : ℝ} (hv : k.Bd a v)
    (hf : ∀ (i : Fin 4), k.Bd b (pd i f x)) :
    k.Bd (a+b) (fderiv ℝ f x v) := by
  simp_rw [fderiv_eq_sum]
  exact .sum _ (fun i _ => (hv.coord i).smul (hf i))

lemma bd_zero {E : Type} [NormedAddCommGroup E] {v : ℋ E} (k : Scale)
    (h : ordinary.Dom v 1) : k.Bd 0 v := by
  dominance only [h]

section
variable [Epoch] [env : Env]
include env

lemma actual_cv (R : Region) (x : ℋ (X 4)) :
    ∃ g, Cv (R.actual x) g ∧ Temporal (unpack g) :=
  Ep.Fill.shelf_cv (temper R).actual.temporal (temper R).actual.size x

lemma enter (hz : Ev z.ok) (hm : Ev (z.pt ∈ R.chamber)) :
    Ev (Entry R z) := by
  have t := temper R
  obtain ⟨ε, _, h⟩ := t.resilient
  obtain ⟨δ, hδ, p⟩ := t.rho_pos
  evt [hz, hm, h, p, temporal R, t.actual.smooth, t.aux.smooth, t.norms.smooth,
    t.rho.smooth, t.drho] with hz hm h p ht hg ha hn hr d
  exact ⟨Ray.good_null.mpr ⟨(ht _).of_le le_top, len_pos.mp hz⟩,
    (hg _ trivial).lower le_top, (ha _ trivial).lower le_top, (hn _ trivial).lower le_top,
    (hr _ trivial).diff le_top, hδ.trans_le (p _), d _ (chamber_tube R hm),
    Action.decay_strict (h _ hm).2.damped⟩

lemma conditioning {x : ℋ (X 4)} (hm : Ev (x ∈ R.chamber)) :
    ∃ C, Ev (Action.conditioning (R.actual x) (R.norms x) ≤ C) := by
  have t := temper R
  obtain ⟨A, hA⟩ := t.actual.size
  obtain ⟨B, hB⟩ := t.inv
  obtain ⟨n, hn⟩ := (t.norms.low x).val.exists_cv
  refine ⟨A + (‖n‖+1) + B + B, ?_⟩
  evt [hm, hA, hB, Cv.ev hn.norm (p := (· ≤ ‖n‖+1)) (ge_mem_nhds (lt_add_one _))] with hm hA hB h
  obtain ⟨b, c⟩ := hB _ (chamber_tube R hm)
  exact add_le_add (add_le_add (add_le_add (hA x) h) b) c

lemma norms_bd (k : Scale) (R : Region) (x : ℋ (X 4)) (i : Fin 4) :
    k.Bd 0 (pd i R.norms x) :=
  bd_zero k (by simpa using! ((temper R).norms.low x).bound [i] le_top)

variable (s : Site R j k r S)
include s

lemma chamber_here (hb : Ev (Tiles.Buffer k.val S z.pt)) : Ev (z.pt ∈ R.chamber) := by
  evt [s.buffer, field_chamber R, hb] with h f hb
  exact f (h _ hb)

lemma actual_bd (x : ℋ (X 4)) (i : Fin 4) : k.Bd 0.01 (pd i R.actual x) := by
  refine s.power.bd.mpr ((View.bd_all.mp ((actual_band R).jet [i]) x).mono ?_)
  simp only [List.length_cons, List.length_nil, Nat.sub_zero, max_eq_left (step_nn R),
    Nat.cast_one, zero_add]
  price only [s.power.pos, s.room, slope_le_small]

lemma cost_bd (x : ℋ (X 4)) :
    k.Bd 0.02 (Action.cost R.frozen R.actual R.norms x (-100)) := by
  have ha : k.Bd 0 (R.frozen.a x) := bd_zero k ((temper R).aux.low x).val
  have hg : k.Bd 0.01 (grad4 R.actual x) := .pi (actual_bd s x)
  have hn : k.Bd 0 (grad4 R.norms x) := .pi (norms_bd k R x)
  unfold Action.cost
  dominance! only [ha, hg, hn]

variable {w : ℋ Node}

omit s env [Epoch] in
lemma pt_bd (hw : k.Bd a w) : k.Bd a w.pt := by
  change k.Bd a (pt w)
  est; simp

lemma form_grad (h : Ev (Entry R z)) (hw : k.Bd a w) (b) :
    k.Bd (a+0.01) (fderiv ℝ ((pulse R j).form b) z (rz z.freq w)) := by
  obtain ⟨p, hp, ne⟩ := unit_cv (h.mono fun h => h.ok)
  obtain ⟨n, hn⟩ := ((temper R).norms.low z.pt).val.exists_cv
  obtain ⟨g, hg, ht⟩ := actual_cv R z.pt
  have hc := (model_smooth j b ht n ne).continuousAt_fderiv (by decide)
  have hcv := Cv.post (hg.prodMk_nhds (hn.prodMk_nhds hp)) hc
  have dg := bd_deriv (pt_bd hw) (actual_bd s z.pt)
  have dn := bd_deriv (pt_bd hw) (norms_bd k R z.pt)
  suffices k.Bd (a+0.01) (fderiv ℝ R.actual z.pt w.pt, fderiv ℝ R.norms z.pt w.pt, w.p) from
    (((bd_zero k hcv.dom).clm_apply this).mono (by simp)).congr
      (h.mono fun h => (h.model_deriv j b w).symm)
  exact dg.prodMk ((dn.mono (by price only)).prodMk (hw.snd.snd.mono (by price only)))

omit s in
lemma pot_grad (h : Ev (Entry R z)) (hw : k.Bd a w) (b) :
    k.Bd a (fderiv ℝ ((pulse R j).pot b) z (rz z.freq w)) := by
  have hz := h.mono fun h => h.ok
  obtain ⟨p, hp, _⟩ := unit_cv hz
  have dl := bd_zero k hp.dom
  have dp : k.Bd a w.p := hw.snd.snd
  have ht : k.Bd a (rz z.freq w).t := hw.fst
  have hpt : k.Bd a (rz z.freq w).pt := pt_bd (w := w) hw
  have ha : k.Bd 0 (R.aux z.pt) := bd_zero k ((temper R).aux.low z.pt).val
  have hb : k.Bd 0 (Raw.z (R.aux z.pt)) := by unfold Raw.z; est
  change k.Bd a (fderiv ℝ (potential R j b) z (rz z.freq w))
  refine Scale.Bd.congr ?_ (h.mono fun h => (h.pot_deriv j b _ (lf_deriv h.ok w)).symm)
  est <;> price only

lemma form_lips (b) : Tiles.Lips k S ((pulse R j).form b) := by
  intro z hz hb
  have h := enter hz (chamber_here s hb)
  refine ⟨h.mono fun h => h.form_diff j b, fun w hw => ?_⟩
  have wd : k.Bd 0 w := by dominance only [hw]
  exact (form_grad s h wd b).mono (by norm_num)

lemma pot_lips (b) : Tiles.Lips k S ((pulse R j).pot b) := by
  intro z hz hb
  have h := enter hz (chamber_here s hb)
  refine ⟨h.mono fun h => h.pot_diff j b, fun w hw => ?_⟩
  have wd : k.Bd 0 w := by dominance only [hw]
  exact (pot_grad (j := j) h wd b).mono (by norm_num)

end

/-! ## Sensitivity of the transport equation

We need stability for both vector fields and the matrix ODE, at
normalized frequency. First compare on jets.
-/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Two expressions of cost at most `a`, agreeing up to 4000 extra
powers. We mostly use `a = 0` (principal parts and normalized
momenta) and `a = 1` (metric derivatives, lower-order coefficients,
velocity, transport generator). -/
structure Match (k : Scale) (a : ℕ) (x y : ℋ E) : Prop where
  size : k.Bd a y
  error : k.Bd (a-4000) (x-y)

namespace Match
variable {i n : ℕ} {x y u v : ℋ E} {ι : Type} [Fintype ι]

lemma left (h : Match k n x y) : k.Bd n x := by
  exact bd_close h.size h.error (by price only)

lemma neg (h : Match k n x y) : Match k n (-x) (-y) :=
  ⟨h.size.neg, h.error.neg.congr (.of_forall fun _ => by abel)⟩

lemma add (h : Match k n x y) (g : Match k n u v) : Match k n (x+u) (y+v) :=
  ⟨h.size.add g.size, (h.error.add g.error).congr (.of_forall fun _ => by abel)⟩

lemma sub (h : Match k n x y) (g : Match k n u v) : Match k n (x-u) (y-v) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma const (k : Scale) (x : E) : Match k 0 x x :=
  ⟨by dominance only, by simp only [sub_self]; exact .zero⟩

lemma prod {u v : ℋ F} (h : Match k n x y) (g : Match k n u v) :
    Match k n (x, u) (y, v) :=
  ⟨h.size.prodMk g.size, h.error.prodMk g.error⟩

lemma pi {f g : ℋ (ι → E)} (h : ∀ a : ι, Match k n (f a) (g a)) : Match k n f g :=
  ⟨.pi fun a => (h a).size, .pi fun a => (h a).error⟩

lemma coord {f g : ℋ (ι → E)} (h : Match k n f g) (a : ι) : Match k n (f a) (g a) :=
  ⟨h.size.coord a, h.error.coord a⟩

lemma sum {f g : ℋ (ι → E)} (h : ∀ a : ι, Match k n (f a) (g a)) :
    Match k n (∑ a, f a) (∑ a, g a) :=
  ⟨.sum _ fun a _ => (h a).size, by
    simp_rw [← Finset.sum_sub_distrib]
    exact .sum _ fun a _ => (h a).error⟩

lemma mono (h : Match k 0 x y) : Match k 1 x y :=
  ⟨h.size.mono (by norm_num), h.error.mono (by norm_num)⟩

section
variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma post (h : Match k 0 x y) {d : E} (hy : Cv y d) {f : E → F} (hf : CAt ⊤ f d) :
    Match k 0 (f x) (f y) := by
  refine ⟨by simpa using bd_zero k (hy.post hf.continuousAt).dom, ?_⟩
  have hx := hy.perturb_bd h.error (by norm_num)
  exact h.error.post_cv (hf.lower le_top) hx hy

lemma apply {f g : ℋ (E →L[ℝ] F)} (h : Match k i f g) (b : Match k n x y) :
    Match k (i+n) (f x) (g y) := by
  refine ⟨by rw [Nat.cast_add]; exact h.size.clm_apply b.size,
    (((h.left.clm_apply b.error).mono ?_).add ((h.error.clm_apply b.size).mono ?_)).congr
      (.of_forall fun _ => by rw [map_sub, sub_apply]; abel)⟩ <;> price only

lemma clm (h : Match k n x y) (L : E →L[ℝ] F) : Match k n (L x) (L y) := by
  simpa only [zero_add] using (const k L).apply h

end

lemma smul {c d : ℋ ℝ} [NormedSpace ℝ E] (h : Match k i c d) (g : Match k n x y) :
    Match k (i+n) (c • x) (d • y) :=
  (h.clm (ContinuousLinearMap.lsmul ℝ ℝ)).apply g

lemma mul {c d r s : ℋ ℝ} (h : Match k i c d) (g : Match k n r s) :
    Match k (i+n) (c*r) (d*s) := h.smul g

lemma half {c d : ℋ ℝ} (h : Match k i c d) : Match k i (c/2) (d/2) := by
  simp_rw [div_eq_mul_inv]; exact h.mul (const _ _)

lemma dot {p q x y : ℋ (X 4)} (h : Match k i p q) (g : Match k n x y) :
    Match k (i+n) (p ⬝ᵥ x) (q ⬝ᵥ y) :=
  sum fun a => (h.coord a).mul (g.coord a)

lemma mv {A B : ℋ (Mat 4)} {x y : ℋ (X 4)} (h : Match k i A B) (g : Match k n x y) :
    Match k (i+n) (A.mv x) (B.mv y) :=
  pi fun a => (h.coord a).dot g

lemma bil {A B : ℋ (Mat 4)} {x y : ℋ (X 4)} (h : Match k i A B) (g : Match k 0 x y) :
    Match k i (A.bil x x) (B.bil y y) := by
  simpa [Mat.bil_eq_dot] using g.dot (h.mv g)

end Match
end

section
variable {ι : Type} [Fintype ι]

def prin (G : Medium ι) := LinearEq.prin G.val
def covector (G : Medium ι) (z : Node) :=
  cov (prin G z.pt) true z.dir

def fullVelocity (G : Medium ι) (z : Node) :=
  hamVec (prin G) z.pt (covector G z)

def motion (G : Medium ι) (z : Node) : Node :=
  (1, Ray.hamil (ham (prin G) true z.t) z.z)

def mixer [DecidableEq ι] (G : Medium ι) (z : Node) :=
  gen G.val z.pt (covector G z)

lemma gdiff (G : Medium ι) (x : X 4) : DifferentiableAt ℝ G.val x :=
  G.smooth.differentiable (by decide) x

lemma ell_deriv (G : Medium ι) (x : X 4) (i) :
    ellDer (prin G) i x = fderiv ℝ WP.ell (prin G x) (pd i G.val x).1 :=
  have e : pd i (prin G) x = (pd i G.val x).1 := pd_clm i (.fst ..) (gdiff G x)
  (pd_chain i ((WP.cAt_ell _).diff le_top) (gdiff G x).fst).trans (congrArg _ e)

lemma cov_dir (G : Medium ι) (z : Node) (hz : z.ok) :
    covector G z = z.freq⁻¹ • cov (prin G z.pt) true z.p := by
  unfold covector Scan.Node.dir cov
  rw [root_smul _ _ _ (inv_pos.mpr hz).le, ← X.cons_smul]
  simp

lemma ham_scale (q : X 4 → WP) (x p : X 4) {c : ℝ} (hc : c ≠ 0) :
    hamVec q x (c • p) = ((hamVec q x p).1, c • (hamVec q x p).2) := by
  have he : force4 q x (c • p) = c • c • force4 q x p := by
    funext i
    unfold force4
    simp only [Mat.bil_smul_left, Mat.bil_smul_right, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [hamVec, he, Mat.mv_smul, Pi.smul_apply, smul_eq_mul,
    Prod.smul_mk, mul_inv_rev, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ hc, mul_one, mul_assoc, inv_mul_cancel_left₀ hc, mul_comm]

lemma motion_unit (G : Medium ι) (z : Node) (hz : z.ok) (hg : IsWave G) :
    rz z.freq⁻¹ (motion G z) =
      (1, X.tail (fullVelocity G z).1, X.tail (fullVelocity G z).2) := by
  rw [fullVelocity, cov_dir G z hz, ham_scale _ _ _ (inv_pos.mpr hz).ne', motion,
    hamil_eq (q := prin G) (gdiff G _).fst (hg _) (len_pos.mp hz)]
  rfl

lemma mixer_eq [DecidableEq ι] (G : Medium ι) (z : Node) (hz : z.ok) :
    mixer G z = bmat G.val true z.t z.z := by
  rw [mixer, cov_dir G z hz, gen_smul _ _ _ (inv_pos.mpr hz).ne']; rfl

variable {G H : ℋ (Medium ι)}

/-- Stability of full Hamilton velocity and transport generator at
unit frequency. Smooth nonlinear operations on convergent
principal data use `Match.post`; remaining operations in these
formulas are polynomial. -/
lemma compare_transport [DecidableEq ι] (hz : Ev z.ok)
    (mq : Match k 0 (prin G z.pt) (prin H z.pt))
    (mg : Match k 1 (G z.pt) (H z.pt))
    (md : ∀ i : Fin 4, Match k 1 (pd i G.val z.pt) (pd i H.val z.pt))
    {q : WP} (cq : Cv (prin H z.pt) q) (hq : q.Good) :
    Match k 1 (fullVelocity G z) (fullVelocity H z) ∧
    Match k 1 (mixer G z) (mixer H z) := by
  -- Normalized momentum, covector and inverse speed.
  obtain ⟨p, cp, hp⟩ := unit_cv hz
  have mp : Match k 0 z.dir z.dir :=
    ⟨by simpa using bd_zero k cp.dom, by simp only [sub_self]; exact .zero⟩
  have reg : CAt ⊤ (fun d : WP × X 3 => cov d.1 true d.2) (q, p) :=
    (cAt_root (hq.2 p hp) true).neg.xcons contDiffAt_snd
  have ell := WP.cAt_ell q
  have velocity : CAt ⊤ (fun d => d.1.ell.mv (cov d.1 true d.2) 0) (q,p) := by
    have ge := ell.comp (q,p) contDiffAt_fst
    unfold Mat.mv
    exact ContDiffAt.sum fun i _ =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp ge 0) i).mul (contDiffAt_pi.mp reg i)
  have he := mq.post cq ell
  have hc : Match k 0 (covector G z) (covector H z) :=
    (mq.prod mp).post (cq.prodMk_nhds cp) reg
  have hv := he.mv hc
  have hi := (mq.prod mp).post (cq.prodMk_nhds cp) (velocity.inv (hq.speed_ne true hp))
  -- Derivative of principal symbol tensor costs one.
  have deriv (i : Fin 4) :
      Match k 1 (ellDer (prin G) i z.pt) (ellDer (prin H) i z.pt) := by
    simp_rw [ell_deriv]
    exact (mq.post cq ((WP.cAt_ell q).fderiv_right (by decide))).apply
      ((md i).clm (.fst ..))
  constructor
  · have force : Match k 1 (force4 (prin G) z.pt (covector G z)) (force4 (prin H) z.pt (covector H z)) :=
      Match.pi fun i => ((deriv i).bil hc).neg.half
    exact hi.smul (hv.mono.prod force)
  · have mflux : Match k 1
        (speedDer (prin G) z.pt (covector G z)) (speedDer (prin H) z.pt (covector H z)) := by
      unfold speedDer
      dsimp only
      simp only [div_eq_mul_inv]
      refine Match.mul (i := 1) (Match.sum fun i => ?_) hi
      exact ((hv.coord i).mul (((deriv i).mv hc).coord 0)).sub
        ((((he.coord 0).coord i).mul ((deriv i).bil hc)).mul (.const _ _))
    have mb (i : Fin 4) : Match k 1 ((G z.pt).b i) ((H z.pt).b i) := by
      exact (mg.clm (.snd ..)).coord (some i)
    have mdiv : Match k 1
        (∑ i, (ellDer (prin G) i z.pt).mv (covector G z) i)
        (∑ i, (ellDer (prin H) i z.pt).mv (covector H z) i) :=
      Match.sum fun i => ((deriv i).mv hc).coord i
    unfold mixer gen
    simp only [mul_inv_rev]
    refine (hi.mul (.const _ _)).smul (n := 1) ?_
    exact ((mdiv.sub mflux).smul (.const _ _)).add (.sum fun i => (hc.coord i).smul (mb i))

end

section
variable [Epoch] [env : Env] (s : Site R j k r S)
include env

lemma canonical_motion (R) (j) :
    Ev (motion (std R j) = ride R.actual) := by
  evt [principal R j, (temper R).actual.temporal] with hg ht
  have he : ham (prin (std R j)) true = Ray.H (tensor R.actual) 0 := by
    funext t z
    change root (std R j (Ray.event t z)).p true z.2 = _
    rw [hg]
    exact (ht _).root_wpOf _
  unfold motion ride
  rw [he]
  rfl

include s

lemma compare (hz : Ev z.ok) :
    Match k 1 (fullVelocity S.base z) (fullVelocity (std R j) z) ∧
    Match k 1 (mixer S.base z) (mixer (std R j) z) := by
  obtain ⟨g, hg, ht⟩ := actual_cv R z.pt
  have cp : Cv (prin (std R j) z.pt) (wpOf (unpack g)) :=
    ((hg.post unpackCLM.continuous.continuousAt).post ht.cAt_wpOf.continuousAt).congr_ev
      ((principal R j).mono fun h => (h _).symm)
  have q := quiet_std R j s.power s.room
  have jet (w : List (Fin 4)) (hw : w.length ≤ 5) :
      Match k 1 (pds w S.base z.pt) (pds w (std R j) z.pt) :=
    ⟨(q w z.pt).mono (by price only [hw, slope_le_small]),
      (s.touch w hw z.pt).mono (by norm_num)⟩
  exact compare_transport hz ⟨by simpa using bd_zero k cp.dom,
    (s.touch.prin z.pt).mono (by norm_num)⟩
    (jet [] (by decide)) (fun i => jet [i] (by simp)) cp ht.wpOf_good

lemma mixer_err (hz : Ev z.ok) :
    k.Bd (-3900) (bmat (Tiles.eqn S) true z.t z.z - bmat (std R j).val true z.t z.z) := by
  refine ((compare s hz).2.error.mono (by norm_num)).congr ?_
  evt [hz]
  rw [mixer_eq _ _ hz, mixer_eq _ _ hz]; rfl

omit s env [Epoch] in
lemma rz_sub (a : ℝ) (u v : Node) : rz a (u-v) = rz a u - rz a v :=
  Prod.ext rfl (Prod.ext rfl (smul_sub a u.p v.p))

lemma speed_err (hz : Ev z.ok) :
    k.Bd (-3900) (rz z.freq⁻¹ (Tiles.speed S z - ride R.actual z)) := by
  have m := (compare s hz).1
  have b := ((Match.const k (1:ℝ)).mono.prod
    (((m.clm (.fst ..)).clm (X.tailL _)).prod ((m.clm (.snd ..)).clm (X.tailL _))))
  refine (b.error.mono (by norm_num)).congr ?_
  evt [hz, canonical_motion R j, s.mild.hyper.wave, (canonical R j k).wave] with hz hb hg hh
  change _ = rz _ (motion S.base z - _)
  rw [rz_sub, ← hb, motion_unit _ _ hz hg, motion_unit _ _ hz hh]
  rfl

end

/-! ## Drift -/

open scoped MatrixEst in
lemma robustness {ι : Type} [Fintype ι] {F X B : ℋ (Matrix ι ι ℝ)} {t : ℋ ℝ}
    (hf : k.Bd 1 F) (hx : k.Bd (-3800) X) (hb : k.Bd (-3900) B)
    (ht : k.Bd (-3800) t) (u : ℋ (ι → ℝ)) :
    Ev (u ⬝ᵥ (X *ᵥ u) + 2 * (u ⬝ᵥ (F *ᵥ (B *ᵥ u))) - 2*t*(u ⬝ᵥ (F *ᵥ u)) ≤
        k.val ^ (-2000:ℝ) * (u ⬝ᵥ u)) := by
  let e : ℋ ℝ := u ⬝ᵥ (X *ᵥ u) + 2 * (u ⬝ᵥ (F *ᵥ (B *ᵥ u))) - 2*t*(u ⬝ᵥ (F *ᵥ u))
  have du : k.g.Dom u ‖u‖ := .self_norm
  have de : k.g.Dom e (k.val ^ (-3000:ℝ) * ‖u‖^2) := by
    unfold e
    est [hf.dom, hx.dom, hb.dom, ht.dom]
    dominance only
  change Ev (e ≤ _)
  have lo : Ev (‖u‖^2 ≤ u ⬝ᵥ u) :=
    .of_forall fun _ => by simp only [dotProduct, ← pow_two, ← len_sq]; gcongr; exact norm_le_len _
  dominance only [lo, de]

section
variable [Epoch] [env : Env] (s : Site R j k r S)
  (hz : Ev (Tiles.Legal k.val S z))
include env s hz

lemma chamber_legal : Ev (z.pt ∈ R.chamber) := by
  refine chamber_here s ?_
  have nn : Ev (0 ≤ k.val ^ (-2:ℝ)) := by dominance only
  evt [nn, hz]
  exact ⟨z, hz, by rwa [dist_self]⟩

lemma enter_legal : Ev (Entry R z) :=
  enter (hz.mono fun h => h.1) (chamber_legal s hz)

lemma form_size :
    Ev ((∀ b, ‖(pulse R j).form b z‖ ≤ k.val) ∧
        ∀ u, u ⬝ᵥ u ≤ k.val * ∑ b, (pulse R j).q b z u) := by
  obtain ⟨A, hm⟩ := conditioning (chamber_legal s hz)
  obtain ⟨C, -, h⟩ := Action.form_bounds j A
  have hc : Ev (C ≤ k.val) := by dominance only
  evt [enter_legal s hz, hm, hc] with he hm hc
  obtain ⟨a, b⟩ := h he.cone_lift he.decay.pos hm
  exact ⟨fun i => (a i).trans hc, fun u => (b u).trans
    (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => he.nonneg j _ _))⟩

omit s hz in
lemma matrix (R) (j) :
    Ev (∀ z : Node, bmat (std R j).val true z.t z.z =
      gen (j.wave R.frozen R.actual) z.pt (lift R.actual z).2) := by
  evt [principal R j, rep R j, (temper R).actual.temporal] with hg he ht
  intro z
  simp only [bmat]
  rw [hg, cov, (ht _).root_wpOf, he]
  rfl

lemma canonical_drift (u : ℋ (j.Idx → ℝ)) (b : Block) :
    Ev (
      let H := pulse R j
      let w := ride R.actual z
      let B := bmat (std R j).val true z.t z.z
      u ⬝ᵥ (fderiv ℝ (H.form b) z w *ᵥ u) + 2 * (u ⬝ᵥ (H.form b z *ᵥ (B *ᵥ u))) ≤
      2 * fderiv ℝ (H.pot b) z w * H.q b z u +
      k.val ^ (0.2:ℝ) * ∑ j, if b < j then H.q j z u else 0) := by
  obtain ⟨A, hm⟩ := conditioning (chamber_legal s hz)
  obtain ⟨C, -, drift⟩ := Action.drift j A
  have hc : Ev (C * Action.cost R.frozen R.actual R.norms z.pt (-100) / (1/4) ≤ k.val ^ (0.2:ℝ)) := by
    dominance only [cost_bd s z.pt]
  evt [enter_legal s hz, hm, hc, matrix R j] with h hm hc hb
  dsimp only
  rw [h.form_ride, hb]
  refine (drift _ _ _ z.pt _ _ (1/4) h.cone_lift h.decay hm h.actual h.aux h.norms
    (by constructor <;> norm_num) b u).trans ?_
  refine add_le_add
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.pot_ride j b) (by norm_num)) (h.nonneg j b u))
    (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ =>
      ite_nonneg (h.nonneg j i u) le_rfl))

omit s env hz [Epoch] in
lemma rz_cancel {a : ℝ} (ha : a ≠ 0) (u : Node) : rz a (rz a⁻¹ u) = u :=
  Prod.ext rfl (Prod.ext rfl (smul_inv_smul₀ ha _))

/-- Spend the additive error of `Drift` on velocity and mixer errors. -/
lemma pulse_drift (u : ℋ (j.Idx → ℝ)) (b : Block) :
    Ev (Tiles.Drift k.val S (pulse R j) b z u) := by
  have h := enter_legal s hz
  have ok := h.mono fun h => h.ok
  have hf : k.Bd 1 ((pulse R j).form b z) := by
    have hle : Ev (‖(pulse R j).form b z‖ ≤ k.val) :=
      (form_size s hz).mono fun h => h.1 b
    dominance only [hle]
  have hw := speed_err s ok
  have small := robustness hf ((form_grad s h hw b).mono (by norm_num)) (mixer_err s ok)
    ((pot_grad (j := j) h hw b).mono (by norm_num)) u
  evt [canonical_drift s hz u b, small, ok] with good small ok
  rw [rz_cancel (ne_of_gt ok)] at small
  simp only [map_sub, Matrix.sub_mulVec, Matrix.mulVec_sub, dotProduct_sub] at small
  dsimp only [Tiles.Heart.q] at good
  unfold Tiles.Drift Tiles.along Tiles.Heart.q
  price +defeq only [good, small]

omit hz in
lemma pulse_heart : Tiles.HeartOk k S (pulse R j) where
  form := form_lips s
  pot := pot_lips s
  size _ b h := (form_size s h).mono fun h => ⟨h.1 b, Action.transpose_form ..⟩
  pos _ _ _ h := (enter_legal s h).mono fun h => h.nonneg j _ _
  cover _ _ h := (form_size s h).mono fun h => h.2 _
  drift _ _ _ h := pulse_drift s h _ _

end

public lemma beats [Epoch] [Env] : Beats :=
  fun R j _ _ _ s => ⟨fun _ hz => (speed_err s (hz.mono fun h => h.1)).mono (by norm_num),
    pulse R j, pulse_heart s, .of_forall fun _ => rfl⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Install
