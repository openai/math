module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Strategy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Flight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-!
# Ray pricing estimates, and completion of the corridor theorem

First we purchase a ticket. We work under a `Budget`, with two
scales:

* K, tile scale. Here k has subpower cost, simplifying
  power-counting. Use this to pay for the endpoint costs,
  Lipschitz controls, and off-diagonal coupling.
* Q, rate scale. Here even k could be too expensive! We
  still have the low geometry bound A at subpower cost.
  The value Q itself serves as staircase price. We need
  to pay growth rates, modulo endpoint terms, for frequency
  and for each action block with this price.

Result: `priced`.

Then we pull everything together to prove the main theorem
(`assemble` near the end of the file).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough

set_option autoImplicit false
noncomputable section
open scoped Price
section
open scoped Dominance Est
open scoped Accelerate EstAuto Matrix Matrix.Norms.Elementwise
open Scan Patch ER Gauge Filter Topology
open Axial Set

structure Budget (s : Shape) (K Q : Scale) (p : ℋ Patch) : Prop extends Bank K Q p where
  allowance : Ev (p.Allowance s)

lemma Budget.large {s} {K Q : Scale} {p : ℋ Patch} (h : Budget s K Q p) :
    Ev (p.k ^ 20 ≤ K.val) := by
  dominance only [h.size]

lemma stair_abs {p : Patch} {x} (h : Sky p x) : |p.stair x| ≤ 2 * p.span := by
  have t (i) : p.lift x.pt i ∈ Icc (p.c.lo i-p.k⁻¹) (p.c.hi i+p.k⁻¹) :=
    ⟨h.mem.1 i, h.mem.2 i⟩
  have u := t 0; rw [lift_U] at u
  have v := t 1; rw [lift_t] at v
  unfold stair span Corridor.width
  have w := span_lb h.toOk; unfold span Corridor.width at w
  price! only [u.1, u.2, v.1, v.2, h.toOk.big, w]

namespace Budget
variable {s : Shape} {K Q : Scale} {p : ℋ Patch} (h : Budget s K Q p)
include h

lemma tilt_mag : K.Mag 0 p.tilt := by
  unfold tilt; dominance only [h.size, h.toCalm.big]

lemma Q_cost : K.Bd 0 Q.val := by
  dominance only [h.afford, Ev.all Q.pos, K.log_mag]

end Budget

/-- Conditions at a (not necessarily unit) sky point. -/
structure Air (s : Shape) (K Q : Scale) (p : ℋ Patch) (x : ℋ Node) : Prop
    extends Budget s K Q p where
  sky : Ev (Sky p x)

variable {s : Shape} {K Q : Scale} {p : ℋ Patch} {x : ℋ Node}

namespace Air
variable (h : Air s K Q p x)
include h

lemma here : Ev (x.pt ∈ p.land) := h.sky.mono fun g => g.mem

lemma stair : Ev (|Q.val * p.stair x| ≤ Real.log K.val / 50) := by
  evt [h.sky, h.room] with g r
  rw [abs_mul, abs_of_pos Q.pos]
  exact (mul_le_mul_of_nonneg_left (stair_abs g) Q.pos.le).trans (by price! only [r])

lemma mark {a : Axial.Flag} {f : CF} (m : Mark a f) (l : a ≤ .b) :
    Q.Bd 0 (f p.c.B (p.lift x.pt)) := by
  let v : Probe := ⟨.b, f, (Tagged.mark m).mono (Nat.zero_le _) l⟩
  have e : Ev (|f p.c.B (p.lift x.pt)| ≤ p.c.A) := by
    evt [h.probe v, h.sky] with t g
    simpa only [v, major, mul_one] using (t.low _ g.mem).bounds v (by simp)
  dominance only [e, h.cheap]

lemma DL (k) : Q.Bd 0 (p.br x 0 1 k) := by
  induction k using frameCases
  · exact h.mark Mark.DL_D (by decide)
  · exact h.mark Mark.DL_L (by decide)
  · exact h.mark (Mark.DL_E _) (by decide)

lemma DE (i j) : Q.Bd 0 (p.br x 0 (screen i) (screen j)) :=
  h.mark (Mark.DE_E ..) (by decide)

/-! ## Tile-scale geometry -/

lemma adm : K.g.Adm (p.g x.pt) where
  temporal := h.sky.mono fun g => g.temp
  size := by dominance only [h.temporal_bd h.here]

lemma jac_bd : K.Bd 0 (jac p.φ x.pt) := by
  dominance only [(h.jac_sym h.here).kval]

lemma jac_back : K.Bd 0 (jac p.φ x.pt).inv := (h.jac_inv_sym h.here).kval

lemma det_ne : Ev ((jac p.φ x.pt).det ≠ 0) := h.sky.mono fun g => g.φ_det

lemma det_mag : K.Mag 0 (jac p.φ x.pt).det :=
  ⟨h.jac_bd.det₀, h.jac_back.det_lo h.det_ne⟩

lemma θ_pos : Ev (0 < p.θ x) := h.sky.mono fun g => g.θ_pos

lemma clock_mag : K.Mag 0 (p.clock x) := by
  have here : K.g.Dom (p.flux x) (p.θ x) := h.adm.future (h.sky.mono fun g => g.flux_future)
  have there := (h.regular _ h.here).future (h.sky.mono fun g => g.regular_future)
  have up := (h.jac_bd.dom_mv (p.flux x)).coord 0
  have down : K.g.Dom (p.θ x) ‖(jac p.φ x.pt).mv (p.flux x)‖ :=
    (h.jac_back.dom_of_mv h.det_ne (p.flux x)).coord 0
  dominance! [h.θ_pos, h.sky.mono fun g => g.clock_eq]

lemma dir0 : Ev (0 ≤ p.dir x 0) := h.sky.mono fun g => g.cone_dir.1

lemma dir1 : Ev (0 ≤ p.dir x 1) := h.sky.mono fun g => g.cone_dir.2.1

lemma tilt_pos : Ev (0 < p.tilt) := h.sky.mono fun g => g.tilt_pos

end Air

/-! ## At unit regular momentum -/

/-- Normalize by positive homogeneity to such a point for Lipschitz prices. -/
structure CheckIn (s : Shape) (K Q : Scale) (p : ℋ Patch) (x : ℋ Node) : Prop
    extends Air s K Q p x where
  unit : Ev (‖p.ζ x‖ = 1)

namespace CheckIn

variable (h : CheckIn s K Q p x)
include h

lemma ζ_mag : K.Mag 0 (p.ζ x) := by dominance only [h.unit]

lemma ω_mag : K.Mag 0 (p.ω x) := by
  have u := h.jac_bd.tp.mag_mv (by simp only [Mat.det_tp]; exact h.det_mag.2) h.ζ_mag
  have e : Ev ((jac p.φ x.pt).tp.mv (p.ζ x) = p.ω x) := by
    evt [h.det_ne] with d
    change Mat.mv _ ((jac p.φ x.pt).inv.tp.mv (p.ω x)) = _
    rw [Mat.tp_inv, Mat.mv_inv_mv]
    rwa [Mat.det_tp]
  dominance only [e, u]

lemma p_mag : K.Mag 0 x.p := by
  have e := h.sky.mono fun g => g.ω_eq
  have b : K.g.Dom (Ray.cov (p.g x.pt) 0 x.p) ‖x.p‖ := by
    unfold Ray.cov
    est [h.adm.ham x.p, show K.g.Dom x.p ‖x.p‖ by dominance only]
  refine ⟨?_, by dominance only [b, e, h.ω_mag]⟩
  have a := h.ω_mag.1.tail
  simpa only [Patch.ω, Wave.cov, X.tail_cons] using a

lemma tile_freq_mag : K.Mag 0 x.freq := h.p_mag.len

lemma id_sym : K.Sym 0 0 (fun y => y) x := by
  have pt := h.z_bd h.here
  have bd : K.Bd 0 x := (pt.coord 0).prodMk (pt.tail.prodMk h.p_mag.1)
  exact ((Drift.kid x).kmono (by norm_num : -(0:ℝ) ≤ 0)).ksym bd

lemma p_sym : K.Sym 0 0 Node.p x := by
  change K.Sym 0 0 (fun y => y.2.2) x
  est [h.id_sym]

lemma pt_sym : K.Sym 0 0 Node.pt x := by
  change K.Sym 0 0 (fun y => X.cons y.1 y.2.1) x
  est [h.id_sym]

lemma metric_sym : K.Sym 0 0 (fun y => p.g y.pt) x := by
  est [h.pt_sym, h.g_sym h.here]

lemma temp_near : Ev (∀ᶠ y in 𝓝 x, Temporal (p.g y.pt)) := by
  evt [h.pt_sym.uc 0 (by simp), h.sky] with d g
  exact (d.continuousAt.eventually g.near).mono fun _ m => g.toOk.temp m

lemma ω_sym : K.Sym 0 0 p.ω x := by
  have t := (h.metric_sym.mono (show K.g.Dom _ 1 by dominance only)).twin
  have u := (h.p_sym.mono (show K.g.Dom _ 1 by dominance only)).twin
  have l : K.g.Dom (1 : ℋ ℝ) ‖x.p‖ := by dominance only [h.p_mag]
  apply ((t.cov h.adm h.adm u l l).left.mono (by dominance only)).congr
  exact h.temp_near.mono fun g => g.mono fun _ a => Sky.ω_eq_of a

lemma compose {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d a}
    {f : ℋ (X 4 → E)} (t : K.Sym d a f x.pt)
    (hd : 0 ≤ -d := by norm_num) (ha : a ≤ 0 := by norm_num) :
    K.Sym 0 0 (fun y => f y.pt) x :=
  (h.pt_sym.drift.kmono hd).kthen (t.kmono ha)

lemma flux_sym : K.Sym 0 0 p.flux x := by
  unfold flux
  est [h.ω_sym, h.compose (h.g_inv_sym h.here)]

lemma θ_sym : K.Sym 0 0 p.θ x := h.flux_sym.apply 0

lemma θ_mag : K.Mag 0 (p.θ x) := by
  have e : Ev (p.θ x = Ray.vel (p.g x.pt) 0 x.p 0) :=
    h.sky.mono fun g => congrFun g.flux_eq _
  dominance only [h.θ_sym.kval, h.adm.lo_vel x.p, h.p_mag, e]

lemma J_sym : K.Sym 0 0 (fun y => jac p.φ y.pt) x := h.compose (h.jac_sym h.here)

lemma clock_sym : K.Sym 0 0 p.clock x := by
  have t : K.Sym 0 0 (fun y => (jac p.φ y.pt).mv (p.flux y) 0 * (p.θ y)⁻¹) x := by
    est [h.J_sym, h.flux_sym, h.θ_sym, h.θ_mag]
    dominance
  apply t.congr
  evt [h.temp_near] with n
  exact n.mono fun _ g => (Sky.clock_eq_of g).trans (div_eq_mul_inv _ _)

lemma lt_bd : K.Bd 0 (p.lt x.pt) :=
  (((h.primitive h.here proto_fr).kval.coord 1).coord 1)

lemma comp_sym : K.Sym 0 0 p.comp x := by
  unfold comp
  est [h.compose (h.frame_sym h.here), h.ω_sym]

lemma cash_sym : K.Sym 0 0 (p.cash) x := by
  unfold cash
  est [h.comp_sym, h.tilt_mag.1.dom]

/-- Cheap relative to tile scale. Here we can afford even the inverse tilt. -/
lemma cash_mag : K.Mag 0 (p.cash x) := by
  dominance only [h.cash_sym.kval, h.dir0, h.dir1, h.tilt_mag, h.tilt_pos,
    Ev.all (p.cash_eq x), h.sky.mono fun g => g.θ_dir, h.θ_mag, h.lt_bd]

lemma ζ_sym : K.Sym 0 0 p.ζ x := by
  unfold ζ chart
  simp only [Function.comp_apply, Ray.lift, Patch.full]
  est [h.compose (h.jac_inv_sym h.here), h.ω_sym]

lemma allowance_ink : Ev (
    (Action.freq (p.ζ x))⁻¹ ≤ p.k ∧
    ∀ b, ‖fderiv ℝ (ink s b) (p.canvas x)‖ ≤ p.k) := by
  evt [h.allowance, h.sky, h.unit] with a g t
  exact a.ink x g t

lemma canvas_sym : K.Sym 0 0 p.canvas x := by
  unfold canvas
  est [h.ζ_sym, h.compose (h.g_ten_sym h.here)]

lemma freq_mag : K.Mag 0 (Action.freq (p.ζ x)) := by
  refine ⟨h.ζ_sym.kval.tail.len, ?_⟩
  dominance only [h.allowance_ink.mono fun a => a.1, h.size,
    h.sky.mono fun g => freq_pos g.regular_cone]

lemma freq_sym : K.Sym 0 0 (fun y => Action.freq (p.ζ y)) x := by
  unfold Action.freq len
  have m : K.Mag 0 (len (X.tail (p.ζ x))) := h.freq_mag
  est [h.ζ_sym]
  all_goals simp only [← len_sq]; dominance

lemma joint_mag : K.Mag 0 ((jac p.φ x.pt).det / p.clock x) := by
  dominance only [h.det_mag, h.clock_mag]

lemma joint_sym : K.Sym 0 0 (fun y => (jac p.φ y.pt).det / p.clock y) x := by
  est [h.J_sym, h.clock_sym, h.clock_mag]
  dominance

lemma stair_sym : K.Sym 0 0 (fun y => Q.val * p.stair y) x := by
  unfold Patch.stair
  est [h.pt_sym, h.period_bd.dom, h.Q_cost.dom]

end CheckIn

/-! ## Derivative bounds -/
lemma small_log {a : ℋ ℝ} (m : K.Mag 0 a) :
    Ev (|Real.log a| ≤ Real.log K.val / 100) := by
  evt [m.1 (1/100) (by norm_num), m.2 ((-1)/100) (by norm_num)] with u d
  simp only [Real.norm_eq_abs] at u d
  price +logs only [u, d, K.pos]

lemma log_drift {f : ℋ (Node → ℝ)} (t : K.Sym 0 0 f x) (m : K.Mag 0 (f x)) :
    K.Wander 0 0 (fun y => Real.log (f y)) x :=
  (t.drift.log (by dominance only [m]) (by dominance only [m])).mono (by dominance only)

lemma mild_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (Node → E)} (t : K.Wander 0 0 f x) :
    K.Bd 0 (fderiv ℝ f x) := by
  exact ((t.fderiv_iso (l := ⊤) le_top).mono (by dominance only)).kval

namespace CheckIn

variable (h : CheckIn s K Q p x)
include h

lemma ticker : K.Wander 0 0 (p.ticker Q.val) x :=
  (log_drift h.cash_sym h.cash_mag).sub h.stair_sym.drift

lemma pot (b) : K.Wander 0 0 ((p.heart s Q.val).pot b) x :=
  let scale (a : ℝ) := a • ContinuousLinearMap.id ℝ ℝ
  let ratio := (log_drift h.freq_sym h.freq_mag).sub (log_drift h.cash_sym h.cash_mag)
  let density := log_drift h.joint_sym h.joint_mag
  ((ratio.clm (scale _)).sub (density.clm (scale _))).add h.stair_sym.drift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (Node → E)}

lemma lip (d : Ev (DifferentiableAt ℝ f x)) (t : K.Bd 0 (fderiv ℝ f x)) :
    Ev (CheapAt K.val x f) := by
  refine d.and (Ev.forall_imp.mpr fun v m => ?_)
  have b : K.Bd 0 v := by dominance only [m]
  have c : K.Bd 0 (dil x.freq v) := by
    change K.Bd 0 (v.1, v.2.1, x.freq • v.2.2)
    est [h.tile_freq_mag.1]
  exact t.clm_apply c _ (by norm_num)

lemma lip_wander (t : K.Wander 0 0 f x) : Ev (CheapAt K.val x f) :=
  h.lip ((t.uc 1 (by simp)).mono fun g => g.diff (by simp)) (mild_deriv t)

lemma form (b) : Ev (CheapAt K.val x ((p.heart s Q.val).form b)) := by
  have c := (h.canvas_sym.uc 1 (by simp)).mono fun g => g.diff (by simp)
  have d : Ev (DifferentiableAt ℝ (ink s b) (p.canvas x)) :=
    h.sky.mono fun g => (ink_cat g.regular_cone s b).diff le_top
  have t : K.Bd 0 (fderiv ℝ (ink s b) (p.canvas x)) := by
    dominance only [h.size, h.allowance_ink.mono fun g => g.2 b]
  change Ev (CheapAt K.val x (ink s b ∘ p.canvas))
  apply h.lip ((d.and c).mono fun g => g.1.comp x g.2)
  refine ((t.clm_comp (mild_deriv h.canvas_sym.drift)).mono (by price)).congr ?_
  evt [d, c]
  exact (fderiv_comp x d c).symm

/-- Pay derivative and endpoint costs. -/
lemma light : Ev (p.Light s K.val Q.val x) := by
  have f : Ev (∀ b, CheapAt K.val x ((p.heart s Q.val).form b)) :=
    Ev.forall_finite.mpr h.form
  have g : Ev (∀ b, CheapAt K.val x ((p.heart s Q.val).pot b)) :=
    Ev.forall_finite.mpr fun b => h.lip_wander (h.pot b)
  evt [f, g, h.lip_wander h.ticker, small_log h.cash_mag, h.stair, small_log h.tile_freq_mag,
       small_log h.freq_mag, small_log h.joint_mag] with f g t c a u d m
  refine ⟨f, g, t, fun b => ?_, ?_⟩
  · dsimp only [heart, seam]
    price only [c, a, d, m, power_le s b]
  · rw [Node.lf, Patch.ticker]
    price only [c, a, u]

end CheckIn

/-! ## Frequency pricing -/

namespace Air

variable (h : Air s K Q p x)
include h

/-- The squared rough bracket can be paid with one factor tilt. -/
lemma tilt_br (i j k) : Q.g.Dom (p.tilt * p.br x i j k ^ 2) 1 := by
  let B : ℋ Box := p.c.B
  let z : ℋ (X 4) := p.lift x.pt
  have f : Q.g.Dom (B.frame z) p.k := by
    have a : Ev (‖B.frame z‖ ≤ p.k) :=
      h.sky.mono fun g => by simpa using (g.short _ g.mem).fr
    dominance only [a]
  have g : Q.g.Dom (B.frame z).inv p.k := by
    have a : Ev (‖(B.frame z).inv‖ ≤ p.k) :=
      h.sky.mono fun g => by simpa using (g.short _ g.mem).fr_inv
    dominance only [a]
  have d (r a b) : Q.g.Dom (pd r (fun y => B.fr a y b) z) (p.k^2) := by
    have m : Ev (|pd r (fun y => B.fr a y b) z| ≤ p.k^2) := by
      evt [h.sky, h.coarse [r]] with l e
      have s : CAt ⊤ B.frame z := CAt.pi_iff.mpr fun _ => l.box.smooth_fr _ _ l.sky_eye
      change |pd r (fun y => B.frame y a b) z| ≤ _
      rw [pd_apply _ ((CAt.pi_iff.mp s a).diff le_top), pd_apply _ (s.diff le_top)]
      exact (norm_le_pi_norm _ b).trans ((norm_le_pi_norm _ a).trans (e _ l.mem).fr)
    dominance only [m]
  have a (i) : Q.g.Dom (B.fr i z) p.k := f.coord i
  have r : Q.g.Dom (CF.br i j k B z) (p.k^4) := by
    unfold CF.br Box.der; est
  unfold tilt br
  dominance! only [r]

lemma A_large : Ev (2 ≤ p.c.A) := h.ok.mono fun g => g.A

lemma rise_pos : Ev (0 < p.rise x) := h.sky.mono fun g => g.rise_pos

lemma rise_large : Ev (p.dir x 0 + p.c.A⁻¹ * p.dir x 1 ≤ p.rise x) := by
  evt [h.sky, h.dir1] with g a
  rw [rise, g.θ_dir]
  price! only [g.toOk.lt_pos g.mem, (g.low _ g.mem).L, a]

lemma rise0 : Q.g.Dom (p.dir x 0) (p.rise x) := by
  dominance only [h.dir0, h.dir1, h.A_large, h.rise_large]

lemma rise1 : Q.g.Dom (p.dir x 1) (p.rise x) := by
  dominance only [h.dir0, h.dir1, h.A_large, h.rise_large, h.cheap]

lemma cash0 : Q.g.Dom (p.tilt * p.dir x 0) (p.cash x) := by
  simp only [cash_eq]; dominance only [h.dir0, h.dir1, h.tilt_pos]

lemma cash1 : Q.g.Dom (p.dir x 1) (p.cash x) := by
  simp only [cash_eq]; dominance only [h.dir0, h.dir1, h.tilt_pos]

/-- Screen component charged by geometric mean. -/
lemma screen_cost (i) : Q.g.Dom (p.dir x (screen i)^2) (p.dir x 0 * p.dir x 1) := by
  have a := h.sky.mono fun g => g.cone_dir.2.2
  fin_cases i
  · change Q.g.Dom (p.dir x 2 ^ 2) _
    dominance only [a]
  · change Q.g.Dom (p.dir x 3 ^ 2) _
    dominance only [a]

lemma rise_dir (i) : Q.g.Dom (p.dir x i) (p.rise x) := by
  cases i using frameCases with
  | d => exact h.rise0
  | l => exact h.rise1
  | e i => dominance only [h.screen_cost i, h.rise0, h.rise1]

omit h in
lemma comp_scr (p : Patch) (x) (i) : p.comp x (screen i) = p.dir x (screen i) := by
  rw [dir_eta]; fin_cases i <;> rfl

lemma rise_comp (i) : Q.g.Dom (p.comp x i) (p.rise x) := by
  cases i using frameCases with
  | d =>
    have e : Ev (p.dir x 1 = -p.comp x 0) := by simp [dir_eta]
    dominance only [e, h.rise1]
  | l =>
    have e : Ev (p.dir x 0 = -p.comp x 1) := by simp [dir_eta]
    dominance only [e, h.rise0]
  | e i => simp only [comp_scr]; exact h.rise_dir _

omit h in
lemma br_diag (p : Patch) (x) (i k) : p.br x i i k = 0 := by
  price only [Sky.br_swap p x i i k]

lemma termL (i k) :
    Q.g.Dom (p.dir x i * (p.tilt * (p.br x i 1 k * p.comp x k))) (p.cash x * p.rise x) := by
  cases i using frameCases with
  | d => dominance only [h.cash0, h.DL k, h.rise_comp k]
  | l => simp only [br_diag]; dominance only
  | e i =>
    -- Tilt is small enough to absorb a rough bracket even
    -- using the geometric mean screen bound.
    dominance only [h.screen_cost i, h.tilt_br (screen i) 1 k, h.tilt_pos,
      h.cash0, h.cash1, h.rise_comp k]

/-- Term from transporting p(D). For screen i, use that [E,D] has
only screen components: the two screen factors let us pay even close to
the generator, where cash can be small relative to frame frequency. -/
lemma termD (i k) :
    Q.g.Dom (p.dir x i * (p.br x i 0 k * p.comp x k)) (p.cash x * p.rise x) := by
  cases i using frameCases with
  | d => simp only [br_diag]; dominance only
  | l =>
    dominance only [h.cash1, h.DL k, h.rise_comp k, Ev.all (Sky.br_swap p x 1 0 k)]
  | e i =>
    simp only [Sky.br_swap _ _ (screen i) 0]
    cases k using frameCases with
    | d => dominance only [h.sky.mono fun g => (g.br_soft i).1]
    | l => dominance only [h.sky.mono fun g => (g.br_soft i).2]
    | e k =>
      simp only [comp_scr]
      dominance only [h.screen_cost i, h.screen_cost k, h.DE i k, h.cash1, h.rise0]

lemma cash_rate : Q.g.Dom (p.cashRate x) (p.cash x * p.rise x) := by
  unfold cashRate
  apply Gauge.Dom.neg
  refine Gauge.Dom.sum _ (fun i _ => ?_)
  simp only [dotProduct, mul_add, Finset.mul_sum]
  exact (Dom.sum _ (fun k _ => h.termD i k)).add (Dom.sum _ (fun k _ => h.termL i k))

/-- Log growth rate per stair has subpower cost in Q. -/
lemma cash_log : Q.g.Dom (p.cashLog x) (p.rise x) := by
  unfold cashLog
  dominance only [h.cash_rate]

lemma drop : Ev (Tiles.along (p.setup s) x (p.ticker Q.val) ≤ 0) := by
  have a : Ev (p.cashLog x ≤ Q.val * p.rise x) := by
    dominance only [h.cash_log, h.rise_pos]
  evt [h.sky, a] with g a
  exact g.ticker_drop s a

/-- Regular time has low cost per stair. -/
lemma rise_clock : Q.g.Dom (p.θ x * p.clock x) (p.rise x) := by
  have e : Ev (p.θ x * p.clock x =
      ∑ i, CF.fr i 0 p.c.B (p.lift x.pt) * p.dir x i) := by
    evt [h.sky] with g
    rw [g.clock_eq, mul_div_cancel₀ _ g.θ_pos.ne', g.flux_frame, ← Mat.mm_mv, Mat.mv_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (· * p.dir x i) ?_
    exact congrFun (g.toOk.jac_vec g.mem i) _
  suffices Q.g.Dom (∑ i, CF.fr i 0 p.c.B (p.lift x.pt) * p.dir x i) (p.rise x) by dominance
  refine Dom.sum _ fun i _ => ?_
  dominance only [h.mark (.fr i 0) (by decide), h.rise_dir i]

end Air

/-! ## Diagonal action rates

Abstract estimates on regular data and auxiliary damping.
-/

open ER.Raw

/-- Data for the auxiliary rates at subpower cost in Q. -/
structure LeanData (Q : Scale) (g : ℋ (Ten ℝ)) (a : ℋ (Aux ℝ)) (w : ℋ (Four ℝ)) : Prop where
  adm : Q.g.Adm (unpack g)
  aux : Q.g.Dom a 1
  tension : Q.g.Dom w 1

namespace LeanData

section
variable {P : Gauge} {R S : ℋ ℝ} {g : ℋ (Ten ℝ)}

lemma pack_dom {a : ℋ (Four (Four ℝ))} (ha : P.Dom a R) : P.Dom (pack a) R := by
  exact ha.clm packCLM

lemma mv_dom {v : ℋ (Four ℝ)} (hg : P.Dom g R) (hv : P.Dom v S) :
    P.Dom (mv g v) (R*S) := by
  unfold mv unpack; est

lemma tr_dom {u : ℋ (Ten ℝ)} (hg : P.Dom g R) (hu : P.Dom u S) :
    P.Dom (tr g u) (R*S) := by
  unfold tr unpack; est

lemma lorenz_dom {p : ℋ (Four (Ten ℝ))} (hg : P.Dom g R) (hp : P.Dom p S) :
    P.Dom (lorenz g p) (R*S) := by
  unfold lorenz unpack; est

end
attribute [local est] pack_dom mv_dom tr_dom lorenz_dom

variable {g : ℋ (Ten ℝ)} {a : ℋ (Aux ℝ)} {w : ℋ (Four ℝ)}
  (h : LeanData Q g a w)
include h

lemma g_dom : Q.g.Dom g 1 := by
  simpa only [pack_unpack] using pack_dom h.adm.bd

lemma inv_dom : Q.g.Dom (invTen g) 1 := pack_dom h.adm.inv

lemma b_dom : Q.g.Dom (b a) 1 := by unfold b; est [h.aux]

lemma t_dom : Q.g.Dom (T a) 1 := by unfold T; est [h.aux]

lemma conn_dom : Q.g.Dom (Raw.conn a) 1 := by unfold Raw.conn; est [h.aux]

lemma source_dom : Q.g.Dom (gSourceUpper (invTen g) a) 1 := by
  unfold gSourceUpper
  est [h.inv_dom, h.conn_dom, h.t_dom]

lemma trace_dom : Q.g.Dom (trConn (invTen g) a w) 1 := by
  unfold trConn
  est [h.source_dom, h.inv_dom, h.b_dom, h.tension]

variable {R : ℋ ℝ} {dv : ℋ (Four (Four ℝ))}

lemma x_first (d : Q.g.Dom dv R) : Q.g.Dom (xFirst (invTen g) a w dv) R := by
  unfold xFirst unpack
  est [h.source_dom, h.inv_dom, h.conn_dom, h.tension, h.b_dom]

lemma c_first (d : Q.g.Dom dv R) : Q.g.Dom (cFirst g (invTen g) a w dv) R := by
  unfold cFirst connAct
  est [h.trace_dom, h.inv_dom, h.g_dom, h.conn_dom, h.t_dom]

lemma velocity_lo {v : ℋ (X 4)} (n : Ev (Mat.bil (unpack g) v v = 0)) :
    Q.g.Dom v (v 0) := by
  by_cases b : Ev (0 ≤ dtCov ⬝ᵥ v)
  · apply h.adm.future
    evt [b, n]; exact ⟨n.le, b⟩
  · rw [← Ev.not_iff] at b
    have a : Q.g.Dom (-v) (-(v 0)) := by
      refine h.adm.future ?_
      evt [b, n]
      exact ⟨by simp [n], by rw [dotProduct_neg]; exact neg_nonneg.mpr (not_le.mp b).le⟩
    dominance only [a]

variable {ξ : ℋ (X 4)} (n : Ev (quad (invTen g) ξ = 0))

lemma recover : Ev (mv g (mv (invTen g) ξ) = ξ) := by
  evt [h.adm.temporal] with t
  change Mat.mv (unpack g) (Mat.mv (unpack (invTen g)) ξ) = ξ
  rw [invTen_unpack, Mat.mv_inv_mv t.lorentz.det]

include n

lemma ray_dom : Q.g.Dom (mv (invTen g) ξ) (mv (invTen g) ξ 0) := by
  apply h.velocity_lo
  evt [n, h.recover (ξ := ξ)] with n r
  change Mat.mv (unpack g) _ = ξ at r
  rw [Mat.bil_eq_dot, r, dotProduct_comm]
  exact (Mat.bil_eq_dot (unpack (invTen g)) ξ ξ).symm.trans n

lemma ξ_dom : Q.g.Dom ξ (mv (invTen g) ξ 0) := by
  dominance only [mv_dom h.g_dom (h.ray_dom n), h.recover (ξ := ξ)]

lemma scale_dom : Q.g.Dom (-(z a ⬝ᵥ ((mv (invTen g) ξ 0)⁻¹ • mv (invTen g) ξ))) 1 := by
  unfold z
  have t : Q.g.Dom ((mv (invTen g) ξ 0)⁻¹ • mv (invTen g) ξ) 1 := by
    dominance only [h.ray_dom n]
  est [h.aux]

lemma drifts (v : ℋ (X 4)) :
    Q.g.Dom (xDrift (invTen g) a w ξ v) (mv (invTen g) ξ 0 * len v) ∧
    Q.g.Dom (cDrift g (invTen g) a w ξ v) (mv (invTen g) ξ 0 * len v) := by
  have t : Q.g.Dom v (len v) := .of_len .refl
  have m : Q.g.Dom (fun i => ξ i • v) (mv (invTen g) ξ 0 * len v) := by est [h.ξ_dom n]
  constructor
  · unfold xDrift; est [h.x_first m, h.trace_dom, h.ξ_dom n]
  · unfold cDrift; est [h.c_first m, h.trace_dom, h.ξ_dom n]

end LeanData

lemma bil_unit (v w : X 4) : bil oneTen v w = v ⬝ᵥ w := by
  change Mat.bil (unpack oneTen) _ _ = _
  rw [unpack_one, Mat.bil_eq_dot, Mat.one_mv]

lemma weak_rate {u : ℋ (Ten ℝ)} {f : ℋ (X 4 → X 4 → X 4)}
    (t : ∀ ξ : ℋ (X 4), Ev (quad u ξ = 0) → ∀ v : ℋ (X 4),
      Q.g.Dom (f ξ v) (mv u ξ 0 * len v)) :
    Ev (Action.LeRate u oneTen 0 f √Q.val) := by
  unfold Action.LeRate
  refine Ev.forall_iff.mpr fun ξ => Ev.imp_iff.mpr fun n => Ev.imp_iff.mpr fun _ =>
    Ev.forall_iff.mpr fun v => ?_
  have e : Ev (quad (gDrift u 0 ξ) v = 0) :=
    Ev.all (by simp [gDrift, quad, bil, unpack])
  have d : Ev (quad oneTen v = len v ^ 2) := by evt []; rw [quad, bil_unit, len_sq_dot]
  have a : Ev ((2 * (v ⬝ᵥ f ξ v)) / mv u ξ 0 ≤ 2 * √Q.val * len v ^ 2) := by
    have b : Q.g.Dom v (len v) := .of_len .refl
    dominance! only [b.dot (t ξ n v)]
  evt [e, d, a]; rwa [e, d, bil_unit, zero_add]

lemma grad_unit (z) : grad4 flatNorm z = 0 := by
  funext i
  change fderiv ℝ (fun _ => unitNorm) z _ = 0
  simp

/-- Auxiliary drift test. The auxiliary transports have tame
coefficients by construction; here we exploit this through
the direct formulas for `xDrift`, `cDrift`. -/
lemma weak_decay {F : ℋ Frozen} {g : ℋ TenF} {z : ℋ (X 4)}
    (h : LeanData Q (g z) (F.a z) (F.C g z)) :
    Ev (Action.Decay F g flatNorm z √Q.val) := by
  evt [weak_rate (fun _ n v => (h.drifts n v).1),
       weak_rate (fun _ n v => (h.drifts n v).2)] with x c
  refine ⟨unit_pos, ?_, ?_⟩
  · rw [grad_unit]; exact x
  · rw [grad_unit]; exact c

namespace Air

variable (h : Air s K Q p x)
include h

lemma slim : Q.g.Adm (tensor p.c.B.g (p.φ x.pt)) where
  temporal := (h.regular _ h.here).temporal
  size := by
    let g : ℋ (Mat 4) := tensor p.c.B.g (p.φ x.pt)
    have t : Q.Bd 0 g :=
      .pi fun i => .pi fun j => (without_expected_type h.mark (.g s(i, j)) (by decide))
    have u : Q.Bd 0 g.inv :=
      .pi fun i => .pi fun j => (without_expected_type h.mark (.u i j) (by decide))
    have e : Ev (p.c.A⁻¹ ≤ -(g.inv 0 0)) :=
      h.sky.mono fun a => le_neg.mpr (a.low _ a.mem).inv00
    have z : Ev (0 ≤ -(g.inv 0 0)) := by evt [e, h.A_large] with e a; price only [e, a]
    change Q.g.Dom (temporalSize g) 1
    unfold temporalSize Mat.lapse
    dominance! only [e, z, h.A_large, h.cheap, t, u]

lemma data : LeanData Q (p.c.B.g (p.φ x.pt)) (p.c.B.frozen.a (p.φ x.pt))
    (p.c.B.frozen.C p.c.B.g (p.φ x.pt)) where
  adm := h.slim
  aux := by
    have b : Q.Bd 0 (p.c.B.frozen.a (p.φ x.pt)) :=
      .pi fun i => (without_expected_type h.mark (.aux i) (by decide))
    dominance only [b]
  tension := by
    have m : Ev (‖p.c.B.error (p.φ x.pt)‖ ≤ 1) := by
      evt [h.acc 0, h.here] with a g
      simpa using! a _ g
    have b : Q.g.Dom (p.c.B.error (p.φ x.pt)) 1 := by dominance only [m]
    exact .tuple fun i => b.coord (.inl i)

lemma tax_bd (b) : Q.Bd (1/2) (p.tax s b x √Q.val) := by
  have m : Q.g.Dom
      (Action.scaleRate p.c.B.frozen p.c.B.g (p.chart x).1 (p.chart x).2) 1 :=
    h.data.scale_dom (h.sky.mono fun g => g.regular_cone.null)
  unfold tax
  dominance only [Ev.all (damp_le s b (Real.sqrt_nonneg Q.val)), m]

lemma room_price (b) : Ev (p.Room s b x √Q.val Q.val) := by
  unfold Room
  dominance only [h.tax_bd b, h.rise_clock, h.cash_log, h.rise_pos]

/-! ## Off-diagonal coupling -/

/-- Coupling can involve large metric derivatives; pay it in K. -/
lemma cost_bd : K.Bd 0
    (Action.cost p.c.B.frozen p.c.B.g flatNorm (p.chart x).1 √Q.val) := by
  have g : K.Bd 0 (grad4 p.c.B.g (p.chart x).1) :=
    .pi fun i => (((h.g_reg h.here).kpd i).kmono (by norm_num)).kval
  have a : K.Bd 0 (p.c.B.frozen.a (p.chart x).1) := (h.aux_sym h.here).kval
  simp only [Action.cost, grad_unit, norm_zero]
  dominance! only [g, a, h.Q_cost, Ev.all Q.pos]

lemma pay :
    Ev (∀ C ∈ Set.Ioc 0 p.k, p.clock x * p.feed (p.chart x) √Q.val C ≤ K.val ^ (0.2:ℝ)) := by
  unfold Patch.feed
  refine Ev.forall_iff.mpr fun C => Ev.imp_iff.mpr fun c => ?_
  dominance only [h.clock_mag, h.cost_bd, h.size, c.mono fun a => a.1, c.mono fun a => a.2]

lemma drift : Ev (∀ b u, Tiles.Drift K.val (p.setup s) (p.heart s Q.val) b x u) := by
  refine Ev.forall_finite.mpr fun b => ?_
  evt [h.sky, h.allowance, h.room_price b, h.pay, weak_decay h.data] with g a r f d
  obtain ⟨C, c, e⟩ := a.trend _ g _ d
  exact g.tile_drift K.pos e r (f C c)

end Air

/-- The pointwise certificate. -/
lemma priced (h : Budget s K Q p) : Ev (p.Ticket s K.val Q.val) := by
  have d : Ev (∀ x, Sky p x →
      (∀ b u, Tiles.Drift K.val (p.setup s) (p.heart s Q.val) b x u) ∧
      Tiles.along (p.setup s) x (p.ticker Q.val) ≤ 0 ∧
      (‖p.ζ x‖ = 1 → p.Light s K.val Q.val x)) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun g => ?_
    have a : Air s K Q p x := ⟨h, g⟩
    exact a.drift.and (a.drop.and (Ev.imp_iff.mpr fun m => CheckIn.light ⟨a, m⟩))
  evt [h.ok, h.allowance, h.large, d] with g a l d
  exact ⟨g, a, l, fun x m => (d x m).2.2, fun x m => (d x m).1, fun x m => (d x m).2.1⟩

end

/-! ## The corridor estimate

We now combine everything following Strategy. Here `bank` is the diagonal
proof; the nontrivial step on the way back is that both the high-frequency
certificate (ticket) and the low-order estimate (absorption) can be delivered
together as an **internal** statement. We don't need finitarization of
arbitrary-order high estimates.

The low estimate itself is taken as a hypothesis; see Low.
-/

open Patch ER Ultra Filter Topology
open scoped Accelerate

variable {s : Shape} {K Q : Scale} {p : ℋ Patch} {δ : ℝ}

/-- At budget n and tile scale K: ticket for the high estimate,
and the low-order absorption step. -/
structure Award (s : Shape) (p : Patch) (K : ℝ) (n : ℕ) : Prop where
  ticket : ∃ ρ, p.Ticket s K ρ
  shrink : ∀ Z (f : Field s) u, p.Experiment Z f u →
    Upr f p.c.pts n (K ^ n)⁻¹ → Upr (p.result u) (p.c.inside p.k) 1 1 →
    Upr (p.result u) (p.c.inside p.k) 1 (1/2)

lemma ready (c : Calm K p δ) (slope : 50*δ ≤ Ultra.slope)
    (g : Ev (∃ ρ, p.Ticket s K.val ρ)) : Ready s K p δ := by
  obtain ⟨ρ, g⟩ := Ev.exists_iff.mp g
  refine ⟨c, slope, g.mono fun t => t.ok.short_duration.trans
    (Real.log_le_log t.ok.pos t.size), ?_⟩
  exact ticket_rays g (c.mild (slope.trans slope_le_small) _)

lemma award (low : Low) (h : Budget s K Q p) : Ev (Award s p K.val Cur.n) := by
  have t : Ev (∃ ρ, p.Ticket s K.val ρ) := (priced h).mono fun a => ⟨_, a⟩
  have r := ready h.toCalm (by simpa using slope_pos.le) t
  have give : Ev ((∃ ρ, p.Ticket s K.val ρ) → _ → Award s p K.val Cur.n) :=
    Ev.all Award.mk
  apply (Ev.imp_iff.mp (Ev.imp_iff.mp give t))
  refine Ev.forall_iff.mpr fun Z => Ev.forall_iff.mpr fun f =>
    Ev.forall_imp.mpr fun u e =>
    Ev.imp_iff.mpr fun src => Ev.imp_iff.mpr fun one => ?_
  have source (j N : ℕ) : Ev (Upr f p.c.pts j (K.val^N)⁻¹) := by
    evt [src, Ev.le_n j, Ev.le_n N] with g hj hN
    exact (g.lower hj).mono (inv_anti₀ (pow_pos K.pos _) (pow_le_pow_right₀ K.one_lt.le hN))
  refine low s K Q p Z f (p.result u)
    { h with
      adm := e.mono fun t => t.adm
      sol := e.mono fun t => t.solves
      source := source 0
      modt := fun j => ?_ }
  obtain ⟨N, b⟩ := exists_nat_gt ((Ultra.cost+9)*(j+3))
  refine ⟨N, ?_⟩
  evt [unit r j, e, source (j+2) 0, one] with pass e src one
  rw [pow_zero, inv_one] at src
  exact (pass _ _ _ e src one).mono ((Real.rpow_le_rpow_of_exponent_le K.one_lt.le b.le).trans_eq
    (Real.rpow_natCast ..))

/-- Finite patch conditions. -/
structure Audit (n : ℕ) (s : Shape) (p : Patch) : Prop where
  ok : p.Ok
  valid : p.c.Valid (stock n) n p.k
  allowance : p.Allowance s
  coarse : ∀ w : List (Fin 4), w.length ≤ n → p.c.Coarse p.k w
  size : ∀ x ∈ p.c.enlarge p.k, temporalSize (tensor p.c.B.g (p.c.B.y x)) ≤ p.k
  accurate : p.c.Accurate p.k (n*n)

private lemma diag_scale (a : ℋ ℝ) (h : Ev (2 ≤ a)) :
    ∃ K : Scale, Ev (K.val = a ^ Cur.n) ∧ K.Bd 0 a := by
  have b : Ev (2 ≤ a ^ Cur.n) := by
    evt [h, Ev.le_n 1] with h n
    calc
      2 ≤ a ^ 1 := by simpa
      _ ≤ a ^ Cur.n := pow_le_pow_right₀ (by price) n
  let K : Scale :=
    { val := max 2 (a ^ Cur.n)
      one_lt := (by norm_num : (1:ℝ)<2).trans_le (le_max_left ..)
      large := fun c => by
        obtain ⟨n, g⟩ := pow_unbounded_of_one_lt c (by norm_num : (1:ℝ)<2)
        evt [h, Ev.le_n n] with h i
        exact g.le.trans ((pow_le_pow_left₀ (by norm_num) h n).trans
          ((pow_le_pow_right₀ (by price) i).trans (le_max_right ..))) }
  have e : Ev (K.val = a ^ Cur.n) := b.mono fun z => max_eq_right z
  refine ⟨K, e, fun c hc => ?_⟩
  obtain ⟨n, g⟩ := exists_nat_gt (1/c)
  evt [h, e, Ev.le_n n] with h e i
  rw [Real.norm_of_nonneg (by price), e, ←Real.rpow_natCast, ←Real.rpow_mul (by price)]
  simpa using Real.rpow_le_rpow_of_exponent_le (by price : 1 ≤ a)
    (show 1 ≤ (Cur.n : ℝ) * c by price)

def Certified (n : ℕ) := ∀ s p, Audit n s p → Award s p (p.k^n) n

/-- Certification at infinite index. -/
lemma bank (low : Low) : Ev (Certified Cur.n) := by
  refine Ev.forall_finite.mpr fun s => Ev.forall_imp.mpr fun p h => ?_
  obtain ⟨K, k, kb⟩ := diag_scale p.k (by evt [h]; price only [h.ok.big])
  obtain ⟨Q, q, qb⟩ := diag_scale p.c.A (h.mono fun t => t.ok.A)
  suffices b : Budget s K Q p by
    evt [k, award low b] with k m
    rwa [← k]
  exact
    { nonneg := le_rfl
      ok := h.mono fun t => t.ok
      size := kb
      coarse := by
        intro v
        evt [h, Ev.le_n v.length] with h t
        exact h.coarse _ t
      reg := by
        intro z m c hc
        evt [h, m, kb c hc] with h m t
        rw [Real.norm_of_nonneg (temporalSize_nonneg _)]
        exact (h.size _ m).trans ((le_abs_self _).trans t)
      allowance := h.mono fun t => t.allowance
      probe := by
        intro a
        obtain ⟨i, f⟩ := stock_valid a
        evt [h, Ev.le_n i] with h i
        exact f i h.ok.pos h.valid
      acc := by
        intro N
        evt [h, k, Ev.le_n N] with h k i
        intro x m
        refine (h.accurate x m).trans (inv_anti₀ (pow_pos K.pos _) ?_)
        rw [pow_mul, ← k]
        exact pow_le_pow_right₀ K.one_lt.le i
      cheap := qb
      room := by
        evt [h, k, q, Ev.le_n 100] with h k q i
        rw [k, q, Real.log_pow]
        exact (mul_le_mul_of_nonneg_left h.valid.time (by norm_num)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast i) (Real.log_nonneg h.ok.one)) }

lemma Good.audit {n N : ℕ} {k : Scale} {c : ℋ Corridor}
    (g : Good (stock n) N k c) (a : Ev (c.Accurate k.val N))
    (n1 : n ≤ N) (n2 : n*n ≤ N) (s) : Ev (Audit n s (patch k.val c)) := by
  obtain ⟨B, reg⟩ := g.regular
  obtain ⟨C, cost⟩ := compact_allowance s B
  have h : Ev (∀ w, w.length ≤ n → c.Coarse k.val w) :=
    Ev.forall_words fun w _ => g.coarse w
  evt [h, a, reg, k.large C, k.large B, g.valid, g.patch_ok] with h a r i l v o
  exact ⟨o, v.mono k.pos n1 (fun _ t => t), cost _ i (fun _ m => r _ m), h,
    (fun _ m => (r _ m).trans l), a.mono o.one n2⟩

/-! ### Absorption by normalization -/

/-- Normalize by the low norm of u or a suitably scaled source bound. -/
lemma absorb {p : Patch} {K P : ℝ} (big : 1 ≤ K) {j n N : ℕ} (n1 : n ≤ N) (n2 : 2 ≤ N)
    (award : Award s p K n) (pass : UnitTest s p j P)
    {Z : Set (X 4)} {f : Field s} {u} (e : p.Experiment Z f u)
    {M : ℝ} (m : 0 ≤ M) (src : Upr f p.c.pts (j+N) M) :
    Upr (p.result u) (p.c.inside p.k) j ((K^n * M)*P) := by
  intro x a w len
  suffices h : ∀ R, K^n * M < R → ‖pds w (p.result u) x‖ ≤ R*P by
    have c : Tendsto (fun R => R*P) (𝓝[>] (K^n * M)) (𝓝 _) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
    exact ge_of_tendsto c (eventually_nhdsWithin_of_forall h)
  intro R r
  obtain ⟨A, _, hA, min⟩ := exists_min_upr (e.bounded 1)
  let B := max R A
  have fee : K^n * M ≤ B := r.le.trans (le_max_left ..)
  have better : M < B := ((le_mul_of_one_le_left m (one_le_pow₀ big)).trans_lt r).trans_le
    (le_max_left ..)
  have pos : 0 < B := m.trans_lt better

  have undo {l : ℕ} {S : ℝ} :
      Upr (p.result (B⁻¹ • u)) (p.c.inside p.k) l S ↔
        Upr (p.result u) (p.c.inside p.k) l (B*S) :=
    upr_iff e.solves.nice pos

  -- Normalize by B. Then satisfy both shrink and pass.
  have one : Upr (p.result (B⁻¹ • u)) (p.c.inside p.k) 1 1 :=
    undo.mpr (hA.mono (by rw [mul_one]; exact le_max_right ..))

  have tiny : Upr (B⁻¹ • f) p.c.pts (j+N) (K^n)⁻¹ := by
    rw [upr_iff e.nice pos]
    apply src.mono
    rwa [← div_eq_mul_inv, le_div_iff₀ (pow_pos (zero_lt_one.trans_le big) _), mul_comm]

  have lo := undo.mp
    (award.shrink _ _ _ (e.smul B⁻¹) (tiny.lower (by omega)) one)
  have ab : A < B := (min _ (by positivity) lo).trans_lt (by linarith only [pos])
  rw [show R = B from (max_choice _ _ |>.resolve_right ab.ne').symm]
  exact undo.mp
    (pass _ _ _ (e.smul B⁻¹) ((tiny.lower (by omega)).mono
      (inv_le_one_of_one_le₀ (one_le_pow₀ big))) one) x a w len

/-! ### Completion -/

def plan : Algorithm := fun _ k c f => (patch k c).result ((patch k c).pick f)

public theorem assemble (low : Low) : ∃ N ps alg, 0 < N ∧ Goal N ps alg := by
  obtain ⟨m, b⟩ := exists_nat_gt (50 / slope)
  obtain ⟨i, d, wins⟩ := Eventually.exists ((Ev.le_n m).and (bank low))
  set n : ℕ := @Cur.n i
  have npos : 0 < (n:ℝ) := by price only [d, b, slope_pos]
  have slope_bound : 50 * (n:ℝ)⁻¹ ≤ slope := by price only [d, b, slope_pos]

  obtain ⟨N, h⟩ := exists_nat_gt ((n:ℝ)*(n+(Ultra.cost+9)*3)+2)
  have n1 : n ≤ N := by price only [h, one_le_cost]
  have n2 : 2 ≤ N := by price only [h, one_le_cost]
  refine ⟨N, stock n, plan, by omega, fun s k c g a j => ?_⟩

  let K := k.power n npos
  have pw := k.powers n npos
  have awards : Ev (Award s (patch k.val c) K.val n) := by
    have n3 : n*n ≤ N := by price only [h, one_le_cost]
    evt [g.audit a n1 n3 s] with audit
    rw [pw.eq, Real.rpow_natCast]
    exact wins s _ audit
  have r := ready (g.calm pw) slope_bound (awards.mono fun a => a.ticket)

  evt [awards, unit r j, g.patch_ok] with award pass ok
  intro Z adm f nice
  have e := experiment ok adm nice
  have sub := ok.toValid.output (by price only [ok.big])
  refine ⟨e.solves.nice.mono sub, fun _ hx => e.solves.eqn _ (sub hx), ?_⟩
  intro M m src
  apply ((absorb K.one_lt.le n1 n2 award pass e m src).on sub).mono
  rw [mul_right_comm _ M, ←Real.rpow_natCast, ←Real.rpow_add K.pos]
  refine mul_le_mul_of_nonneg_right ?_ m
  rw [pw.pow, ←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le k.one_lt.le (by price only [h, one_le_cost])

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough
