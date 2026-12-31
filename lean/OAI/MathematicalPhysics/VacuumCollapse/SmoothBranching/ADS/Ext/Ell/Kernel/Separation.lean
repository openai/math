module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Kernel.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.MerGlobal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRoundHeight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Transfer and separation tools

Exterior smoothness bridge; decay at infinity; angular calculus (modes, completeness).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-!
## Transfer into stationary calculus

Bridge between the exterior field equations and component identities
in `F`. Exterior smoothness is understood up to (and beyond) the
screen; equations are not imposed off the domain. The price of taking
a derivative of an equation at the screen is accounted for by
`UniqueDiffOn` in our scalar calculus.
-/

section

section

open Ax Engine Cal EE.Spot
attribute [local instance] laws_real

abbrev schw := Kerr.bl 0

section
variable [Kerr.BLTheory] {x : V 4}

lemma schw_spot (hx : 2 < srad x) : IsMetricAt schw x := by
  have m := Kerr.metric_bl (a := 0) (by norm_num) (Kerr.rplus_zero.symm ▸ hx)
  exact ⟨niceM_real.mpr ((m.contDiffAt.eventually (by simp)).mono fun _ h => h.of_le le_top),
    m.eventually_isSymm, m.det_ne⟩

lemma schw_vac (hx : 2 < srad x) : ricci schw x = 0 := by
  rw [ricci_real (schw_spot hx).nice (schw_spot hx).det_ne]
  exact Kerr.ricci_bl (by norm_num) (by rw [Kerr.rplus_zero]; exact hx)

end

variable [game : Problem] {x : V 4}

lemma high (hx : x ∈ dom game) : 2 < srad x := ray_high (dom_ray hx)

def RepM (h : MF) (H : V 4 → Mat 4 4) := ∀ i j, Rep (h i j) (fun x => H x i j)
def RepV (f : VF) (J : V 4 → V 4) := ∀ i, Rep (f i) (fun x => J x i)

variable {f : VF} {J : V 4 → V 4}
variable {h : MF} {H : V 4 → Mat 4 4}

lemma RepV.eval (hf : RepV f J) (hx : x ∈ dom game) :
    evV hx f = J x := funext fun i => (hf i).eval hx

lemma RepM.eval (hh : RepM h H) (hx : x ∈ dom game) :
    evM hx h = H x := Matrix.ext fun i j => (hh i j).eval hx

lemma RepV.nice (hf : RepV f J) (hx : x ∈ dom game) : niceV J x :=
  fun i => (hf i).smooth hx

lemma RepM.nice (hh : RepM h H) (hx : x ∈ dom game) : niceM H x :=
  fun i j => (hh i j).smooth hx

lemma RepM.deriv (hh : RepM h H) (i : Fin 4) :
    RepM (coord.dm h i) (fun x => dm H x i) :=
  fun a b => (hh a b).pd _

lemma RepV.deriv (hf : RepV f J) (i : Fin 4) :
    RepV (coord.dv f i) (fun x => dv J x i) :=
  fun a => (hf a).pd _

lemma lift_v (sm : ∀ x ∈ dom game, SmoothNear J x)
    (tm : ∀ x ∈ dom game, StationaryAt J x) :
    ∃ f, RepV f J := by
  have hJ (i) : (exterior game).Prints (fun x => J x i) :=
    field (fun _ hx => SmoothNear.pi.mp (sm _ hx) i)
      (fun _ hx t => congrFun (tm _ hx t) i)
  exact ⟨fun i => (hJ i).script, fun i => (hJ i).rep⟩

lemma lift_m (sm : ∀ x ∈ dom game, SmoothNear H x)
    (tm : ∀ x ∈ dom game, StationaryAt H x) :
    ∃ h, RepM h H := by
  have hH (i j) : (exterior game).Prints (fun x => H x i j) :=
    field (fun _ hx => SmoothNear.matrix.mp (sm _ hx) i j)
      (fun _ hx t => congrArg (fun a : Mat 4 4 => a i j) (tm _ hx t))
  exact ⟨Matrix.of fun i j => (hH i j).script, fun i j => (hH i j).rep⟩

lemma RepM.symm (hh : RepM h H) (hs : ∀ x ∈ dom game, (H x).IsSymm) :
    h.IsSymm :=
  Matrix.IsSymm.ext fun i j => Script.ext fun hx => by
    rw [(hh ..).eval, (hh ..).eval]
    exact (hs _ hx).apply i j

omit game in
lemma dt_succ (i : Fin 3) : dt i.succ = 0 := by fin_cases i <;> rfl

lemma ev_schw [Kerr.BLTheory] (hx : x ∈ dom game) :
    g.map (ev hx) = schw x := by
  have drs (i : Fin 3) : dr x i.succ = dir (sp x) i := tx_succ ..
  have dts : dt 0 = 1 := rfl
  have dr0 : dr x 0 = 0 := rfl
  have sp : srad x ≠ 0 := (ray_pos (dom_ray hx)).ne'
  have me : (ev hx (σ M))^2 = 1 + 2 / (srad x - 2) := by
    rw [ev_rad, ev_M, inv_pow, Real.sq_sqrt (lapse_pos (high hx)).le,
      show 1-2/srad x = (srad x - 2)/srad x by field_simp, inv_div]
    have : srad x - 2 ≠ 0 := (sub_pos.mpr (high hx)).ne'
    field_simp; ring
  rw [schw, Kerr.bl_zero (high hx)]
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Kerr.square, Matrix.vecMulVec_apply, eta, Matrix.diagonal_apply]
  cases i using Fin.cases <;> cases j using Fin.cases
  · rw [g00, map_neg, map_pow, ev_rad, ev_N, Real.sq_sqrt (lapse_pos (high hx)).le]
    simp [dts, dr0]; ring
  · simp [g0s, dr0, dt_succ, Ne.symm (Fin.succ_ne_zero _)]
  · simp [gs0, dr0, dt_succ]
  · simp [gss, P, me, ev_n, drs, dt_succ, apply_ite (ev hx), eq_comm]
    ring

lemma RepM.map (hh : RepM h H) (hx : x ∈ dom game) :
    h.map (ev hx) = H x := hh.eval hx

variable [Kerr.BLTheory]

lemma schw_rep : RepM g schw :=
  fun i j => Rep.of_smooth
    (fun hx => (schw_spot (high hx)).nice i j)
    (fun hx => congrArg (fun a : Mat 4 4 => a i j) (ev_schw hx))

lemma ev_inv (hx : x ∈ dom game) :
    g⁻¹.map (ev hx) = (schw x)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← ev_schw hx, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ metric.isUnit_det,
    Matrix.map_one _ (map_zero _) (map_one _)]

lemma ev_christ (hx : x ∈ dom game) (i j k : Fin 4) :
    ev hx (coord.christ g i j k) = christ schw x i j k := by
  simp only [EE.CoordD.christ, EE.map_christ, ev_inv, (schw_rep.deriv _).map hx]
  rfl

lemma ev_riemann (hx : x ∈ dom game) (i j k l : Fin 4) :
    ev hx (coord.riemann g i j k l) = riemann schw x i j k l := by
  simp only [EE.CoordD.riemann, EE.map_riemann, ev_inv,
    (schw_rep.deriv _).map hx, ev_schw]
  simp only [EE.CoordD.ddm, ((schw_rep.deriv _).deriv _).map hx]
  rfl

lemma inv_ev (hx : x ∈ dom game) (i j : Fin 4) :
    ev hx (g⁻¹ i j) = (schw x)⁻¹ i j :=
  congrArg (fun a : Mat 4 4 => a i j) (ev_inv hx)

lemma RepM.covariant (hh : RepM h H) (i : Fin 4) :
    RepM (coord.nabla g h i) (fun x => nabla schw H x i) := by
  intro j k
  refine Rep.of_smooth (fun hx =>
    (schw_spot (high hx)).nice_nabla (hh.nice hx) i j k) ?_
  intro x hx
  simp only [EE.CoordD.nabla, nabla, EE.nabla, Matrix.of_apply,
    map_sub, map_sum, map_add, map_mul, ev_christ,
    (hh.deriv _ _ _).eval hx, (hh ..).eval hx]

lemma RepV.covariant (hf : RepV f J) :
    RepM (grad f) (fun x => Matrix.of (nablaCov schw J x)) := by
  intro i j
  refine Rep.of_smooth (fun hx =>
    (schw_spot (high hx)).nice_nablaCov (hf.nice hx) i j) ?_
  intro x hx
  simp only [grad, EE.CoordD.nablaCov, nablaCov, EE.nablaCov, Matrix.of_apply,
    map_sub, map_sum, map_mul, ev_christ,
    (hf.deriv _ _).eval hx, (hf _).eval hx]

lemma RepM.div (hh : RepM h H) (hx : x ∈ dom game) (i : Fin 4) :
    ev hx (coord.divCov g h i) = divCov schw H x i := by
  simp only [div_entry, map_sum, map_mul, inv_ev, (hh.covariant _ _ _).eval hx]
  rfl

lemma RepV.wave (hf : RepV f J) (hx : x ∈ dom game) (i : Fin 4) :
    ev hx (coord.waveCov g f i) = waveCov schw J x i := by
  rw [wave_grad, hf.covariant.div hx, waveCov]
  simp only [Finset.sum_apply]
  rfl

lemma RepM.second_ev (hh : RepM h H) (hx : x ∈ dom game) (i j k l : Fin 4) :
    ev hx (coord.second g h i j k l) = second schw H x i j k l := by
  simp only [EE.CoordD.second, second, EE.CoordD.nablaThree, nablaThree, EE.nablaThree,
    Matrix.of_apply, map_sub, map_sum, map_add, map_mul, ev_christ,
    ((hh.covariant _).deriv _ _ _).eval hx, (hh.covariant _ _ _).eval hx]

lemma RepM.wave_ev (hh : RepM h H) (hx : x ∈ dom game) (i j : Fin 4) :
    ev hx (coord.wave g h i j) = wave schw H x i j := by
  simp only [wave, EE.CoordD.wave, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_sum, map_mul, inv_ev, hh.second_ev]

lemma RepM.act_ev (hh : RepM h H) (hx : x ∈ dom game) (i j : Fin 4) :
    ev hx (act h i j) =
      EE.riemannAct (schw x)⁻¹ (riemann schw x) (H x) i j := by
  simp only [act, EE.riemannAct, EE.raise, Matrix.of_apply, Matrix.mul_apply,
    map_sum, map_mul, ev_riemann, inv_ev, (hh ..).eval hx]

lemma RepM.trace_rep (hh : RepM h H) :
    Rep (tr h) (fun y => EE.pair (schw y)⁻¹ (H y)) := by
  apply Rep.of_smooth
  · intro x hx
    have m := schw_spot (high hx)
    refine nice_real.mp ?_
    unfold EE.pair
    exact nice_sum fun i => nice_sum fun j =>
      (m.nice.inv m.det_ne i j).mul (hh.nice hx i j)
  · intro x hx
    simp only [tr_def, EE.pair, map_sum, map_mul, inv_ev, (hh ..).eval hx]

lemma RepM.gauge [EE.Theory] (hh : RepM h H) :
    RepV (B h) (bGauge schw H) := by
  intro i
  refine Rep.of_smooth (fun hx =>
    (schw_spot (high hx)).nice_bGauge (hh.nice hx) i) ?_
  intro x hx
  rw [(schw_spot (high hx)).bGauge_eq (hh.nice hx)]
  simp only [B, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
    EE.map_half, hh.div hx, EE.CoordD.ds, (hh.trace_rep.pd i).eval hx]
  rfl

/-! ### Exterior equations -/

omit game [Kerr.BLTheory] in
lemma deform_eq (x) (J : V 4 → V 4) :
    (2:ℝ) • DeT.symD schw J x = deform schw J x := by
  ext i j
  simp only [DeT.symD, deform, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [← mul_assoc, EE.two_mul_half, one_mul]

omit [Kerr.BLTheory] in
lemma B_zero : B 0 = 0 := by
  funext i
  simp [B, EE.CoordD.ds, div_entry, EE.CoordD.nabla, EE.nabla, EE.CoordD.dm_apply]

variable [GaugeTheory]

lemma of_vect (hf : RepV f J)
    (e : ∀ x ∈ dom game, Reduced.Vect schw J x = 0) : Harm f := by
  funext i
  rw [Pi.zero_apply]
  apply Script.ext; intro x hx
  have t := e x hx
  rw [(schw_spot (high hx)).reduced.Vect_wave (hf.nice hx), schw_vac (high hx),
    Matrix.zero_mulVec, add_zero] at t
  rw [hf.wave, t, Pi.zero_apply, map_zero]

lemma RepV.harm (hf : RepV f J)
    (e : ∀ x ∈ dom game, schwarzOp .v J x = 0) : Harm f :=
  of_vect hf fun x hx =>
    (L_Vect (schw_spot (high hx)).nice (hf.nice hx)).symm.trans (e x hx)

variable [EE.Theory]

omit game in
lemma lich_formula (hx : 2 < srad x) (hh : IsSymmAt H x) :
    Reduced.Lich schw H x = wave schw H x +
      (2:ℝ) • EE.riemannAct (schw x)⁻¹ (riemann schw x) (H x) := by
  have m := schw_spot hx
  rw [m.reduced.Lich_eq hh, neg_smul, smul_sub, deform_eq,
    m.linRicci_wave hh, schw_vac hx, EE.ricciAct, zero_mul, zero_mul, mul_zero]
  abel

lemma of_lich (hh : RepM h H) (hs : ∀ x ∈ dom game, IsSymmAt H x)
    (e : ∀ x ∈ dom game, Reduced.Lich schw H x = 0) : KernelPDE h where
  symm := hh.symm fun x hx => (hs x hx).isSymm
  wave := by
    ext i j : 1
    apply Script.ext; intro x hx
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      map_add, map_mul, map_ofNat, map_zero, hh.wave_ev, hh.act_ev]
    exact congrArg (fun a : Mat 4 4 => a i j)
      ((lich_formula (high hx) (hs x hx)).symm.trans (e x hx))
  gauge := by
    refine of_vect hh.gauge ?_
    have hL : RepM 0 (Reduced.Lich schw H) := fun i j => Rep.of_smooth
      (fun hx => ((schw_spot (high hx)).reduced.Lich_nice (hs _ hx)).nice i j)
      (fun hx => by rw [e _ hx, Matrix.zero_apply, Matrix.zero_apply, map_zero])
    intro x hx
    rw [(schw_spot (high hx)).reduced.constraint (hs x hx), ← hL.gauge.eval hx, B_zero]
    · rfl
    exact (continuous_srad.continuousAt.eventually (lt_mem_nhds (high hx))).mono
      fun _ => schw_vac

lemma RepM.pde (hh : RepM h H)
    (hs : ∀ x ∈ dom game, ∀ᶠ y in 𝓝 x, (H y).IsSymm)
    (e : ∀ x ∈ dom game, schwarzOp .m H x = 0) : KernelPDE h :=
  of_lich hh (fun x hx => ⟨hh.nice hx, hs x hx⟩) fun x hx =>
    (L_Lich (schw_spot (high hx)).nice (hh.nice hx)).symm.trans (e x hx)

end

/-! ### End estimates

For both function rings we use elementary notions of bounded and
vanishing at an end (in the exterior, uniformly on each sphere).
We transfer exterior decay through first derivatives. This gives just
the vanishing we need, namely of the solution and its gauge.
-/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Page E}

def Kept (l : Filter E) (a : Script P) :=
  ∃ c : ℝ, ∀ᶠ x in l, ∀ hx : x ∈ P.region, |ev hx a| ≤ c

def Faint (l : Filter E) (a : Script P) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, ∀ hx : x ∈ P.region, |ev hx a| ≤ ε

variable {l : Filter E} {a b : Script P}

lemma Faint.kept (ha : Faint l a) : Kept l a := ⟨_, ha 1 one_pos⟩

lemma Kept.positive (ha : Kept l a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in l, ∀ hx : x ∈ P.region, |ev hx a| ≤ c := by
  obtain ⟨c,hc⟩ := ha
  exact ⟨max 1 c, lt_of_lt_of_le one_pos (le_max_left ..),
    hc.mono fun _ h hx => (h hx).trans (le_max_right ..)⟩

lemma Kept.add (ha : Kept l a) (hb : Kept l b) : Kept l (a+b) := by
  obtain ⟨c,hc⟩ := ha; obtain ⟨d,hd⟩ := hb
  use c+d
  filter_upwards [hc,hd] with x h k hx
  rw [map_add]
  exact (abs_add_le ..).trans (add_le_add (h hx) (k hx))

lemma Faint.add (ha : Faint l a) (hb : Faint l b) : Faint l (a+b) := by
  intro ε hε
  filter_upwards [ha _ (half_pos hε), hb _ (half_pos hε)] with x h k hx
  rw [map_add]
  exact (abs_add_le ..).trans ((add_le_add (h hx) (k hx)).trans (add_halves _).le)

lemma Kept.mul (ha : Kept l a) (hb : Kept l b) : Kept l (a*b) := by
  obtain ⟨c,hc⟩ := ha; obtain ⟨d,hd⟩ := hb
  use c*d
  filter_upwards [hc,hd] with x h k hx
  rw [map_mul, abs_mul]
  exact mul_le_mul (h hx) (k hx) (abs_nonneg _) ((abs_nonneg _).trans (h hx))

lemma Faint.mul_left (ha : Kept l a) (hb : Faint l b) : Faint l (a*b) := by
  intro ε hε
  obtain ⟨c,cp,hc⟩ := ha.positive
  filter_upwards [hc,hb _ (div_pos hε cp)] with x h k hx
  rw [map_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_right (h hx) (abs_nonneg _)).trans
    ((le_div_iff₀' cp).mp (k hx))

lemma Faint.mul (ha : Faint l a) (hb : Kept l b) : Faint l (a*b) :=
  mul_comm b a ▸ ha.mul_left hb

lemma Faint.neg (ha : Faint l a) : Faint l (-a) :=
  fun ε hε => by simpa only [map_neg, abs_neg] using ha ε hε

lemma Kept.neg (ha : Kept l a) : Kept l (-a) := by
  simpa only [Kept, map_neg, abs_neg] using ha

lemma Faint.zero : Faint l (0 : Script P) :=
  fun ε hε => Eventually.of_forall fun _ _ => by simpa using hε.le

lemma Kept.zero : Kept l (0 : Script P) := Faint.zero.kept

lemma Kept.const (c : ℝ) : Kept l (algebraMap ℝ (Script P) c) :=
  ⟨|c|, Eventually.of_forall fun _ _ => by rw [AlgHom.commutes, Algebra.algebraMap_self_apply]⟩

lemma Kept.one : Kept l (1 : Script P) := by simpa using (Kept.const (P:=P) (l:=l) 1)
lemma Kept.num (n : ℕ) [n.AtLeastTwo] : Kept l (OfNat.ofNat n : Script P) :=
  map_ofNat (algebraMap ℝ (Script P)) n ▸ Kept.const _

variable {ι : Type} [Fintype ι] {f : ι → Script P}

lemma Kept.sub (ha : Kept l a) (hb : Kept l b) : Kept l (a-b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

lemma Kept.sum (h : ∀ i, Kept l (f i)) : Kept l (∑ i, f i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on
  · rw [Finset.sum_empty]; exact Kept.zero
  · rename_i hi ih; rw [Finset.sum_insert hi]; exact (h _).add ih

lemma Faint.sub (ha : Faint l a) (hb : Faint l b) : Faint l (a-b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

lemma Faint.sum (h : ∀ i, Faint l (f i)) : Faint l (∑ i, f i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on
  · rw [Finset.sum_empty]; exact Faint.zero
  · rename_i hi ih; rw [Finset.sum_insert hi]; exact (h _).add ih

end

open Ax Engine

def far : Filter (V 4) := comap srad atTop
def neck : Filter (V 4) := comap srad (𝓝[>] 2)

lemma far_radius : Tendsto srad far atTop := tendsto_comap

variable [game : Problem]

lemma Faint.radial {f : I} {l : Filter ℝ} (hf : Faint l f) :
    Faint (comap srad l) (σ f) :=
  fun ε hε => (tendsto_comap.eventually (hf ε hε)).mono fun _ h hx => by
    rw [ev_rad]; exact h _

lemma Kept.radial {f : I} {l : Filter ℝ} (hf : Kept l f) :
    Kept (comap srad l) (σ f) := by
  obtain ⟨a,h⟩ := hf
  exact ⟨a,(tendsto_comap.eventually h).mono fun _ k hx => by rw [ev_rad]; exact k _⟩

lemma c_faint : Faint atTop c :=
  fun ε hε => (tendsto_inv_atTop_zero.eventually (Metric.ball_mem_nhds _ hε)).mono
    fun x hx _ => (by rw [ev_c]; exact le_of_lt (by simpa using hx))

lemma N_kept {l : Filter ℝ} : Kept l N := by
  refine ⟨1, Eventually.of_forall fun x (hx : x ∈ ray game) => ?_⟩
  rw [abs_of_pos (N_pos hx), ev_N]
  exact (Real.sqrt_le_sqrt (sub_le_self 1 (div_nonneg (by norm_num) (ray_pos hx).le))).trans
    (Real.sqrt_one.le)

lemma M_kept : Kept atTop M := by
  refine ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with x hx h
  rw [ev_M, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  have : (1:ℝ)/2 ≤ √(1-2/x) :=
    Real.le_sqrt_of_sq_le (by
      have : 2/x ≤ 1/2 := by rw [div_le_iff₀ (ray_pos h)]; linarith
      linarith)
  simpa using one_div_le_one_div_of_le (by norm_num) this

lemma b_kept : Kept atTop b := N_kept.mul c_faint.kept
lemma u_kept : Kept atTop u := by
  rw [u, sq]; exact (c_faint.kept.mul c_faint.kept).mul M_kept

variable (i j : Fin 3)

lemma n_kept {l} : Kept l (n i) := by
  refine ⟨1, Eventually.of_forall fun x hx => ?_⟩
  have e := congrArg (ev hx) nn
  simp only [map_sum, map_mul, map_one] at e
  have : ev hx (n i) * ev hx (n i) ≤ 1 := by
    rw [← e]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (ev hx (n j))) (Finset.mem_univ i)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma P_kept {l} : Kept l (P i j) :=
  Kept.sub (by split; exact Kept.one; exact Kept.zero) ((n_kept _).mul (n_kept _))

lemma far_T (a : Fin 4) : Kept far (T a) := by
  cases a using Fin.cases
  · exact M_kept.radial
  · rw [Ts]; exact Kept.zero

lemma far_R (a : Fin 4) : Kept far (R a) := by
  cases a using Fin.cases
  · rw [R0]; exact Kept.zero
  · rw [Rs]; exact N_kept.radial.mul (n_kept _)

lemma far_E (a : Fin 4) : Kept far (E i a) := by
  cases a using Fin.cases
  · exact Kept.zero
  · rw [Es]; exact P_kept ..

lemma far_upper (a d : Fin 4) : Kept far (g⁻¹ a d) := by
  rw [inverse]
  exact ((((far_T _).mul (far_T _)).neg).add ((far_R _).mul (far_R _))).add
    (Kept.sum fun _ => (far_E ..).mul (far_E ..))

lemma far_metric (a j k : Fin 4) : Kept far (coord a (g j k)) := by
  cases a using Fin.cases
  · rw [coord_time]; exact Kept.zero
  rename_i l
  let J (f : F) := Kept far f ∧ Kept far (coord l.succ f)
  have mul {f g} (hf : J f) (hg : J g) : J (f*g) :=
    ⟨hf.1.mul hg.1, by
      rw [Derivation.leibniz]; exact (hf.1.mul hg.2).add (hg.1.mul hf.2)⟩
  have hN : J (σ N) :=
    ⟨N_kept.radial, by rw [coord_rad, d_N]; exact (n_kept _).mul u_kept.radial⟩
  have hM : J (σ M) :=
    ⟨M_kept.radial, by
      rw [coord_rad, d_M, sq]
      exact (n_kept _).mul ((u_kept.mul (M_kept.mul M_kept)).neg).radial⟩
  have hn (i) : J (n i) :=
    ⟨n_kept _, by rw [coord_n]; exact c_faint.kept.radial.mul (P_kept ..)⟩
  cases j using Fin.cases <;> cases k using Fin.cases
  · rw [g00, map_neg, sq]; exact (mul hN hN).2.neg
  · rw [g0s, map_zero]; exact Kept.zero
  · rw [gs0, map_zero]; exact Kept.zero
  · rw [gss, P, map_add, sq, map_sub]
    exact (mul (mul (mul hM hM) (hn _)) (hn _)).2.add
      (Kept.sub (by split <;> simp <;> exact Kept.zero) (mul (hn _) (hn _)).2)

lemma kept_half {l} : Kept l (EE.half : F) :=
  ⟨|EE.half|, Eventually.of_forall fun _ _ => by rw [EE.map_half]⟩

lemma far_christ (a i j : Fin 4) : Kept far (coord.christ g a i j) :=
  kept_half.mul (Kept.sum fun _ => (far_upper ..).mul
    (((far_metric ..).add (far_metric ..)).sub (far_metric ..)))

structure OneEnd (L : F → Prop) (f : VF) : Prop where
  time : L (fT f)
  radial : L (fR f)
  ang (i : Fin 3) : L (fE f i)

structure TwoEnd (L : F → Prop) (h : MF) : Prop where
  tt : L (p h)
  rr : L (q h)
  tr : L (z h)
  te (i : Fin 3) : L (v h i)
  re (i : Fin 3) : L (w h i)
  ang (i j : Fin 3) : L (k h i j)
  gauge : OneEnd L (B h)

lemma far_dot {f t : VF} (hf : ∀ a, Faint far (f a)) (ht : ∀ a, Kept far (t a)) :
    Faint far (f ⬝ᵥ t) := Faint.sum fun i => (hf i).mul (ht i)

lemma one_far {f : VF} (hf : ∀ a, Faint far (f a)) : OneEnd (Faint far) f :=
  ⟨far_dot hf far_T, far_dot hf far_R, fun i => far_dot hf (far_E i)⟩

lemma two_far {h : MF} (hh : ∀ i j, Faint far (h i j))
    (dh : ∀ a i j, Faint far (coord a (h i j))) :
    TwoEnd (Faint far) h := by
  have on {s t : VF} (hs : ∀ a, Kept far (s a)) (ht : ∀ a, Kept far (t a)) :
      Faint far (bil h s t) := by
    rw [bil, dotProduct_comm]
    exact far_dot (fun i => far_dot (hh i) ht) hs
  refine ⟨(on far_T far_T).neg, on far_R far_R, on far_T far_R,
    fun i => on far_T (far_E i), fun i => on far_R (far_E i),
    fun i j => on (far_E i) (far_E j), ?_⟩
  have hn (a i j : Fin 4) : Faint far (coord.nabla g h a i j) := by
    rw [EE.CoordD.nabla, EE.nabla, Matrix.of_apply, EE.CoordD.dm_apply]
    apply (dh _ _ _).sub
    apply Faint.sum
    intro k
    exact (Faint.mul_left (far_christ ..) (hh _ _)).add
      (Faint.mul_left (far_christ ..) (hh _ _))
  have dv (a : Fin 4) : Faint far (coord.divCov g h a) := by
    rw [div_entry]
    apply Faint.sum; intro i
    apply Faint.sum; intro j
    exact Faint.mul_left (far_upper ..) (hn _ _ _)
  have gauge {s : VF} (hs : ∀ a, Kept far (s a)) : Faint far (B h ⬝ᵥ s) := by
    rw [B_dot, ← tr_nab, tr_def, EE.pair]
    apply (far_dot dv hs).sub
    apply Faint.mul_left kept_half
    apply Faint.sum; intro i
    apply Faint.sum; intro j
    apply Faint.mul_left (far_upper ..)
    rw [nab, Matrix.of_apply]
    apply Faint.sum; intro a
    exact Faint.mul_left (hs _) (hn _ _ _)
  exact ⟨gauge far_T, gauge far_R, fun i => gauge (far_E i)⟩

variable {s : ℝ}

lemma faint_power (C : ℝ) (hs : s < 0) {a : F}
    (h : ∀ x, 5 ≤ srad x → ∀ hx : x ∈ dom game, |ev hx a| ≤ C * srad x ^ s) :
    Faint far a := by
  have ht : Tendsto (fun x => C * srad x ^ s) far (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_rpow_neg_atTop (neg_pos.mpr hs)).comp far_radius).const_mul C
  intro ε hε
  filter_upwards [far_radius.eventually (eventually_ge_atTop 5),
    ht.eventually (gt_mem_nhds hε)] with x h₁ h₂ hx
  exact (h x h₁ hx).trans h₂.le

lemma RepV.end_far {f : VF} {J} (hf : RepV f J) (hs : 0 < s) (hJ : Faded s J) :
    OneEnd (Faint far) f := by
  obtain ⟨C,hC⟩ := hJ
  refine one_far fun a => faint_power C (neg_lt_zero.mpr hs) fun x gx hx => ?_
  rw [(hf a).eval]
  exact (norm_le_pi_norm _ _).trans (hC x gx).1

lemma RepM.end_far {h : MF} {H} (hh : RepM h H) (hs : 0 < s) (hH : Faded s H) :
    TwoEnd (Faint far) h := by
  obtain ⟨C,hC⟩ := hH
  apply two_far
  · refine fun i j => faint_power C (neg_lt_zero.mpr hs) fun x gx hx => ?_
    rw [(hh i j).eval]
    exact (H x).norm_entry_le_entrywise_sup_norm.trans (hC x gx).1
  · refine fun a i j => faint_power C (show -s-1 < 0 by linarith) fun x gx hx => ?_
    rw [((hh i j).pd a).eval, ← (hh.nice hx).fderiv_D]
    exact (pd a H x).norm_entry_le_entrywise_sup_norm.trans ((hC x gx).2 a)

lemma ev_dot (s t : VF) {x} (hx : x ∈ dom game) :
    ev hx (s ⬝ᵥ t) = evV hx s ⬝ᵥ evV hx t := by simp [evV, dotProduct]

lemma ev_bil (h : MF) (s t : VF) {x} (hx : x ∈ dom game) :
    ev hx (bil h s t) = bil (evM hx h) (evV hx s) (evV hx t) := by
  simp only [bil, Matrix.mulVec, dotProduct, map_sum, map_mul]; rfl

end

/-!
## Sphere moments

We integrate on spatial spheres, using unit-sphere area measure
as for the screen data. Angular integration by parts and the zonal
harmonics used here are in terms of the redundant tangential fields.
Scalar completeness uses `S2.Peter`.
-/

section
open SmoothBranching.Extensions
open scoped TensorRing.Gen

open MeasureTheory Ax

def point (s : ℝ) (v : V 3) : V 4 := tx 0 (s • v)

variable {s : ℝ}

lemma radius (hs : 0 < s) (w : S2) : srad (point s w.1) = s := by
  rw [point, srad, sp_tx, rad_smul, (rad_eq_one.mpr w.2), mul_one, abs_of_pos hs]

lemma point_cd : ContDiff ℝ ∞ (Function.uncurry point) :=
  contDiff_const.tx (contDiff_fst.smul contDiff_snd)

lemma point_line (s : ℝ) (v : V 3) :
    HasDerivAt (fun t => point t v) (tx 0 v) s := by
  have h (t : ℝ) : point t v = t • tx 0 v := by rw [← tx_smul, mul_zero, point]
  simp only [h]
  simpa using (hasDerivAt_id' s).smul_const (tx 0 v)

lemma ray_dir (hs : 0 < s) (w : S2) : dr (point s w.1) = tx 0 w.1 := by
  rw [dr, radius hs, point, sp_tx, inv_smul_smul₀ hs.ne']

variable [game : Problem]

lemma point_mem (hs : s ∈ ray game) (w : S2) : point s w.1 ∈ dom game := by
  change srad _ ∈ ray game
  rw [radius (ray_pos hs)]
  exact hs

def shell (hs : s ∈ ray game) (w : S2) : F →ₐ[ℝ] ℝ := ev (point_mem hs w)

lemma shell_n (hs : s ∈ ray game) (w : S2) (i : Fin 3) :
    shell hs w (n i) = w.val i := by
  rw [shell, ev_n, point, sp_tx, dir_smul (ray_pos hs), dir_eq (rad_eq_one.mpr w.2)]

lemma shell_rad (hs : s ∈ ray game) (w : S2) (a : I) :
    shell hs w (σ a) = ev hs a := by
  rw [shell, ev_rad, a.rep.eval, radius (ray_pos hs), ← a.rep.eval hs]

lemma on_ray {x} (hx : x ∈ dom game) (f : F) :
    ev hx f = shell (dom_ray hx) (sph.toSph (sp x)) f := by
  rw [shell, f.rep.eval, f.rep.eval]
  convert (f.rep.shift hx (-x 0)).symm using 2
  rw [point, show srad x • (sph.toSph (sp x)).1 = sp x from sph.rad_smul_incl_toSph (sp x)]
  change _ = x + _ • Pi.single 0 1
  rw [slide, shiftT, add_neg_cancel]

lemma shell_cont (hs : s ∈ ray game) (f : F) :
    Continuous (fun w => shell hs w f) := by
  simp only [shell, f.rep.eval]
  refine continuous_iff_continuousAt.mpr fun w =>
    (f.rep.smooth (point_mem hs w)).continuousAt.comp (f := fun w : S2 => point s w) ?_
  exact (point_cd.continuous.comp (continuous_const.prodMk continuous_subtype_val)).continuousAt

lemma shell_integrable (hs : s ∈ ray game) (f : F) :
    Integrable (fun w => shell hs w f) area2 :=
  (shell_cont hs f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ### The spherical integral and radial differentiation -/

omit game in
lemma round_eq (f : V 3 → ℝ) :
    ∫ v in {v | rad v = 1}, f v ∂roundArea 3 = ∫ w : S2, f w.1 ∂area2 := by
  rw [Measure.restrict_eq_self_of_ae_mem (by exact Round.ae_unit)]
  exact (sph.mp_incl.integral_comp sph.me_incl f).symm

def wrap (f : F) (s : ℝ) (v : V 3) := f.lift (point s v)

lemma wrap_eq (f : F) (hs : s ∈ ray game) (w : S2) :
    wrap f s w.1 = shell hs w f := (f.rep.eval _).symm

lemma wrap_smooth (f : F) (hs : s ∈ ray game) (v) (hv : rad v = 1) :
    Cal.SmoothNear (Function.uncurry (wrap f)) (s, v) :=
  (f.rep.smooth (point_mem hs ⟨v,rad_eq_one.mp hv⟩)).comp (g := Function.uncurry point) (x := (s, v))
    (Cal.SmoothNear.of_contDiff point_cd)

lemma mean_prints (f : F) :
    (radial game).Prints (fun s => ∫ v in {v | rad v = 1}, wrap f s v ∂roundArea 3) :=
  profile fun _ hs =>
    ((isCompact_rad_eq 1).eventually_forall_of_forall_eventually (wrap_smooth f hs)).mono
      fun _ h => contDiffAt_setIntegral_compact (isCompact_rad_eq 1) h (by simp)

lemma mean_eval (hs : s ∈ ray game) (f : F) :
    ev hs (mean_prints f).script = ∫ w : S2, shell hs w f ∂area2 := by
  rw [(mean_prints f).rep.eval, round_eq]
  simp only [wrap_eq f hs]

/-- Unnormalized spherical integral, returning a radial profile. -/
def areaSum : F →ₗ[ℝ] I where
  toFun f := (mean_prints f).script
  map_add' f g := Script.ext fun hs => by
    rw [map_add, mean_eval, mean_eval, mean_eval, ← integral_add (shell_integrable hs _)
      (shell_integrable hs _)]
    simp only [map_add]
  map_smul' a f := Script.ext fun _ => by
    rw [map_smul, mean_eval, mean_eval]
    simp only [map_smul, integral_smul, RingHom.id_apply]

lemma ev_area (hs : s ∈ ray game) (f : F) :
    ev hs (areaSum f) = ∫ w, shell hs w f ∂area2 := mean_eval ..

lemma area_rad (a : I) (f : F) : areaSum (σ a * f) = a * areaSum f :=
  Script.ext fun hs => by
    rw [map_mul (ev hs), ev_area, ev_area]
    simp only [map_mul, shell_rad, integral_const_mul]

lemma d_area (f : F) : d (areaSum f) = areaSum (δ Y f) :=
  Script.ext fun hs => by
    rw [ev_area hs (δ Y f)]
    apply ((mean_prints f).rep.hasDerivAt hs).unique
    convert hasDerivAt_setIntegral_compact (μ := roundArea 3) (f := wrap f) (isCompact_rad_eq 1)
      (fun v h => (wrap_smooth f hs v h).contDiffAt.of_le (by simp)) using 1
    rw [round_eq]
    apply integral_congr_ae; apply Eventually.of_forall; intro w
    dsimp only
    rw [shell, f.rep.direction, ev_Y, ray_dir (ray_pos hs)]
    exact (((f.rep.diff (point_mem hs w)).hasFDerivAt.comp_hasDerivAt _
      (point_line _ w.1)).deriv).symm

omit game in
lemma area_pos : 0 < area2.real Set.univ := by
  exact ENNReal.toReal_pos (isOpen_univ.measure_pos area2 Set.univ_nonempty).ne' (measure_ne_top _ _)

section
variable {l : Filter ℝ} {f : F}

lemma area_bound {e : ℝ}
    (h : ∀ᶠ x in comap srad l, ∀ hx : x ∈ dom game, |ev hx f| ≤ e) :
    ∀ᶠ s in l, ∀ hs : s ∈ ray game, |ev hs (areaSum f)| ≤ e*area2.real Set.univ :=
  (eventually_comap.mp h).mono fun _ g hs => by
    rw [ev_area]
    exact norm_integral_le_of_norm_le_const (f := fun w => shell hs w f)
      (.of_forall fun w => g _ (radius (ray_pos hs) w) _)

lemma Kept.area (hf : Kept (comap srad l) f) : Kept l (areaSum f) := by
  obtain ⟨e,h⟩ := hf
  exact ⟨_, area_bound h⟩

lemma Faint.area (hf : Faint (comap srad l) f) : Faint l (areaSum f) :=
  fun ε hε => by
    simpa only [div_mul_cancel₀ _ area_pos.ne'] using area_bound (hf _ (div_pos hε area_pos))

lemma shell_zero (hs : s ∈ ray game) (hf : ∀ w, 0 ≤ shell hs w f)
    (h : ev hs (areaSum f) = 0) (w : S2) : shell hs w f = 0 := by
  rw [ev_area] at h
  exact congrFun (((shell_cont hs f).ae_eq_iff_eq area2 continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg hf (shell_integrable ..)).mp h)) w

end

/-! ### Angular differentiation -/

variable (i j : Fin 3)

def ang : Derivation ℚ F F := σ r • δ (E i)

lemma ang_def (f : F) : ang i f = σ r * δ (E i) f := rfl

lemma δ_ang (f : F) : δ (E i) f = σ c * ang i f := by
  rw [ang_def, ← mul_assoc, mul_comm (σ c), ← map_mul, rc, map_one, one_mul]

lemma ang_mul (f g : F) : ang i (f*g) = ang i f * g + f * ang i g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

lemma ang_rad (a : I) : ang i (σ a) = 0 := by rw [ang_def, δ_E_rad, mul_zero]

lemma ang_n : ang i (n j) = P i j := by
  rw [ang_def, δ_E_n, ← mul_assoc, ← map_mul, rc, map_one, one_mul]

lemma ang_P (l : Fin 3) :
    ang i (P j l) = -(P i j*n l + P i l*n j) := by
  rw [ang_def, δ_E_P, mul_neg, ← mul_assoc, ← map_mul, rc, map_one, one_mul]

lemma n_ang (f : F) : ∑ i, n i * ang i f = 0 := by
  simp only [ang_def]
  tensor_ring over ℚ [nδ f]

lemma δ_R_ang (f : F) : δ R (ang i f) = ang i (δ R f) := by
  have h := δ_comm R (E i) f
  change _ = δ (br R (E i)) f at h
  rw [br_RE] at h
  rw [ang_def, δ_prod, δ_R_rad, d_r, mul_one, sub_eq_iff_eq_add.mp h, ang_def]
  have rb : σ r * σ b = σ N := by
    rw [← map_mul, b, mul_left_comm, rc, mul_one]
  simp only [δ_apply, Pi.smul_apply]
  tensor_ring over ℚ [rb]

/-- Derivative under a spatial plane rotation. -/
def turn (f : F) := n i * ang j f - n j * ang i f

omit game in
def rotGen : V 3 →ₗ[ℝ] V 3 where
  toFun v := v i • Pi.single j 1 - v j • Pi.single i 1
  map_add' v w := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' a v := by simp only [Pi.smul_apply, RingHom.id_apply, smul_sub, smul_eq_mul, mul_smul]

omit game in
lemma rotGen_skew (v : V 3) : v ⬝ᵥ rotGen i j v = 0 := by
  change v ⬝ᵥ (_ • Pi.single j 1 - _ • Pi.single i 1) = 0
  simp [mul_comm]

def turnVF : VF := σ r • (n i • E j - n j • E i)

lemma turn_eq (f : F) : turn i j f = δ (turnVF i j) f := by
  simp only [turn, ang_def, δ_apply, turnVF, Pi.smul_apply, Pi.sub_apply]
  tensor_ring over ℚ

lemma turn_eval (hs : s ∈ ray game) (w : S2) :
    evV (point_mem hs w) (turnVF i j) = point s (rotGen i j w.1) := by
  funext l
  change shell hs w (turnVF i j l) = _
  cases l using Fin.cases
  · simp [turnVF, E0, point]
  · simp only [turnVF, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Es, P, map_mul, map_sub,
      shell_n, shell_rad, ev_r, point, tx_succ, apply_ite (shell hs w), map_zero, map_one]
    rename_i k
    congr 1
    change _ = (w.1 i • Pi.single j 1 - w.1 j • Pi.single i 1 : V 3) k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    ring

omit game in
lemma point_linear (s : ℝ) : ∃ L : V 3 →L[ℝ] V 4, point s = ⇑L :=
  ⟨(txCLE 3).toContinuousLinearMap.comp
    ((ContinuousLinearMap.inr ℝ ℝ (V 3)).comp (s • ContinuousLinearMap.id ℝ (V 3))), rfl⟩

lemma turn_wrap (f : F) (hs : s ∈ ray game) (w : S2) :
    shell hs w (turn i j f) = fderiv ℝ (wrap f s) w.1 (rotGen i j w.1) := by
  rw [shell, turn_eq, f.rep.direction, turn_eval _ _ hs]
  obtain ⟨L,hL⟩ := point_linear s
  have d : HasFDerivAt (point s) L w.1 := hL.symm ▸ L.hasFDerivAt
  change _ = fderiv ℝ (f.lift ∘ point s) _ _
  rw [((f.rep.diff (point_mem hs w)).hasFDerivAt.comp _ d).fderiv,
    ContinuousLinearMap.comp_apply, hL]

lemma area_turn (f : F) : areaSum (turn i j f) = 0 := by
  apply Script.ext
  intro s hs
  rw [map_zero, ev_area]
  simp only [turn_wrap]
  refine (sph.mp_incl.integral_comp sph.me_incl
    (fun v => fderiv ℝ (wrap f s) v (rotGen i j v))).trans ?_
  apply Round.integral_skew _ (rotGen_skew i j)
  intro v hv
  exact ((wrap_smooth f hs v hv).contDiffAt.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp v
    (contDiffAt_const.prodMk contDiffAt_id)

lemma area_ang (f : F) : areaSum (ang i f) = areaSum (2 * n i * f) := by
  rw [← sub_eq_zero, ← map_sub]
  have h : ang i f - 2 * n i * f = ∑ j, turn j i (n j * f) := by
    simp only [turn, ang_mul, ang_n]
    tensor_ring over ℚ [trP, Pn, nn, n_ang f]
  rw [h, map_sum]
  exact Finset.sum_eq_zero fun _ _ => area_turn ..

def adiv (o : Spins) := ∑ i, ang i (o i)

lemma ibp (o : Spins) (ho : ∑ i, n i * o i = 0) (f : F) :
    areaSum (adiv o * f) = -areaSum (∑ i, o i * ang i f) := by
  rw [eq_neg_iff_add_eq_zero, ← map_add]
  have e : adiv o * f + ∑ i, o i * ang i f = ∑ i, ang i (o i * f) := by
    simp only [ang_mul, adiv]
    tensor_ring over ℚ
  rw [e, map_sum]
  simp only [area_ang, ← map_sum]
  convert map_zero areaSum using 1
  congr 1
  tensor_ring over ℚ [ho]

def lap (f : F) := adiv (fun i => ang i f)

lemma area_lap_symm (f g : F) :
    areaSum (f * lap g) = areaSum (lap f * g) := by
  rw [mul_comm, lap, lap, ibp _ (n_ang g), ibp _ (n_ang f)]
  simp only [mul_comm]

lemma ang_shell_zero (hs : s ∈ ray game) {f : F} (hf : ∀ w, shell hs w f = 0)
    (i) (w) : shell hs w (ang i f) = 0 := by
  have e := congrArg (ev hs) (area_ang i (f * ang i f))
  rw [ang_mul, map_add, map_add, ev_area hs (f * _), ev_area hs (2 * _ * _)] at e
  simp only [map_mul, hf, zero_mul, mul_zero, integral_zero, add_zero] at e
  have h := shell_zero hs (fun v => by rw [map_mul]; exact mul_self_nonneg _) e w
  simpa only [map_mul, mul_self_eq_zero] using h

lemma ang_shell_congr (hs : s ∈ ray game) {f g : F}
    (e : ∀ w, shell hs w f = shell hs w g)
    (i) (w) : shell hs w (ang i f) = shell hs w (ang i g) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  exact ang_shell_zero hs (fun v => by rw [map_sub, e, sub_self]) i w

lemma lap_n : lap (n i) = -2*n i := by
  simp only [lap, adiv, ang_n, ang_P]
  tensor_ring over ℚ [trP, P_symm, Pn]

lemma sdiv_adiv (o : Spins) : sdiv o = σ c * adiv o := by
  simp only [sdiv, adiv, δ_ang]
  tensor_ring over ℚ

lemma δ_R_adiv (o : Spins) : δ R (adiv o) = adiv (fun i => δ R (o i)) := by
  simp only [adiv, map_sum, δ_R_ang]

lemma S_split (f : F) :
    S f = δ R (δ R f) + drift * δ R f + σ c ^ 2 * lap f := by
  simp only [S, δ_ang, ang_mul, ang_rad, lap, adiv]
  tensor_ring over ℚ

lemma S_radial (f : F) :
    σ r ^ 2 * S f = δ Y (σ A * δ Y f) + lap f := by
  have rNu : r^2 * N * u = 1 := by
    unfold u
    calc
      _ = (r*c)^2*(N*M) := by ring
      _ = 1 := by rw [rc, NM]; ring
  have rNb : r^2 * N * b = r - 2 := by
    unfold b
    rw [← show r*N^2 = r-2 from r_lapse]
    linear_combination r * N^2 * rc
  have ru : σ r^2 * σ N * σ u = 1 := by simpa using congrArg σ rNu
  have rb : σ r^2 * σ N * σ b = σ r - 2 := by
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using congrArg σ rNb
  have a : σ r^2 * σ N^2 = σ A := by simpa using congrArg σ area
  have t : σ r * σ c = 1 := by rw [← map_mul, rc, map_one]
  rw [S_split, δ_R, δ_R, δ_prod, δ_prod, δ_Y_rad, δ_Y_rad, d_N,
    d_A, map_sub, map_mul, map_ofNat, drift]
  linear_combination
    δ Y (δ Y f) * a + 2 * δ Y f * (ru + rb) + (σ r*σ c + 1) * lap f * t

/-! ### Modes -/

structure Mode (m : ℕ) (χ : F) : Prop where
  fixed : δ Y χ = 0
  eigen : lap χ = -(m : F) * χ
  kept {l} : Kept l χ

lemma mode_const : Mode 0 1 where
  fixed := by simp
  eigen := by simp [lap, adiv]
  kept := Kept.one

lemma mode_n : Mode 2 (n i) :=
  ⟨δ_Y_n _, by simpa using lap_n i, n_kept _⟩

def pick (χ : F) : F →ₗ[ℝ] I :=
  areaSum.comp (LinearMap.mulLeft ℝ χ)

lemma pick_def (χ f : F) : pick χ f = areaSum (χ*f) := rfl

lemma pick_one (f : F) : pick 1 f = areaSum f := by rw [pick_def, one_mul]

lemma pick_rad (χ : F) (a : I) (f : F) :
    pick χ (σ a * f) = a * pick χ f := by
  rw [pick_def, pick_def, mul_left_comm, area_rad]

variable {m : ℕ} {χ : F}

lemma Mode.pick_d (h : Mode m χ) (f : F) :
    pick χ (δ Y f) = d (pick χ f) := by
  rw [pick_def, pick_def, d_area, δ_prod, h.fixed, zero_mul, zero_add]

lemma Mode.pick_R (h : Mode m χ) (f : F) :
    pick χ (δ R f) = N * d (pick χ f) := by rw [δ_R, pick_rad, h.pick_d]

lemma Mode.pick_lap (h : Mode m χ) (f : F) :
    pick χ (lap f) = -(m : I)*pick χ f := by
  rw [pick_def, pick_def, area_lap_symm, h.eigen, mul_assoc, ← area_rad, map_neg, map_natCast]

lemma Mode.pick_S (h : Mode m χ) (f : F) :
    r^2 * pick χ (S f) = d (A * d (pick χ f)) - (m : I)*pick χ f := by
  rw [← pick_rad, map_pow, S_radial, map_add, h.pick_lap, h.pick_d, pick_rad,
    h.pick_d, neg_mul, sub_eq_add_neg]

lemma Mode.pick_const (h : Mode m χ) (a : I) :
    (m : I) * pick χ (σ a) = 0 := by
  have e := h.pick_lap (σ a)
  simp only [lap, adiv, ang_rad, map_zero, Finset.sum_const_zero, neg_mul] at e
  exact neg_eq_zero.mp e.symm

lemma Mode.faint (h : Mode m χ) {f : F} {l : Filter ℝ}
    (hf : Faint (comap srad l) f) : Faint l (pick χ f) :=
  (hf.mul_left h.kept).area

lemma Mode.bounded (h : Mode m χ) {f : F} {l : Filter ℝ}
    (hf : Kept (comap srad l) f) : Kept l (pick χ f) :=
  (h.kept.mul hf).area

lemma ev_pick (hs : s ∈ ray game) (χ f : F) :
    ev hs (pick χ f) = ∫ w, shell hs w χ * shell hs w f ∂area2 := by
  rw [pick_def, ev_area]
  simp only [map_mul]

lemma pick_shell_congr (hs : s ∈ ray game) (χ : F) {f g : F}
    (e : ∀ w, shell hs w f = shell hs w g) :
    ev hs (pick χ f) = ev hs (pick χ g) := by simp only [ev_pick, e]

/-! ### Zonal harmonics -/

def C : ℝ →+* F := algebraMap ℝ F

lemma rep_C (a : ℝ) : Rep (C a) (fun _ => a) :=
  ⟨Page.Prints.const a, fun hx => by rw [C, AlgHom.commutes, Algebra.algebraMap_self_apply]⟩

lemma shell_C (hs : s ∈ ray game) (w : S2) (a : ℝ) : shell hs w (C a) = a :=
  (rep_C a).eval _

lemma area_C (a : ℝ) (f : F) :
    areaSum (C a * f) = a • areaSum f := by
  rw [C, ← Algebra.smul_def, map_smul]

lemma δ_C (v : VF) (a : ℝ) : δ v (C a) = 0 :=
  Script.ext fun hx => by rw [(rep_C _).direction, map_zero]; simp

lemma ang_C (a : ℝ) : ang i (C a) = 0 := by rw [ang_def, δ_C, mul_zero]

variable (w : S2)

def height := ∑ i : Fin 3, C (w.1 i) * n i

lemma shell_height (hs : s ∈ ray game) (v : S2) :
    shell hs v (height w) = w.1 ⬝ᵥ v.1 := by simp [height, shell_C, shell_n, dotProduct]

lemma fixed_height : δ Y (height w) = 0 := by simp [height, δ_Y_n, δ_C]

lemma lap_height : lap (height w) = -2 * height w := by
  simp only [lap, adiv, height, map_sum, ang_mul, ang_C, ang_n, zero_mul,
    zero_add, ang_P]
  tensor_ring over ℚ [trP, P_symm, Pn]

lemma sq_height : ∑ i, ang i (height w) ^ 2 = 1 - height w ^ 2 := by
  have e := congrArg C w.2
  simp only [dotProduct, map_sum, map_mul, map_one] at e
  change ∑ i : Fin 3, C (w.1 i) * C (w.1 i) = 1 at e
  simp only [height, map_sum, ang_mul, ang_C, ang_n, P]
  tensor_ring over ℚ [nn, e]

section
variable {f : ℝ → ℝ}

lemma zPrint (hf : ContDiff ℝ ∞ f) :
    (exterior game).Prints (f ∘ (height w).lift) :=
  ⟨fun hx => (Cal.SmoothNear.of_contDiff hf).comp ((height w).rep.smooth hx),
    fun hx t => congrArg f ((height w).rep.shift hx t)⟩

def zone (hf : ContDiff ℝ ∞ f) := (zPrint w hf).script

variable (hf : ContDiff ℝ ∞ f)

lemma ev_zone {x} (hx : x ∈ dom game) :
    ev hx (zone w hf) = f (ev hx (height w)) := by
  rw [(height w).rep.eval]
  rfl

lemma shell_zone (hs : s ∈ ray game) (v : S2) :
    shell hs v (zone w hf) = f (w.1 ⬝ᵥ v.1) := by
  rw [← shell_height w hs v]; exact ev_zone ..

omit game in
include hf in
lemma cd_derive : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2

lemma δ_zone (v : VF) :
    δ v (zone w hf) = zone w (cd_derive hf) * δ v (height w) :=
  Script.ext fun {x} hx => by
    rw [map_mul, ev_zone, (height w).rep.direction, (height w).rep.eval,
      zone, (zPrint w hf).rep.direction,
      (((contDiff_infty_iff_deriv.mp hf).1 _).hasDerivAt.comp_hasFDerivAt x
        ((height w).rep.diff hx).hasFDerivAt).fderiv]
    simp

lemma ang_zone :
    ang i (zone w hf) = zone w (cd_derive hf) * ang i (height w) := by
  rw [ang_def, ang_def, δ_zone, mul_left_comm]

lemma lap_zone :
    lap (zone w hf) =
      (1 - height w ^ 2) * zone w (cd_derive (cd_derive hf)) -
        2 * height w * zone w (cd_derive hf) := by
  have e : 2 * height w = -lap (height w) := by rw [lap_height]; ring
  rw [← sq_height, e]
  simp only [lap, adiv, ang_zone, ang_mul]
  tensor_ring over ℚ

lemma kept_zone {l} : Kept l (zone w hf) := by
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hf.continuous.comp (continuous_const.dotProduct continuous_subtype_val) :
      Continuous (fun v : S2 => f (w.1 ⬝ᵥ v.1))).continuousOn
  refine ⟨K, .of_forall fun x hx => ?_⟩
  rw [on_ray hx, shell_zone]
  exact hK _ (Set.mem_univ _)

end

omit game in
lemma legendre_cd (d : ℕ) : ContDiff ℝ ∞ (S2.legendre d) := by
  unfold S2.legendre
  simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) (S2.legendrePoly d) ∞

lemma mode_zonal [S2.Peter] (l : ℕ) : Mode (l*(l+1)) (zone w (legendre_cd l)) where
  fixed := by rw [δ_zone, fixed_height, mul_zero]
  eigen := by
    rw [lap_zone]
    apply Script.ext
    intro x hx
    simp only [map_sub, map_mul, map_one, map_pow, map_ofNat, map_neg, map_natCast, ev_zone]
    rw [S2.Peter.legendre_ode]
    push_cast
    ring
  kept := kept_zone w _

lemma zone_zero : zone w (legendre_cd 0) = 1 :=
  Script.ext fun _ => by
    rw [ev_zone, map_one]
    have p : S2.legendrePoly 0 = 1 := by with_unfolding_all rfl
    simp [S2.legendre, p]

lemma zone_one : zone w (legendre_cd 1) = height w :=
  Script.ext fun _ => by
    rw [ev_zone]
    have p : S2.legendrePoly 1 = Polynomial.X := by with_unfolding_all rfl
    simp [S2.legendre, p]

lemma pick_zone (f : F)
    (h₀ : pick 1 f = 0)
    (h₁ : ∀ i, pick (n i) f = 0)
    (h₂ : ∀ (m : ℕ) (χ : F), 6 ≤ m → Mode m χ → pick χ f = 0)
    [S2.Peter] (l : ℕ) :
    pick (zone w (legendre_cd l)) f = 0 := by
  match l with
  | 0 => rw [zone_zero, h₀]
  | 1 =>
    rw [zone_one, pick_def, height, Finset.sum_mul, map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [mul_assoc, area_C, ← pick_def, h₁, smul_zero]
  | l+2 => exact h₂ _ _ (by nlinarith) (mode_zonal w _)

lemma project_zero (f : F) (hs : s ∈ ray game) (l : ℕ)
    (h : ∀ w, pick (zone w (legendre_cd l)) f = 0) :
    S2.project l (fun v => shell hs v f) = 0 := by
  funext w
  have e := congrArg (ev hs) (h w)
  rw [ev_pick, map_zero] at e
  simp only [shell_zone] at e
  simp only [S2.project, S2.kernel, smul_eq_mul, mul_assoc, Pi.zero_apply]
  rw [integral_const_mul, prob2, sph.prob, integral_smul_measure, e, smul_zero, mul_zero]

/-- Vanishing of all scalar modes implies vanishing, with degree 0 and 1
specified simply by testing against the constant and the direction components. -/
theorem complete [S2.Peter] (f : F)
    (h₀ : pick 1 f = 0)
    (h₁ : ∀ i, pick (n i) f = 0)
    (h₂ : ∀ (m : ℕ) (χ : F), 6 ≤ m → Mode m χ → pick χ f = 0) :
    f = 0 :=
  Script.ext fun hx => by
    rw [on_ray hx f, map_zero]
    exact congrFun ((S2.Peter.forTarget ℝ).complete (shell_cont (dom_ray hx) f)
      (fun l => project_zero _ _ _ (fun v => pick_zone v f h₀ h₁ h₂ l))) _

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Kernel
