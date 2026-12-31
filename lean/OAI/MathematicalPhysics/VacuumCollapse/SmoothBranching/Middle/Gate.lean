module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Solve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Coordinates at the gate

Uniqueness and existence of double-null gauge with a specified marking
at a spacelike gate. For optical functions use `t` and `-y`, both
future-increasing. Transport the marked coordinate along the first.
The two sign conditions imply negative normal derivative of Y on
the gate; the DN condition with that orientation in turn implies
the optical functions have the required signs.

The constructions and uniqueness are germ-local, but also give a single
transition through a whole gate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Gate

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

variable {p q : V 4} {z : V 3} {F : V 4 → V 4} {g h : Met} {Z : V 3 → V 3}
  {b G : ℝ} {k : ℕ} {n : ℕ∞ω}

open SmoothBranching.Extensions

def τ (F : V 4 → V 4) : V 4 → ℝ := Far.t ∘ F

def σ (F : V 4 → V 4) : V 4 → ℝ := (-Far.y) ∘ F

def W (F : V 4 → V 4) : V 4 → V 3 := sp ∘ F

def time (m : Mat 4 4) (v : V 4) := (m⁻¹ *ᵥ v) 0

@[mk_iff null_fields] structure Null (g : Met) (F : V 4 → V 4) (p : V 4) : Prop where
  t : bil (g p)⁻¹ (grad (τ F) p) (grad (τ F) p) = 0
  y : bil (g p)⁻¹ (grad (σ F) p) (grad (σ F) p) = 0
  transport : fderiv ℝ (W F) p ((g p)⁻¹ *ᵥ grad (τ F) p) = 0

def Increasing (g : Met) (F : V 4 → V 4) (p : V 4) : Prop :=
  time (g p) (grad (τ F) p) < 0 ∧ time (g p) (grad (σ F) p) < 0

def cross (g : Met) (F : V 4 → V 4) (p : V 4) : ℝ :=
  -bil (g p)⁻¹ (grad (τ F) p) (grad (σ F) p)

/-! ## Coordinate algebra of the gauge -/

structure Chart (n : ℕ∞ω) (F : V 4 → V 4) (p : V 4) : Prop where
  cd : ContDiffAt ℝ n F p
  pos : 0 < F p 0
  ne : W F p ≠ 0

namespace Chart
variable (c : Chart n F p)
include c

lemma lower {m : ℕ∞ω} (hm : m ≤ n) : Chart m F p :=
  ⟨c.cd.of_le hm, c.pos, c.ne⟩

lemma ev (hn : n ≠ ∞) : ∀ᶠ x in 𝓝 p, Chart n F x := by
  filter_upwards [c.cd.eventually hn, ((continuous_apply _).continuousAt.comp
    c.cd.continuousAt).eventually (lt_mem_nhds c.pos),
    (continuous_sp.continuousAt.comp c.cd.continuousAt).eventually
      (eventually_ne_nhds c.ne)] with x hd hp hn
  exact ⟨hd, hp, hn⟩

lemma y_pos : 0 < Far.y (F p) := Far.y_pos.mpr c.pos

lemma tcd : ContDiffAt ℝ n (τ F) p := (Far.contDiffAt_t c.ne).comp _ c.cd
lemma ycd : ContDiffAt ℝ n (σ F) p := (Far.contDiffAt_y c.ne).neg.comp _ c.cd
lemma wcd : ContDiffAt ℝ n (W F) p := contDiff_sp.contDiffAt.comp _ c.cd
end Chart

lemma cov_ext {n : ℕ} {u v : V n} (h : ∀ x, u ⬝ᵥ x = v ⬝ᵥ x) : u = v := by
  ext i; simpa using h (Pi.single i 1)

namespace Chart

-- work at order 2 throughout

variable (c : Chart 2 F p)
include c

lemma diff : DifferentiableAt ℝ F p := c.cd.differentiableAt (by decide)

lemma dt : grad (τ F) p = (jacmat F p)ᵀ *ᵥ Far.dt (F p) := by
  apply cov_ext; intro v
  rw [τ, grad_pair, fderiv_comp _ (Far.differentiableAt_t c.ne) c.diff,
    ContinuousLinearMap.comp_apply, Far.fderiv_t, transpose_mulVec_dot, jacmat_mulVec]

lemma dy : grad (σ F) p = (jacmat F p)ᵀ *ᵥ (-Far.dy (F p)) := by
  apply cov_ext; intro v
  rw [σ, grad_pair, fderiv_comp _ (Far.differentiableAt_y c.ne).neg c.diff,
    ContinuousLinearMap.comp_apply, fderiv_neg, neg_apply, Far.fderiv_y,
    transpose_mulVec_dot, neg_dotProduct, jacmat_mulVec]

lemma dw (v : V 4) : fderiv ℝ (W F) p v = sp (jacmat F p *ᵥ v) := by
  rw [jacmat_mulVec]
  exact DFunLike.congr_fun ((spCLM 3).hasFDerivAt.comp p c.diff.hasFDerivAt).fderiv v

variable {m : Mat 4 4}

lemma null_iff (eqn : g p = pull m (jacmat F p)) (hj : (jacmat F p).det ≠ 0) :
    Null g F p ↔
      bil m⁻¹ (Far.dt (F p)) (Far.dt (F p)) = 0 ∧
      bil m⁻¹ (Far.dy (F p)) (Far.dy (F p)) = 0 ∧
      sp (m⁻¹ *ᵥ Far.dt (F p)) = 0 := by
  rw [null_fields]
  simp only [c.dt, c.dy, eqn, bil_inv_pull _ hj, bil_neg_neg, c.dw, raise_pull _ hj]

lemma cross_eq (eqn : g p = pull m (jacmat F p)) (hj : (jacmat F p).det ≠ 0) :
    cross g F p = bil m⁻¹ (Far.dt (F p)) (Far.dy (F p)) := by
  rw [cross, eqn, c.dt, c.dy, bil_inv_pull _ hj, bil_neg_right, neg_neg]

lemma dn (eqn : g p = pull m (jacmat F p)) (hj : (jacmat F p).det ≠ 0)
    (hs : Sliced (g p)) :
    Far.DN m (F p) ↔ Null g F p ∧ 0 < cross g F p := by
  rw [c.null_iff eqn hj, c.cross_eq eqn hj]
  constructor
  · intro d
    refine ⟨⟨d.null_t, d.null_y, ?_⟩, d.pos⟩
    have h := congrArg sp d.single_eq
    rw [sp_smul] at h
    apply (smul_eq_zero_iff_right d.lapse_pos.ne').mp
    rw [← h]
    ext i; simp [sp]
  · rintro ⟨⟨ht, hy, hw⟩, hp⟩
    rw [eqn] at hs
    have l := (lorentz_pull_iff.mp hs.toLorentz).1
    refine ⟨l, c.ne, ht, hy, hp, ?_⟩
    rw [l.inv.bil_comm, bil] at hp
    let v := m⁻¹ *ᵥ Far.dt (F p)
    have hn : v ≠ 0 := by
      intro h; unfold v at h; rw [h, dotProduct_zero] at hp; exact lt_irrefl _ hp
    have hv : v = v 0 • Pi.single 0 1 := by
      ext i
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        simpa using! (congrFun hw i : v i.succ = 0)
    have a : bil m v v = 0 := (l.bil_raise _ _).trans ht
    rw [hv] at a hn
    have hv0 := (smul_ne_zero_iff.mp hn).1
    rwa [bil_smul_left, bil_smul_right, bil_single,
      mul_eq_zero_iff_left hv0, mul_eq_zero_iff_left hv0] at a

end Chart

/-- The bridge trace. -/
def Trace (b G : ℝ) (Z : V 3 → V 3) (F : V 4 → V 4) (z : V 3) :=
  ∀ᶠ x in 𝓝 z, F (tx b x) = tx G (Z x)

section
open scoped RealArith
variable (c : Chart 2 F (tx b z)) (e : Trace b G Z F z) (hz : DifferentiableAt ℝ Z z)
include c e hz

lemma lateral (v : V 3) : jacmat F (tx b z) *ᵥ tx 0 v = tx 0 (jacmat Z z *ᵥ v) := by
  have h (t : ℝ) (x : V 3) : DifferentiableAt ℝ (tx t) x :=
    (differentiableAt_const _).tx differentiableAt_id
  rw [← jacmat_tx_mulVec b z, Matrix.mulVec_mulVec, ← jacmat_comp c.diff (h b z),
    (show F ∘ tx b =ᶠ[𝓝 z] tx G ∘ Z from e).jacmat_eq,
    jacmat_comp (h _ _) hz, ← Matrix.mulVec_mulVec, jacmat_tx_mulVec]

lemma top_left (v : V 4) : (jacmat F (tx b z) *ᵥ v) 0 = jacmat F (tx b z) 0 0 * v 0 := by
  conv_lhs =>
    rw [show v = tx (v 0) 0 + tx 0 (sp v) by rw [← tx_add, add_zero, zero_add, tx_sp]]
  rw [tx_single_zero, Matrix.mulVec_add, lateral c e hz]
  simp [mul_comm]

lemma det (hZ : (jacmat Z z).det ≠ 0) (hj : jacmat F (tx b z) 0 0 ≠ 0) :
    (jacmat F (tx b z)).det ≠ 0 := by
  refine mulVec_injective_iff_det_ne.mp (mulVec_injective_iff.mpr fun v hv => ?_)
  have t : v 0 = 0 := (mul_eq_zero_iff_left hj).mp (by rw [← top_left c e hz, hv]; rfl)
  rw [← tx_sp v, t] at hv ⊢
  rw [lateral c e hz] at hv
  have ev := mulVec_injective_iff.mp (mulVec_injective_iff_det_ne.mpr hZ) (sp v) (congrArg sp hv)
  rw [ev, tx_zero_zero]

lemma orientation (hs : Sliced (g (tx b z))) (hn : Null g F (tx b z)) :
    Increasing g F (tx b z) ↔ jacmat F (tx b z) 0 0 < 0 ∧ 0 < cross g F (tx b z) := by
  let p₀ := tx b z
  let J := jacmat F p₀
  let T := grad (τ F) p₀
  let S := grad (σ F) p₀
  let m := g p₀
  let Y := Far.y (F p₀)
  let μ := Real.exp (Far.t (F p₀)) * J 0 0
  have balance (v : V 4) :
      bil m⁻¹ S v + Y * bil m⁻¹ T v = -μ * time m v := by
    unfold S T Y μ J m p₀
    rw [c.dt, c.dy, bil, bil, transpose_mulVec_dot, transpose_mulVec_dot,
      neg_dotProduct, Far.dy_dot c.ne, top_left c e hz, Far.y, time]
    ring
  have st : μ * time m T = cross g F p₀ := by
    have t := balance T
    rw [hn.t, hs.toLorentz.inv.bil_comm] at t
    unfold cross; rarith [t]
  have ss : μ * time m S = Y * cross g F p₀ := by
    have t := balance S
    rw [hn.y] at t
    unfold cross; rarith [t]
  have sign : μ < 0 ↔ J 0 0 < 0 := by
    conv_rhs => rw [← mul_lt_mul_iff_right₀ (Real.exp_pos (Far.t (F p₀))), mul_zero]
  constructor
  · rintro ⟨ht, hy⟩
    let v : V 4 := Pi.single 0 1
    have f (w) : bil (m)⁻¹ w v = time m w :=
      (hs.toLorentz.inv.bil_comm ..).trans (bil_single_left ..)
    have hv : time m v < 0 := (f v) ▸ hs.bil_neg_single
    have hμ : μ < 0 := by
      by_contra! hμ
      have n := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hμ) hv.le
      rw [← balance v, f, f] at n
      exact (add_neg hy (mul_neg_of_pos_of_neg c.y_pos ht)).not_ge n
    exact ⟨sign.mp hμ, st ▸ mul_pos_of_neg_of_neg hμ ht⟩
  · rintro ⟨hj, hc⟩
    have neg (w : ℝ) (hw : 0 < μ * w) : w < 0 := by
      by_contra! h; exact hw.not_ge (mul_nonpos_of_nonpos_of_nonneg (sign.mpr hj).le h)
    exact ⟨neg _ (st.symm ▸ hc), neg _ (ss.symm ▸ mul_pos c.y_pos hc)⟩

end
section
variable (c : Chart 2 F p) (hg : Reg 2 g p)
include c hg

omit c hg in
lemma grad_cont {f : V 4 → ℝ} (hf : ContDiffAt ℝ 2 f p) : ContinuousAt (grad f) p :=
  continuousAt_pi.mpr fun _ => (hf.continuousAt_fderiv (by decide)).clm_apply continuousAt_const

lemma cross_cont : ContinuousAt (cross g F) p :=
  ((hg.cd.continuousAt.matrix_inv hg.sliced.det_ne).bil (grad_cont c.tcd) (grad_cont c.ycd)).neg

lemma Increasing.ev (h : Increasing g F p) : ∀ᶠ x in 𝓝 p, Increasing g F x := by
  have t {f : V 4 → ℝ} (hf : ContDiffAt ℝ 2 f p) :
      ContinuousAt (fun x => time (g x) (grad f x)) p :=
    (continuous_apply _).continuousAt.comp
      ((hg.cd.continuousAt.matrix_inv hg.sliced.det_ne).matrix_mulVec (grad_cont hf))
  exact ((t c.tcd).eventually (gt_mem_nhds h.1)).and ((t c.ycd).eventually (gt_mem_nhds h.2))

end

structure Shoot (b G : ℝ) (g : Met) (Z : V 3 → V 3) (F : V 4 → V 4) (z : V 3) : Prop where
  chart : Chart 2 F (tx b z)
  trace : Trace b G Z F z
  null : ∀ᶠ p in 𝓝 (tx b z), Null g F p
  sign : Increasing g F (tx b z)

lemma direction_zero_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → ℝ} (h : time (g p) (grad f p) < 0) (A : V 4 →L[ℝ] E) :
    A (Eikonal.direction g f p) = 0 ↔ A ((g p)⁻¹ *ᵥ grad f p) = 0 := by
  simp only [Eikonal.direction, map_smul, smul_eq_zero_iff_right
    (inv_ne_zero (show ((g p)⁻¹ *ᵥ grad f p) 0 ≠ 0 from h.ne))]

lemma decode (F : V 4 → V 4) (p : V 4) :
    F p = tx (-σ F p / Real.exp (τ F p)) (W F p) := by
  simp only [σ, τ, W, Function.comp_apply, Pi.neg_apply, neg_neg, Far.y,
    mul_div_cancel_left₀ _ (Real.exp_ne_zero _), tx_sp]

namespace Shoot
variable (s : Shoot b G g Z F z) (hg : Reg 2 g (tx b z))
include s hg

lemma equations : Eikonal.Solution g (τ F) (tx b z) ∧ Eikonal.Solution g (σ F) (tx b z) := by
  have r : Bichar.Regular g (tx b z) := ⟨hg.cd, hg.ev⟩
  have h := s.null.and (s.sign.ev s.chart hg)
  exact ⟨⟨r, s.chart.tcd, h.mono fun _ hx => ⟨hx.1.t, hx.2.1⟩⟩,
    ⟨r, s.chart.ycd, h.mono fun _ hx => ⟨hx.1.y, hx.2.2⟩⟩⟩

lemma transport {f : V 4 → ℝ} (e : f =ᶠ[𝓝 (tx b z)] τ F) :
    ∀ᶠ p in 𝓝 (tx b z), DifferentiableAt ℝ (W F) p ∧
      fderiv ℝ (W F) p (Eikonal.direction g f p) = 0 := by
  filter_upwards [e.eventuallyEq_nhds, s.chart.ev (by decide), s.null,
    s.sign.ev s.chart hg] with p ep cp np ip
  refine ⟨cp.wcd.differentiableAt (by decide), ?_⟩
  change f =ᶠ[𝓝 p] τ F at ep
  rw [show Eikonal.direction g f p = Eikonal.direction g (τ F) p by
    have eg : grad f p = grad (τ F) p := by ext; rw [grad, grad, pd, pd, ep.fderiv_eq]
    simp only [Eikonal.direction, eg]]
  exact (direction_zero_iff ip.1 _).mpr np.transport

lemma unique [Eikonal.API] {F' : V 4 → V 4} (s' : Shoot b G g Z F' z) :
    F =ᶠ[𝓝 (tx b z)] F' := by
  have t : F ∘ tx b =ᶠ[𝓝 z] F' ∘ tx b :=
    (s.trace.and s'.trace).mono fun _ hx => hx.1.trans hx.2.symm
  obtain ⟨t₁, y₁⟩ := s.equations hg
  obtain ⟨t₂, y₂⟩ := s'.equations hg
  have et := Eikonal.API.unique t₁ t₂ (t.fun_comp Far.t)
  have ey := Eikonal.API.unique y₁ y₂ (t.fun_comp (-Far.y))
  have ew := Eikonal.API.unique_transport t₁ (s.transport hg (EventuallyEq.refl ..))
    (s'.transport hg et) (t.fun_comp sp)
  filter_upwards [et, ey, ew] with p t y w
  rw [decode F p, decode F' p, t, y, w]

end Shoot
/-! ## Local construction -/

def out (Z : V 3 → V 3) := L ∘ Z

def inc (G : ℝ) (Z : V 3 → V 3) (z : V 3) := -(Real.exp (out Z z) * G)

def aim (b G : ℝ) (g : Met) (Z : V 3 → V 3) (p : V 4) : V 4 :=
  let x := Eikonal.localFoot g b (out Z) p
  let y := Eikonal.localFoot g b (inc G Z) p
  tx (-inc G Z y / Real.exp (out Z x)) (Z x)

structure Seed (n : ℕ∞ω) (b G : ℝ) (g : Met) (Z : V 3 → V 3) (z : V 3) : Prop where
  gate : 0 < G
  reg : Reg n g (tx b z)
  cd : ContDiffAt ℝ n Z z
  ne : Z z ≠ 0
  jac : (jacmat Z z).det ≠ 0

namespace Seed

section
variable (s : Seed n b G g Z z)
include s

lemma lower {m : ℕ∞ω} (hm : m ≤ n) : Seed m b G g Z z :=
  ⟨s.gate, s.reg.of_le hm, s.cd.of_le hm, s.ne, s.jac⟩

lemma out_cd : ContDiffAt ℝ n (out Z) z := (L_cd s.ne).comp _ s.cd
lemma inc_cd : ContDiffAt ℝ n (inc G Z) z := (s.out_cd.exp.mul contDiffAt_const).neg
omit s in
lemma radial {x : V 3} (hx : x ≠ 0) : fderiv ℝ L x x = -1 := by
  have d : HasDerivAt (fun a : ℝ => a • x) x 1 := by
    simpa using! (hasDerivAt_id' (1:ℝ)).smul_const x
  apply (((L_cd (k := 1) hx).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
    1 d (one_smul ℝ x).symm).unique
  have t : HasDerivAt (fun a => L x - Real.log a) (-1) 1 := by
    simpa using (Real.hasDerivAt_log (x := 1) one_ne_zero).const_sub (L x)
  exact t.congr_of_eventuallyEq ((lt_mem_nhds zero_lt_one).mono fun _ ha => L_smul ha hx)

lemma nonzero (hn : n ≠ 0) : grad (out Z) z ≠ 0 ∧ grad (inc G Z) z ≠ 0 := by
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_det_ne.mpr s.jac (Z z)
  have t : fderiv ℝ (out Z) z v = -1 := by
    rw [out, fderiv_comp _ ((L_cd s.ne).differentiableAt hn) (s.cd.differentiableAt hn),
      ContinuousLinearMap.comp_apply, ← jacmat_mulVec, hv, radial s.ne]
  constructor
  · intro e; rw [← grad_pair, e, zero_dotProduct] at t; norm_num at t
  have d := s.out_cd.differentiableAt hn
  have ht : 0 < fderiv ℝ (inc G Z) z v := by
    unfold inc
    rw [fderiv_fun_neg, fderiv_mul_const d.exp, fderiv_exp d]
    simpa [t] using mul_pos s.gate (Real.exp_pos (out Z z))
  intro e; rw [← grad_pair, e, zero_dotProduct] at ht; exact ht.false

end

lemma aim_τ : τ (aim b G g Z) = out Z ∘ Eikonal.localFoot g b (out Z) := rfl
lemma aim_σ : σ (aim b G g Z) = inc G Z ∘ Eikonal.localFoot g b (inc G Z) := by
  ext p; change -Far.y _ = _
  rw [Far.y, show Far.t (aim b G g Z p) = _ from congrFun aim_τ p, aim, tx_zero,
    Function.comp_apply, mul_div_cancel₀ _ (Real.exp_ne_zero _), neg_neg]; rfl
lemma aim_W : W (aim b G g Z) = Z ∘ Eikonal.localFoot g b (out Z) := rfl

open Eikonal (Foot localFoot)

lemma aim_optical
    (ht : Foot g b (out Z) (localFoot g b (out Z)) p)
    (hy : Foot g b (inc G Z) (localFoot g b (inc G Z)) p)
    (hz : DifferentiableAt ℝ Z (localFoot g b (out Z) p)) :
    Null g (aim b G g Z) p ∧ Increasing g (aim b G g Z) p := by
  rw [null_fields, Increasing, aim_τ, aim_σ, aim_W]
  refine ⟨⟨ht.optical.1, hy.optical.1, (direction_zero_iff ht.optical.2 _).mp ?_⟩,
    ht.optical.2, hy.optical.2⟩
  rw [fderiv_comp _ hz (ht.cd.differentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply, ht.transport, map_zero]

variable [Eikonal.API]

lemma shoot (s : Seed (n+1) b G g Z z) (hn : 2 ≤ n) (hn' : n ≤ ∞) :
    Shoot b G g Z (aim b G g Z) z ∧ ContDiffAt ℝ n (aim b G g Z) (tx b z) := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  obtain ⟨tn, yn⟩ := s.nonzero (ne_of_gt (lt_of_lt_of_le zero_lt_one le_add_self))
  obtain ⟨te, tc, ft⟩ := Eikonal.API.localFoot_germ hn1 hn' s.out_cd tn s.reg.cd s.reg.ev
  obtain ⟨ye, yc, fy⟩ := Eikonal.API.localFoot_germ hn1 hn' s.inc_cd yn s.reg.cd s.reg.ev
  have s' := s.lower le_self_add
  have zc : ContDiffAt ℝ n Z (localFoot g b (out Z) (tx b z)) := by rw [te]; exact s'.cd
  have tr : Trace b G Z (aim b G g Z) z := by
    filter_upwards [(continuousAt_const.tx continuousAt_id).eventually (ft.and fy)] with x hx
    simp only [id_eq] at hx
    rw [aim, hx.1.trace rfl, hx.2.trace rfl, sp_tx, inc, neg_neg,
      mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
  have cd : ContDiffAt ℝ n (aim b G g Z) (tx b z) := by
    refine ((?_ : ContDiffAt ℝ n (inc G Z ∘ _) _).neg.div
      (?_ : ContDiffAt ℝ n (out Z ∘ _) _).exp (Real.exp_ne_zero _)).tx (zc.comp _ tc)
    · exact ContDiffAt.comp _ (by rw [ye]; exact s'.inc_cd) yc
    · exact ContDiffAt.comp _ (by rw [te]; exact s'.out_cd) tc
  have ev : ∀ᶠ p in 𝓝 (tx b z), Null g (aim b G g Z) p ∧ Increasing g (aim b G g Z) p := by
    filter_upwards [ft, fy, tc.continuousAt.eventually
      ((zc.of_le hn1).eventually (by decide))] with p ht hy hz
    exact aim_optical ht hy (hz.differentiableAt one_ne_zero)
  exact ⟨⟨⟨cd.of_le hn, by rw [tr.self_of_nhds]; exact s.gate,
    by rw [W, Function.comp_apply, tr.self_of_nhds]; exact s.ne⟩, tr,
    ev.mono fun _ hx => hx.1, ev.self_of_nhds.2⟩, cd⟩

lemma shoots (s : Seed 3 b G g Z z) : Shoot b G g Z (aim b G g Z) z :=
  (shoot (n := 2) s le_rfl (by decide)).1
lemma base (s : Seed 3 b G g Z z) :
    aim b G g Z (tx b z) = tx G (Z z) := s.shoots.trace.self_of_nhds

lemma facts (s : Seed 3 b G g Z z) :
    (jacmat (aim b G g Z) (tx b z)).det ≠ 0 ∧
      jacmat (aim b G g Z) (tx b z) 0 0 < 0 ∧
      0 < cross g (aim b G g Z) (tx b z) :=
  have h := s.shoots
  have d := s.cd.differentiableAt (by decide)
  have o := (orientation h.chart h.trace d s.reg.sliced h.null.self_of_nhds).mp h.sign
  ⟨det h.chart h.trace d s.jac o.1.ne, o⟩

end Seed

/-! ## Fitting an output metric -/

/-- Double-null gauge through a gate point. -/
structure Fits (b G : ℝ) (g : Met) (Z : V 3 → V 3) (h : Met) (z : V 3) : Prop where
  bridge : ∃ F, BridgeAt 2 b G Z g (Far.phys h) F z
  dn : ∀ᶠ q in 𝓝 (tx G (Z z)), Far.DN (h q) q

lemma smul_dn {m : Mat 4 4} (h : Far.DN m q) {r : ℝ} (hr : 0 < r) :
    Far.DN (r • m) q := by
  refine ⟨h.toLorentz.smul hr, h.sp_ne, ?_, ?_, ?_, ?_⟩
  · rw [Coord.inv_smul, smul_bil, h.null_t, mul_zero]
  · rw [Coord.inv_smul, smul_bil, h.null_y, mul_zero]
  · rw [Coord.inv_smul, smul_bil]; exact mul_pos (inv_pos.mpr hr) h.pos
  · rw [Matrix.smul_apply, h.null_Y, smul_zero]

lemma Chart.ev_det (c : Chart 2 F p) (hj : (jacmat F p).det ≠ 0) :
    ∀ᶠ x in 𝓝 p, (jacmat F x).det ≠ 0 :=
  ((c.cd.tendsCAt (l := pure ())).JM (r := 1)
    (by decide)).contDiffAt.continuousAt.matrix_det.eventually (eventually_ne_nhds hj)

lemma Fits.metric [Eikonal.API] (fit : Fits b G g Z h z) (s : Seed 3 b G g Z z) :
    g =ᶠ[𝓝 (tx b z)] Coord.pullback (aim b G g Z) (Far.phys h) := by
  obtain ⟨F, f⟩ := fit.bridge
  have c : Chart 2 F (tx b z) :=
    ⟨f.cd, by rw [f.gate.self_of_nhds]; exact s.gate,
      by rw [W, Function.comp_apply, f.gate.self_of_nhds]; exact s.ne⟩
  have tf := c.cd.continuousAt.tendsto
  rw [f.gate.self_of_nhds] at tf
  have ev : ∀ᶠ p in 𝓝 (tx b z), Null g F p ∧ 0 < cross g F p := by
    filter_upwards [c.ev (by decide), f.metric, tf.eventually fit.dn, s.reg.ev, c.ev_det f.jac]
      with p cp e d sp jp
    exact (cp.dn e jp sp).mp (smul_dn d (pow_pos (inv_pos.mpr cp.y_pos) _))
  have a := ev.self_of_nhds
  have sh : Shoot b G g Z F z := ⟨c, f.gate, ev.mono fun _ hx => hx.1,
    (orientation c f.gate (s.cd.differentiableAt (by decide)) s.reg.sliced a.1).mpr
      ⟨f.sign, a.2⟩⟩
  exact f.metric.trans (Coord.pullback_congr
    (sh.unique (s.reg.of_le (by decide)) s.shoots) _)

-- Recover h by an inverse.

def push (g : Met) (H : V 4 → V 4) (q : V 4) : Mat 4 4 :=
  Far.y q ^ 2 • Coord.pullback H g q

lemma phys_push {H : V 4 → V 4} (hy : 0 < Far.y q) :
    Far.phys (push g H) q = Coord.pullback H g q := by
  rw [Far.phys, push, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hy.ne')]

lemma pos_ev (hp : 0 < q 0) : ∀ᶠ x in 𝓝 q, 0 < Far.y x :=
  ((continuous_apply _).continuousAt.eventually (lt_mem_nhds hp)).mono fun _ => Far.y_pos.mpr

section
variable {m : ℕ} {f : V m → V m} {x : V m}

lemma invertible (hj : (jacmat f x).det ≠ 0) : (fderiv ℝ f x).IsInvertible := by
  have hb : Function.Bijective (fderiv ℝ f x) := by
    rw [← show _ = ⇑(fderiv ℝ f x) from funext (jacmat_mulVec f x)]
    exact ⟨mulVec_injective_iff_det_ne.mpr hj, mulVec_surjective_iff_det_ne.mpr hj⟩
  exact ⟨(LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hb).toContinuousLinearEquiv, rfl⟩

structure Germ (n : ℕ∞ω) (f : V m → V m) (x : V m) : Prop where
  cd : ContDiffAt ℝ n f x
  det : (jacmat f x).det ≠ 0
  one : 1 ≤ n

namespace Germ
variable (r : Germ n f x)
include r

lemma inv : ∃ h : V m → V m, h ∘ f =ᶠ[𝓝 x] id := by
  obtain ⟨_, h, _, _, e, _⟩ :=
    (r.cd.tendsCAt (l := pure ())).exists_inverse r.one (invertible r.det)
  exact ⟨h, e⟩

lemma map : Filter.map f (𝓝 x) = 𝓝 (f x) := by
  have e := (r.cd.tendsCAt (l := pure ())).map_eq r.one (invertible r.det)
  rw [pure_prod, pure_prod] at e
  have t := congrArg (Filter.map Prod.snd) e
  rw [map_map, map_map, map_map] at t
  exact t.trans map_id

lemma diff : DifferentiableAt ℝ f x :=
  r.cd.differentiableAt ((lt_of_lt_of_le zero_lt_one r.one).ne')

lemma ev (hn : n ≠ ∞) : ∀ᶠ y in 𝓝 x, Germ n f y := by
  have t := (r.cd.jacmat (r := 0) (by simpa using r.one)).continuousAt.matrix_det
  filter_upwards [r.cd.eventually hn, t.eventually (eventually_ne_nhds r.det)] with y cd det
  exact ⟨cd, det, r.one⟩

lemma symm {h : V m → V m} (e : h ∘ f =ᶠ[𝓝 x] id) : Germ n h (f x) := by
  have cd := ((r.cd.tendsCAt (l := pure ())).inverse r.one (invertible r.det)
    (g := fun _ => h) (by rw [pure_prod]; exact e) e).contDiffAt
  refine ⟨cd, ?_, r.one⟩
  have j := e.jacmat_eq
  rw [jacmat_comp (cd.differentiableAt ((lt_of_lt_of_le zero_lt_one r.one).ne')) r.diff,
    jacmat_id] at j
  exact left_ne_zero_of_mul (by rw [← Matrix.det_mul, j, Matrix.det_one]; exact one_ne_zero
    : _ * (jacmat f x).det ≠ 0)

lemma inj : ∃ S ∈ 𝓝 x, InjOn f S := by
  obtain ⟨h, e⟩ := r.inv
  exact ⟨_, e, (show LeftInvOn h f {y | h (f y) = y} from fun _ hy => hy).injOn⟩

end Germ
end

lemma Germ.push_pull {H : V 4 → V 4} (r : Germ 2 F p)
    (e : H ∘ F =ᶠ[𝓝 p] id) (hp : 0 < F p 0) :
    push g H =ᶠ[𝓝 (F p)] h ↔ g =ᶠ[𝓝 p] Coord.pullback F (Far.phys h) := by
  rw [← r.map]
  refine eventually_map.trans (eventually_congr ?_)
  filter_upwards [r.ev (by decide), e.eventuallyEq_nhds,
    r.cd.continuousAt.eventually (pos_ev hp)] with x rx ex hy
  have gg : g x = pull (Far.phys (push g H) (F x)) (jacmat F x) := by
    rw [phys_push hy, show pull _ _ = Coord.pullback (H ∘ F) g x from
      (Coord.pullback_comp (rx.symm ex).diff rx.diff _).symm,
      (Coord.pullback_congr ex _).eq_of_nhds, Coord.pullback_id]
  rw [Coord.pullback, gg]
  have hinj : Function.Injective (fun m => pull m (jacmat F x)) := by
    intro a b eab
    dsimp only at eab
    rw [← pull_pull_inv a rx.det, eab, pull_pull_inv b rx.det]
  rw [hinj.eq_iff, Far.phys, Far.phys, smul_right_inj (pow_pos (inv_pos.mpr hy) 2).ne']

lemma Seed.germ [Eikonal.API] (s : Seed 3 b G g Z z) :
    Germ 2 (aim b G g Z) (tx b z) :=
  ⟨s.shoots.chart.cd, s.facts.1, by decide⟩
lemma Fits.recover [Eikonal.API] (fit : Fits b G g Z h z) (s : Seed 3 b G g Z z)
    {H : V 4 → V 4} (e : H ∘ aim b G g Z =ᶠ[𝓝 (tx b z)] id) :
    push g H =ᶠ[𝓝 (tx G (Z z))] h := by
  rw [← s.base]
  exact (s.germ.push_pull e s.shoots.chart.pos).mpr (fit.metric s)

lemma Seed.dn [Eikonal.API] (s : Seed 3 b G g Z z)
    (e : g =ᶠ[𝓝 (tx b z)] Coord.pullback (aim b G g Z) (Far.phys h)) :
    ∀ᶠ q in 𝓝 (tx G (Z z)), Far.DN (h q) q := by
  rw [← s.base, ← s.germ.map, eventually_map]
  have t := cross_cont s.shoots.chart (s.reg.of_le (by decide))
  filter_upwards [s.germ.ev (by decide), s.shoots.chart.ev (by decide), s.reg.ev, e,
    s.shoots.null, t.eventually (lt_mem_nhds s.facts.2.2)] with p r c sp ep n pos
  have d := (c.dn ep r.det sp).mpr ⟨n, pos⟩
  have hp := pow_pos (inv_pos.mpr c.y_pos) 2
  have d' := smul_dn d (inv_pos.mpr hp)
  rwa [Far.phys, inv_smul_smul₀ hp.ne'] at d'

lemma Seed.output [Eikonal.API] [CurvatureAPI]
    (s : Seed ((k:ℕ∞ω)+1+1) b G g Z z) (hk : 2 ≤ k)
    (hv : ∀ᶠ p in 𝓝 (tx b z), Coord.ricci g p = 0)
    {H : V 4 → V 4} (e : H ∘ aim b G g Z =ᶠ[𝓝 (tx b z)] id) :
    BridgeAt k b G Z g (Far.phys (push g H)) (aim b G g Z) z ∧
      Far.StripVac k (push g H) (tx G (Z z)) := by
  have h2 : 2 ≤ (k:ℕ∞ω) := by exact_mod_cast hk
  have h3 : 3 ≤ (k:ℕ∞ω)+1 := by
    convert add_le_add_left h2 1 using 1
    norm_num
  have fin : (k:ℕ∞ω)+1 < ∞ := WithTop.coe_lt_coe.mpr (by simp)
  have s' := s.lower (h3.trans le_self_add)
  have cd := (s.shoot (h2.trans le_self_add) fin.le).2
  have met := (s'.germ.push_pull (g := g) e s'.shoots.chart.pos).mp (EventuallyEq.refl ..)
  have r : Germ ((k:ℕ∞ω)+1) (aim b G g Z) (tx b z) :=
    ⟨cd, s'.facts.1, le_add_self⟩
  refine ⟨⟨cd.of_le le_self_add, s'.facts.1, s'.facts.2.1, s'.shoots.trace, met⟩,
    ?_, s'.dn met, ?_⟩
  · rw [← s'.base]
    apply ((Far.contDiffAt_y s'.shoots.chart.ne).pow 2).smul
    apply Coord.contDiffAt_pullback _ (r.symm e).cd
    rw [show H _ = _ from e.eq_of_nhds]
    exact s.reg.cd.of_le (le_self_add.trans le_self_add)
  · rw [← s'.base, ← r.map, eventually_map]
    filter_upwards [r.ev fin.ne, e.eventuallyEq_nhds, s'.shoots.chart.ev (by decide),
      s'.reg.ev3, hv] with p rp ep cp gp vp
    have eq : H (aim b G g Z p) = p := ep.self_of_nhds
    have metric : Coord.IsMetricAt 2 g (H (aim b G g Z p)) := by
      rw [eq]; exact gp.metric.of_le (by decide)
    have rh := rp.symm ep
    rw [Coord.ricci_congr ((pos_ev cp.pos).mono fun _ => phys_push),
      metric.ricci_pullback (rh.cd.of_le h3) rh.det, Coord.pullback, eq, vp, zero_pull]

/-! ## A transition through the whole gate

A variable-size neighborhood suffices. Select an inverse locally
using a continuous guess on the target (based on the marking).
-/

def window (F H : V 4 → V 4) : Set (V 4) :=
  {p | Germ 2 F p ∧ H ∘ F =ᶠ[𝓝 p] id}

lemma window_open (F H : V 4 → V 4) : IsOpen (window F H) :=
  isOpen_iff_mem_nhds.mpr fun _ hp => (hp.1.ev (by decide)).and hp.2.eventuallyEq_nhds

lemma window_map {H : V 4 → V 4} (hp : p ∈ window F H) : F p ∈ window H F := by
  refine ⟨hp.1.symm hp.2, ?_⟩
  rw [← hp.1.map]
  exact eventually_map.mpr (hp.2.mono fun _ e => congrArg F e)

def transition (F H : V 4 → V 4) : OpenPartialHomeomorph (V 4) (V 4) where
  toFun := F
  invFun := H
  source := window F H
  target := window H F
  open_source := window_open ..
  open_target := window_open ..
  map_source' _ := window_map
  map_target' _ := window_map
  left_inv' _ h := h.2.eq_of_nhds
  right_inv' _ h := h.2.eq_of_nhds
  continuousOn_toFun _ h := h.1.cd.continuousAt.continuousWithinAt
  continuousOn_invFun _ h := h.1.cd.continuousAt.continuousWithinAt

def nearest (F guess : V 4 → V 4) (q : V 4) : V 4 :=
  Classical.epsilon fun p => F p = q ∧ ∀ x, F x = q → dist p (guess q) ≤ dist x (guess q)

lemma Germ.near {guess : V 4 → V 4} (r : Germ n F p)
    (h : Tendsto guess (𝓝 (F p)) (𝓝 p)) : nearest F guess ∘ F =ᶠ[𝓝 p] id := by
  obtain ⟨S, hS, inj⟩ := r.inj
  obtain ⟨ε, hε, sub⟩ := Metric.mem_nhds_iff.mp hS
  have t := h.comp r.cd.continuousAt.tendsto
  filter_upwards [hS, t.eventually (Metric.ball_mem_nhds p (half_pos hε)),
    (tendsto_id.dist t).eventually (gt_mem_nhds (show dist p p < ε/2 from
      (dist_self p).trans_lt (half_pos hε)))] with x hx hg hd
  let g := guess (F x)
  have eq (y) (e : F y = F x) (d : dist y g ≤ dist x g) : y = x :=
    inj (sub ((dist_triangle y g p).trans_lt
      (add_lt_add (d.trans_lt hd) (Metric.mem_ball.mp hg) |>.trans_eq (add_halves ε)))) hx e
  obtain ⟨e, hmin⟩ := Classical.epsilon_spec
    (show ∃ y, F y = F x ∧ ∀ z, F z = F x → dist y g ≤ dist z g from
      ⟨x, rfl, fun z ez => le_of_not_gt fun dz => dz.ne (congrArg (dist · g) (eq z ez dz.le))⟩)
  exact eq _ e (hmin _ rfl)

lemma germ_guess {S : Set (V 3)} (hS : S ∈ 𝓝 z) (hr : Germ n Z z) (hi : InjOn Z S) :
    Tendsto (fun q => tx b (Function.invFunOn Z S (sp q))) (𝓝 (tx G (Z z))) (𝓝 (tx b z)) := by
  have t : Tendsto (Function.invFunOn Z S) (𝓝 (Z z)) (𝓝 z) := by
    rw [← hr.map, tendsto_map'_iff]
    exact tendsto_id.congr' (eventually_of_mem hS fun _ hx => (hi.leftInvOn_invFunOn hx).symm)
  exact (continuousAt_const.tx continuousAt_id).tendsto.comp (t.comp (continuous_sp.tendsto _))

theorem collar [Eikonal.API] [CurvatureAPI]
    {S : Set (V 3)} (hS : IsOpen S) (hi : InjOn Z S)
    (hk : 2 ≤ k)
    (hs : ∀ z ∈ S, Seed ((k:ℕ∞ω)+1+1) b G g Z z)
    (hv : ∀ z ∈ S, ∀ᶠ p in 𝓝 (tx b z), Coord.ricci g p = 0) :
    ∃ h : Met, ∃ F : OpenPartialHomeomorph (V 4) (V 4), ∀ z ∈ S,
      tx b z ∈ F.source ∧ BridgeAt k b G Z g (Far.phys h) F z ∧
        Far.StripVac k h (tx G (Z z)) := by
  let F := aim b G g Z
  let H := nearest F (fun q => tx b (Function.invFunOn Z S (sp q)))
  refine ⟨push g H, transition F H, fun z hz => ?_⟩
  have h2 : 2 ≤ (k:ℕ∞ω) := by exact_mod_cast hk
  have s : Seed 3 b G g Z z := (hs z hz).lower ((add_le_add_left h2 1).trans le_self_add)
  have e : H ∘ F =ᶠ[𝓝 (tx b z)] id := by
    apply s.germ.near
    rw [s.base]
    exact germ_guess (hS.mem_nhds hz) ⟨s.cd, s.jac, by decide⟩ hi
  exact ⟨⟨s.germ, e⟩, (hs z hz).output hk (hv z hz) e⟩

/-! ## Change of scale -/

def cloth (R : ℝ) (h : Met) : Met := Coord.pullback (Static.dil R) h

def relabel (R : ℝ) (Z : V 3 → V 3) (z : V 3) : V 3 :=
  R⁻¹ • Z (R • z)

variable {R : ℝ}

lemma cloth_apply (R : ℝ) (h : Met) (q : V 4) :
    cloth R h q = pull (h (Static.dil R q)) (D R) := by
  rw [cloth, Coord.pullback, jac_dil]

lemma y_dil (hR : 0 < R) (hq : sp q ≠ 0) :
    Far.y (Static.dil R q) = Far.y q / R := by
  rw [Far.y, t_eq_L, Static.sp_dil, L_smul hR hq, Real.exp_sub, Real.exp_log hR,
    Static.dil_zero, div_mul_eq_mul_div]; rfl

lemma phys_cloth (hR : 0 < R) (hq : sp q ≠ 0) :
    Far.phys (cloth R h) q = scale R (Far.phys h) q := by
  rw [Far.phys, cloth_apply, scale_apply, Far.phys, smul_pull, y_dil hR hq,
    inv_div, div_eq_mul_inv, mul_pow, mul_smul, inv_smul_smul₀ (pow_ne_zero _ hR.ne')]

lemma dt_dil (hR : 0 < R) (hq : sp q ≠ 0) :
    Far.dt q = (D R)ᵀ *ᵥ Far.dt (Static.dil R q) := by
  apply cov_ext; intro v
  rw [transpose_mulVec_dot, D_mul, Far.dt_dot hq, Far.dt_dot,
    Static.sp_dil, Static.sp_dil, smul_dotProduct, dotProduct_smul,
    rad_smul, abs_of_pos hR, mul_pow]
  · rw [smul_smul, ← pow_two, smul_eq_mul, ← mul_neg,
      mul_div_mul_left _ _ (pow_ne_zero 2 hR.ne')]
  · rw [Static.sp_dil]; exact smul_ne_zero hR.ne' hq

lemma dy_dil (hR : 0 < R) (hq : sp q ≠ 0) :
    Far.dy q = R • ((D R)ᵀ *ᵥ Far.dy (Static.dil R q)) := by
  apply cov_ext; intro v
  rw [Far.dy_dot hq, smul_dotProduct, smul_eq_mul, transpose_mulVec_dot, D_mul, Far.dy_dot,
    dt_dil hR hq, transpose_mulVec_dot, D_mul,
    t_eq_L q, t_eq_L, Static.sp_dil, L_smul hR hq, Real.exp_sub, Real.exp_log hR,
    Static.dil_zero, Static.dil_zero, ← mul_assoc R, mul_div_cancel₀ _ hR.ne']
  rw [Static.sp_dil]; exact smul_ne_zero hR.ne' hq

lemma dn_cloth (hR : 0 < R) (d : Far.DN (h (Static.dil R q)) (Static.dil R q)) :
    Far.DN (cloth R h q) q := by
  have hz := d.sp_ne
  rw [Static.sp_dil, smul_ne_zero_iff] at hz
  rw [cloth_apply]
  refine ⟨lorentz_pull_iff.mpr ⟨d.toLorentz, D_det hR⟩, hz.2, ?_, ?_, ?_, ?_⟩
  · rw [dt_dil hR hz.2, bil_inv_pull _ (D_det hR), d.null_t]
  · rw [dy_dil hR hz.2, bil_smul_left, bil_smul_right, bil_inv_pull _ (D_det hR), d.null_y]
    simp
  · rw [dt_dil hR hz.2, dy_dil hR hz.2, bil_smul_right, bil_inv_pull _ (D_det hR)]
    exact mul_pos hR d.pos
  · rw [pull_D, d.null_Y]; simp

def adapt (R : ℝ) (F : V 4 → V 4) : V 4 → V 4 :=
  Static.dil R⁻¹ ∘ F ∘ Static.dil R

lemma adapted (hR : 0 < R) (F : V 4 → V 4) (p : V 4) :
    Static.dil R (adapt R F p) = F (Static.dil R p) := dil_inv hR _

lemma adapt_jac (hR : 0 < R) (hf : DifferentiableAt ℝ F (Static.dil R p)) :
    D R * jacmat (adapt R F) p = jacmat F (Static.dil R p) * D R := by
  have d : DifferentiableAt ℝ (adapt R F) p :=
    (dil_diff _ _).comp _ (hf.comp _ (dil_diff _ _))
  simpa only [show Static.dil R ∘ adapt R F = F ∘ Static.dil R from funext (adapted hR F),
    jacmat_comp hf (dil_diff _ _), jac_dil] using (jacmat_comp (dil_diff R _) d).symm

lemma pull_adapt (hR : 0 < R) (hf : DifferentiableAt ℝ F (Static.dil R p)) (h : Met) :
    scale R (Coord.pullback F h) p = Coord.pullback (adapt R F) (scale R h) p := by
  rw [scale_apply, Coord.pullback, ← pull_mul, Coord.pullback, scale_apply, adapted hR,
    smul_pull, ← pull_mul, adapt_jac hR hf]

lemma relabel_dil (hR : 0 < R) :
    Static.dil R (tx G (relabel R Z z)) = tx G (Z (R • z)) := by
  rw [Static.dil_tx, relabel, smul_inv_smul₀ hR.ne']

lemma Fits.scale (hR : 0 < R) (fit : Fits b G g Z h (R • z)) :
    Fits b G (scale R g) (relabel R Z) (cloth R h) z := by
  obtain ⟨F, f⟩ := fit.bridge
  have ed : ∀ᶠ q in 𝓝 (tx G (relabel R Z z)), Far.DN (cloth R h q) q := by
    have t := (dil_diff R (tx G (relabel R Z z))).continuousAt.tendsto
    rw [relabel_dil hR] at t
    exact (t.eventually fit.dn).mono fun _ => dn_cloth hR
  have d : ContDiffAt ℝ 2 F (Static.dil R (tx b z)) := by rw [Static.dil_tx]; exact f.cd
  have cd : ContDiffAt ℝ 2 (adapt R F) (tx b z) :=
    (dil_cd _).contDiffAt.comp _ (d.comp _ (dil_cd _).contDiffAt)
  have j := adapt_jac hR (d.differentiableAt (by decide))
  rw [Static.dil_tx] at j
  have t : Trace b G (relabel R Z) (adapt R F) z := by
    have tr : Tendsto (fun x => R • x) (𝓝 z) (𝓝 (R • z)) := tendsto_const_nhds.smul tendsto_id
    filter_upwards [tr.eventually f.gate] with x hx
    simp only [adapt, Function.comp_apply, Static.dil_tx, hx, relabel]
  refine ⟨⟨_, cd, ?_, ?_, t, ?_⟩, ed⟩
  · apply right_ne_zero_of_mul (a := (D R).det)
    rw [← Matrix.det_mul, j, Matrix.det_mul]
    exact mul_ne_zero f.jac (D_det hR)
  · have e := congrArg (fun m => m 0 0) j
    simp [D, axis] at e
    rw [e]; exact f.sign
  · have d₁ := (dil_diff R (tx b z)).continuousAt
    have d₂ := cd.continuousAt.tendsto
    rw [t.self_of_nhds] at d₂
    filter_upwards [d₁.eventually (d.eventually (by decide)),
      d₁.eventually (show _ from Static.dil_tx .. ▸ f.metric), d₂.eventually ed] with p dp ep dn
    rw [scale_eq ep, pull_adapt hR (dp.differentiableAt (by decide)), Coord.pullback,
      Coord.pullback, phys_cloth hR dn.sp_ne]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Gate
