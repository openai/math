module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RDevelopment
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The round marking from development

* `Developed.config`: the vertex marking gives the full intrinsic round table.
* `Traced`: also allow an arbitrary given marking (for uniqueness).
  The table has a simple form in the parallel tractor frame. Along each
  generator the marked frame in this trivialization grows at worst
  quadratically; this controls the dual transverse vector and lets
  us take early limits of mixed curvature (hence use transport).
* `align`: two such tables with equal shear (even just germ at the vertex)
  always match in these trivializations by a **constant** orthogonal
  transformation. Indeed, the moving frame comparison is constant
  along generators by the generator equation; hence so are its angular
  derivatives. The angular equation then forces these derivatives
  to tend to zero as the spheres shrink to the vertex.
* `Developed.map_standard`: in the vertex marking the entire marked
  frame in the parallel trivialization is universal, given by elementary
  polynomials from flat spacetime. For the last null slots one uses
  both the trace condition and transport (`FrameRows.rigid`).
  Thus, even when the shear doesn't vanish for the genuine solution,
  we may use this same frame for the flat comparison solution,
  which has shear zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

open Cartan _root_.Filter _root_.Set News G
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {A : Conn} {I : V 4 → V 6} {P : V 4 → Mat 6 6} {x p : V 4}

/-! ### Round marking -/

def last (g : V 4 → Mat 4 4) (z : V 4 → V 4) (w : V 4 → ℝ) (p : V 4) :=
  let G := w p ^ 2 • g (z p)
  lastSlot G (pd 0 z p) (fun i => da i z p) (G *ᵥ pd 0 z p)

lemma round_last [GAPI] {g Ω z w}
    (wp : 0 < w p)
    (cw : ContDiffAt ℝ ∞ w p)
    (cz : ContDiffAt ℝ ∞ z p)
    (cg : ContDiffAt ℝ ∞ g (z p))
    (hn : fderiv ℝ Ω (z p) ≠ 0)
    (sc : Screen p (w p ^ 2 • g (z p)) (pd 0 z p) (fun i => da i z p))
    (gradient : ∀ x, fderiv ℝ Ω (z p) x = w p * bil (g (z p)) (pd 0 z p) x) :
    RoundAt g Ω z w (last g z w) p := by
  let G q := w q ^ 2 • g (z q)
  let seed q := G q *ᵥ pd 0 z q
  have nz : bil (G p) (seed p) (pd 0 z p) ≠ 0 := by
    intro e
    have e' : (w p ^ 2 • g (z p)) *ᵥ pd 0 z p = 0 := dotProduct_self_eq_zero.mp e
    apply hn
    ext v
    apply (mul_eq_zero.mp ?_).resolve_left wp.ne'
    rw [gradient, ← mul_assoc, ← sq, ← smul_bil, bil_comm sc.symm, bil, e', dotProduct_zero]
  have v : LastSlot (G p) (pd 0 z p) (fun i => da i z p) (last g z w p) := GAPI.lastSlot_valid sc _ nz
  refine ⟨wp, cw, ?_, fun i j => by rw [← smul_bil, sc.ee], gradient, ?_, ?_, by rw [← smul_bil]; exact v.vl⟩
  · have cG : ContDiffAt ℝ ∞ G p := (cw.pow 2).smul (cg.comp p cz)
    have cl : ContDiffAt ℝ ∞ (pd 0 z) p := cz.pd _ (by decide)
    have ce i := cd_da (m := ∞) cz (by decide) i
    have cseed : ContDiffAt ℝ ∞ seed p := cG.matrix_mulVec cl
    have ct := ((cG.bil cseed cl).inv nz).smul cseed
    have cu := ct.sub (ContDiffAt.sum (s := Finset.univ)
      (fun i _ => (cG.bil ct (ce i)).smul (ce i)))
    exact cu.sub (((cG.bil cu cu).div_const 2).smul cl)
  · apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 wp.ne')
    rw [← smul_bil]; exact v.vv
  · intro i
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 wp.ne')
    rw [← smul_bil]; exact v.ve _

lemma ea_dot (hp : p ∈ cyl) (i j) : sp (ea i p) ⬝ᵥ sp (ea j p) = q p i j := by
  rw [← q_mul hp i j]
  refine Finset.sum_congr rfl (fun k _ => ?_); rw [q_symm p i k]
  simp only [sp, ea_succ]

namespace Vertex

def transverse (A : Conn) (P : V 4 → Mat 6 6) := last (toMetric A) (param P) (weight P)
def frame (A : Conn) (P : V 4 → Mat 6 6) :=
  canonical A (param P) (weight P) (transverse A P)
def shear (A : Conn) (P : V 4 → Mat 6 6) := frameShear (frame A P) A (param P)

end Vertex
namespace Developed
open Vertex

variable (d : Developed A I P) (len : Long P)
include d

lemma mark_of_round [GeometryAPI] {z w v}
    (cz : ContDiffAt ℝ ∞ z p) (hz : z p ∈ scri)
    (r : RoundAt (toMetric A) (omegaOf I) z w v p) :
    MarkAt A (toMetric A) (omegaOf I) I z w v p :=
  ⟨r, d.reg hz, cz, d.cdI hz, differentiableAt_pi.mp (d.diffI hz) 0,
    ⟨rfl, rfl, d.scale hz⟩, d.zero hz, by rw [pair_X_right]; exact d.zero hz,
    (d.vacuum hz).parallel, d.K_eq hz, d.F_shape hz⟩

include len

lemma param_da (hp : p ∈ cyl) i :
    Tangent (param P p) (da i (param P) p) (sp (ea i p)) := by
  simpa using tangent_da hp ((d.cd_param len hp).differentiableAt (by simp))
    differentiableAt_id (fun _ h _ => d.param_along len h) i

lemma mark [GAPI] [GeometryAPI] (hp : p ∈ cyl) :
    MarkAt A (toMetric A) (omegaOf I) I (param P) (weight P) (transverse A P) p := by
  obtain ⟨hz, hn, _⟩ := d.param_along len hp
  have c := d.cd_param len hp
  have df := c.differentiableAt (by simp)
  have l : Tangent (param P p) (pd 0 (param P) p) 0 := by
    have h := hasDerivAt_tx_left (t := p 0) (x := sp p) (f := param P) (by rwa [tx_sp])
    rw [tx_sp] at h
    refine ⟨_, _, _, by rw [tx_sp], h, hasDerivAt_const _ (sp p), .of_forall fun t => ?_⟩
    simpa using d.param_along len (p := tx t (sp p)) (tx_mem_cyl.mpr hp)
  have a := d.param_da len hp
  apply d.mark_of_round c hz
  apply round_last (w := weight P) (p := p) (d.markWeight_pos hz hn)
    ((d.cd_markWeight hz hn).comp p c) c (cd_metric (d.reg hz).cd) (d.simple hz hn)
  · refine ⟨hp, (isSymm_metric _).smul _, ?_, ?_, ?_, da_tangent _ hp⟩
    · rw [smul_bil, weight, d.metric_tangent l l, dotProduct_zero]
    · intro i
      rw [smul_bil, weight, d.metric_tangent l (a i), zero_dotProduct]
    · intro i j
      rw [smul_bil, weight, d.metric_tangent (a i) (a j), ea_dot hp]
  · intro v
    have du := (d.cd_markTime hz hn).differentiableAt (by simp)
    rw [weight, d.gradient l, ← pd_comp du df, pd0_congr (f := markTime P ∘ param P) hp
      (eventually_mem_nhdsWithin.mono fun _ h => d.mark_param len h)
      (du.comp p df) (differentiableAt_apply 0 p), pd_proj, ite_eq_left rfl, one_mul]

lemma config [GAPI] [GeometryAPI] (hp : p ∈ cyl) :
    ConfigAt (frame A P) A (param P) (weight P) (transverse A P) (shear A P) p ∧
    (frame A P).L p = I (param P p) :=
  GAPI.canonical_config hp (eventually_mem_nhdsWithin.mono fun _ h => d.mark len h)

end Developed

/-! ### Frame rows in varying gauges -/

namespace FrameRows

variable {T U : SkyFrame} {H : V 4 → Mat 6 6} {σ : News}
variable {a b : Mat 6 6} {c d : Fin 3 → Mat 6 6}

lemma da_mulVec {Y : V 4 → V 6} (dh : DifferentiableAt ℝ H p) (dy : DifferentiableAt ℝ Y p)
    (i : Fin 3) :
    da i (fun p => H p *ᵥ Y p) p = da i H p *ᵥ Y p + H p *ᵥ da i Y p :=
  isBoundedBilinearMap_matrix_mulVec.fderiv_comp_apply dh dy _

lemma push (hp : p ∈ cyl) (dh : DifferentiableAt ℝ H p)
    (st : SmoothAt T p) (su : SmoothAt U p)
    (m : ∀ᶠ q in 𝓝[cyl] p, FrameMapAt T U (H q) q)
    (rt : RowsAt T a c σ p)
    (hl : pd 0 H p + b * H p = H p * a)
    (he : ∀ i, da i H p + d i * H p = H p * c i) :
    RowsAt U b d σ p := by
  have h {Y Z : V 4 → V 6} (cy : ContDiffAt ℝ ∞ Y p) (cz : ContDiffAt ℝ ∞ Z p)
      (m : (fun q => H q *ᵥ Y q)=ᶠ[𝓝[cyl] p] Z) :
      pd 0 Z p + b *ᵥ Z p = H p *ᵥ (pd 0 Y p + a *ᵥ Y p) ∧

      ∀ i, da i Z p + d i *ᵥ Z p = H p *ᵥ (da i Y p + c i *ᵥ Y p) := by
    have dy := cy.differentiableAt (by simp)
    have dz := cz.differentiableAt (by simp)
    constructor
    · rw [← pd0_congr hp m (dh.matrix_mulVec dy) dz, pd_matrix_mulVec dh dy,
        ← m.eq_of_nhdsWithin hp, Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        ← hl, Matrix.add_mulVec]
      abel
    · intro i
      rw [← da_congr hp m (dh.matrix_mulVec dy) dz, da_mulVec dh dy,
        ← m.eq_of_nhdsWithin hp, Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        ← he, Matrix.add_mulVec]
      abel
  have x := h st.cdξ su.cdξ (m.mono fun _ k => k.ξ)
  have l := h st.cdL su.cdL (m.mono fun _ k => k.L)
  have e i := h (st.cdE i) (su.cdE i) (m.mono fun _ k => k.E i)
  have y := h st.cdY su.cdY (m.mono fun _ k => k.Y)
  have n := h st.cdN su.cdN (m.mono fun _ k => k.N)
  have k := m.self_of_nhdsWithin hp
  constructor <;> intros <;>
    simp only [x, l, e, y, n, rt.lξ, rt.lL, rt.lE, rt.lY, rt.lN, rt.eξ, rt.eL, rt.eE, rt.eY, rt.eN,
      Matrix.mulVec_zero, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_sum, k.ξ, k.L, k.E, k.Y]

lemma compare [GAPI] (hp : p ∈ cyl) (dh : DifferentiableAt ℝ H p) (hn : (H p).det ≠ 0)
    (st : SmoothAt T p) (su : SmoothAt U p)
    (m : ∀ᶠ q in 𝓝[cyl] p, FrameMapAt T U (H q) q)
    (rt : RowsAt T a c σ p) (ru : RowsAt U b d σ p) (bu : BasisAt U p)
    (ha : ∀ᶠ q in 𝓝[cyl] p, AngularAt σ q) :
    pd 0 H p + b * H p = H p * a ∧ ∀ i, da i H p + d i * H p = H p * c i := by
  have e (v y : Mat 6 6) : v + (H p * y - v) * (H p)⁻¹ * H p = H p * y := by
    rw [mul_assoc, mat_inv_mul hn, mul_one, add_sub_cancel]
  have z := push hp dh st su m rt (e _ _) (d := fun i => (H p * c i - da i H p) * (H p)⁻¹) (fun _ => e _ _)
  obtain ⟨kb, kd⟩ := (GAPI.rows_iff bu z ha ha _ _).mp ru
  rw [kb]
  exact ⟨e .., fun i => by rw [kd, add_sub_cancel_right]; exact e ..⟩

def map (T : SkyFrame) (H : V 4 → Mat 6 6) : SkyFrame :=
  ⟨fun p => H p *ᵥ T.ξ p, fun p => H p *ᵥ T.L p, fun i p => H p *ᵥ T.E i p,
   fun p => H p *ᵥ T.Y p, fun p => H p *ᵥ T.N p⟩

lemma smooth_map (h : SmoothAt T p) (c : ContDiffAt ℝ ∞ H p) : SmoothAt (map T H) p :=

  ⟨c.matrix_mulVec h.cdξ, c.matrix_mulVec h.cdL, fun i => c.matrix_mulVec (h.cdE i),
    c.matrix_mulVec h.cdY, c.matrix_mulVec h.cdN⟩

lemma frameMap : FrameMapAt T (map T H) (H p) p := ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩

lemma basis_map (h : BasisAt T p) (g : IsOrtho (H p)) : BasisAt (map T H) p := by
  constructor
  · exact h.mem
  all_goals simp only [map, g.pair_map]
  · exact h.ξξ
  · exact h.ξY
  · exact h.ξL
  · exact h.ξN
  · exact h.ξE
  · exact h.YY
  · exact h.YL
  · exact h.YN
  · exact h.YE
  · exact h.LL
  · exact h.LN
  · exact h.LE
  · exact h.NN
  · exact h.NE
  · exact h.EE
  · simp only [← Matrix.mulVec_smul, ← Matrix.mulVec_sum, h.tangent, Matrix.mulVec_zero]

end FrameRows

/-! ### Alignment at the vertex -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}

lemma sky_const (t : ℝ) (h : ∀ n ∈ sky, DifferentiableAt ℝ f (tx t n) ∧ ∀ i, da i f (tx t n) = 0)
    {n m} (hn : n ∈ sky) (hm : m ∈ sky) : f (tx t n) = f (tx t m) := by
  let j (y : V 3) := tx t (dir y)
  let F := f ∘ j
  have dj y (hy : y ≠ 0) : DifferentiableAt ℝ j y :=
    (differentiableAt_const _).tx ((contDiffAt_dir (k := ∞) hy).differentiableAt (by simp))
  have df y hy : DifferentiableAt ℝ F y := (h _ (rad_dir hy)).1.comp (f := j) y (dj y hy)
  have dz y (hy : y ≠ 0) : fderiv ℝ F y = 0 := by
    ext v
    let c (s : ℝ) := y + s • v
    have c0 : y = c 0 := by simp [c]
    have dc : HasDerivAt c v 0 := by simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
    have e := ((contDiffAt_dir (k := ∞) hy).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq _ dc c0
    have k := (h _ (rad_dir hy)).1.hasFDerivAt.comp_hasDerivAt_of_eq _
      ((hasDerivAt_const 0 t).tx e) (by simp [← c0])

    rw [fderiv_tangent] at k
    · simp only [(h _ (rad_dir hy)).2, smul_zero, Finset.sum_const_zero, tx_zero, zero_smul, add_zero] at k
      exact ((df y hy).hasFDerivAt.comp_hasDerivAt_of_eq _ dc c0).unique k
    · have z : dir y ⬝ᵥ dir y = 1 := rad_eq_one.mp (rad_dir hy)
      rw [sp_tx, sp_tx, fderiv_dir hy, dotProduct_smul, dotProduct_sub, dotProduct_smul, z,
        smul_eq_mul, smul_eq_mul, mul_one, sub_self, mul_zero]
  have r : 1 < Module.rank ℝ (V 3) := by
    rw [← Module.finrank_eq_rank]
    norm_num [V]
  have nz {y} (hy : y ∈ sky) : y ∈ ({0}ᶜ : Set (V 3)) := fun e => by
    change y = 0 at e
    change rad y = 1 at hy; simp [e] at hy
  have k := isOpen_compl_singleton.is_const_of_fderiv_eq_zero
    (isConnected_compl_singleton_of_one_lt_rank r 0).isPreconnected
    (fun y hy => (df y hy).differentiableWithinAt)
    (fun {y} hy => dz y hy) (nz hn) (nz hm)
  simpa only [F, j, Function.comp_apply, dir_eq hn, dir_eq hm] using k

lemma early_const {s : Set ℝ} (ho : IsOpen s) (hu : IsUpperSet s)
    (c : ∀ p ∈ cyl, p 0 ∈ s → ContDiffAt ℝ ∞ f p)
    (z : ∀ p ∈ cyl, p 0 ∈ s → pd 0 f p = 0)
    (l : EarlyLimit f → ∀ i, EarlyZero (da i f))
    {p q} (hp : p ∈ cyl) (tp : p 0 ∈ s) (hq : q ∈ cyl) (tq : q 0 ∈ s) :
    f p = f q := by
  have df p hp tp := (c p hp tp).differentiableAt (by simp)
  have e n (hn : n ∈ sky) t (ht : t ∈ s) : f (tx t n) = f (tx (q 0) n) :=
    ho.is_const_of_deriv_eq_zero hu.ordConnected.isPreconnected
      (fun t ht => (hasDerivAt_tx_left (df _ (tx_mem_cyl.mpr hn) ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ((hasDerivAt_tx_left (df _ (tx_mem_cyl.mpr hn) ht)).deriv.trans
        (z _ (tx_mem_cyl.mpr hn) ht))) ht tq
  have lf : EarlyLimit f := fun n hn => ⟨_, tendsto_const_nhds.congr'
    ((eventually_ge_atTop _).mono fun _ ht => (e n hn _ (hu ht tq)).symm)⟩
  rw [← tx_sp p, e _ hp _ tp]
  conv_rhs => rw [← tx_sp q]
  refine sky_const _ (fun n hn => ⟨df _ (tx_mem_cyl.mpr hn) tq, fun i => ?_⟩) hp hq
  apply eq_limit_atTop (l lf i n hn)
  intro t ht
  have ts := hu ht tq
  have a : tx t n ∈ cyl := tx_mem_cyl.mpr hn

  have k := c _ a ts
  refine (hasDerivAt_tx_left ((cd_da (m := ∞) k (by decide) i).differentiableAt (by simp))).congr_deriv ?_
  have ze : pd 0 f=ᶠ[𝓝[cyl] (tx t n)] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,
      ((continuous_apply 0).continuousAt.eventually (ho.eventually_mem (show tx t n 0 ∈ s from ts))).filter_mono
      nhdsWithin_le_nhds] with p hp tp using z p hp tp
  rw [pd0_da (k.of_le (by decide)), da_congr a ze
    ((k.pd (m := ∞) 0 (by decide)).differentiableAt (by simp)) (differentiableAt_const _)]
  simp [da]

end

/-- Table in transport gauge near the vertex. Angular potential tends to zero. -/
structure Table (s : Set ℝ) (σ : News) (T : SkyFrame) (J : V 4 → Fin 3 → Mat 6 6) : Prop where
  smooth {p : V 4} : p ∈ cyl → SmoothAt T p
  basis {p : V 4} : p ∈ cyl → BasisAt T p
  limit (i) : EarlyZero (fun p => J p i)
  rows {p : V 4} : p ∈ cyl → p 0 ∈ s → RowsAt T 0 (J p) σ p

theorem align [GAPI] {s σ T U J K} (ho : IsOpen s) (hu : IsUpperSet s) (hn : s.Nonempty)
    (ha : Angular σ) (t : Table s σ T J) (u : Table s σ U K) :
    ∃ h, IsOrtho h ∧ ∀ p ∈ cyl, p 0 ∈ s → FrameMapAt T U h p ∧ ∀ i, K p i * h = h * J p i := by
  let H := T.map U
  have c p (hp : p ∈ cyl) : ContDiffAt ℝ ∞ H p := GAPI.cd_map (t.smooth hp) (u.smooth hp)
  have m p (hp : p ∈ cyl) : IsOrtho (H p) ∧ FrameMapAt T U (H p) p :=
    GAPI.frame_map (t.basis hp) (u.basis hp)
  have k p hp tp := FrameRows.compare hp ((c p hp).differentiableAt (by simp))
    (m p hp).1.det_ne (t.smooth hp) (u.smooth hp)
    (eventually_mem_nhdsWithin.mono fun _ hp => (m _ hp).2)
    (t.rows hp tp) (u.rows hp tp) (u.basis hp)
    (eventually_mem_nhdsWithin.mono fun _ hp => ha _ hp)
  obtain ⟨r, hr⟩ := hn
  have l (lh : EarlyLimit H) i : EarlyZero (da i H) := by

    intro n hn
    obtain ⟨a, h⟩ := lh n hn
    have e := (h.mul (t.limit i n hn)).sub ((u.limit i n hn).mul h)
    rw [mul_zero, zero_mul, sub_self] at e
    exact e.congr' ((eventually_ge_atTop r).mono fun _ ht =>
      (eq_sub_iff_add_eq.mpr ((k _ (tx_mem_cyl.mpr hn) (hu ht hr)).2 i)).symm)
  obtain ⟨q, hq, tq⟩ : ∃ q ∈ cyl, q 0 ∈ s := by
    obtain ⟨n, hn⟩ := exists_ne (0 : V 3)
    exact ⟨_, tx_mem_cyl.mpr (rad_dir hn), hr⟩
  have e p hp tp : H p = H q := early_const ho hu (fun p hp _ => c p hp)
    (fun p hp tp => by simpa using (k p hp tp).1) l hp tp hq tq
  refine ⟨H q, (m q hq).1, fun p hp tp => ?_⟩
  rw [← e p hp tp]
  refine ⟨(m p hp).2, fun i => ?_⟩
  have he : H=ᶠ[𝓝[cyl] p] fun _ => H q := by
    filter_upwards [self_mem_nhdsWithin,
      ((continuous_apply 0).continuousAt.eventually (ho.eventually_mem tp)).filter_mono
      nhdsWithin_le_nhds] with y hy ty using e y hy ty
  rw [← (k p hp tp).2, da_congr hp he ((c p hp).differentiableAt (by simp)) (differentiableAt_const _)]
  simp [da]

/-! ### Limits along a marked generator -/

namespace Face
variable {z : V 4 → V 4} {n : V 3} (par : Parametrizes z)
include par

lemma speed (hn : n ∈ sky) (t : ℝ) :
    HasDerivAt (fun t => z (tx t n) 0) (pd 0 z (tx t n) 0) t := by
  have dz := (par.cd (tx t n) (tx_mem_cyl.mpr hn)).differentiableAt (by simp)
  have k := hasDerivAt_tx_left dz
  exact hasDerivAt_pi.mp k 0

lemma decreasing (hn : n ∈ sky) : StrictAnti (fun t => z (tx t n) 0) :=
  strictAnti_of_deriv_neg (fun t => by
    rw [(speed par hn t).deriv]; exact par.decreasing _ (tx_mem_cyl.mpr hn))

lemma timeRange (hn : n ∈ sky) :
    range (fun t => z (tx t n) 0) = Ioo 0 topTime := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨m, k⟩ := par.bij.1 (show tx s n ∈ cyl from tx_mem_cyl.mpr hn)
    exact ⟨pos m k, m.2⟩
  intro ht
  obtain ⟨ψ, hψ, e⟩ := par.angle
  have a := along ht (hψ.1 hn)
  obtain ⟨p, hp, r⟩ := par.bij.2.2 ⟨a.mem, a.ne⟩
  have k := e p hp
  rw [r, tx_zero, sp_tx] at k
  obtain ⟨_, _, _, hi, _⟩ := hψ.2.2
  have m : n = sp p := hi.injOn hn hp (smul_right_injective _ ht.1.ne' k)
  exact ⟨p 0, by dsimp; rw [m, tx_sp, r, tx_zero]⟩

lemma limit (hn : n ∈ sky) : Tendsto (fun t => z (tx t n)) atTop (𝓝 0) := by
  have e := timeRange par hn
  have l : Tendsto (fun t => z (tx t n) 0) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      refine .of_forall (fun t => ha.trans ?_)
      exact (show z (tx t n) 0 ∈ Ioo 0 topTime by rw [← e]; exact mem_range_self t).1
    · intro b hb
      obtain ⟨r, hr, h⟩ := exists_between (lt_min hb (by norm_num [topTime] : (0 : ℝ) < topTime))
      obtain ⟨s, rfl⟩ : r ∈ range (fun t => z (tx t n) 0) := e.symm ▸ ⟨hr, (lt_min_iff.mp h).2⟩
      exact (eventually_gt_atTop s).mono fun _ ht => (decreasing par hn ht).trans (lt_min_iff.mp h).1
  obtain ⟨ψ, _, k⟩ := par.angle
  have h := l.smul (tendsto_const_nhds (x := tx (1 : ℝ) (ψ n)))
  rw [zero_smul] at h
  refine h.congr (fun t => ?_); dsimp
  rw [← tx_smul, mul_one]
  have m := k (tx t n) (tx_mem_cyl.mpr hn)
  rw [sp_tx] at m
  rw [← m, tx_sp]

end Face

namespace AlongRay

private lemma const {f : ℝ → V 6} (h : ∀ t, HasDerivAt f 0 t) (a b) : f a = f b :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) a b

private lemma linear {f : ℝ → V 6} {v} (h : ∀ t, HasDerivAt f v t) :
    Tendsto (fun t => t⁻¹ • f t) atTop (𝓝 v) := by
  have e t : HasDerivAt (fun t => f t - t • v) 0 t := by
    exact ((h t).sub ((hasDerivAt_id' t).smul_const v)).congr_deriv (by simp)
  have l := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_const_nhds (x := f 0))).add_const v
  rw [zero_smul, zero_add] at l
  refine l.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have z := const e t 0
  rw [zero_smul, sub_zero] at z
  rw [← z, smul_sub, inv_smul_smul₀ ht.ne', sub_add_cancel]

private lemma quadratic {f g : ℝ → V 6} {v}
    (h : ∀ t, HasDerivAt f (g t) t) (k : ∀ t, HasDerivAt g v t) :
    ∃ w, Tendsto (fun t => t⁻¹ • t⁻¹ • f t) atTop (𝓝 w) := by
  have e t : HasDerivAt (fun t => f t - t • g t + t • t • (2⁻¹ : ℝ) • v) 0 t := by
    have d := hasDerivAt_id' t
    exact (((h t).sub (d.smul (k t))).add (d.smul (d.smul_const _))).congr_deriv (by module)

  have i := tendsto_inv_atTop_zero (𝕜 := ℝ)
  refine ⟨_, (((i.smul (i.smul (tendsto_const_nhds (x := f 0)))).add
    (linear k)).sub_const ((2⁻¹ : ℝ) • v)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with t ht
  have z := const e t 0
  simp only [zero_smul, sub_zero, add_zero] at z
  rw [← z, smul_add, smul_sub, inv_smul_smul₀ ht.ne', inv_smul_smul₀ ht.ne',
    smul_add, smul_sub, inv_smul_smul₀ ht.ne']
  abel

lemma limits {n : V 3} {T : SkyFrame} {J : ℝ → Fin 3 → Mat 6 6} {σ}
    (s : ∀ t, SmoothAt T (tx t n))
    (r : ∀ t, RowsAt T 0 (J t) σ (tx t n))
    (l : ∀ t, T.L (tx t n) = X) :
    Tendsto (fun t => t⁻¹ • T.ξ (tx t n)) atTop (𝓝 X) ∧
    (∀ i, ∃ v, Tendsto (fun t => T.E i (tx t n)) atTop (𝓝 v)) ∧
    ∃ v, Tendsto (fun t => t⁻¹ • t⁻¹ • T.N (tx t n)) atTop (𝓝 v) := by
  have d t {f : V 4 → V 6} {w} (c : ContDiffAt ℝ ∞ f (tx t n)) (e : pd 0 f (tx t n) +
      (0 : Mat 6 6) *ᵥ f (tx t n) = w) :
      HasDerivAt (fun t => f (tx t n)) w t := by
    simpa [← e] using hasDerivAt_tx_left (c.differentiableAt (by simp))

  have a t := d t (s t).cdξ ((r t).lξ.trans (l t))
  refine ⟨linear a, fun i => ⟨_, tendsto_const_nhds.congr
    (fun t => const (fun t => d t ((s t).cdE i) ((r t).lE i)) 0 t)⟩, ?_⟩
  apply quadratic (v := X) (fun t => d t (s t).cdN (r t).lN)
  intro t
  exact ((d t (s t).cdY (r t).lY).neg.add ((a t).const_smul (2⁻¹ : ℝ))).congr_deriv
    (by rw [l]; module)

end AlongRay

/-- Development together with a marked trace (not necessarily in the
vertex-based round scale). -/
structure Traced (A : Conn) (I : V 4 → V 6) (P : V 4 → Mat 6 6)
    (z : V 4 → V 4) (w : V 4 → ℝ) (v : V 4 → V 4) (T : SkyFrame) (σ : News) : Prop where
  dev : Developed A I P
  par : Parametrizes z
  config {p : V 4} : p ∈ cyl → ConfigAt T A z w v σ p
  L {p : V 4} : p ∈ cyl → T.L p = I (z p)

open Vertex in
lemma Developed.traced [GAPI] [GeometryAPI] (d : Developed A I P) (len : Long P) :
    Traced A I P (param P) (weight P) (transverse A P) (frame A P) (shear A P) :=
  ⟨d, d.parametrizes len, fun hp => (d.config len hp).1, fun hp => (d.config len hp).2⟩

namespace Traced

def chart (P : V 4 → Mat 6 6) (z : V 4 → V 4) (T : SkyFrame) := FrameRows.map T (P ∘ z)

def angular (A : Conn) (P : V 4 → Mat 6 6) (z : V 4 → V 4) (p : V 4) (i : Fin 3) :=
  P (z p) * (alongE A z p i - alongE (pureConn P) z p i) * (P (z p))⁻¹

variable {z v : V 4 → V 4} {w : V 4 → ℝ} {T : SkyFrame} {σ : News}
variable (h : Traced A I P z w v T σ)
include h

lemma mem (hp : p ∈ cyl) : z p ∈ scri := (h.par.bij.1 hp).1

lemma ortho (hp : p ∈ cyl) : IsOrtho (P (z p)) := h.dev.ortho (h.mem hp)

lemma cd (hp : p ∈ cyl) : ContDiffAt ℝ ∞ (P ∘ z) p :=
  (h.dev.cd (h.mem hp)).comp p (h.par.cd p hp)

lemma df (hp : p ∈ cyl) : DifferentiableAt ℝ (P ∘ z) p := (h.cd hp).differentiableAt (by simp)

lemma smooth (hp : p ∈ cyl) : SmoothAt (chart P z T) p := FrameRows.smooth_map (h.config hp).smooth (h.cd hp)

lemma basis (hp : p ∈ cyl) : BasisAt (chart P z T) p :=
  FrameRows.basis_map (H := P ∘ z) (h.config hp).basis (h.ortho hp)

lemma chart_L (hp : p ∈ cyl) : (chart P z T).L p = X := by
  change P (z p) *ᵥ T.L p = X
  rw [h.L hp, h.dev.PI (h.mem hp)]

lemma fderiv_chart (hp : p ∈ cyl) x : fderiv ℝ (P ∘ z) p x =
    P (z p) * evalOne (pureConn P (z p)) (fderiv ℝ z p x) := by
  have m := h.dev.mem (h.mem hp)
  rw [fderiv_comp p (h.dev.par.diff m) ((h.par.cd p hp).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, h.dev.par.pure_eval m]

lemma radial (hp : p ∈ cyl) : alongL (pureConn P) z p = alongL A z p := by
  have k := (h.dev.par.pure_radial (h.dev.mem (h.mem hp))).symm
  have a := Face.pos (h.mem hp) (h.par.bij.1 hp).2
  apply smul_right_injective _ (div_ne_zero a.ne' (h.par.decreasing _ hp).ne)
  dsimp only
  rw [alongL, alongL, ← evalOne_smul, ← evalOne_smul, ← Face.radial_pd0 h.par hp]
  exact k

lemma pd0 (hp : p ∈ cyl) : pd 0 (P ∘ z) p = P (z p) * alongL A z p := by
  rw [← h.radial hp]
  exact h.fderiv_chart hp _

lemma da_chart (hp : p ∈ cyl) i : da i (P ∘ z) p = P (z p) * alongE (pureConn P) z p i :=
  h.fderiv_chart hp _

lemma rows_of (hp : p ∈ cyl) {τ}
    (c : ConfigAt T A z w v τ p) :
    RowsAt (chart P z T) 0 (angular A P z p) τ p := by
  refine FrameRows.push hp (h.df hp) c.smooth (h.smooth hp)
    (.of_forall fun _ => FrameRows.frameMap) c.rows ?_ (fun i => ?_)
  · rw [h.pd0 hp, zero_mul, add_zero]; rfl
  · rw [h.da_chart hp, angular, Function.comp_apply, mul_assoc,
      mat_inv_mul (h.ortho hp).det_ne, mul_one, mul_sub, add_sub_cancel]

lemma rows (hp : p ∈ cyl) :
    RowsAt (chart P z T) 0 (angular A P z p) σ p := h.rows_of hp (h.config hp)

variable {n : V 3}

lemma limitP (hn : n ∈ sky) : Tendsto (fun t => P (z (tx t n))) atTop (𝓝 (P 0)) :=
  (h.dev.cd Face.apex).continuousAt.tendsto.comp (Face.limit h.par hn)

lemma limitP_inv (hn : n ∈ sky) : Tendsto (fun t => (P (z (tx t n)))⁻¹) atTop (𝓝 (P 0)⁻¹) :=
  (h.limitP hn).matrix_inv (h.dev.ortho Face.apex).det_ne

lemma transport (s) : EarlyTransport A z s (P ∘ z) :=
  ⟨fun _ hn => ⟨_, h.limitP hn⟩, fun _ hp _ => ⟨h.ortho hp, h.df hp, h.pd0 hp⟩⟩

lemma limits (hn : n ∈ sky) :
    Tendsto (fun t => t⁻¹ • T.ξ (tx t n)) atTop (𝓝 (I 0)) ∧
    (∀ i, ∃ u, Tendsto (fun t => T.E i (tx t n)) atTop (𝓝 u)) ∧
    ∃ u, Tendsto (fun t => t⁻¹ • t⁻¹ • T.N (tx t n)) atTop (𝓝 u) := by
  have m t : tx t n ∈ cyl := tx_mem_cyl.mpr hn
  obtain ⟨x, e, u, k⟩ := AlongRay.limits (fun t => h.smooth (m t))
    (fun t => h.rows (m t)) (fun t => h.chart_L (m t))
  have r := h.limitP_inv hn
  dsimp only [chart, FrameRows.map, Function.comp_apply] at x e k
  have g t := mat_inv_mul (h.ortho (m t)).det_ne

  rw [← h.dev.PI Face.apex] at x
  refine ⟨?_, fun i => ?_, (P 0)⁻¹ *ᵥ u, ?_⟩
  · simpa only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, g,
      mat_inv_mul (h.dev.ortho Face.apex).det_ne, Matrix.one_mulVec] using r.matrix_mulVec x
  · obtain ⟨a, ha⟩ := e i
    exact ⟨_, by simpa only [Matrix.mulVec_mulVec, g, Matrix.one_mulVec] using r.matrix_mulVec ha⟩
  · simpa only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, g, Matrix.one_mulVec] using r.matrix_mulVec k

lemma limitL (hn : n ∈ sky) : Tendsto (fun t => T.L (tx t n)) atTop (𝓝 (I 0)) :=
  ((h.dev.cdI Face.apex).continuousAt.tendsto.comp (Face.limit h.par hn)).congr
    (fun _ => (h.L (tx_mem_cyl.mpr hn)).symm)

lemma limitW (hn : n ∈ sky) : ∃ c, c ≠ 0 ∧ Tendsto (fun t => t⁻¹ * w (tx t n)) atTop (𝓝 c) := by
  obtain ⟨c, hc, e, _⟩ := h.dev.tip
  have k := tendsto_pi_nhds.mp (h.limits hn).1 1
  rw [e, Pi.smul_apply, X_one, smul_eq_mul, mul_one] at k
  exact ⟨c, hc.ne', k.congr fun _ => by simp [(h.config (tx_mem_cyl.mpr hn)).adapted.ξ]⟩

lemma limit_slot (hn : n ∈ sky) {Xr : ℝ → V 4} {Y : ℝ → V 6} {a : V 6} (l : Tendsto Y atTop (𝓝 a))
    (e : ∀ t, ∃ r : ℝ, Y t = w (tx t n) • evalOne (e (A (z (tx t n)))) (Xr t) + r • X) :
    ∃ b, Tendsto (fun t => t • Xr t) atTop (𝓝 b) := by
  obtain ⟨c, hc, q⟩ := h.limitW hn
  have m : Tendsto (fun t => middle (Y t)) atTop (𝓝 (middle a)) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mp l _
  have g := ((cd_coframe (h.dev.reg Face.apex).cd).continuousAt.tendsto.comp
    (Face.limit h.par hn)).matrix_inv (h.dev.good Face.apex).det_coframe
  refine ⟨_, ((q.inv₀ hc).smul (g.matrix_mulVec m)).congr (fun t => ?_)⟩
  obtain ⟨_, ey⟩ := e t
  have cfg := h.config (show tx t n ∈ cyl from tx_mem_cyl.mpr hn)
  dsimp
  rw [ey, middle_add, middle_smul, middle_smul, middle_X, smul_zero, add_zero,
    ← coframe_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    mat_inv_mul cfg.regular.good.det_coframe, Matrix.one_mulVec,
    mul_inv, inv_inv, ← smul_smul, inv_smul_smul₀ cfg.adapted.positive.ne']

lemma limitPd (hn : n ∈ sky) : ∃ a, Tendsto (fun t => t • pd 0 z (tx t n)) atTop (𝓝 a) :=
  h.limit_slot hn (h.limitL hn) (fun _ => ⟨_, (h.config (tx_mem_cyl.mpr hn)).adapted.L⟩)

lemma limitDa (hn : n ∈ sky) i : ∃ a, Tendsto (fun t => t • da i z (tx t n)) atTop (𝓝 a) :=
  let ⟨_, k⟩ := (h.limits hn).2.1 i
  h.limit_slot hn k (fun _ => ⟨_, (h.config (tx_mem_cyl.mpr hn)).adapted.E i⟩)

lemma limitV (hn : n ∈ sky) : ∃ a, Tendsto (fun t => t⁻¹ • v (tx t n)) atTop (𝓝 a) := by
  obtain ⟨_, k⟩ := (h.limits hn).2.2
  obtain ⟨b, l⟩ := h.limit_slot (Xr := fun t => t⁻¹ • t⁻¹ • v (tx t n)) hn k (by
    intro t
    obtain ⟨r, e⟩ := (h.config (show tx t n ∈ cyl from tx_mem_cyl.mpr hn)).adapted.N
    refine ⟨t⁻¹ * (t⁻¹ * r), ?_⟩
    rw [e, evalOne_smul, evalOne_smul]; module)
  exact ⟨_, l.congr' ((eventually_gt_atTop 0).mono fun _ ht => smul_inv_smul₀ ht.ne' _)⟩

lemma limitAngular i : EarlyZero (fun p => angular A P z p i) := by
  intro n hn
  have l : Tendsto (fun t => da i z (tx t n)) atTop (𝓝 0) := by
    obtain ⟨_, l⟩ := h.limitDa hn i
    have e := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul l
    rw [zero_smul] at e
    exact e.congr' ((eventually_gt_atTop 0).mono fun _ ht => inv_smul_smul₀ ht.ne' _)
  have k (B : Conn) (c : Regular B ∞ 0) : Tendsto (fun t => alongE B z (tx t n) i) atTop (𝓝 0) := by
    have e := c.cd.continuousAt.tendsto.comp (Face.limit h.par hn)
    have q := tendsto_finsetSum Finset.univ (fun j _ =>
      (tendsto_pi_nhds.mp l j).smul (tendsto_pi_nhds.mp e j))
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at q
    exact q
  have m := ((h.limitP hn).mul ((k _ (h.dev.reg Face.apex)).sub
    (k _ (h.dev.pure_regular Face.apex)))).mul (h.limitP_inv hn)
  rw [sub_self, mul_zero, zero_mul] at m
  exact m

lemma table : Table univ σ (chart P z T) (angular A P z) :=
  ⟨fun hp => h.smooth hp, fun hp => h.basis hp, h.limitAngular, fun hp _ => h.rows hp⟩

/-! ### Early limits of curvature -/

omit h in
private lemma limit_mixed {f : ℝ → Fin 4 → Fin 4 → Mat 6 6}
    {x y : ℝ → V 4} {u v : ℝ → ℝ}
    (lf : Tendsto f atTop (𝓝 0))
    (lx : ∃ a, Tendsto (fun t => u t • x t) atTop (𝓝 a))
    (ly : ∃ b, Tendsto (fun t => v t • y t) atTop (𝓝 b))
    (e : ∀ t, 0 < t → u t * v t = 1) :
    Tendsto (fun t => evalTwo (f t) (x t) (y t)) atTop (𝓝 0) := by
  obtain ⟨_, lx⟩ := lx
  obtain ⟨_, ly⟩ := ly
  have k := tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ (fun j _ =>
    ((tendsto_pi_nhds.mp lx i).mul (tendsto_pi_nhds.mp ly j)).smul
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lf i) j)))
  simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero] at k
  refine k.congr' ((eventually_gt_atTop 0).mono fun t ht => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_mul_mul_comm, e t ht, one_mul]

lemma solution {B : Conn} {τ s}
    (b : Regular B ∞ 0) (f : F B 0 = 0)
    (k : ∀ p ∈ cyl, p 0 ∈ s → ConfigAt T B z w v τ p ∧ K B (z p) = 0 ∧ ym B (z p) = 0) :
    SolutionTrace T B z w v τ s := by

  have lf n (hn : n ∈ sky) : Tendsto (fun t => F B (z (tx t n))) atTop (𝓝 0) := by
    rw [← f]
    exact (cd_F (k := ∞) b.cd).continuousAt.tendsto.comp (Face.limit h.par hn)
  exact ⟨fun _ hn => limit_mixed (lf _ hn) (h.limitPd hn) (h.limitV hn)
      (fun _ ht => mul_inv_cancel₀ ht.ne'),
    fun _ hn => tendsto_pi_nhds.mpr fun i => limit_mixed (lf _ hn) (h.limitV hn) (h.limitDa hn i)
      (fun _ ht => inv_mul_cancel₀ ht.ne'), k⟩

lemma solution_self [GeometryAPI] [YMAPI] (s) : SolutionTrace T A z w v σ s :=
  h.solution (h.dev.reg Face.apex) h.dev.F_tip (fun _ hp _ =>
    ⟨h.config hp, h.dev.K_eq (h.mem hp), h.dev.ym_zero (h.mem hp)⟩)

lemma angular_σ : Angular σ := fun _ hp => (h.config hp).angular

lemma change [GAPI] {τ} (ha : Angular τ) (e : EqOn σ τ cyl) :
    Traced A I P z w v T τ :=
  ⟨h.dev, h.par, fun hp => GAPI.config_congr (h.config hp) (ha _ hp)
    (eventually_mem_nhdsWithin.mono fun _ hp => e hp), fun hp => h.L hp⟩

lemma mixed [GeometryAPI] [YMAPI] [GAPI] {c b}
    (ha : ∀ p ∈ cyl, AspectsAt σ c b p) (d : CoeffDecay σ c b) :
    ∀ p ∈ cyl, MixedAt T A z v σ c b p := by
  intro p hp
  refine GAPI.mixed_reference isOpen_univ isUpperSet_univ (h.solution_self _)
    (h.transport _) (fun p hp _ => ha p hp) ?_ p hp (mem_univ _)
  exact GAPI.early_goal d (fun _ hn => ⟨_, (h.limits hn).1⟩)
    (fun _ hn => ⟨_, h.limitL hn⟩) (fun i _ hn => (h.limits hn).2.1 i)

end Traced

/-! ### Standard flat frame -/

namespace RoundModel

def north := incl (tx 1 0)
def radial (p : V 4) := incl (tx 0 (sp p))
def pos (p : V 4) := p 0 • X + incl (tx 1 (sp p))

def standard : SkyFrame :=
  ⟨pos, fun _ => X, fun i p => incl (ea i p),
    fun p => radial p - (2⁻¹ : ℝ) • pos p,
    fun p => Y₀ + p 0 • north + p 0 • p 0 • (2⁻¹ : ℝ) • X⟩

lemma pos_eq (p : V 4) : pos p = p 0 • X + (north + radial p) := by
  rw [pos, north, radial, ← map_add, ← tx_add, add_zero, zero_add]

lemma pair_incl (v w : V 4) : pair (incl v) (incl w) = -(v 0 * w 0) + sp v ⬝ᵥ sp w := by
  change pair (ofMiddle v) (ofMiddle w) = _
  simp [pair_slots, bil_eta]

private lemma incl_zero (v : V 4) : incl v 0 = 0 := rfl
private lemma incl_one (v : V 4) : incl v 1 = 0 := rfl

lemma basis (hp : p ∈ cyl) : BasisAt standard p := by
  have n : sp p ⬝ᵥ sp p = 1 := cyl_dot hp
  have e i : sp p ⬝ᵥ sp (ea i p) = 0 := by
    rw [dotProduct_comm]
    refine (Finset.sum_congr rfl (fun j _ => ?_)).trans (q_sp hp i)
    rw [q_symm p i j]
    simp only [sp, ea_succ]
  constructor
  · exact hp

  case tangent =>
    simp only [standard, ← map_smul, ← map_sum, ea_sp hp, map_zero]
  all_goals
    intros
    simp only [standard, pos, radial, north, pair_add_left, pair_add_right, pair_smul_left, pair_smul_right,
      pair_sub_left, pair_sub_right]
    simp only [pair_incl, pair_X_left, pair_X_right, pair_Y₀_left, pair_Y₀_right,
      incl_zero, incl_one, X_zero, X_one, Y₀_zero, Y₀_one,
      tx_zero, sp_tx, ea_zero, n, e, ea_dot hp, zero_dotProduct, dotProduct_zero,
      mul_zero, neg_zero, zero_add, add_zero, mul_one] <;> ring

lemma smooth (p : V 4) : SmoothAt standard p := by
  have u := (contDiff_apply ℝ ℝ (0 : Fin 4) (n := ∞)).contDiffAt (x := p)
  have x : ContDiffAt ℝ ∞ pos p := (u.smul contDiffAt_const).add
    (incl.contDiff.contDiffAt.comp p (contDiffAt_const.tx contDiff_sp.contDiffAt))
  have r : ContDiffAt ℝ ∞ radial p := incl.contDiff.contDiffAt.comp p
    (contDiffAt_const.tx contDiff_sp.contDiffAt)
  exact ⟨x, contDiffAt_const, fun i => incl.contDiff.contDiffAt.comp p (cd_ea i).contDiffAt,
    r.sub ((contDiffAt_const (c := (2⁻¹ : ℝ))).smul x),
    (contDiffAt_const.add (u.smul contDiffAt_const)).add (u.smul (u.smul contDiffAt_const))⟩

private lemma derivative (p v : V 4) :
    fderiv ℝ standard.ξ p v = v 0 • X + radial v ∧
    fderiv ℝ standard.Y p v = radial v - (2⁻¹ : ℝ) • (v 0 • X + radial v) ∧
    fderiv ℝ standard.N p v = v 0 • (north + p 0 • X) := by
  let c (t : ℝ) := p + t • v
  have c0 : p = c 0 := by simp [c]
  have dc : HasDerivAt c v 0 := by simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  have u := hasDerivAt_pi.mp dc 0
  have m (a : ℝ) : HasDerivAt (fun t => incl (tx a (sp (c t)))) (radial v) 0 :=
    incl.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const 0 a).tx dc.sp)

  have x : HasDerivAt (standard.ξ ∘ c) (v 0 • X + radial v) 0 := (u.smul_const X).add (m 1)
  have k {f : V 4 → V 6} (h : ContDiffAt ℝ ∞ f p) :=
    ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq _ dc c0)
  refine ⟨(k (smooth p).cdξ).unique x,
    (k (smooth p).cdY).unique ((m 0).sub (x.const_smul (2⁻¹ : ℝ))), (k (smooth p).cdN).unique ?_⟩
  refine (((u.smul_const north).const_add Y₀).add
    (u.smul (u.smul_const ((2⁻¹ : ℝ) • X)))).congr_deriv ?_
  rw [← c0]
  module

private lemma da_ea_eq (p : V 4) (i j) :
    da i (ea j) p = -(sp p j • ea i p) - q p i j • tx 0 (sp p) := by
  rw [da_ea]
  ext k
  refine Fin.cases ?_ (fun l => ?_) k
  · simp [ea_zero]
  · simp only [tx_succ, da_q, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ea_succ]
    rw [q_symm p i j]
    ring

lemma rows (hp : p ∈ cyl) : RowsAt standard 0 (fun _ => 0) 0 p := by
  have de i v : fderiv ℝ (standard.E i) p v = incl (fderiv ℝ (ea i) p v) := by
    change fderiv ℝ (incl ∘ ea i) p v = _
    rw [fderiv_comp p incl.differentiableAt (df_ea _ _), incl.fderiv]; rfl
  have dl v : fderiv ℝ standard.L p v = 0 := by simp [standard]
  have r : radial (Pi.single 0 1) = 0 := by simp [radial, sp_single_zero, tx_zero_zero]
  have a i : radial (ea i p) = standard.E i p := by
    dsimp only [radial, standard]
    rw [← ea_zero i p, tx_sp]
  have s i j : screenP 0 p i j = q p i j / 2 := by simp [screenP, pd]
  have sy i : ∑ j, screenP 0 p i j • standard.E j p = (2⁻¹ : ℝ) • standard.E i p := by
    simp only [s, div_eq_inv_mul, ← smul_smul, ← Finset.smul_sum]
    rw [q_project (basis hp).tangent]
  have d i : divT 0 p i = 0 := by simp [divT, da]
  constructor <;> intros <;>
    simp only [Matrix.zero_mulVec, add_zero, pd, da, derivative, de, dl, sy, d, ea_zero, r, a,
      Pi.single_eq_same, zero_smul, one_smul, zero_add, sub_zero]

  · rfl
  · rw [← pd, pd0_ea, map_zero]
  · exact zero_sub _
  · dsimp only [standard]
    rw [pos_eq]; module
  · rw [← da, da_ea_eq, map_sub, map_neg, map_smul, map_smul, s]
    dsimp only [standard, radial, Pi.zero_apply, Matrix.zero_apply]
    module
  · module
  · simp

lemma table (s) : Table s 0 standard (fun _ _ => 0) :=
  ⟨fun _ => smooth _, fun hp => basis hp, fun _ _ _ => tendsto_const_nhds, fun hp _ => rows hp⟩

end RoundModel

/-! ### Rigidity in the round development scale -/

namespace FrameRows

lemma Y_trace [GAPI] {T : SkyFrame} {σ} {a J}
    (b : BasisAt T p) (r : RowsAt T a J σ p)
    (h : ∀ᶠ q in 𝓝[cyl] p, AngularAt σ q) :
    T.Y p = - (2⁻¹ : ℝ) • (T.ξ p + ∑ i, (da i (T.E i) p + J i *ᵥ T.E i p)) := by
  have e : ∑ i, σ p i i = 0 := (h.self_of_nhdsWithin b.mem).trace
  have f : ∑ i, pd 0 σ p i i = 0 := (GAPI.angular_pd0 b.mem h).trace
  have g : ∑ i, screenP σ p i i = 1 := by
    simp [screenP, Finset.sum_sub_distrib, ← Finset.sum_div, q_trace b.mem, f]
  simp only [r.eE, Finset.sum_sub_distrib, Finset.sum_neg_distrib, b.tangent,
    ← Finset.sum_smul, e, g, q_trace b.mem]
  module

def transverse (x y l : V 6) (e : Fin 3 → V 6) (t : V 6) : V 6 :=
  let u := t - pair y t • x - pair x t • y - ∑ i, pair (e i) t • e i
  u - (pair u u / 2) • l

lemma N_proj [GAPI] {T : SkyFrame} (b : BasisAt T p) (t : V 6) (ht : pair (T.L p) t = 1) :
    T.N p = transverse (T.ξ p) (T.Y p) (T.L p) (fun i => T.E i p) t := by
  have e := GAPI.basis_expand b t
  rw [ht, one_smul] at e

  have k : t - pair (T.Y p) t • T.ξ p - pair (T.ξ p) t • T.Y p -
      ∑ i, pair (T.E i p) t • T.E i p = pair (T.N p) t • T.L p + T.N p := by
    nth_rw 1 [← e]
    abel
  have nl : pair (T.N p) (T.L p) = 1 := (Cartan.pair_comm ..).trans b.LN
  dsimp only [transverse]
  rw [k]
  simp only [pair_add_left, pair_add_right, pair_smul_left, pair_smul_right, b.LL, b.NN, b.LN, nl]
  module

open RoundModel

lemma rigid [GAPI] {T : SkyFrame} {σ J} (h : Angular σ)
    (t : Table univ σ T J)
    (x : EqOn T.ξ standard.ξ cyl)
    (l : EqOn T.L standard.L cyl)
    (e : ∀ i, EqOn (T.E i) (standard.E i) cyl)
    (hp : p ∈ cyl) :
    FrameMapAt T standard 1 p := by
  have y p (hp : p ∈ cyl) : T.Y p - standard.Y p = - (2⁻¹ : ℝ) • ∑ i, J p i *ᵥ standard.E i p := by
    have de i : da i (T.E i) p = da i (standard.E i) p := da_congr hp
      (eventually_mem_nhdsWithin.mono fun _ hp => e i hp)
      (((t.smooth hp).cdE i).differentiableAt (by simp))
      (((smooth p).cdE i).differentiableAt (by simp)) i
    rw [Y_trace (t.basis hp) (t.rows hp (mem_univ _))
      (eventually_mem_nhdsWithin.mono fun _ hp => h _ hp),
      Y_trace (RoundModel.basis hp) (RoundModel.rows hp) (.of_forall angularAt_zero)]
    simp only [de, fun i => e i hp, x hp, Matrix.zero_mulVec, add_zero, Finset.sum_add_distrib]
    module

  have yp : T.Y p = standard.Y p := by
    have m u : tx u (sp p) ∈ cyl := tx_mem_cyl.mpr hp

    rw [← tx_sp p, ← sub_eq_zero]
    refine eq_limit_atTop (f := fun u => T.Y (tx u (sp p)) - standard.Y (tx u (sp p))) ?_ (fun u _ => ?_)
    · have ee i u : standard.E i (tx u (sp p)) = standard.E i p := by simp [standard, ea, q]
      simp only [fun u => y _ (m u), ee]
      have k := tendsto_finsetSum Finset.univ (fun i _ => (t.limit i _ hp).matrix_mulVec
        (tendsto_const_nhds (x := standard.E i p)))
      simp only [Matrix.zero_mulVec, Finset.sum_const_zero] at k
      simpa using k.const_smul (-(2⁻¹ : ℝ))
    · refine ((hasDerivAt_tx_left ((t.smooth (m u)).cdY.differentiableAt (by simp))).sub
        (hasDerivAt_tx_left ((smooth (tx u (sp p))).cdY.differentiableAt (by simp)))).congr_deriv ?_
      have a := (t.rows (m u) (mem_univ _)).lY
      have b := (RoundModel.rows (m u)).lY
      rw [Matrix.zero_mulVec, add_zero] at a b
      rw [a, l (m u), b, sub_self]
  have n : T.N p = standard.N p := by
    let w := standard.N p
    have b := RoundModel.basis hp
    rw [N_proj (t.basis hp) w (by rw [l hp]; exact b.LN), x hp, l hp, yp,
      show (fun i => T.E i p) = (fun i => standard.E i p) by funext i; exact e i hp]
    exact (N_proj b w b.LN).symm
  constructor <;> intros <;> simp only [Matrix.one_mulVec, x hp, l hp, yp, n, fun i => e i hp]

end FrameRows

namespace Developed
open Vertex RoundModel

variable [GAPI] [GeometryAPI] (d : Developed A I P) (len : Long P)
include d len

lemma map_standard (hp : p ∈ cyl) : FrameMapAt (frame A P) standard (P (param P p)) p := by
  have h := d.traced len
  have x : EqOn (Traced.chart P (param P) (frame A P)).ξ standard.ξ cyl := by
    intro q hq
    change P (param P q) *ᵥ (frame A P).ξ q = pos q
    rw [(h.config hq).adapted.ξ, Matrix.mulVec_smul, weight, ← position,
      d.map_markWeight (d.param_along len hq), d.mark_param len hq]
    rfl
  have e i : EqOn ((Traced.chart P (param P) (frame A P)).E i) (standard.E i) cyl := by
    intro q hq
    have dz := (d.cd_param len hq).differentiableAt (by simp)
    have a := d.param_along len hq
    have du := (d.cd_markTime a.mem a.ne).differentiableAt (by simp)
    have dw := (d.cd_markWeight a.mem a.ne).differentiableAt (by simp)
    have w : da i (weight P) q = fderiv ℝ (markWeight P) (param P q) (da i (param P) q) := by
      change fderiv ℝ (markWeight P ∘ param P) q _ = _
      rw [fderiv_comp q dw dz]; rfl
    have u := da_congr hq (f := markTime P ∘ param P)
      (eventually_mem_nhdsWithin.mono fun _ h => d.mark_param len h)
      (du.comp q dz) (differentiableAt_apply 0 q) i

    rw [da, fderiv_comp q du dz, ContinuousLinearMap.comp_apply, da, ← da, (hasFDerivAt_apply 0 q).fderiv] at u
    change _ = 0 at u
    change P (param P q) *ᵥ (frame A P).E i q = incl (ea i q)
    rw [(h.config hq).adapted.E, w, weight, d.map_tangent (d.param_da len hq i),
      u, zero_smul, zero_add, ← ea_zero i q, tx_sp]
  obtain ⟨a, b, c, f, g⟩ := FrameRows.rigid h.angular_σ h.table x (fun _ hp => h.chart_L hp) e hp
  simp only [Matrix.one_mulVec] at a b c f g
  exact ⟨a, b, c, f, g⟩

lemma pure_config (hp : p ∈ cyl) :
    ConfigAt (frame A P) (pureConn P) (param P) (weight P) (transverse A P) 0 p := by
  have h := d.traced len
  have c := h.config hp
  refine ⟨c.basis, ?_, c.smooth, d.pure_regular (h.mem hp), c.cdZ, c.cdW, c.cdV, angularAt_zero p, ?_⟩
  · rw [d.pure_e (h.mem hp)]; exact c.adapted
  rw [h.radial hp]
  let J i := alongE A (param P) p i + shift (frame A P) 0 p i - shift (frame A P) (shear A P) p i
  have r : RowsAt (frame A P) (alongL A (param P) p) J 0 p :=
    (GAPI.rows_iff c.basis c.rows (eventually_mem_nhdsWithin.mono fun _ hp => h.angular_σ _ hp)
      (.of_forall angularAt_zero) _ _).mpr ⟨rfl, fun _ => rfl⟩
  have k := (FrameRows.compare hp (h.df hp) (h.ortho hp).det_ne
    c.smooth (RoundModel.smooth p) (eventually_mem_nhdsWithin.mono fun _ hp => d.map_standard len hp)
    r (RoundModel.rows hp) (RoundModel.basis hp) (.of_forall angularAt_zero)).2
  have e : alongE (pureConn P) (param P) p = J := by
    funext i
    have a := k i
    rw [h.da_chart hp, zero_mul, add_zero, Function.comp_apply] at a
    have b := congrArg ((P (param P p))⁻¹ * ·) a
    simpa only [← mul_assoc, mat_inv_mul (h.ortho hp).det_ne, one_mul] using b
  exact e.symm ▸ r

end Developed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
