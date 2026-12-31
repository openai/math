module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Definitions
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Drum.Drum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.SecondRenderAdj
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Drum.Seam
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCrossingPseudolocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.Red
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOpticAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportFlow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportCurve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Phys
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spectral.Tools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Optical input for rendering

Bridge between adjoint wave solutions and the seam tests. Complex-linear
duals of the displacement and velocity are represented separately on
the H-scale (so velocity covector gains one power).
Uses Riccati diagonalization, adjoint trapping estimates, and crossing.
See V G1–2. Main results
`Echo.decay`, `noDefect`, `fluxReg`: decay above the threshold,
no weak adjoint defect below it, ability to cross it if the pulse
tests have asymptotically zero pairing.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render

set_option autoImplicit false

open Wave Torus Wave.HF Cyl ER Set Filter
open scoped Topology Matrix.Norms.Elementwise ComplexConjugate Accelerate FastAdditive
variable {ι : Type} [Fintype ι] {D : Drum} {s r : ℝ}
  {a : LinearEq ι}

/-- A trial with optical hypotheses, adapted to the seam. -/
public structure Echo {c : Source.Config} (D : Drum) (T : Trial c) : Prop where
  period : D.L = T.L
  ball : D.d = Cyl.ball 1
  good : T.Good
  red : T.frozen.Red T.metric T.L T.v.κ c.r
  valid : D.Valid T.wave

namespace Drum.Valid

theorem osc (h : D.Valid a) : Osc a D.L :=
  ⟨h.pos, h.smooth, h.good, h.per, h.period⟩

theorem backdrop (h : D.Valid a) : a.Backdrop 2 univ :=
  ⟨fun x _ => (h.smooth x trivial).of_le (by norm_num), fun t _ => h.per t, fun x _ => h.good x⟩

variable [DecidableEq ι]

theorem decay (h : D.Valid a) (hd : D.d = ball 1) (hr : UpperRate a s 0) : D.Decay a s := by
  obtain ⟨r, hneg, C, _, hr⟩ := hr
  have ht : Tendsto (fun n : ℕ => C * Real.exp (r * (n * D.L))) atTop (𝓝 (C*0)) :=
    have ht := (tendsto_natCast_atTop_atTop.atTop_mul_const h.pos).const_mul_atTop_of_neg hneg
    (Real.tendsto_exp_atBot.comp ht).const_mul _
  rw [mul_zero] at ht
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn e z hz
  obtain ⟨hne, _, hc⟩ := hz
  rw [hd] at hc
  -- Stays in the periodic cell of the ball, hence after ONE spatial
  -- translation stays in the ball closure; apply the rate estimate there.
  have hit t := h.backdrop.track le_rfl (subset_univ (uIcc 0 t)) hne e
  obtain ⟨m, hm⟩ := singleBall isPreconnected_Icc (x := fun t => (traj a.prin e 0 t z).1)
    (fun t _ => (hit t).deriv.continuousAt.fst.continuousWithinAt) hc
  have hp t := h.backdrop.periodic le_rfl (subset_univ (uIcc 0 t)) hne e m
  rw [← (hp _).2.2]
  have tr := h.backdrop.track le_rfl (z := (z.1 + step m, z.2))
    (subset_univ (uIcc 0 (n * D.L))) hne e
  refine (hr e 0 (n * D.L) (z.1 + step m, z.2) (mul_nonneg (by positivity) h.pos.le)
    ⟨hne, tr.flows, ?_⟩).trans (by rw [sub_zero]; exact hn.le)
  intro t ht
  rw [(hp t).1]
  exact hm t ht

end Drum.Valid

section Dual

open Matrix
variable [DecidableEq ι]

theorem dual_bound (A : Matrix ι ι ℝ) (B : Matrix ι ι ℂ)
    (h : star B * A.map Complex.ofReal = 1) (x : ι → ℂ) (y : ι → ℝ) :
    ‖∑ i, x i * y i‖ ≤ Fintype.card ι * ‖B *ᵥ x‖ * ‖A *ᵥ y‖ := by
  have h' : B.transpose * A.map Complex.ofReal = 1 := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using
      congrArg (fun M => conj (M i j)) h
  have e : (fun i => ((A *ᵥ y) i : ℂ)) = (A.map Complex.ofReal) *ᵥ (fun i => (y i : ℂ)) := by
    ext i; simp [mulVec, dotProduct]
  have d : (B *ᵥ x) ⬝ᵥ (fun i => ((A *ᵥ y) i : ℂ)) = ∑ i, x i * y i := by
    rw [e, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, h', one_mulVec]
    rfl
  rw [← d, mul_assoc]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (g := fun _ => ‖B *ᵥ x‖ * ‖A *ᵥ y‖) fun i _ => ?_).trans (by simp)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)

end Dual

variable {c : Source.Config} {T : Trial c}

namespace Echo

variable (h : Echo D T)
include h

theorem like : T.wave.OpticLike (T.frozen.eWave T.metric) :=
  ⟨fun x _ => h.valid.backdrop.reg x trivial,
    fun _ hx => congrArg Coeff.p (h.good.wave_eq hx),
    fun _ hx => congrArg Coeff.b (h.good.wave_eq hx)⟩

/-- High: the ray decay giving access to Fredholm theory. -/
public theorem decay (hs : c.r + 1 ≤ s) : D.Decay T.wave s :=
  h.valid.decay h.ball ((h.red.reduced h.like hs).mono (by linarith [h.red.pos]))

/-- Low: the dual exclusion criterion used for no defect
and for further regularity after crossing. -/
theorem noPoly (hs : 1 ≤ s) (hs' : s ≤ c.r) (e) :
    (flow T.wave e).dual.NoPoly D.d D.L (-s) := by
  have hr : (flow T.wave e).Reg 1 univ :=
    flow_reg isOpen_univ (by norm_num; exact h.valid.backdrop) e
  rw [h.ball, h.period]
  apply Flow.noPoly_ball hr.dual_reg
  intro z hz hb x C hg
  have ht (t) := h.valid.backdrop.track le_rfl (subset_univ (uIcc 0 t)) hz e
  refine h.red.exclude (C := Fintype.card IdS * C) h.like (by linarith) hs'
    (e := e) ⟨hz, fun t => (ht t).flows, hb⟩ ?_
  intro n y
  rw [mul_assoc _ C]
  refine (dual_bound _ _ ?_ x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hg n) (by positivity)) (norm_nonneg _))
  rw [hr.dual_wt le_rfl (subset_univ _) hz, star_star, neg_neg, ← flow_wt (ht _)]
  exact hr.wt_symm le_rfl (subset_univ _) hz _

end Echo

/-! ## Dual coordinates -/

namespace Coad

open HScale
section Solid

variable {E : Type} [AddCommGroup E] [Module ℂ E] (S : HScale E) [S.Solid]

def enc (s : ℝ) : S.Space s ≃ₗᵢ[ℂ] L2 S.Idx :=
  .ofSurjective (S.encode s) (fun x => ⟨S.decode s x, by
    ext i
    rw [S.encode_eq, S.decode_val, S.read_write, weight_right S.one_le]⟩)

def dualize (r s : ℝ) : S.Space r ≃ₗᵢ⋆[ℂ] (S.Space s →L[ℂ] ℂ) :=
  (enc S r).trans ((enc S s).symm.trans (InnerProductSpace.toDual ℂ _))

theorem dualize_apply (hr : r = -s) (x : S.Space r) (y : S.Space s) :
    dualize S r s x y = S.pair x.val y.val := by
  obtain rfl : s = -r := by linarith
  change inner ℂ (enc S _ ((enc S _).symm (enc S r x))) (enc S _ y) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (pair_inner _ _ _).symm

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (r : ℝ) (P : S.Space s →L[ℂ] B)

/-- Represent one coordinate of a functional, pulled in along P. -/
def get (w : B →L[ℂ] ℂ) : S.Space r :=
  (dualize S r s).symm (w.comp P)

theorem cont_get : Continuous (get S r P) :=
  (dualize S r s).symm.continuous.comp (continuous_id.clm_comp continuous_const)

theorem get_sub (v w : B →L[ℂ] ℂ) : get S r P (v-w) = get S r P v - get S r P w :=
  map_sub (dualize S r s).symm (v.comp P) (w.comp P)

theorem get_pair (h : r = -s) (w : B →L[ℂ] ℂ) (x : S.Space s) :
    S.pair (get S r P w).val x.val = w (P x) := by
  rw [← dualize_apply S h, get, LinearIsometryEquiv.apply_symm_apply]
  rfl

def vec (s : ℝ) (i : S.Idx) : S.Space s :=
  ⟨_, (S.solid_basis s i).has⟩

theorem read_get (h : r = -s) (w : B →L[ℂ] ℂ) (i : S.Idx) :
    S.read (get S r P w).val i = conj (w (P (vec S s i))) := by
  rw [← get_pair S r P h, pair_conj]
  exact (pair_basis ..).symm

theorem weak_get (hp : S.Proper) (h : r = -s) {w : ℋ (B →L[ℂ] ℂ)}
    (hb : ∃ C, Ev (‖w‖ ≤ C)) (hw : ∀ x, Cv (w x) 0) :
    Weak S r (get S r P w).val := by
  obtain ⟨C, hC⟩ := hb
  refine Weak.of_read hp ⟨C * ‖P‖, ?_⟩ ?_
  · evt [hC] with hC
    apply (get S r P w).bd.mono
    rw [get, LinearIsometryEquiv.norm_map]
    exact (w.opNorm_comp_le P).trans (mul_le_mul_of_nonneg_right hC (_root_.norm_nonneg _))
  · intro i
    simp only [read_get S r P h]
    have e := (Complex.continuous_conj.tendsto _).comp (hw (P (vec S s i)))
    rw [map_zero] at e
    exact e

theorem small_sub {v w : ℋ (B →L[ℂ] ℂ)} (hw : Cv (v-w) 0) :
    HF.Small S r ((get S r P v).val - (get S r P w).val) := by
  have e : get S r P 0 = 0 := map_zero (dualize S r s).symm
  have hh := (((cont_get S r P).tendsto 0).comp hw).norm
  rw [e, _root_.norm_zero] at hh
  refine ⟨Ev.all (get S r P v - get S r P w).2, hh.congr fun _ => ?_⟩
  rw [Function.comp_apply, get_sub]
  rfl

theorem small_dual (P : B →L[ℂ] S.Space s)
    {v : ℋ (S.Space r)} (hv : HF.Small S r v.val) :
    Cv ((dualize S r s v).comp P) 0 := by
  have h : Cv ‖v‖ 0 := hv.norm
  have hm := h.mul_const ‖P‖
  rw [zero_mul] at hm
  refine squeeze_zero_norm' (Ev.all ?_) hm
  intro
  simpa only [LinearIsometryEquiv.norm_map] using (dualize S r s v).opNorm_comp_le P

end Solid

abbrev F (ι : Type) [Fintype ι] (s : ℝ) := (Y ι).Space s →L[ℂ] ℂ

def d (ι : Type) [Fintype ι] (s : ℝ) : (H 3 ι).Space s →L[ℂ] (Y ι).Space s :=
  (Y.pair le_rfl).comp (.inl _ _ _)

def v (ι : Type) [Fintype ι] (s : ℝ) : (H 3 ι).Space (s-1) →L[ℂ] (Y ι).Space s :=
  Y.inVel le_rfl

/-! Represent a functional on the state space by two coordinates
α and β (on the displacement and velocity spectra). Read off
each frequency by testing the functional against single-frequency
data. Thus compatible across levels, and to extend to rougher
input it's enough to improve regularity of these coordinates. -/

local instance : (tor 3).Solid := ⟨fun _ => rfl⟩

def α (w : F ι s) := get (H 3 ι) (-s) (d ι s) w

def β (w : F ι s) := get (H 3 ι) (1-s) (v ι s) w

theorem pair_rep (w : F ι s) (x : (Y ι).Space s) :
    adjPair (α w).val (β w).val x.val = w x := by
  have e : d ι s (Y.fst x) + v ι s (Y.snd x) = x :=
    Space.ext (Prod.ext (add_zero x.val.1) (zero_add x.val.2))
  exact (congrArg₂ (· + ·) (get_pair _ _ _ rfl w (Y.fst x))
    (get_pair _ _ _ (by ring) w (Y.snd x))).trans (by rw [← map_add, e])

def functional (u : (H 3 ι).Space (-s)) (p : (H 3 ι).Space (1-s)) : F ι s :=
  (dualize _ _ _ u).comp Y.fst + (dualize _ _ _ p).comp Y.snd

theorem functional_apply (u : (H 3 ι).Space (-s)) (p : (H 3 ι).Space (1-s))
    (x : (Y ι).Space s) :
    functional u p x = adjPair u.val p.val x.val :=
  congrArg₂ (· + ·) (dualize_apply _ rfl u (Y.fst x)) (dualize_apply _ (by ring) p (Y.snd x))

theorem small_rep {w : ℋ (F ι s)} (ha : HF.Small (H 3 ι) (-s) (α w).val)
    (hb : HF.Small (H 3 ι) (1-s) (β w).val) : Cv w 0 := by
  have e : Cv (functional (α w) (β w)) 0 := by
    rw [← add_zero (0 : F ι s)]
    exact (small_dual _ _ Y.fst ha).add (small_dual _ _ Y.snd hb)
  exact e.congr fun _ => ContinuousLinearMap.ext fun _ =>
    (functional_apply ..).trans (pair_rep ..)

theorem extends_rep {w : F ι s} (h : r ≤ s)
    (ha : (H 3 ι).Has (-r) (α w).val) (hb : (H 3 ι).Has (1-r) (β w).val) :
    ∃ v : F ι r, w = v.comp ((Y ι).incl h) :=
  ⟨functional ⟨_, ha⟩ ⟨_, hb⟩, ContinuousLinearMap.ext fun x =>
    ((functional_apply ⟨_, ha⟩ ⟨_, hb⟩ ((Y ι).incl h x)).trans (pair_rep w x)).symm⟩

theorem coords_eq {w : F ι s} {w' : F ι r} (h : r ≤ s)
    (hw : w = w'.comp ((Y ι).incl h)) :
    (α w).val = (α w').val ∧ (β w).val = (β w').val := by
  constructor
  · apply (H 3 ι).read_injective
    funext i
    rw [α, α, read_get _ _ _ rfl, read_get _ _ _ rfl, hw]
    rfl
  · apply (H 3 ι).read_injective
    funext i
    rw [β, β, read_get _ _ _ (by ring), read_get _ _ _ (by ring), hw]
    rfl

section Support
variable {A : Set (X 3)} {χ : X 3 → ℂ} (hχ : Test χ) (hd : Disjoint (tsupport χ) (closure (cell A)))
include hχ hd

theorem loc_zero (hr : s = -r) (u : (H 3 ι).Space r)
    (hu : ∀ x : (H 3 ι).Space s, (∀ i, EqIn (x.val i) 0 A) → (H 3 ι).pair u.val x.val = 0) :
    localize χ u.val = 0 := by
  classical
  subst s
  funext i
  rw [localize, Pi.zero_apply, ← eqIn_univ]
  intro ψ hψ _
  rw [mulD_comm, pair_mulD_test (u.property.eval i).slow hχ hψ, zero_pair]
  let f (y) := conj (χ y * ψ y)
  have hf : Test f := (hχ.mul hψ).conjugate
  let x : V 3 ι := Pi.single i (fc f)
  -- Use the annihilation hypothesis against the spectrum of f
  -- (in just the i-th component), supported away from the periodic cell.
  have xi : x i = fc f := Pi.single_eq_same ..
  have hx j : (tor 3).Has (-r) (x j) ∧ EqIn (x j) 0 A := by
    by_cases h : j = i
    · rw [h, xi]
      refine ⟨hf.fast.has _, ?_⟩
      rw [← fc_zero]
      apply (eqIn_fc_iff hf.integrable (by simp)).mpr
      exact Eventually.of_forall fun y hy => by
        have hz : χ y = 0 := by
          by_contra hn
          exact Set.disjoint_left.mp hd (subset_tsupport χ hn) (subset_closure hy)
        simp [f, hz]
    · unfold x
      rw [Pi.single_eq_of_ne h]
      exact ⟨HScale.has_zero .., .refl _ _⟩
  have he : (H 3 ι).Has (-r) x := pi_has_finite.mpr fun j => (hx j).1
  have h0 : (H 3 ι).pair _ x = 0 := hu ⟨x, he⟩ (fun j => (hx j).2)
  -- Convert pairings: conjugate the H-scale pairing to get
  -- the bilinear distribution/test pairing with χψ.
  rw [u.property.pair_pi he, tsum_eq_single i, xi] at h0
  · rw [show fc f = _ from fc_conj (fun y => χ y * ψ y)] at h0
    change ∑' k, conj (u.val i k) * conj (fc _ (-k)) = 0 at h0
    simpa only [Torus.pair, Complex.conj_tsum, map_mul, map_zero, starRingEnd_self_apply] using
      congrArg (starRingEnd ℂ) h0
  · intro j h; simp [x, h, pair_zero_right]

/-- A functional testing only in the domain has both coordinates
supported in the closure (taking periodic copies). -/
theorem supported {w : F ι s} (hw : ∀ x, x.val.EqIn 0 A → w x = 0) :
    localize χ (α w).val = 0 ∧ localize χ (β w).val = 0 :=
  ⟨loc_zero hχ hd (s := s) (by ring) _ (fun x hx =>
    (get_pair _ _ _ rfl w x).trans (hw (d ι s x) ⟨hx, fun _ => .refl _ _⟩)),
   loc_zero hχ hd (s := s-1) (by ring) _ (fun x hx =>
    (get_pair _ _ _ (by ring) w x).trans (hw (v ι s x) ⟨fun _ => .refl _ _, hx⟩))⟩

end Support

end Coad

/-! ## Adjoint propagation -/

open Coad HScale

namespace Drum

def disp (D : Drum) (a : LinearEq ι) (w : F ι s) (t : ℝ) := (α (D.pull a w t)).val
def vel (D : Drum) (a : LinearEq ι) (w : F ι s) (t : ℝ) := (β (D.pull a w t)).val

namespace Valid

set_option backward.isDefEq.respectTransparency.types false in
theorem disp_cont (h : D.Valid a) (w : F ι s) :
    (H 3 ι).ContOn (-s) (D.disp a w) (Icc 0 D.L) :=
  contOn_val_iff.mpr ((cont_get ..).comp_continuousOn (h.cont_pull w))

set_option backward.isDefEq.respectTransparency.types false in
theorem vel_cont (h : D.Valid a) (w : F ι s) :
    (H 3 ι).ContOn (1-s) (D.vel a w) (Icc 0 D.L) :=
  contOn_val_iff.mpr ((cont_get ..).comp_continuousOn (h.cont_pull w))

/-- Thus backpropagation gives genuine adjoint solutions vanishing
in the exterior, in the sense needed by `Adj`. -/
theorem sol (h : D.Valid a) {w : F ι s} (hw : w.comp (D.P ι s) = w) :
    AdjSol a D.c D.b D.d D.L s (D.disp a w) (D.vel a w) := by
  refine ⟨h.disp_cont w, h.vel_cont w, fun _ hc hd _ ht => supported hc hd (h.pull_zero hw ht), ?_⟩
  intro x hx _ ht
  obtain ⟨g, hg, hd⟩ := h.pull_der w ht ⟨x, hx s⟩ (hx _)
  simp_rw [← pair_rep, hg] at hd
  exact hd

/-- Better terminal regularity propagates back. -/
theorem upgrade (h : D.Valid a) {w : F ι s} (hw : w.comp (D.P ι s) = w) (hr : r ≤ s)
    (ha : (H 3 ι).Has (-r) (D.disp a w D.L)) (hb : (H 3 ι).Has (1-r) (D.vel a w D.L)) :
    AdjSol a D.c D.b D.d D.L r (D.disp a w) (D.vel a w) := by
  obtain ⟨w', e⟩ := extends_rep (w := D.pull a w D.L) hr ha hb
  rw [h.pull_end] at e
  have hh t ht := coords_eq hr (h.pull_extend hr e (t := t) ht)
  exact ⟨(h.disp_cont w').congr (fun t ht => (hh t ht).1),
    (h.vel_cont w').congr (fun t ht => (hh t ht).2), (h.sol hw).ext, (h.sol hw).der⟩

/-- Extension of the functional jump means more regular coordinate jumps. -/
theorem jump {w : F ι s} (hr : r ≤ s)
    (hw : ∃ w' : F ι r, D.pull a w D.L - D.pull a w 0 = w'.comp ((Y ι).incl hr)) :
    (H 3 ι).Has (-r) (D.disp a w D.L - D.disp a w 0) ∧
    (H 3 ι).Has (1-r) (D.vel a w D.L - D.vel a w 0) := by
  obtain ⟨w', e⟩ := hw
  obtain ⟨ha, hb⟩ := coords_eq hr e
  rw [α, get_sub] at ha
  rw [β, get_sub] at hb
  change D.disp a w D.L - D.disp a w 0 = _ at ha
  change D.vel a w D.L - D.vel a w 0 = _ at hb
  exact ⟨ha.symm ▸ (α w').property, hb.symm ▸ (β w').property⟩

/-! ## No defect -/

variable {b : ℋ (LinearEq ι)} (h : D.Valid a)
  (hb : Ev (D.Valid b)) (hc : JetsCv 100 univ b a)
include h hb hc

set_option backward.isDefEq.respectTransparency.types false in
/-- Weak-null terminal data stay weak-null in the varying family:
each fixed datum we test against goes forward to strongly converging data. -/
theorem weak_back {w : ℋ (F ι s)} (hn : Ev (‖w‖ = 1)) (hw : ∀ x, Cv (w x) 0)
    {t : ℋ ℝ} (ht : Ev (t ∈ Icc 0 D.L)) :
    Weak (H 3 ι) (-s) (D.disp b w t) ∧ Weak (H 3 ι) (1-s) (D.vel b w t) := by
  obtain ⟨_, _, ht'⟩ := (isCompact_Icc (a := 0) (b := D.L)).ultrafilter_le_nhds' (curU.map @t) ht
  have g := Conv.tail ⟨h, hb, hc⟩ s ht ht'
  have hn' : Spectral.Bound (@w) curU := ⟨1, hn.mono fun h => h.le⟩
  have hb' : ∃ C, Ev (‖D.pull b w t‖ ≤ C) := hn'.comp g.bound
  have hw' (x) : Cv (D.pull b w t x) 0 := hn'.joint (g.strong x) (hw _)
  have hp : (H 3 ι).Proper := (proper_tor 3).pi ι
  exact ⟨weak_get _ _ _ hp rfl hb' hw', weak_get _ _ _ hp (by ring) hb' hw'⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Use `adj_small` (weak-null + small seam jump implies small, when
we have exclusion) to rule out defective terminal data. -/
theorem noDefect [DecidableEq ι]
    (hp : ∀ e, (flow a e).dual.NoPoly D.d D.L (-s)) : D.NoDefect b s := by
  intro w hn hP hw hj
  have he : Ev (D.pull b w D.L = w) := by
    evt [hb]
    exact hb.pull_end _
  have hj' : Cv (D.pull b w D.L - D.pull b w 0) 0 := by
    refine hj.congr' ?_
    evt [he]
    rw [he]
    rfl
  obtain ⟨ha, hb'⟩ := adj_small h.osc (by evt [hb]; exact hb.osc) hc hp
    (by evt [hb, hP]; exact hb.sol hP) (fun _ => h.weak_back hb hc hn hw)
    (small_sub _ _ _ hj') (small_sub _ _ _ hj') D.L (Ev.all h.right)
  have cv : Cv w 0 := (small_rep ha hb').congr' he
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm hn))
    (tendsto_zero_iff_norm_tendsto_zero.mp cv))

end Valid
end Drum

namespace Echo

/-- Below threshold: no weak adjoint defect (including under small
coefficient perturbations). This will give stable surjectivity. -/
public theorem noDefect (h : Echo D T)
    {b : ℋ (LinearEq IdS)} (hb : Ev (D.Valid b)) (hc : JetsCv 100 univ b T.wave)
    (hs : 1 ≤ s) (hs' : s ≤ c.r) : D.NoDefect b s :=
  h.valid.noDefect hb hc (h.noPoly hs hs')

/-! ## Adjoint flux regularity -/

private theorem pair_up (hu : s+r = 0) (u v : V 3 ι) :
    (H 3 ι).pair (up s u) (up r v) = (H 3 ι).pair u v := by
  trans (H 3 ι).pair u (up s (up r v))
  · apply tsum_congr
    rintro ⟨i, k⟩
    change conj ((_ : ℝ) • u i k) * up r v i k = conj (u i k) * ((_ : ℝ) • up r v i k)
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
    ring
  · rw [up_up, hu, up_zero]

variable [c.Ready] (h : Echo D T)
include h

theorem cross {a b : ℝ → V 3 IdS}
    (hs : AdjSol T.wave D.c D.b D.d D.L (c.r+1) a b)
    (ha : (H 3 IdS).Has (1-c.r) (a D.L - a 0)) (hb : (H 3 IdS).Has (2-c.r) (b D.L - b 0))
    (hf : Crossing.Flux T (up (1-c.r) (a D.L)) (up (1-c.r) (b D.L))) :
    (H 3 IdS).Has (-c.r : ℝ) (a D.L) ∧ (H 3 IdS).Has (1-c.r) (b D.L) := by
  obtain ⟨y, hy, ha', hb'⟩ := adj_extract h.valid.osc hs ha hb
  rw [h.ball] at hy
  rw [h.period] at hf hy ha' hb' ⊢
  have hh := Crossing.crossing h.good h.red hy ha' hb' hf
  rwa [has_up, has_up, show (-1 : ℝ)+(1-c.r) = -c.r by ring, zero_add] at hh

/-- Flux regularity for the pulse tests.
A functional at level r+1, on the projected space, with jump extending
to low level s: if its asymptotic pairing against each profile's pulses
vanishes, then the functional itself extends to s.

Cross the critical exponent using `Crossing`: go from acting at r+1
to acting at r. Propagate the improvement back along the interval.
Now we have access to exclusion; apply `adj_upgrade` to reach s. -/
public theorem fluxReg (hs : 1 ≤ s) (hs' : s ≤ c.r - 1)
    (J : {φ // Source.Valid φ} → ℕ → (Y IdS).Space (c.r+1))
    (he : ∀ p n, (J p n).val = T.test p.val n) :
    D.FluxReg T.wave (show s ≤ c.r+1 by linarith only [hs']) J := by
  intro w hw hj ht
  obtain ⟨ha, hb⟩ := Drum.Valid.jump (a := T.wave) (w := w) (show s ≤ c.r+1 by linarith only [hs'])
    (by rw [h.valid.pull_end]; exact hj)
  rw [← h.valid.pull_end w] at ht ⊢
  obtain ⟨ha', hb'⟩ := h.cross (h.valid.sol hw)
    (ha.lower (by linarith only [hs'])) (hb.lower (by linarith only [hs'])) (by
      intro φ hφ
      refine (ht ⟨φ, hφ⟩).congr (fun n => ?_)
      rewrite [← pair_rep, adjPair, he, pair_up (by ring), pair_up (by ring)]
      rfl)
  have sol := adj_upgrade h.valid.osc (h.valid.upgrade hw (by linarith only) ha' hb')
    (fun k hk => h.noPoly (hs.trans hk.1) hk.2) ha hb
  exact extends_rep _ (sol.disp.has h.valid.right) (sol.vel.has h.valid.right)

end Echo

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render
