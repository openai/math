module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Fan.Expands
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone

/-!
# Local optical model for area growth at a crease

Shared by VI.A and VI §21. Work near a patch of the last cut. Input:

* Optical position formula up to the face, with contact and first derivative control.
* Cut with active slopes and support theory. Short rays of inactive supporting slopes
  embed injectively into the rim.
* A scalar projection gap at one angle.

Then the rim is nonempty, and in fact exhibits area growth, once realized
in physical space with expected conformal scaling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Fan

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise

/-- Face points in raw coordinates; depth parameterized by y, with x = y^M;
ray position with C¹ coefficients across y=0. -/
structure Model where
  g : Lor (flat 4)
  x : V 4 → ℝ
  M : ℕ
  face : Event → V 4
  vel : Strip → V 4

namespace Model

variable (m : Model)

/-- Position at ray-depth from label. -/
def F (p : Strip) := m.face p.2.1 + p.1 ^ m.M • m.vel p

structure Leg (p : Strip) : Prop where
  depth : m.x (m.F p) = p.1 ^ m.M
  causal : m.g.causal (m.F p) (-fderiv ℝ m.F p (1, 0))
  nonzero : fderiv ℝ m.F p (1, 0) ≠ 0
  contact : ∀ d : Strip, d.2.1.1 = p.2.2 ⬝ᵥ d.2.1.2 →
    bil (m.g.mat (m.F p)) (fderiv ℝ m.F p (1, 0)) (fderiv ℝ m.F p d) = 0

def Tip (l : Label) : Prop :=
  let g := m.g.mat (m.face l.1)
  let v := m.vel (0, l)
  bil g v v = 0 ∧
  ∃ k > 0, ∀ d : Event,
    bil g v (fderiv ℝ m.face l.1 d) = k * (d.1 - l.2 ⬝ᵥ d.2)

structure Optical (q : Event) : Prop where
  order : 0 < m.M
  cont : ContinuousAt m.g.mat (m.face q)
  good : ∀ᶠ p in 𝓝 (m.face q), Lorentz (m.g.mat p)
  cd : ContDiffAt ℝ 1 m.face q
  cd_vel : ∀ a, ContDiffAt ℝ 1 m.vel (0, q, a)
  tip : ∀ a, m.Tip (q, a)
  leg : ∀ a, ∀ᶠ p in 𝓝 ((0 : ℝ), q, a), 0 < p.1 → m.Leg p

/-- Local embedding into rim along inactive (artificial) slopes with common support control. -/
def Into (rim : Set (V 4)) (L : Set Label) : Prop :=
  ∀ l ∈ L, ∃ T ∈ 𝓝 ((0 : ℝ), l),
    let S := T ∩ (Ioi 0 ×ˢ L)
    InjOn m.F S ∧ MapsTo m.F S rim

structure Ready (φ : Ang → ℝ) (active : Ang → Set Ang)
    (rim : Set (V 4)) : Prop where
  data : CutData φ active
  gap : ∃ z v r, Gap (active z) v r
  optical : ∀ z, m.Optical (φ z, z)
  into : ∀ C U, m.Into rim (labels φ active C U)

variable {N : Mfd 4}

/-- Representation in physical space. -/
structure Realizes (q : Event) (rim : Set (V 4))
    (g : Lor N) (U EH : Set N) (e : V 4 → N) : Prop where
  inj : InjOn e rim
  maps : MapsTo e rim (U ∩ EH)
  conformal :
    ∃ R > 0, ∀ᶠ p in 𝓝 (m.face q), p ∈ rim → 0 < m.x p →
      CdAt (flat 4) N 1 e p ∧
      ∃ a : ℝ, R ≤ m.x p * a ∧
        (g.cone (e p)).pull (jac (flat 4) N e p) = (m.g.cone p).scale (a ^ 2)
  escape : ∀ K ⊆ U, IsCompact K →
    ∀ᶠ p in 𝓝 (m.face q), p ∈ rim → e p ∉ K

end Model

class ModelAPI : Prop where
  nonempty {m : Model} {φ active rim} :
    m.Ready φ active rim → rim.Nonempty
  expands {m : Model} {φ active rim}
      {N : Mfd 4} {g : Lor N} {U EH e} :
    m.Ready φ active rim →
    (∀ z, m.Realizes (φ z, z) rim g U EH e) →
    Expands g U EH

/-! ## Common lemmas for the proofs -/

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

namespace Aux

lemma unit_lim {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {ι : Type*} {F : Ultrafilter ι} {d : ι → E}
    (h : ∀ᶠ i in F, ‖d i‖ = 1) :
    ∃ d₀, ‖d₀‖ = 1 ∧ Tendsto d F (𝓝 d₀) := by
  simpa only [Metric.mem_sphere, dist_zero_right] using compact_lim (x := d) (u := F)
    (isCompact_sphere 0 1) (by simpa only [Metric.mem_sphere, dist_zero_right] using h)

variable {ι : Type*} {F : Filter ι}

/-- C¹ transports normalized secants. -/
lemma sec_lim {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {x d : E} {R : E → H} {D : E →L[ℝ] H}
    (hR : HasStrictFDerivAt R D x)
    {p q : ι → E} (hp : Tendsto p F (𝓝 x)) (hq : Tendsto q F (𝓝 x))
    (hd : Tendsto (fun i => ‖p i - q i‖⁻¹ • (p i - q i)) F (𝓝 d)) :
    Tendsto (fun i => ‖p i - q i‖⁻¹ • (R (p i) - R (q i))) F (𝓝 (D d)) := by
  have h := hR.isLittleO.norm_right.tendsto_inv_smul_nhds_zero
  have l := (h.comp (hp.prodMk_nhds hq)).add ((D.continuous.tendsto d).comp hd)
  simpa only [zero_add, Function.comp_apply, ← map_smul, smul_sub, sub_add_cancel] using l

lemma box {E : Type*} [TopologicalSpace E] {l : E} {p : ℝ × E → Prop}
    (h : ∀ᶠ z in 𝓝 ((0 : ℝ), l), p z) :
    ∃ b > 0, ∃ U ∈ 𝓝 l, ∀ m ∈ U, ∀ y ∈ Icc 0 b, p (y, m) := by
  obtain ⟨I, hI, U, hU, s⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨a, b, _, hb, hb'⟩ := exists_Icc_mem_subset_of_mem_nhds hI
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at hb
  exact ⟨b, hb.2, U, hU, fun m hm y hy => s ⟨hb' ⟨hb.1.le.trans hy.1, hy.2⟩, hm⟩⟩

lemma line_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  exact (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt.const_add x

lemma near_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (h : ContDiffAt ℝ 1 f x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y :=
  h.eventually (by decide)

lemma fan_zero (m : Model) (l : Label) (hM : 0 < m.M) :
    m.F (0, l) = m.face l.1 := by
  change _ + (0 : ℝ) ^ m.M • _ = _
  rw [zero_pow hM.ne', zero_smul, add_zero]

variable {m : Model}
variable {P : Strip}

lemma fan_deriv
    (df : DifferentiableAt ℝ m.face P.2.1)
    (dv : DifferentiableAt ℝ m.vel P)
    (dr : DifferentiableAt ℝ m.F P)
    (d : Label) :
    fderiv ℝ m.F P (0, d) =
      fderiv ℝ m.face P.2.1 d.1 + P.1 ^ m.M • fderiv ℝ m.vel P (0, d) := by
  have id := hasFDerivAt_id (𝕜 := ℝ) P.2
  have pr := (hasFDerivAt_const P.1 P.2).prodMk id
  have D := (dr.hasFDerivAt.comp P.2 pr).unique
    ((df.hasFDerivAt.comp P.2 id.fst).add
      ((dv.hasFDerivAt.comp P.2 pr).const_smul (P.1 ^ m.M)))
  exact DFunLike.congr_fun D d

variable {C : ℝ}

lemma mono_smul {a b : Ang} (h : b ⬝ᵥ a ≤ 2 * rem C a) (r : ℝ) :
    (r • b) ⬝ᵥ (r • a) ≤ 2 * rem C (r • a) := by
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg r)
  rw [sq, mul_assoc] at h'
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact h'.trans_eq (by simp only [rem, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ac_rfl)

lemma strict_chart {m n : ℕ} {M : Mfd m} {N : Mfd n} {f : M → N} {x : M}
    (h : CdAt M N 1 f x) :
    HasStrictFDerivAt (inCharts M N f x (f x))
      (matCL n m (jac M N f x)) (M.chart x x) := by
  rw [jac, ContinuousLinearEquiv.apply_symm_apply]
  have r := h.2 _ _ (M.mem x) (N.mem (f x))
  rw [preimage_univ, contDiffWithinAt_univ] at r
  exact r.hasStrictFDerivAt one_ne_zero

end Aux

open Aux
variable {C : ℝ}
variable {N : Mfd 4} {g : Lor N} {R : Strip → N} {A : Strip →L[ℝ] Ang}

lemma Steep.map {M : Mfd 4} {g' : Lor M} {f : N → M} {p}
    (s : Steep g R C A p) (hf : CdAt N M 1 f (R p))
    (e : (g'.cone (f (R p))).pull (jac N M f (R p)) = g.cone (R p))
    (det : (jac N M f (R p)).det ≠ 0) :
    Steep g' (f ∘ R) C A p := by
  obtain ⟨hR, D, hD, hca, hn, hl⟩ := s
  refine ⟨hf.continuousAt.comp hR, (matCL _ _ (jac N M f (R p))).comp D, ?_, ?_, ?_, ?_⟩
  · refine ((strict_chart hf).comp (f := N.chart (R p) ∘ R) p hD).congr_of_eventuallyEq ?_
    filter_upwards [hR.tendsto.eventually_mem ((N.chart (R p)).open_source.mem_nhds (N.mem _))]
      with y hy
    exact congrArg (M.chart _ ∘ f) ((N.chart _).left_inv hy)
  · rw [ContinuousLinearMap.comp_apply, ← map_neg]
    exact (Cone.pull_causal _ det).mp (e.symm ▸ hca)
  · exact mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr det) hn
  · intro d hd hn
    refine (hl d hd hn).trans_eq ?_
    change bil (g.cone (R p)).g _ _ = _
    rw [← e, Cone.pull_g]
    exact bil_pull ..

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Fan
