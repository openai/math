module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Einstein condition at the wall

First compactification identity, by continuity from the physical side.
Used for the geodesic defining gauge and for computing expansions.

Also: `Local.tendsto_kretsch`, a curvature limit used to distinguish
spacetimes. Also `HemAPI` for smoothness of the boundary 2-jet
in geodesic defining gauge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

namespace BoundaryLaw
open SmoothBranching.Extensions
open scoped TensorRing.Gen
open Coord

/-- Regularity up to the boundary. -/
structure Fields (r : ℕ∞ω) (h : V 4 → Mat 4 4) (z : V 4 → ℝ) (x : V 4) : Prop where
  metric : IsMetricAt r h x
  cd : ContDiffAt ℝ r z x

/-- Equations on the physical side. -/
structure Phys (h : V 4 → Mat 4 4) (z : V 4 → ℝ)
    (g : V 4 → Mat 4 4) (x : V 4) : Prop where
  fields : Fields 2 h z x
  ne : z x ≠ 0
  eq : ∀ᶠ y in 𝓝 x, h y = z y ^ 2 • g y
  metric : IsMetricAt 2 g x
  ric : ricci g x = (-3 : ℝ) • g x

variable {h g : V 4 → Mat 4 4} {z : V 4 → ℝ} {x : V 4} {r s : ℕ∞ω}

lemma Fields.of_le (u : Fields r h z x) (hs : s ≤ r) : Fields s h z x :=
  ⟨u.metric.of_le hs, u.cd.of_le hs⟩

section
variable (h z x)

def A : Mat 4 4 := hessian h z x + z x • schouten h x

def σ : ℝ := ((h x)⁻¹ * A h z x).trace / 4

def Q : ℝ := bil (h x) (gradUp h z x) (gradUp h z x)

structure Identities : Prop where
  hessian_eq : A h z x = σ h z x • h x
  normal_sq : Q h z x = 1 + 2 * z x * σ h z x

end

lemma Fields.bil_normal (u : Fields r h z x) (v : V 4) :
    bil (h x) v (gradUp h z x) = ∑ i, pd i z x * v i := by
  rw [bil, gradUp, mulVec_inv_mulVec₀ u.metric.det_ne, dotProduct_comm]
  rfl

lemma Fields.Q_eq (u : Fields r h z x) :
    Q h z x = ∑ i, pd i z x * gradUp h z x i :=
  u.bil_normal _

lemma Fields.cd_A (u : Fields r h z x) (hs : s+2 ≤ r) : ContDiffAt ℝ s (A h z) x := by
  have hu : s+1+1 ≤ r := (add_assoc s 1 1).le.trans hs
  have hu' := (self_le_add_right _ _).trans hu
  have hc := u.metric.christ_contDiffAt hu'
  refine ContDiffAt.add ?_ ((u.cd.of_le ((self_le_add_right _ _).trans hs)).smul
    (u.metric.schouten_contDiffAt hs))
  refine contDiffAt_matrix.mpr fun i j => ((u.cd.pd j hu).pd i le_rfl).sub
    (ContDiffAt.sum fun a _ => ?_)
  exact (contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hc a) i) j).mul (u.cd.pd a hu')

lemma Fields.cd_σ (u : Fields r h z x) (hs : s+2 ≤ r) : ContDiffAt ℝ s (σ h z) x := by
  have hh := u.metric.contDiffAt.of_le ((self_le_add_right _ _).trans hs)
  have hm := (hh.matrix_inv u.metric.det_ne).matrix_mul (u.cd_A hs)
  exact (ContDiffAt.sum fun i _ => hm.matrix_elem i i).div_const _

lemma Fields.cd_gradUp (u : Fields r h z x) (hs : s+1 ≤ r) :
    ContDiffAt ℝ s (gradUp h z) x :=
  ((u.metric.contDiffAt.of_le ((self_le_add_right _ _).trans hs)).matrix_inv
    u.metric.det_ne).matrix_mulVec (contDiffAt_pi.mpr fun i => u.cd.pd i hs)

lemma Fields.cd_Q (u : Fields r h z x) (hs : s+1 ≤ r) : ContDiffAt ℝ s (Q h z) x := by
  have hn := u.cd_gradUp hs
  have hm := (u.metric.contDiffAt.of_le ((self_le_add_right _ _).trans hs)).matrix_mulVec hn
  unfold Q bil dotProduct
  exact ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hn i).mul (contDiffAt_pi.mp hm i)

lemma Phys.schouten_phys (p : Phys h z g x) :
    schouten g x = (-1/2 : ℝ) • g x :=
  ((p.metric.schouten_eq_iff _).mpr p.ric).trans (by norm_num)

lemma Phys.identities [ConformalAPI] (p : Phys h z g x) : Identities h z x := by
  have c := p.fields.metric.conformal_schouten p.metric p.fields.cd p.ne p.eq
  rw [p.schouten_phys, smul_sub, smul_smul, show 2 * z x ^ 2 * (-1 / 2) = -(z x ^ 2) by ring,
    neg_smul, ← p.eq.self_of_nhds, ← p.fields.Q_eq] at c
  have a : (2 * z x) • A h z x = (Q h z x - 1) • h x := by
    rw [A, smul_add, smul_smul, mul_assoc, ← sq, sub_smul, one_smul]
    rw [← sub_add_cancel ((2 * z x) • hessian h z x) (Q h z x • h x), ← c]
    abel
  have b := congrArg (fun m => ((h x)⁻¹ * m).trace) a
  simp only [Matrix.mul_smul, mat_inv_mul p.fields.metric.det_ne, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat] at b
  have e : Q h z x = 1 + 2 * z x * σ h z x := by
    unfold σ
    linear_combination -b / 4
  refine ⟨(smul_right_inj (mul_ne_zero two_ne_zero p.ne)).mp ?_, e⟩
  rw [a, e, add_sub_cancel_left, smul_smul]

lemma Fields.identities_of_freq (u : Fields 2 h z x)
    (hp : ∃ᶠ y in 𝓝 x, Identities h z y) :
    Identities h z x := by
  have ha := (u.cd_A (s := 0) (by decide)).continuousAt
  have hs := (u.cd_σ (s := 0) (by decide)).continuousAt
  have hq := (u.cd_Q (s := 0) (by decide)).continuousAt
  exact ⟨tendsto_nhds_unique_of_frequently_eq ha
    (hs.smul u.metric.contDiffAt.continuousAt) (hp.mono fun _ h => h.hessian_eq),
    tendsto_nhds_unique_of_frequently_eq hq
      (continuousAt_const.add ((continuousAt_const.mul u.cd.continuousAt).mul hs))
      (hp.mono fun _ h => h.normal_sq)⟩

lemma Phys.weyl_eq [ConformalAPI] (p : Phys h z g x) :
    weyl h x = z x ^ 2 • weyl g x :=
  p.fields.metric.conformal_weyl p.metric p.fields.cd p.ne p.eq

/-! ### Curvature limit -/
open Curvature

/-- Dimensionless curvature, regular up to z = 0. -/
def scaled (h : V 4 → Mat 4 4) (z : V 4 → ℝ) (x : V 4) : T4 4 :=
  z x ^ 2 • weyl h x + (-1/2 : ℝ) • kulkarni (h x) (h x)

lemma Phys.scaled_eq [ConformalAPI] (p : Phys h z g x) :
    scaled h z x = (z x ^ 2 * z x ^ 2) • riemann g x := by
  rw [scaled, p.weyl_eq, weyl, p.schouten_phys, kulkarni_smul,
    smul_smul, smul_sub, p.eq.self_of_nhds, smul_kulkarni, kulkarni_smul]
  rw [smul_smul, smul_smul, smul_smul, mul_assoc (-1 / 2), mul_comm _ (-1 / 2),
    sub_add_cancel]

lemma rescale_curvature (G : Mat 4 4) (R : T4 4) {c : ℝ} (hc : c ≠ 0) :
    k (c • G) ((c*c) • R) = k G R := by
  have e (T : T4 4) : raise (c • G) ((c*c) • T) = raise G T := by
    funext i j a b
    simp only [raise, inv_smul, Matrix.smul_apply, Pi.smul_apply]
    tensor_ring [inv_mul_cancel₀ hc]
  rw [k, e, show swapped ((c*c) • R) = (c*c) • swapped R from rfl, e]
  rfl

lemma Phys.K_eq [ConformalAPI] (p : Phys h z g x) :
    K g x = k (h x) (scaled h z x) := by
  rw [p.scaled_eq, p.eq.self_of_nhds, rescale_curvature _ _ (pow_ne_zero _ p.ne)]
  rfl

lemma k_kulkarni (G : Mat 4 4) (hd : G.det ≠ 0) (hs : G.IsSymm) :
    k G ((-1/2 : ℝ) • kulkarni G G) = 24 := by
  let R := (-1/2 : ℝ) • kulkarni G G
  have e : swapped R = R := by
    funext i j a b
    exact congrArg ((-1/2 : ℝ) • ·) (kulkarni_swap hs hs a b i j)
  let d (i a : Fin 4) : ℝ := if i = a then 1 else 0
  have r (i j a b : Fin 4) :
      raise G R i j a b = d i b * d j a - d i a * d j b := by
    simp only [raise, R, Pi.smul_apply, kulkarni, d]
    tensor_ring! [inv_mul_delta hd]
  change k G R = _
  rw [k, e]
  simp only [contract, r, d]
  tensor_ring

lemma Fields.tendsto_k (u : Fields 2 h z x) (hz : z x = 0) :
    Tendsto (fun y => k (h y) (scaled h z y)) (𝓝 x) (𝓝 24) := by
  have e : k (h x) (scaled h z x) = 24 := by
    rw [scaled, hz, sq, mul_zero, zero_smul, zero_add,
      k_kulkarni _ u.metric.det_ne u.metric.isSymm]
  have hu := u.of_le (s := 0) (by decide)
  have hh := hu.metric.contDiffAt
  have hr : ContDiffAt ℝ 0 (scaled h z) x :=
    ((hu.cd.pow 2).smul (u.metric.weyl_contDiffAt (by decide))).add
      ((contDiffAt_const (c := (-1/2 : ℝ))).smul (hh.kulkarni hh))
  have ht := contDiffAt_matrix.mp (hh.matrix_inv hu.metric.det_ne)
  simp only [contDiffAt_pi] at hr
  have cd : ContDiffAt ℝ 0 (fun y => k (h y) (scaled h z y)) x := by
    unfold k contract raise swapped
    exact ContDiffAt.sum fun _ _ => ContDiffAt.sum fun _ _ =>
      ContDiffAt.sum fun _ _ => ContDiffAt.sum fun _ _ =>
      (ContDiffAt.sum fun _ _ => ContDiffAt.sum fun _ _ =>
        ((ht _ _).mul (ht _ _)).mul (hr _ _ _ _)).mul
      (ContDiffAt.sum fun _ _ => ContDiffAt.sum fun _ _ =>
        ((ht _ _).mul (ht _ _)).mul (hr _ _ _ _))
  rw [← e]
  exact cd.continuousAt

end BoundaryLaw

open BoundaryLaw

variable {M : Mfd 4} {W : Wall M} {k : ℕ∞ω} {U : Set M}

lemma compactMat_eq {x : M} (hx : 0 < W.Ω x) : W.h.mat x = W.Ω x ^ 2 • W.g.mat x := by
  rw [Lor.mat, Lor.mat, g_cone hx]
  exact (smul_inv_smul₀ (pow_ne_zero 2 hx.ne') _).symm

namespace Local

/-- Test the physical equation in a chart. -/
lemma pull_phys [CurvatureAPI] (w : W.Local k U)
    {x : V 4} {h : V 4 → Mat 4 4} {z : V 4 → ℝ} {f : V 4 → M}
    (u : Fields 2 h z x)
    (hf : CdAt (flat 4) M 3 f x) (hd : (jac (flat 4) M f x).det ≠ 0)
    (hx : f x ∈ interior U) (hz : z x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, h y = z y ^ 2 • (flat 4).pullback M f W.g.mat y) :
    Phys h z ((flat 4).pullback M f W.g.mat) x := by
  have hg := (w.einstein.isMetricAt hx).of_le w.low
  refine ⟨u, hz, he, Mfd.isMetricAt_flat_iff.mp (hg.pullback hf hd), ?_⟩
  rw [← Mfd.ricci_flat, hg.ricci_pullback hf hd, Mfd.pullback, Mfd.pullback,
    w.einstein.ricci _ hx, smul_pull]

variable {p x : M}

lemma chart_fields (w : W.Local k U) (hx : x ∈ U) (hp : x ∈ (M.chart p).source) :
    Fields k (M.inChart W.h.mat (M.chart p)) (W.Ω ∘ (M.chart p).symm) (M.chart p x) :=
  ⟨(w.isMetricAt hx).chart hp,
    contDiffAt_pi.mp ((w.cdNear.cdAt hx).contDiffAt hp (line.mem _)) 0⟩

variable [CurvatureAPI]

lemma chart_phys (w : W.Local k U) (hx : x ∈ interior U)
    (hp : x ∈ (M.chart p).source) :
    Phys (M.inChart W.h.mat (M.chart p)) (W.Ω ∘ (M.chart p).symm)
      (M.inChart W.g.mat (M.chart p)) (M.chart p x) := by
  have hu := interior_subset hx
  have hc : CdAt (flat 4) M 3 (M.chart p).symm (M.chart p x) :=
    cdAt_chart_symm ((w.reg.cdAt hu).of_le (add_le_add_left w.low 1)) hp
  refine w.pull_phys ((w.chart_fields hu hp).of_le w.low) hc
    ((M.isChart p).det_jac_symm_ne ((M.chart p).map_source hp)) ?_ ?_ ?_
  · rwa [(M.chart p).left_inv hp]
  · rw [Function.comp_apply, (M.chart p).left_inv hp]
    exact (w.pos hx).ne'
  · filter_upwards [((M.chart p).tendsto_symm hp).eventually (isOpen_interior.mem_nhds hx)]
      with y hy
    rw [Mfd.inChart, Mfd.pullback, Mfd.pullback, compactMat_eq (w.pos hy), smul_pull]
    rfl

variable [ConformalAPI]

lemma chart_identities (w : W.Local k U) (hx : x ∈ U) (hp : x ∈ (M.chart p).source) :
    Identities (M.inChart W.h.mat (M.chart p)) (W.Ω ∘ (M.chart p).symm) (M.chart p x) := by
  refine ((w.chart_fields hx hp).of_le w.low).identities_of_freq ?_
  rw [← (M.chart p).map_nhds_eq hp, frequently_map]
  have f := mem_closure_iff_frequently.mp (w.closure hx)
  exact (f.and_eventually ((M.chart p).open_source.mem_nhds hp)).mono fun _ hy =>
    (w.chart_phys hy.1 hy.2).identities

/-- For `FGAPI.hessian_eq` and `normal_sq`. -/
lemma equations (w : W.Local k U) (hx : x ∈ U) :
    (M.hessian W.h.mat W.Ω x + W.Ω x • M.schouten W.h.mat x = W.lap x • W.h.mat x) ∧
    bil (W.h.mat x) (W.normal x) (W.normal x) = 1 + 2 * W.Ω x * W.lap x := by
  obtain ⟨h₁, h₂⟩ := w.chart_identities hx (M.mem x)
  simp only [BoundaryLaw.σ, BoundaryLaw.A, BoundaryLaw.Q, Function.comp_apply,
    (M.chart x).left_inv (M.mem x), M.inChart_center] at h₁ h₂
  exact ⟨h₁, h₂⟩

end Local

private lemma kretsch_preferred [KAPI] {g : Lor M} (h : g.Regular 2 U) {p x : M}
    (hx : x ∈ U) (hp : x ∈ (M.chart p).source) :
    g.kretsch x = Coord.K (M.inChart g.mat (M.chart p)) (M.chart p x) := by
  -- Restrict chart to region with C³ atlas.
  have hc : IsChart M 3 ((M.chart p).restr U) := by
    constructor
    · intro y hy
      rw [OpenPartialHomeomorph.restr_source, h.isOpen.interior_eq] at hy
      exact (cdAt_chart (h.reg.cdAt (h.isOpen.mem_nhds hy.2)) hy.1).cdWithinAt
    · intro y hy
      rw [OpenPartialHomeomorph.restr_target, h.isOpen.interior_eq] at hy
      have ha := cdAt_chart_symm (h.reg.cdAt (h.isOpen.mem_nhds hy.2))
        ((M.chart p).map_target hy.1)
      rw [(M.chart p).right_inv hy.1] at ha
      exact ha.cdWithinAt
  exact h.kretsch_chart (e := (M.chart p).restr U) hx hc (by
    rw [OpenPartialHomeomorph.restr_source, h.isOpen.interior_eq]
    exact ⟨hp, hx⟩)

/-- Physical Kretschmann scalar tends to its value on empty AdS. -/
theorem Local.tendsto_kretsch [CurvatureAPI] [ConformalAPI] [KAPI]
    (w : W.Local k U) {x} (hx : x ∈ W.face U) :
    Tendsto W.g.kretsch (𝓝[interior U] x) (𝓝 24) := by
  have e : (W.Ω ∘ (M.chart x).symm) (M.chart x x) = 0 := by
    rw [Function.comp_apply, (M.chart x).left_inv (M.mem x), hx.2]
  have h := ((w.chart_fields hx.1 (M.mem x)).of_le w.low).tendsto_k e
  refine (h.comp (((M.chart x).continuousAt (M.mem x)).tendsto.mono_left
    nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((M.chart x).open_source.mem_nhds (M.mem x)),
    self_mem_nhdsWithin] with y hp hy
  exact ((kretsch_preferred (w.einstein.toRegular.of_le w.low) hy hp).trans
    (w.chart_phys hy hp).K_eq).symm

/-- The universal boundary 2-jet is smooth, also with finite ambient regularity. -/
class HemAPI : Prop where
  gammaTwo_eq (q) :
    gammaTwo q = (-1/2 : ℝ) • cylMetric q - Matrix.single 0 0 1
  contDiffAt_pds {M : Mfd 4} {W : Wall M} {c : Collar M} {k r U}
    (hc : c.Valid W r U) (h : W.Local k U) (hk : 16 ≤ k)
    {n : ℕ} {F : V 4 → FGStrip} {z : V n → V 4} {x}
    (hF : CdAt (flat 4) FGStrip ∞ F (z x)) (hz : ContDiffAt ℝ ∞ z x)
    (hd : F (z x) ∈ c.D) (hface : ∀ᶠ y in 𝓝 x, (F (z y)).1 = 0)
    {l : List (Fin 4)} (hl : l.length ≤ 2) :
    ContDiffAt ℝ ∞ (pds l ((flat 4).pullback FGStrip F (c.h W).mat) ∘ z) x

export HemAPI (gammaTwo_eq)

namespace Collar.Valid
export HemAPI (contDiffAt_pds)
end Collar.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall
