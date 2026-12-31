module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light.Hamilton
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light.Beam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Transversality at the null face

For an affine causal segment in the core the depth differential, applied
to its velocity, is strictly negative not only in the interior but
also at the face, provided it starts in positive depth and has nonzero
velocity.

Indeed, a tangent arrival would have vanishing depth and tangential
momentum. But vanishing of this pair propagates by ODE uniqueness:
its derivative is given by a C¹ function of all phases, and is
zero whenever the pair vanishes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open _root_.Set _root_.Filter Topology
open scoped _root_.Matrix Matrix.Norms.Elementwise unitInterval
sb_fix_matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

public lemma unique (f : E × F → E) (param : ℝ → F) {x y : ℝ → E} {s u : ℝ}
    (hx : ∀ t ∈ I, ContDiffAt ℝ 1 f (x t, param t) ∧ HasDerivWithinAt x (f (x t, param t)) I t)
    (hy : ∀ t ∈ I, ContDiffAt ℝ 1 f (y t, param t) ∧ HasDerivWithinAt y (f (y t, param t)) I t)
    (hc : ContinuousOn param I)
    (hs : s ∈ I) (e : x s = y s) (hu : u ∈ I) : x u = y u := by
  have cx : ContinuousOn x I := fun _ ht => (hx _ ht).2.continuousWithinAt
  have cy : ContinuousOn y I := fun _ ht => (hy _ ht).2.continuousWithinAt
  have hk := (isCompact_Icc.image_of_continuousOn (cx.prodMk hc)).union
    (isCompact_Icc.image_of_continuousOn (cy.prodMk hc))
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := f) hk (by
    intro p hp
    have cd : ContDiffAt ℝ 1 f p := by
      rcases hp with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact (hx _ ht).1
      · exact (hy _ ht).1
    obtain ⟨C, U, hU, hl⟩ := cd.exists_lipschitzOnWith
    exact ⟨C, U, mem_nhdsWithin_of_mem_nhds hU, hl⟩)
  have sub := ordConnected_Icc.uIcc_subset hs hu
  have hd (t) (ht : t ∈ uIcc s u) :
      ‖f (x t, param t) - f (y t, param t)‖ ≤ C * ‖x t - y t‖ + 0 := by
    have hr := hC.dist_le_mul (x t, param t) (.inl ⟨t, sub ht, rfl⟩)
      (y t, param t) (.inr ⟨t, sub ht, rfl⟩)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at hr
    rwa [add_zero, ← dist_eq_norm, ← dist_eq_norm]
  have hr := norm_le_gronwall
    (fun t ht => ((hx _ (sub ht)).2.sub (hy _ (sub ht)).2).mono sub) le_rfl hd
  simp only [Pi.sub_apply] at hr
  rwa [gronwallBound_ε0, e, sub_self, norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hr

end

variable {B : Box} {K : Set (V 4)} {a : Arc} {x : V 4} {t : ℝ}

@[expose] public def Arc.mom (a : Arc) (B : Box) (t : ℝ) :=
  B.g.mat (a.x t) *ᵥ a.v t

public lemma Beam.dm [CurvatureAPI] (ha : Beam B.g K a) (hx : a.x t ∈ B.domain) (ht : t ∈ I) :
    HasDerivWithinAt (a.mom B) (force B (a.x t) (a.v t)) I t := by
  have m : Coord.IsMetricAt 1 B.g.mat (a.x t) := {
    contDiffAt := (reg hx).c1
    eventually_isSymm := (near hx).mono (fun _ hx => (reg hx).dn.isSymm)
    det_ne := (reg hx).dn.det_ne }
  convert! (((reg hx).c1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt
    t (ha.dx ht)).matrix_mulVec (ha.dv ht) using 1
  unfold force
  funext i
  rw [Function.comp_apply, Pi.add_apply, ← bil_single_left, ← bil_single_left, bil_neg_right, m.bil_christApply]
  unfold pd
  ring

public lemma normal (hx : x ∈ B.domain) (hx0 : x 0 = 0) (v) :
    bil (B.g.mat x) (Far.N (B.g.mat x) x) v = Far.lapse (B.g.mat x) x * v 0 := by
  rw [(reg hx).dn.bil_N, hx0, zero_mul, add_zero]

public lemma face_causal (hx : x ∈ B.domain) (hx0 : x 0 = 0) {v} (hv : B.g.causal x v) : v 0 ≤ 0 := by
  rw [Lor.causal, (reg hx).cone] at hv
  have dn := (reg hx).dn
  rw [← mul_le_mul_iff_right₀ dn.lapse_pos, mul_zero, ← normal hx hx0]
  exact dn.good.bil_causal dn.causal_N hv

lemma axial_speed (hx : x ∈ B.domain) (hx0 : x 0 = 0) (c : ℝ) :
    sharp B x (tx c 0) 0 = 0 := by
  have dn := (reg hx).dn
  rw [← mul_right_inj' dn.lapse_pos.ne', mul_zero]
  rw [← normal hx hx0, dn.bil_comm, bil_sharp hx, dot_tx, dn.N_zero, hx0,
    neg_zero, mul_zero, zero_dotProduct, add_zero]

lemma axial_null (hx : x ∈ B.domain) (hx0 : x 0 = 0) (c : ℝ) :
    H B x (tx c 0) = 0 := by
  rw [H, dot_tx, axial_speed hx hx0, mul_zero, zero_dotProduct, add_zero, zero_div]

lemma axial_force {z : V 3} (hz : tx 0 z ∈ B.domain) (c : ℝ) :
    sp (force B (tx 0 z) (sharp B (tx 0 z) (tx c 0))) = 0 := by
  funext i
  let d : V 3 := Pi.single i 1
  have ht := (HasTan.const z d 0).tx (HasTan.id z d)
  have h := tangent_eq (tangent_H ht (HasTan.const z d (tx c 0)) hz)
    (HasTan.const z d 0)
    ((ht.diff.continuousAt.eventually (near hz)).mono (fun _ hh => axial_null hh (tx_zero ..) _))
  dsimp [d] at h
  rw [zero_dotProduct, dot_tx, zero_mul, zero_add, single_one_dotProduct,
    zero_sub, neg_eq_zero] at h
  exact h

public lemma tangent_collinear (hx : x ∈ B.domain) (hx0 : x 0 = 0) {v : V 4}
    (hv : bil (B.g.mat x) v v ≤ 0) (he : v 0 = 0) :
    ∃ r : ℝ, v = r • Far.N (B.g.mat x) x := by
  have dn := (reg hx).dn
  have hn : Far.N (B.g.mat x) x ≠ 0 := by
    intro h
    have hu := dn.dt_N
    rw [h, dotProduct_zero] at hu
    exact zero_ne_one hu
  have hem := normal hx hx0 v
  rw [he, mul_zero] at hem
  exact dn.collinear dn.causal_N.1 hn hv hem

lemma tangent_momentum (hx : x ∈ B.domain) (hx0 : x 0 = 0) {v : V 4}
    (hv : bil (B.g.mat x) v v ≤ 0) (he : v 0 = 0) :
    sp (B.g.mat x *ᵥ v) = 0 := by
  have dn := (reg hx).dn
  obtain ⟨r, rfl⟩ := tangent_collinear hx hx0 hv he
  funext i
  change (B.g.mat x *ᵥ _) i.succ = 0
  rw [← bil_single_left, dn.bil_comm, bil_smul_left, normal hx hx0,
    Pi.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero _)), mul_zero, mul_zero]

/-- RHS for (depth, tangential momentum), regarding the remaining
components of position and momentum as parameters. -/
def field (B : Box) (p : (ℝ × V 3) × (V 3 × ℝ)) : ℝ × V 3 :=
  let x := tx p.1.1 p.2.1
  let v := sharp B x (tx p.2.2 p.1.2)
  (v 0, sp (force B x v))

lemma cd_field (p : (ℝ × V 3) × (V 3 × ℝ)) (h : tx p.1.1 p.2.1 ∈ B.domain) :
    ContDiffAt ℝ 1 (field B) p := by
  have hx : ContDiffAt ℝ 1 (fun p => tx p.1.1 p.2.1) p :=
    contDiffAt_fst.fst.tx contDiffAt_snd.fst
  have hv := cd_sharp hx (contDiffAt_snd.snd.tx contDiffAt_fst.snd) h
  exact (contDiffAt_pi.mp hv 0).prodMk (cd_force hx hv h)

lemma field_zero {p : V 3 × ℝ} (h : tx 0 p.1 ∈ B.domain) : field B (0, p) = 0 :=
  Prod.ext (axial_speed h (tx_zero ..) _) (axial_force h _)

lemma invariant [CurvatureAPI] (ha : Beam B.g K a) (r : B.Regular) (hk : K ⊆ B.core)
    (h0 : 0 < a.x 0 0) (ht : t ∈ I) :
    (a.x t 0, sp (a.mom B t)) ≠ (0 : ℝ × V 3) := by
  let p (s : ℝ) := (a.x s 0, sp (a.mom B s))
  let q (s : ℝ) := (sp (a.x s), a.mom B s 0)
  have hx s := r.through (hk (ha.mem s))
  intro e
  suffices hu : p 0 = 0 from h0.ne' (congrArg Prod.fst hu)
  refine unique (field B) q (y := fun _ => 0) ?_ ?_ ?_ ht e unitInterval.zero_mem
  · intro s hs
    constructor
    · apply cd_field
      simpa only [p, q, tx_sp] using hx s
    simp only [field, p, q, tx_sp, Arc.mom, sharp_lower (hx s)]
    exact (hasDerivWithinAt_pi.mp (ha.dx hs) 0).prodMk (ha.dm (hx s) hs).sp
  · intro s _
    have h : tx 0 (sp (a.x s)) ∈ B.domain := by
      have hs := hk (ha.mem s)
      apply r.through
      simp only [Box.core, Far.core, mem_ofPred, Far.t, tx_zero, sp_tx]
      exact ⟨hs.1, ⟨le_rfl, r.G_pos.le⟩, hs.2.2⟩
    refine ⟨cd_field _ h, ?_⟩
    rw [field_zero h]
    exact hasDerivWithinAt_const ..
  · intro s hs
    exact ((ha.dx hs).sp.prodMk
      (hasDerivWithinAt_pi.mp (ha.dm (hx s) hs) 0)).continuousWithinAt

/-- Nonstationary rays from positive depth are transverse throughout,
including any arrival at depth zero. -/
public theorem Beam.transverse [CurvatureAPI] (ha : Beam B.g K a)
    (r : B.Regular) (hk : K ⊆ B.core) (h0 : 0 < a.x 0 0)
    (ht : t ∈ I) (hne : a.v t ≠ 0) :
    a.v t 0 < 0 := by
  have hx := r.through (hk (ha.mem t))
  rcases (hk (ha.mem t)).2.1.1.eq_or_lt with e | hp
  · refine (face_causal hx e.symm (ha.causal t)).lt_of_ne fun he => ?_
    exact invariant ha r hk h0 ht (Prod.ext e.symm
      (tangent_momentum hx e.symm ((ha.causal t).1) he))
  · have h := ha.causal t
    rw [Lor.causal, (reg hx).cone] at h
    have hv := (reg hx).dn.temporal_neg_Y hp _ h hne
    rwa [neg_dotProduct, single_one_dotProduct, neg_pos] at hv

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light
