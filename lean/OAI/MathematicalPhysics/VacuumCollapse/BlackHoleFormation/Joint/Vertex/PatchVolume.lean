module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Conformal
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Change
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame

/-!
# The volume profile in a patch

Continuous convergence and smooth frame metric convergence suffice here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealArith

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.Coord

def vol (m : Matrix4) : ℝ := √|m.det|

lemma vol_continuous : Continuous vol := continuous_id.matrix_det.abs.sqrt

lemma vol_pull (m A : Matrix4) : vol (pull m A) = |A.det| * vol m := by
  rw [vol,det_pull,abs_mul,abs_of_nonneg (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,vol]

lemma vol_smul (m : Matrix4) (r : ℝ) : vol (r • m) = r^2 * vol m := by
  rw [vol,det_smul,Fintype.card_fin, show r ^ 4 = (r^2)^2 from pow_mul r 2 2,
    abs_mul, abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (sq_nonneg _), vol]

lemma vol_eta : vol (eta 4) = 1 := by rw [vol, det_eta]; simp

def Zoom.volume (c : Cell) (z : Zoom) (x : X) := |(jacmat z.f x).det| * vol (c.g (z.f x))

variable {c : Cell}

lemma Cell.Regular.metric (h : c.Regular) {x} (hx : x ∈ c.U) : IsMetricAt ∞ c.g x :=
  h.1.isMetricAt_flat hx

lemma Zoom.In.loc {z : Zoom} (h : z.In c) {x} (hx : x ∈ z.U) : Local z.f x :=
  ⟨cdAt_flat_iff.mp (h.2.cd.cdAt (h.2.isOpen.mem_nhds hx)), by rw [← flat_jac]; exact h.2.det _ hx⟩

lemma Zoom.In.vol (hc : c.Regular) {z : Zoom} (h : z.In c) {x} (hx : x ∈ z.U) :
    ContinuousAt (z.volume c) x :=
  (((h.loc hx).1.jacmat (r := 0) (by decide)).continuousAt.matrix_det.abs).mul
    ((vol_continuous.tendsto _).comp ((hc.metric (h.2.mapsTo hx)).contDiffAt.continuousAt.tendsto.comp
      (h.loc hx).1.continuousAt.tendsto))

abbrev Patch.model (s : Patch) := pullback s.H s.m

def Patch.unit (s : Patch) (n : ℕ) := (s.b n).len ^ 4

variable {l : Filter ℕ} {d : Device} {w : Window} {z : ℕ → Zoom} {s : Patch} {y p : X}

private lemma factor {z : Zoom} {x : X} {b : Frame} {F : X → X}
    (h : Local z.f x) (df : ContDiffAt ℝ 1 F x) (de : DifferentiableAt ℝ (b.emit d) (F x))
    (e : b.emit d ∘ F =ᶠ[𝓝 x] z.f) :
    Local F x ∧ z.volume c x / b.len ^ 4 =
      |(jacmat F x).det| * vol (b.metric c d (F x)) := by
  have j := e.jacmat_eq
  rw [jacmat_comp de (df.differentiableAt one_ne_zero)] at j
  have n := h.2
  rw [← j,det_mul] at n
  refine ⟨⟨df,(mul_ne_zero_iff.mp n).2⟩, ?_⟩
  rw [Zoom.volume, ← e.self_of_nhds, Function.comp_apply, ← j, det_mul, abs_mul, Frame.metric,
    Pi.smul_apply, vol_smul, pullback, vol_pull, inv_pow,
    ← show b.len ^ 4 = _ from pow_mul b.len 2 2, div_eq_mul_inv]
  rarith

theorem Patch.Valid.vague [l.NeBot] {q : Coeff} (hc : c.Regular)
    (hz : ∀ᶠ i in l, (z i).In c) (hu : ∀ᶠ t in l ×ˢ 𝓝 y, t.2 ∈ (z t.1).U)
    (h : s.Valid c d l z y w p)
    (sh : Shape s.model q y) :
    ∃ S ∈ 𝓝 y, Vague S l (fun n => (z n).volume c) q s.unit := by
  refine vague_change (σ := vol ∘ s.m) (s := fun n => vol ∘ s.metric c d n) h.read ?_ ?_ ?_ ?_ ?_
  · have rt := h.read.self_of_nhds
    rw [h.center] at rt
    have proj := h.proj.self_of_nhds.eventually_contDiffAt le_rfl (by decide)
    filter_upwards [(tendsto_fst.prodMk rt).eventually proj, h.emit.eventually_snd, hu,
      tendsto_fst.eventually hz] with t dt he ht zi
    have de : DifferentiableAt ℝ ((s.b t.1).emit d) (s.coords d z t.1 t.2) := by
      have e : (s.b t.1).emit d = fun x => s.proj d w t.1 x + w.shift t.1 :=
        funext fun _ => (sub_add_cancel ..).symm
      rw [e]
      exact (dt.differentiableAt (by decide)).add_const _
    have k := factor (c := c) (zi.loc ht) he.self_of_nhds.2 de (he.mono fun _ h' => h'.1)
    exact ⟨k.1, zi.vol hc ht, k.2⟩
  · obtain ⟨A,a,B,b,k⟩ := mem_prod_iff.mp (hu.and h.emit)
    refine ⟨B,b, ?_⟩
    filter_upwards [a,hz] with n hn zi
    intro x hx y hy e
    obtain ⟨mx,ex,-⟩ := @k (n,x) ⟨hn,hx⟩
    obtain ⟨my,ey,-⟩ := @k (n,y) ⟨hn,hy⟩
    dsimp only at ex ey
    exact zi.2.injOn mx my (by rw [← ex, ← ey, e])
  · filter_upwards [sh,h.conf] with x hx cf
    refine ⟨⟨cf.1.of_le (by decide), cf.2.1⟩, hx.1, ?_⟩
    have e := congrArg vol hx.2
    rw [vol_eta, vol_smul, model, pullback, vol_pull,
      ← show Q q x ^ 4 = _ from pow_mul (Q q x) 2 2] at e
    exact inv_eq_of_mul_eq_one_right e.symm
  · rw [h.center]
    filter_upwards [h.metric] with u hu
    exact ⟨vol_continuous.continuousAt.comp hu.1.contDiffAt.continuousAt,
      (vol_continuous.tendsto _).comp hu.1.tendsto⟩
  · rw [h.center]
    filter_upwards [h.metric.self_of_nhds.1.eventually_contDiffAt le_rfl (by decide)] with u hu
    exact vol_continuous.continuousAt.comp hu.continuousAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
