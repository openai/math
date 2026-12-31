module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalScri
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorProjection
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Changing into Bondi gauge

This positive scaling preserves all the data that are tested at Scri
and transports the validity (including comparison).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Attachment

set_option autoImplicit false

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Set Filter Topology SmoothBranching.Cau.Plus SmoothBranching.Lor
open scoped ContDiff Matrix Matrix.Norms.Elementwise

variable {M N : Mfd 4}

sb_fix_matrix

/-- Change conformal factor and set the Bondi scale to one.
Use with a positive multiplier r agreeing with the old Bondi scale at the face.
Note this does not change **any** of: P, D, g, map, last, dom, e, light.
-/
@[expose] public def normalize (a : Attachment M N) (r : N → ℝ) : Attachment M N where
  P := a.P
  D := a.D
  g := a.g
  h := ⟨fun x => (a.h.cone x).scale (r x ^ 2)⟩
  map := a.map
  Ω x := r x * a.Ω x
  e := a.e
  last := a.last
  scale _ := 1

public structure Gauge (a : Attachment M N) (r : N → ℝ) : Prop where
  pos : ∀ x, 0 < r x
  cd : ∀ x ∈ a.D, CdAt N line 2 r x
  eq : EqOn r a.scale a.scri

namespace Gauge
open SmoothBranching.Cone.Extensions
variable {a : Attachment M N} {r : N → ℝ} {g : Lor M} {R : Set M}

lemma metric (x : N) :
    (a.normalize r).h.mat x = r x ^ 2 • a.h.mat x := rfl

lemma cone (e : OpenPartialHomeomorph N (V 4)) (z) :
    ((a.normalize r).h.inChart e).cone z =
    ((a.h.inChart e).cone z).scale ((r ∘ e.symm) z ^ 2) := Cone.pull_scale ..

variable (h : a.Gauge r)
include h

lemma sq_pos (x) : 0 < r x ^ 2 := pow_pos (h.pos x) _

public lemma same : (a.normalize r).h.SameCones a.h :=
  ⟨rfl, funext fun x => funext fun _ => propext (Cone.scale_causal _ (h.sq_pos x))⟩

public lemma visible : (a.normalize r).visible = a.visible := by
  unfold Bridge.visible Visible
  rw [h.same.chron]
  rfl

public lemma sends : (a.normalize r).sends = a.sends := by
  unfold Attachment.sends
  rw [h.same.causal_rel]
  rfl

public lemma sendsChron : (a.normalize r).sendsChron = a.sendsChron := by
  unfold Attachment.sendsChron
  rw [h.same.chron]
  rfl

lemma regular {k : ℕ∞ω} {U : Set N} (hg : a.h.Regular k U)
    (cd : ∀ x ∈ U, CdAt N line k r x) (reg : Reg N k) :
    (a.normalize r).h.Regular k U := by
  have sm x (hx : x ∈ U) p (hp : x ∈ (N.chart p).source) :
      ContDiffAt ℝ k (r ∘ (N.chart p).symm) (N.chart p x) :=
    (cdAt_iff_contDiffAt (flat 4) line).mp ((cdAt_iff_source
      (reg.isChart p) hp).mp (cd x hx))

  exact {
    good x hx := (hg.good _ hx).scale (h.sq_pos x)
    cont x hx p hp := by
      simp only [cone]
      exact (hg.cont x hx p hp).tendsto.cone_scale
        (((sm x hx p hp).continuousAt.pow 2).tendsto.comp
          ((N.chart p).continuousAt hp).continuousWithinAt.tendsto)
        (inChart_good (N.isChart _) hp (hg.good x hx)) (h.sq_pos _)
    isOpen := hg.isOpen
    reg₂ := hg.reg₂
    reg := hg.reg
    smooth x hx p hp := by
      simp only [mat, cone]
      exact ((sm x hx p hp).pow 2).smul (hg.smooth x hx p hp)
  }

variable (ha : a.Good g R)
include ha

lemma reg : ∃ U, (a.normalize r).D ⊆ U ∧ (a.normalize r).h.Regular 1 U := by
  obtain ⟨U, sub, hg⟩ := ha.reg
  let V := interior {x | CdAt N line 2 r x}
  refine ⟨U ∩ V, fun x hx => ⟨sub hx, mem_interior_iff_mem_nhds.mpr
    ((h.cd x hx).eventually (ha.atlas.of_le (by decide)) reg_line (by decide))⟩, ?_⟩
  refine h.regular (hg.mono (hg.isOpen.inter isOpen_interior) inter_subset_left)
    (fun x hx => ?_) N.reg_one
  have sub' : V ⊆ {x | CdAt N line 2 r x} := interior_subset
  exact (show CdAt N line 2 r x from sub' hx.2).of_le (by decide)

public lemma chart {x} (hx : x ∈ a.scri) {e} (he : a.Chart x e) :
    (a.normalize r).Chart x e := by
  obtain ⟨_, sub, hr⟩ := h.reg ha
  have cd := (hr.inChartOn he.chart).contDiffAt
    ⟨e.map_source he.source, by simpa [e.left_inv he.source] using sub hx.1⟩
  refine ⟨he.source, he.chart, he.side, ?_, cd.contDiffWithinAt, ?_⟩
  · obtain ⟨f, p, c, eq⟩ := he.ratio
    refine ⟨fun y => r y * f y, mul_pos (h.pos x) p,
      ((h.cd x hx.1).of_le (by decide)).mul c, eq.mono fun y hy => ?_⟩
    change r y * a.Ω y = _
    rw [hy, mul_left_comm]
  · have ct := (continuous_apply (0 : Fin 4)).continuousAt.sqrt.mul
      (cd.continuousAt_fderiv one_ne_zero).norm
    let g' : V 4 → Mat 4 4 := ((a.normalize r).h.inChart e).mat
    obtain ⟨C, b⟩ := exists_gt (√(e x 0) * ‖fderiv ℝ g' (e x)‖)
    refine ⟨C, ?_⟩
    filter_upwards [ct.eventually (ge_mem_nhds b)] with z hz _ v
    refine le_trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v)
      (Real.sqrt_nonneg _)) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

lemma normal {x} (hx : x ∈ a.scri) :
    (a.normalize r).normal x = (r x)⁻¹ • a.normal x := by
  have zero : a.Ω x = 0 := by
    obtain ⟨e, he⟩ := ha.chart x hx
    obtain ⟨f, _, _, eq⟩ := he.ratio
    have side := he.side.self_of_nhds
    have z := le_antisymm (not_lt.mp (mt side.2.mpr hx.2)) (side.1.mp hx.1)
    rw [eq.self_of_nhds, z, zero_mul]
  have j : jac N line (a.normalize r).Ω x = r x • jac N line a.Ω x := by
    change jac N line (fun x => r x * a.Ω x) x = _
    simpa [zero] using (((h.cd x hx.1).hasJacAt (by decide)).mul
      ((ha.cd x hx.1).hasJacAt (by decide))).jac
  unfold Collar.normal
  rw [j, metric, mat_inv_real_smul, Matrix.smul_mulVec]
  change (r x ^ 2)⁻¹ • (a.h.mat x)⁻¹ *ᵥ (r x • jac N line a.Ω x 0) = _
  rw [Matrix.mulVec_smul, smul_smul, pow_two, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (h.pos x).ne', mul_one]

lemma future {x} (hx : x ∈ a.scri) :
    Light (a.normalize r).h ⟨x, (a.normalize r).normal x⟩ := by
  rw [h.normal ha hx]
  have b := inv_pos.mpr (h.pos x)
  obtain ⟨hc, hz, hn⟩ := ha.future _ hx
  refine ⟨?_, ?_, smul_ne_zero b.ne' hn⟩
  · change (a.normalize r).h.causal x _
    rw [h.same.causal]
    exact Cone.causal.smul hc b.le
  · change bil ((a.normalize r).h.mat x) ((r x)⁻¹ • _) ((r x)⁻¹ • _) = 0
    change bil (a.h.mat x) (a.normal x) (a.normal x) = 0 at hz
    rw [metric, smul_bil, bil_smul_left, bil_smul_right, hz]
    simp

lemma bridge : (a.normalize r).toBridge.End g R := by
  obtain ⟨_, sub, hr⟩ := h.reg ha
  exact {
    atlas := ha.atlas
    regular := ha.regular
    regular_h := h.regular ha.regular_h (fun x hx => h.cd x (ha.subset hx))
      (ha.atlas.of_le (by decide))
    continuous := hr.toGoodOn.mono sub
    subset := ha.subset
    cd x hx := (h.cd x hx).mul (ha.cd x hx)
    pos x hx := mul_pos (h.pos x) (ha.pos x hx)
    conformal x hx := by
      rw [metric, ha.conformal x hx, smul_smul, ← mul_pow]
      rfl
    same := ⟨ha.same.time, ha.same.causal.trans h.same.causal.symm⟩
    future _ hx := h.future ha hx
    chart x hx := (ha.chart x hx).imp fun _ he => h.chart ha hx he
    reg := h.reg ha
    iso := ha.iso
    past := ha.past
    separated := ha.separated
    connected := ha.connected
    represents := by
      unfold Bridge.Represents
      rw [h.same.causal_rel]
      exact ha.represents
  }

omit h in
lemma edge {p} (hp : p ∈ a.dom) : a.e p ∈ a.scri := ha.frame.image.subset ⟨_, hp, rfl⟩

lemma frame : (a.normalize r).toBondi.Frame (a.normalize r).toCollar where
  isOpen := ha.frame.isOpen
  image := ha.frame.image
  emb := ha.frame.emb
  cd := ha.frame.cd
  scale_pos _ _ := zero_lt_one
  scale_cd _ _ := cdAt_const.cdWithinAt
  round p hp v w := by
    change (1 : ℝ)^2 * bil ((a.normalize r).h.mat (a.e p)) _ _ = _
    rw [metric, smul_bil, one_pow, one_mul, h.eq (edge ha hp)]
    exact ha.frame.round p hp v w
  normalization p hp := by
    change (1 : ℝ) • _ = (a.normalize r).normal (a.e p)
    rw [h.normal ha (edge ha hp), one_smul, ← ha.frame.normalization p hp,
      ← h.eq (edge ha hp), inv_smul_smul₀ (h.pos _).ne']
    rfl

public lemma good : (a.normalize r).Good g R where
  toEnd := h.bridge ha
  frame := h.frame ha
  closed := by
    unfold Bridge.Closed
    rw [h.same.causal_rel]
    exact ha.closed
  closure_visible := by rw [h.visible]; exact ha.closure_visible

lemma transfer {X : Mfd 4} {b : Bridge M X} {S f j t}
    (m : a.toBridge.Match b S f j t) :
    (a.normalize r).toBridge.Match b S f j (fun x => t x / r x) :=
  { m with
    cont := m.cont.div
      (fun x hx => (h.cd x (m.subset hx)).continuousAt.continuousWithinAt)
      (fun x _ => (h.pos x).ne')
    pos x hx := div_pos (m.pos x hx) (h.pos x)
    ratio x hx := by
      change _ = t x / r x * (r x * a.Ω x)
      rw [m.ratio x hx, ← mul_assoc, div_mul_cancel₀ _ (h.pos x).ne']
    conformal x hx := by
      dsimp only
      rw [m.conformal x hx, metric, smul_smul, div_pow,
        div_mul_cancel₀ _ (h.sq_pos x).ne']
    normal x hx := by
      rw [h.normal ha hx.2, Matrix.mulVec_smul, m.normal x hx, smul_smul,
        mul_comm, ← div_eq_mul_inv]
  }

lemma affine {S t} (haff : a.Affine S t) :
    (a.normalize r).Affine S (fun x => t x / r x) := by
  intro p hp hs
  have u : Tendsto (fun z : ℝ => (z, p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [haff _ hp hs, u (ha.frame.isOpen.mem_nhds hp)] with z hz hz'
  change t (a.e (z, p.2)) / r (a.e (z, p.2)) / 1 = t (a.e p) / r (a.e p) / 1
  rw [h.eq (edge ha hp), h.eq (edge ha hz'), hz]

omit ha in
public lemma valid {s} (hv : a.Valid g R s) : (a.normalize r).Valid g R s where
  toGood := h.good hv.toGood
  comparison b hb hor := by
    obtain ⟨_, _, _, _, m, f⟩ := hv.comparison b hb hor
    exact ⟨_, _, _, _, h.transfer hv.toGood m, fun ht => h.affine hv.toGood (f ht)⟩

end Gauge

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Attachment
