module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Joint
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build

/-!
# Seam algebra for cap termination

Xj3–4. Apply a pack increment through the transition band; compute
the *exact* residual using Bianchi. This is a joint metric / stress /
gauge calculation as in our correction system (stress not projected
out). Cutoffs here and in estimates are smooth macroscopic cylinder
cutoffs depending only on latitude.

Main identities:

* `res_split`: nonlinear termination decomposition
* `lin_beamPack`, `bracket_eq`: linearized calculation for a probe
* `defect_eq`: variation of the decomposition

For `defect_eq`, vary the approximate input, **before**
correction; we are constructing low lifts as well as a small residual.
The same estimates will apply on taking the value or a first variation.
This uses a pair of parameters for complexification (test all Floquet
twists). The `NilCd` upgrade lemmas use twisted echo and compactness
to justify taking `res_split` (including Bianchi on the whole cylinder)
on some parameter neighborhood.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Render SmoothBranching.Cyl _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
  _root_.ContDiff Topology

sb_fix_matrix

/-! ## Band cutoffs -/

abbrev Scalar := V 4 → ℝ

/-- The command switch and three auxiliary cutoffs:

* `cmd` rises strictly within the termination band;
* `low` and `lip` localize respectively to "through transition" and "transition only";
* `tail` makes a collar extension from a slightly enlarged cap.

See `Curtain.Banded` for precise specifications. -/
structure Curtain where
  cmd : Scalar
  low : Scalar
  lip : Scalar
  tail : Scalar

namespace Curtain

structure Smooth (χ : Scalar) : Prop where
  cd : IsCd ∞ χ
  css : IsCSS χ

theorem Smooth.at_order {χ : Scalar} (h : Smooth χ) (n : ℕ) : IsCd n χ :=
  h.cd.of_le (WithTop.coe_le_coe.mpr le_top)

structure Banded (c : Curtain) (α β γ : ℝ) : Prop where
  cmd : Smooth c.cmd
  low : Smooth c.low
  lip : Smooth c.lip
  tail : Smooth c.tail
  before {x} : x ≠ 0 → lat x ≤ α →
    c.cmd =ᶠ[𝓝 x] 0 ∧ c.low =ᶠ[𝓝 x] 1 ∧ c.lip =ᶠ[𝓝 x] 0
  after {x} : x ≠ 0 → β ≤ lat x →
    c.cmd =ᶠ[𝓝 x] 1 ∧ c.low =ᶠ[𝓝 x] 0 ∧ c.lip =ᶠ[𝓝 x] 0
  cover {x} : x ≠ 0 →
    c.cmd =ᶠ[𝓝 x] 1 ∨ c.low =ᶠ[𝓝 x] 1 ∧ (c.cmd =ᶠ[𝓝 x] 0 ∨ c.lip =ᶠ[𝓝 x] 1)
  tail_zero {x} : x ≠ 0 → lat x ≤ γ → c.tail =ᶠ[𝓝 x] 0
  tail_one {x} : x ≠ 0 → α ≤ lat x → c.tail =ᶠ[𝓝 x] 1

private theorem Smooth.mul {χ ψ : Scalar} (h : Smooth χ) (g : Smooth ψ) :
    Smooth (χ * ψ) where
  cd := h.cd.smul g.cd
  css a ha := congrArg₂ (· * ·) (h.css a ha) (g.css a ha)

private theorem latch {a b : ℝ} (h : a < b) (u v : ℝ) :
    ∃ χ, Smooth χ ∧
      (∀ x, x ≠ 0 → lat x ≤ a → χ =ᶠ[𝓝 x] (fun _ => u)) ∧
      (∀ x, x ≠ 0 → b ≤ lat x → χ =ᶠ[𝓝 x] (fun _ => v)) := by
  obtain ⟨s, has, hsb⟩ := exists_between h
  obtain ⟨t, hst, htb⟩ := exists_between hsb
  have hp : 0 < t - s := sub_pos.mpr hst
  let Q x := Real.smoothTransition ((lat x - s) / (t - s))
  have hc {x} (hx : x ≠ 0) : ContDiffAt ℝ ∞ Q x :=
    Real.smoothTransition.contDiff.contDiffAt.comp x
      (((contDiffAt_lat hx).sub contDiffAt_const).div_const _)
  have ha {x} (hx : x ≠ 0) : ContinuousAt lat x :=
    (contDiffAt_lat (k := 0) hx).continuousAt
  refine ⟨puncture (fun x => u + Q x * (v - u)), ⟨?_, ?_⟩, ?_, ?_⟩
  · exact isCd_puncture fun _ hx =>
      contDiffAt_const.add ((hc hx).mul contDiffAt_const)
  · intro c cp
    funext x
    rw [dilate_apply]
    by_cases hx : x = 0
    · rw [hx, smul_zero]
    rw [puncture_eq _ hx, puncture_eq _ (smul_ne_zero cp.ne' hx)]
    unfold Q
    rw [lat_smul cp]
  · intro x hx hz
    refine (puncture_ev _ hx).trans ?_
    filter_upwards [ha hx (gt_mem_nhds (hz.trans_lt has))] with y hy
    have hQ : Q y = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (show lat y < s from hy).le) hp.le)
    rw [hQ, zero_mul, add_zero]
  · intro x hx hz
    refine (puncture_ev _ hx).trans ?_
    filter_upwards [ha hx (lt_mem_nhds (htb.trans_le hz))] with y hy
    have hQ : Q y = 1 :=
      Real.smoothTransition.one_of_one_le
        ((one_le_div hp).mpr (sub_le_sub_right (show t < lat y from hy).le s))
    rw [hQ, one_mul, add_sub_cancel]

theorem exists_banded {α β γ : ℝ} (hab : α < β) (hca : γ < α) :
    ∃ c, Banded c α β γ := by
  obtain ⟨s, has, hsb⟩ := exists_between hab
  obtain ⟨t, hst, htb⟩ := exists_between hsb
  obtain ⟨χ, c, c0, c1⟩ := latch hst 0 1
  obtain ⟨l, m, m1, m0⟩ := latch htb 1 0
  obtain ⟨r, n, n0, n1⟩ := latch has 0 1
  obtain ⟨d, w, w0, w1⟩ := latch hca 0 1
  refine ⟨⟨χ, l, r * l, d⟩, c, m, n.mul m, w, ?_, ?_, ?_, fun {_} => w0 _, fun {_} => w1 _⟩
  · intro x hx hz
    refine ⟨c0 _ hx (hz.trans has.le), m1 _ hx (hz.trans (has.trans hst).le), ?_⟩
    exact (n0 x hx hz).mono fun y hy =>
      (congrArg (· * l y) hy).trans (zero_mul _)
  · intro x hx hz
    refine ⟨c1 _ hx (htb.le.trans hz), m0 _ hx hz, ?_⟩
    exact (m0 x hx hz).mono fun y hy =>
      (congrArg (r y * ·) hy).trans (mul_zero _)
  · intro x hx
    rcases le_total t (lat x) with h|h
    · exact .inl (c1 _ hx h)
    refine .inr ⟨m1 _ hx h, ?_⟩
    rcases le_total (lat x) s with g|g
    · exact .inl (c0 _ hx g)
    right
    filter_upwards [m1 x hx h, n1 x hx g]
    intro y hy hz
    rw [Pi.mul_apply, Pi.one_apply, hy, hz, one_mul]

end Curtain

/-! ## First-order commutators -/

open SmoothBranching.EAlg _root_.Matrix

section
variable {p q : ℕ}

/-- Matrix operation on a field. -/
def action (A : V 4 → Mat p q) (v : V 4 → V q) : V 4 → V p :=
  fun x => A x *ᵥ v x

lemma action_zero (A : V 4 → Mat p q) : action A 0 = 0 :=
  funext fun _ => mulVec_zero _

lemma action_sub (A : V 4 → Mat p q) (v w) :
    action A (v - w) = action A v - action A w :=
  funext fun _ => mulVec_sub ..

lemma action_smul (A : V 4 → Mat p q) (u : Scalar) (v : V 4 → V q) :
    action A (u • v) = u • action A v :=
  funext fun x => mulVec_smul (A x) (u x) (v x)

end

def dCoef (χ : Scalar) (x : V 4) : Mat 4 10 :=
  ∑ i, rpd i χ x • q i

def zCoef (B : BlockField) (χ : Scalar) (x : V 4) : Mat 10 4 :=
  -((B x).B * (dCoef χ x)ᵀ)

def connection (g : Tensor) : V 4 → Mat 4 10 :=
  puncture fun x => chr (rj1 g x)

lemma dCoef_at_zero (χ : Scalar) : dCoef χ 0 = 0 := by
  simp only [dCoef, rpd_at_zero, zero_smul, Finset.sum_const_zero]

lemma zCoef_zero (B : BlockField) {χ x} (h : dCoef χ x = 0) : zCoef B χ x = 0 := by
  rw [zCoef, h, transpose_zero, Matrix.mul_zero, neg_zero]

lemma dCoef_eq_zero {χ : Scalar} {x : V 4} {t : ℝ}
    (h : χ =ᶠ[𝓝 x] (fun _ => t)) : dCoef χ x = 0 := by
  exact Finset.sum_eq_zero fun i _ => by rw [rpd_congr i h, rpd, pd_const, smul_zero, zero_smul]

private lemma divert_apply (g s : Tensor) {x} (hx : x ≠ 0) :
    divert g s x =
      connection g x *ᵥ s x + (∑ i, q i *ᵥ rpd i s x) -
        (2 : ℝ) • (∑ i, dir x i • (q i *ᵥ s x)) := by
  rw [divert, connection, puncture_eq _ hx, puncture_eq _ hx]
  rfl

lemma divert_change (g m s : Tensor) :
    divert g s = divert m s + action (connection g - connection m) s := by
  funext x
  rw [Pi.add_apply, action, Pi.sub_apply, sub_mulVec]
  by_cases hx : x = 0
  · rw [hx]
    simp only [divert, connection, puncture_at_zero, sub_self, add_zero]
  rw [divert_apply _ _ hx, divert_apply _ _ hx]
  abel

lemma divert_mask (g : Tensor) {χ : Scalar} {s : Tensor}
    (hc : IsCd 1 χ) (hs : IsCd 1 s) :
    divert g (χ • s) = χ • divert g s + action (dCoef χ) s := by
  funext x
  rw [Pi.add_apply, action, Pi.smul_apply']
  by_cases hx : x = 0
  · rw [hx, dCoef_at_zero, zero_mulVec, add_zero]
    rw [divert_at_zero, divert_at_zero, smul_zero]
  rw [divert_apply _ _ hx, divert_apply _ _ hx, dCoef, sum_mulVec]
  simp only [rpd_smul _ hc hs, Pi.add_apply, Pi.smul_apply', mulVec_add, mulVec_smul,
    smul_mulVec, Finset.sum_add_distrib, smul_comm _ (χ x), ← Finset.smul_sum,
    smul_sub, smul_add]
  abel

private lemma gaugeZ_apply (B : BlockField) (u : VField) {x} (hx : x ≠ 0) :
    gaugeZ B u x =
      (B x).B *ᵥ ((B x).gammaᵀ *ᵥ u x -
        ∑ i, (q i)ᵀ *ᵥ (rpd i u x - dir x i • u x)) := by
  rw [gaugeZ, puncture_eq _ hx]
  rfl

lemma gaugeZ_mask (B : BlockField) {χ : Scalar} {u : VField}
    (hc : IsCd 1 χ) (hu : IsCd 1 u) :
    gaugeZ B (χ • u) = χ • gaugeZ B u + action (zCoef B χ) u := by
  funext x
  rw [Pi.add_apply, action, Pi.smul_apply']
  by_cases hx : x = 0
  · rw [hx, zCoef_zero _ (dCoef_at_zero _), zero_mulVec, add_zero]
    rw [gaugeZ_at_zero, gaugeZ_at_zero, smul_zero]
  rw [gaugeZ_apply _ _ hx, gaugeZ_apply _ _ hx, zCoef, neg_mulVec, ← mulVec_mulVec,
    ← mulVec_smul, ← sub_eq_add_neg, ← mulVec_sub]
  refine congrArg _ ?_
  rw [dCoef, transpose_sum, sum_mulVec]
  simp only [rpd_smul _ hc hu, Pi.add_apply, Pi.smul_apply', transpose_smul, smul_mulVec,
    mulVec_sub, mulVec_add, mulVec_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    smul_comm _ (χ x), ← Finset.smul_sum, smul_sub]
  abel

/-! ## The seam operator -/

/-- Linear seam from pre-termination residual `F` and gauge `z`. -/
def seam (B : BlockField) (χ : Scalar) (F : Tensor) (z : VField) : Force :=
  (F - χ • F - action (zCoef B χ) z,
    action (dCoef χ) (F - gaugeZ B z))

section

variable {c : Curtain} {α β γ : ℝ} (hc : c.Banded α β γ) (B : BlockField)

include hc

lemma seam_cap (F : Tensor) (z : VField) :
    Cap α (seam B c.cmd F z).2 := by
  intro x hx
  have hd := dCoef_eq_zero (t := 0) (hc.before hx.1 hx.2.le).1
  simp only [seam, action, hd, zero_mulVec]

lemma seam_mask {F : Tensor} (hF : F 0 = 0) (z : VField) :
    seam B c.cmd (c.low • F) (c.lip • z) = seam B c.cmd F z := by
  have haf : (c.low • F) - c.cmd • (c.low • F) = F - c.cmd • F := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply']
    by_cases hx : x = 0
    · rw [hx, hF, smul_zero]
    rcases hc.cover hx with h|⟨h,_⟩
    · rw [h.self_of_nhds, Pi.one_apply, one_smul, one_smul, sub_self, sub_self]
    rw [h.self_of_nhds, Pi.one_apply, one_smul]
  have hp {x} (hd : dCoef c.cmd x ≠ 0) :
      (c.low • F) x = F x ∧ c.lip • z =ᶠ[𝓝 x] z := by
    have hx : x ≠ 0 := by rintro rfl; exact hd (dCoef_at_zero _)
    rcases hc.cover hx with h|⟨l, h|h⟩
    · exact (hd (dCoef_eq_zero (t := 1) h)).elim
    · exact (hd (dCoef_eq_zero (t := 0) h)).elim
    refine ⟨?_, ?_⟩
    · rw [Pi.smul_apply', l.self_of_nhds, Pi.one_apply, one_smul]
    filter_upwards [h] with y hy
    rw [Pi.smul_apply', hy, Pi.one_apply, one_smul]
  rw [seam, seam, haf]
  refine congrArg₂ Prod.mk (congrArg _ ?_) ?_
  · funext x
    rw [action, action]
    by_cases h : dCoef c.cmd x = 0
    · rw [zCoef_zero _ h, zero_mulVec, zero_mulVec]
    rw [(hp h).2.self_of_nhds]
  funext x
  rw [action, action]
  by_cases h : dCoef c.cmd x = 0
  · rw [h, zero_mulVec, zero_mulVec]
  rw [Pi.sub_apply, Pi.sub_apply, (hp h).1, gaugeZ_congr (.refl _ _) (hp h).2]

end

lemma seam_zero (B : BlockField) (χ : Scalar) : seam B χ 0 0 = 0 := by
  rw [seam, action_zero, (gaugeZ_linear B).zero, smul_zero, sub_self, sub_self, action_zero]
  rfl

lemma seam_sub (B : BlockField) (χ : Scalar) (F F' : Tensor) {z z' : VField}
    (hz : IsCd 1 z) (hz' : IsCd 1 z') :
    seam B χ (F - F') (z - z') = seam B χ F z - seam B χ F' z' := by
  rw [seam, seam, seam, (gaugeZ_linear B).sub hz hz', smul_sub, action_sub,
    sub_sub_sub_comm F F' (gaugeZ B z), action_sub]
  exact Prod.ext (by simp only [Prod.fst_sub]; abel) rfl

/-! ## The seam computation -/

open Solve

def jump (g h : Tensor) : Tensor :=
  grav (g + h) - grav g

/-- Raw pre-termination residual (pack-independent part, including
gauge compensation). -/
def raw (B : BlockField) (g h : Tensor) : Tensor :=
  jump g h + gaugeZ B (gaugeC B h)

/-- Terminate by taking the array metric increment, and switching on
the stress increment and gauge compensation in the transition. -/
def terminate (B : BlockField) (χ : Scalar) (m : Pack) (h : Tensor) : Pack :=
  m + (h, χ • jump m.1 h, χ • gaugeC B h)

def excess (χ : Scalar) (m : Pack) : Tensor :=
  m.2.1 - χ • grav m.1

def leak (χ : Scalar) (m : Pack) (h : Tensor) : VField :=
  action (connection (m.1 + h) - connection m.1) (excess χ m)

lemma terminate_zero (B : BlockField) (χ : Scalar) (m : Pack) :
    terminate B χ m 0 = m := by
  rw [terminate, (gaugeC_linear B).zero, jump, add_zero, sub_self, smul_zero, smul_zero]
  exact add_zero _

section
variable {χ : Scalar} {m : Pack} {h : Tensor}

private lemma terminate_gauge {B : BlockField} (hc : IsCd 1 χ)
    (hb : IsCd 2 B) (hg : IsCd 2 m.1) (hh : IsCd 2 h) (ha : IsCd 1 m.2.2) :
    gaugeZ B (gaugeC B (m.1 + h) - (m.2.2 + χ • gaugeC B h)) =
      gaugeZ B (gaugeC B m.1 - m.2.2) +
        (gaugeZ B (gaugeC B h) - (χ • gaugeZ B (gaugeC B h) + action (zCoef B χ) (gaugeC B h))) := by
  have e : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hg' : IsCd 1 (gaugeC B m.1) := gaugeC_isCd hb hg
  have hh' : IsCd 1 (gaugeC B h) := gaugeC_isCd hb hh
  rw [(gaugeC_linear B).add (hg.of_le e) (hh.of_le e), add_sub_add_comm,
    (gaugeZ_linear B).add (hg'.sub ha) (hh'.sub (hc.smul hh')),
    (gaugeZ_linear B).sub hh' (hc.smul hh'), gaugeZ_mask B hc hh']

variable [Gravity.API]

private lemma terminate_div (hc : IsCd 1 χ)
    (hg : IsCd 3 m.1) (hh : IsCd 3 h) (hs : IsCd 1 m.2.1)
    (gm : Good m.1) (gt : Good (m.1 + h)) :
    divert (m.1 + h) (m.2.1 + χ • jump m.1 h) =
      divert m.1 m.2.1 + action (dCoef χ) (jump m.1 h) + leak χ m h := by
  have hm : IsCd 1 (grav m.1) := grav_isCd gm hg
  have ht : IsCd 1 (grav (m.1 + h)) := grav_isCd gt (hg.add hh)
  have hd : IsCd 1 (jump m.1 h) := ht.sub hm
  rw [(divert_linear _).add hs (hc.smul hd), divert_mask _ hc hd,
    divert_change _ m.1 m.2.1, jump, (divert_linear _).sub ht hm,
    Gravity.API.bianchi gt (hg.add hh), divert_change _ m.1 (grav m.1),
    Gravity.API.bianchi gm hg, leak, excess, action_sub _ m.2.1, action_smul,
    zero_add, zero_sub, smul_neg]
  abel

/-- Exact residual after termination. The conservation defect only
involves switching and the lower-order connection leak. -/
theorem res_terminate {B : BlockField} (hc : IsCd 1 χ) (hb : IsCd 2 B)
    (hg : IsCd 3 m.1) (hh : IsCd 3 h) (hs : IsCd 1 m.2.1) (ha : IsCd 1 m.2.2)
    (gm : Good m.1) (gt : Good (m.1 + h)) :
    res B (terminate B χ m h) =
      res B m + seam B χ (raw B m.1 h) (gaugeC B h) + (0, leak χ m h) := by
  have e : (2 : ℕ∞ω) ≤ 3 := by norm_num
  simp only [res, terminate, Prod.fst_add, Prod.snd_add, seam, raw, add_sub_cancel_right]
  refine Prod.ext ?_ (terminate_div hc hg hh hs gm gt)
  simp only [Prod.fst_add, add_zero]
  rw [terminate_gauge hc hb (hg.of_le e) (hh.of_le e) ha, smul_add]
  unfold jump
  abel

end

section
variable {c : Curtain} {α β γ : ℝ} (hc : c.Banded α β γ)
include hc

lemma cap_cmd (s : Tensor) : Cap α (c.cmd • s) := by
  intro x hx
  rw [Pi.smul_apply', (hc.before hx.1 hx.2.le).1.self_of_nhds, Pi.zero_apply, zero_smul]

lemma terminate_cap (B : BlockField) {m : Pack} (hm : Cap α m.2.1) (h : Tensor) :
    Cap α (terminate B c.cmd m h).2.1 :=
  hm.add (cap_cmd hc _)

lemma excess_cap {m : Pack} (hm : Cap α m.2.1) : Cap α (excess c.cmd m) :=
  hm.sub (cap_cmd hc _)

lemma excess_whole (B : BlockField) {g : Tensor} (hg : Cap β (grav g)) :
    excess c.cmd (whole B g) = 0 := by
  funext x
  change grav g x - c.cmd x • grav g x = 0
  by_cases hx : x = 0
  · rw [hx, grav_at_zero, smul_zero, sub_self]
  rcases lt_or_ge (lat x) β with h|h
  · rw [hg x ⟨hx, h⟩, smul_zero, sub_self]
  rw [(hc.after hx h).1.self_of_nhds, Pi.one_apply, one_smul, sub_self]

lemma leak_whole (B : BlockField) {g : Tensor} (hg : Cap β (grav g)) (h : Tensor) :
    leak c.cmd (whole B g) h = 0 := by rw [leak, excess_whole hc B hg, action_zero]

lemma excess_eq (B : BlockField) {g : Tensor} (hg : Cap β (grav g)) (v : Pack) :
    excess c.cmd (whole B g + v) = v.2.1 - c.cmd • jump g v.1 := by
  have he : grav g = c.cmd • grav g := sub_eq_zero.mp (excess_whole hc B hg)
  change grav g + v.2.1 - c.cmd • grav (g + v.1) = _
  rw [jump, smul_sub, ← he]
  abel

end

/-! ## The macroscopic increment -/

lemma res_whole [Gravity.API] (B : BlockField) {g : Tensor} (gd : Good g) (hg : IsCd 3 g) :
    res B (whole B g) = 0 := by
  simp only [res, whole, sub_self, (gaugeZ_linear B).zero, add_zero,
    Gravity.API.bianchi gd hg]
  rfl

def taylor {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x y : E) : F :=
  f (x + y) - f x - fderiv ℝ f x y

def quadratic (g : Tensor) (v : Pack) : Force :=
  (puncture (fun x => taylor (ein 0) (rj2 g x) (rj2 v.1 x)),
    puncture (fun x => Gravity.dError (rj1 g x) (grav g x) (rj1 v.1 x) (v.2.1 x)))

lemma res_whole_add [Gravity.API] (B : BlockField) {g : Tensor} {v : Pack}
    (gd : Good g) (hg : IsCd 3 g) (hv : IsCd 2 v.1) (hs : IsCd 1 v.2.1) :
    res B (whole B g + v) = lin B (whole B g) v + quadratic g v := by
  have g2 := hg.of_le (l := 2) (by norm_num)
  have e : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have grav_eq : grav (g + v.1) - grav g - gravLin g v.1 = (quadratic g v).1 := by
    funext x
    by_cases hx : x = 0
    · simp only [hx, Pi.sub_apply, grav_at_zero, sub_self, gravLin_at_zero,
        quadratic, puncture_at_zero]
    simp only [Pi.sub_apply, grav, gravLin, quadratic, puncture_eq _ hx,
      rj2_linear.add g2 hv, Pi.add_apply, taylor]
  simp only [res, lin, whole, Prod.fst_add, Prod.snd_add]
  apply Prod.ext
  · simp only [Prod.fst_add]
    rw [(gaugeC_linear B).add (g2.of_le e) (hv.of_le e), add_sub_add_left_eq_sub,
      ← grav_eq]
    abel
  · simp only [Prod.snd_add]
    rw [divert_split (g2.of_le e) (grav_isCd gd hg) (hv.of_le e) hs,
      Gravity.API.bianchi gd hg, zero_add]
    rfl

/-! ## Combined identity with subtraction of a model -/

/-- Model seam from regular parts F₀, z₀, using the masks
(which by `seam_mask` do not affect the calculation). -/
def forcing (B : BlockField) (c : Curtain) (F : Tensor) (z : VField) : Force :=
  seam B c.cmd (c.low • F) (c.lip • z)

lemma forcing_zero (B : BlockField) (c : Curtain) : forcing B c 0 0 = 0 := by
  rw [forcing, smul_zero, smul_zero, seam_zero]

lemma res_split [Gravity.API] {c : Curtain} {α β γ : ℝ} (hc : c.Banded α β γ)
    {B : BlockField} {g : Tensor} {v : Pack} {h : Tensor} (F : Tensor) {z : VField}
    (hb : IsCd 2 B) (hg : IsCd 3 g) (hv : IsCd 3 v.1)
    (hs : IsCd 1 v.2.1) (ha : IsCd 1 v.2.2) (hh : IsCd 3 h) (hz : IsCd 1 z)
    (gd : Good g) (gm : Good (g + v.1)) (gt : Good (g + v.1 + h)) :
    res B (terminate B c.cmd (whole B g + v) h) - lin B (whole B g) v - forcing B c F z =
      quadratic g v + forcing B c (raw B (g + v.1) h - F) (gaugeC B h - z) +
        (0, leak c.cmd (whole B g + v) h) := by
  have e : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have hs' : IsCd 1 (whole B g + v).2.1 := (grav_isCd gd hg).add hs
  have ha' : IsCd 1 (whole B g + v).2.2 := (gaugeC_isCd hb (hg.of_le e)).add ha
  have hm : IsCd 3 (whole B g + v).1 := hg.add hv
  have hl : IsCd 1 c.lip := hc.lip.at_order 1
  have hz' : IsCd 1 (c.lip • gaugeC B h) := hl.smul (gaugeC_isCd hb (hh.of_le e))
  have he : raw B (g + v.1) h 0 = 0 := by
    simp only [raw, jump, Pi.add_apply, Pi.sub_apply, grav_at_zero, sub_self, gaugeZ_at_zero, add_zero]
  rw [res_terminate (hc.cmd.at_order 1) hb hm hh hs' ha' gm gt, res_whole_add B gd hg (hv.of_le e) hs,
    forcing, forcing, smul_sub, smul_sub, seam_sub B c.cmd _ _ hz' (hl.smul hz),
    seam_mask hc B he]
  rw [show (whole B g + v).1 = g + v.1 from rfl]
  abel

/-! ## Linear termination of a probe

Only used in weak placement. We want the commutator, not the full
stress variation, to exhibit only order one on the probe.
-/

def bracket (g : Tensor) (χ : Scalar) (h : Tensor) : Tensor :=
  gravLin g (χ • h) - χ • gravLin g h

/-- Focus change, cutting off the probe. -/
def beamPack (B : BlockField) (χ : Scalar) (g h : Tensor) : Pack :=
  (χ • h, bracket g χ h, gaugeC B (χ • h))

lemma beamPack_zero (B : BlockField) (χ : Scalar) (g : Tensor) :
    beamPack B χ g 0 = 0 := by
  simp only [beamPack, bracket, smul_zero, (gravLin_linear g).zero,
    sub_self, (gaugeC_linear B).zero]
  rfl

lemma beamPack_cap {c : Curtain} {α β γ : ℝ} (hc : c.Banded α β γ)
    (B : BlockField) (g h : Tensor) :
    Cap α (beamPack B c.low g h).2.1 := by
  intro x hx
  have e := (hc.before hx.1 hx.2.le).2.1
  have hloc : c.low • h =ᶠ[𝓝 x] h :=
    e.mono fun _ he => by rw [Pi.smul_apply', he, Pi.one_apply, one_smul]
  change bracket g c.low h x = _
  rw [bracket, Pi.sub_apply, Pi.smul_apply', e.self_of_nhds, Pi.one_apply, one_smul,
    gravLin_congr (.refl _ _) hloc, sub_self]

lemma lin_beamPack [Gravity.API] (B : BlockField) {χ : Scalar} (hc : IsCd 3 χ)
    {g h : Tensor} (gd : Good g) (hg : IsCd 3 g) (hh : IsCd 3 h) :
    lin B (whole B g) (beamPack B χ g h) =
      (χ • gravLin g h, -divert g (χ • gravLin g h)) := by
  have h1 : IsCd 1 (gravLin g (χ • h)) := gravLin_isCd gd hg (hc.smul hh)
  have h2 : IsCd 1 (χ • gravLin g h) :=
    (hc.of_le (by norm_num)).smul (gravLin_isCd gd hg hh)
  simp only [lin, whole, beamPack, bracket, sub_self, (gaugeZ_linear B).zero, add_zero,
    sub_sub_cancel]
  rw [(divert_linear g).sub h1 h2, sub_add_eq_add_sub,
    Gravity.API.bianchi_lin gd hg (hc.smul hh), zero_sub]

open SmoothBranching.WJ

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Commutator of the second radius jet with a scalar multiplier. -/
def cross (a : Jet2 ℝ) (b : Jet1 E) : Jet2 E :=
  ((0, fun i => a.1.2 i • b.1), fun i j =>
    a.2 i j • b.1 + a.1.2 i • b.2 j + a.1.2 j • b.2 i)

lemma cross_bilinear : IsBilinearMap ℝ (cross (E := E)) := by
  unfold cross
  constructor
  all_goals intros; ext
  all_goals simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, add_smul, smul_add, smul_eq_mul,
    mul_smul, add_zero, smul_zero]
  · abel
  · abel
  · exact smul_comm ..
  · exact congrArg₂ _ (congrArg₂ _ (smul_comm ..) (smul_comm ..)) (smul_comm ..)

lemma rj2_mask {χ : Scalar} {f : V 4 → E} (hc : IsCd 2 χ) (hf : IsCd 2 f) (x : V 4) :
    rj2 (χ • f) x = χ x • rj2 f x + cross (rj2 χ x) (rj1 f x) := by
  have hc1 : IsCd 1 χ := hc.of_le (by norm_num)
  have hf1 : IsCd 1 f := hf.of_le (by norm_num)
  rw [cross, rj2_eq (hc.smul hf), rj2_eq hc, rj2_eq hf]
  simp only [rj1_eq, rpd_smul _ hc1 hf1]
  apply Prod.ext
  · exact Prod.ext (add_zero _).symm (funext fun _ => add_comm ..)
  · funext i j
    have cj : IsCd 1 (rpd j χ) := hc.rpd j le_rfl
    have fj : IsCd 1 (rpd j f) := hf.rpd j le_rfl
    simp only [rpd_add _ (cj.smul hf1) (hc1.smul fj), rpd_smul _ cj hf1, rpd_smul _ hc1 fj,
      Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.smul_apply', smul_add,
      smul_sub, sub_smul, smul_eq_mul, mul_smul]
    rw [smul_comm (χ x)]
    abel

end

lemma bracket_eq (g : Tensor) {χ : Scalar} {h : Tensor} (hc : IsCd 2 χ) (hh : IsCd 2 h) :
    bracket g χ h = puncture fun x =>
      fderiv ℝ (ein 0) (rj2 g x) (cross (rj2 χ x) (rj1 h x)) := by
  funext x
  rw [bracket, Pi.sub_apply, Pi.smul_apply']
  by_cases hx : x = 0
  · rw [hx, puncture_at_zero, gravLin_at_zero, gravLin_at_zero, smul_zero, sub_self]
  rw [gravLin, gravLin, puncture_eq _ hx, puncture_eq _ hx, puncture_eq _ hx,
    rj2_mask hc hh, map_add, map_smul, add_sub_cancel_left]

/-! ## Variations

For nil families (two extra real parameters), commuting a pinned
first derivative through our identities. -/

open Dome

variable {E F : Type} {k : ℕ} {p : ℕ} {z : Circle}

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint regularity for nil variations at zero parameter. -/
structure NilCd (k : ℕ) (u : Nil E) : Prop where
  at_zero : ∀ t, u t 0 = 0
  cd {x} : x ≠ 0 → ContDiffAt ℝ k (Function.uncurry u) (0, x)

end

section

open scoped ComplexConjugate

private lemma turn_eq (t) : turn z t = cscale (conj (z : ℂ)) t := by
  funext i
  simp only [turn_apply, cscale_apply, cscaleMat_conj, smul_eq_mul]

private lemma turn_turn (w : Circle) (t) :
    turn z (turn w t) = turn (z * w) t := by
  simp only [turn_eq, Circle.coe_mul, map_mul, cscale_mul]

private lemma turn_one (t) : turn 1 t = t := by
  rw [turn_eq, Circle.coe_one, map_one, cscale_one]

private lemma travel {u : Nil E} (hu : Tilt p z u) (n : ℤ) (t x) :
    u t (dy (n*p) x) = u (turn (z^n) t) x := by
  induction n using Int.induction_on generalizing t x with
  | zero => rw [zero_mul, dy_zero, zpow_zero, turn_one]
  | succ i ih =>
    rw [add_mul, one_mul, add_comm, dy_add, hu, ih, turn_turn, _root_.zpow_add, zpow_one]
  | pred i ih =>
    have h t x : u t (dy (-p) x) = u (turn (z⁻¹) t) x := by
      simpa only [dy_dy_neg, turn_turn, mul_inv_cancel, turn_one] using
        (hu (turn (z⁻¹) t) (dy (-p) x)).symm
    rw [sub_mul, one_mul, sub_eq_neg_add, dy_add]
    rw [h, ih, turn_turn, _root_.zpow_sub, zpow_one]

private lemma eventually_turn {P : V 2 → Prop} (h : ∀ᶠ t in 𝓝 0, P t) :
    ∀ᶠ t in 𝓝 0, ∀ w : Circle, P (turn w t) := by
  suffices ∀ᶠ t in 𝓝 0, ∀ w ∈ Set.univ, P (turn w t) from
    this.mono fun _ hh w => hh w trivial
  apply isCompact_univ.eventually_all
  intro w _
  have hc : Continuous (fun z : Circle => conj (z : ℂ)) :=
    Complex.continuous_conj.comp continuous_subtype_val
  have ht : Tendsto (fun b => turn b.2 b.1) (𝓝 0 ×ˢ 𝓝 w) (𝓝 0) := by
    have H := tendsto_cscale ((hc.tendsto w).comp tendsto_snd)
      (tendsto_fst (f := 𝓝 (0 : V 2)))
    rw [map_zero] at H
    simp only [turn_eq]
    exact H
  exact ht.eventually h

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Nil E}

lemma NilCd.upgrade (hc : NilCd k u) (hu : Tilt p z u) (hp : 0 < p)
    {S : Set E} (hs : IsOpen S) (hs₀ : ∀ x, x ≠ 0 → u 0 x ∈ S) :
    ∀ᶠ t in 𝓝 0, IsCd k (u t) ∧ ∀ x, x ≠ 0 → u t x ∈ S := by
  have hl : ∀ᶠ t in 𝓝 0, ∀ x ∈ band 0 (0 + shift p),
      ContDiffAt ℝ k (u t) x ∧ u t x ∈ S := by
    apply (isCompact_band ..).eventually_all
    intro x hx
    have H := hc.cd hx.1
    rw [← nhds_prod_eq]
    refine ((H.eventually (by simp)).mono ?_).and
      (H.continuousAt.eventually (hs.eventually_mem (hs₀ x hx.1)))
    rintro ⟨t, y⟩ hd
    exact hd.comp (f := fun b => (t, b)) _ (contDiffAt_const.prodMk contDiffAt_id)
  filter_upwards [eventually_turn hl] with t ht
  have at_x (x) (hx : x ≠ 0) : ContDiffAt ℝ k (u t) x ∧ u t x ∈ S := by
    obtain ⟨n, hn⟩ := exists_dy_mem_band hx 0 (Int.natCast_pos.mpr hp)
    obtain ⟨hd, hs⟩ := ht (z^(-n)) _ hn
    have he : u t = u (turn (z^(-n)) t) ∘ dy (n*p) := by
      funext y
      rw [Function.comp_apply, ← travel hu (-n), neg_mul, dy_neg_dy]
    rw [he]
    exact ⟨hd.comp _ (contDiff_dy _).contDiffAt, hs⟩
  exact ⟨⟨hc.at_zero t, fun hx => (at_x _ hx).1⟩, fun _ hx => (at_x _ hx).2⟩

lemma NilCd.upgrade_cd (hc : NilCd k u) (hu : Tilt p z u) (hp : 0 < p) :
    ∀ᶠ t in 𝓝 0, IsCd k (u t) :=
  (hc.upgrade hu hp isOpen_univ (fun _ _ => trivial)).mono fun _ h => h.1

lemma open_good : IsOpen {a | Sliced (mat a)} := by
  simpa only [Set.preimage_ofPred_eq, isSymm_mat, true_implies] using
    isOpen_sliced.preimage mat.continuous

lemma NilCd.upgrade_good {g : Nil (V 10)} (hc : NilCd k g)
    (hu : Tilt p z g) (hp : 0 < p) (hg : Good (g 0)) :
    ∀ᶠ t in 𝓝 0, Good (g t) :=
  (hc.upgrade hu hp open_good hg).mono fun _ h => h.2

end

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace NilCd

variable {u v : Nil E}

lemma mono {l : ℕ} (h : NilCd k u) (hl : l ≤ k) : NilCd l u :=
  ⟨h.at_zero, fun hx => (h.cd hx).of_le (by exact_mod_cast hl)⟩

lemma const {f : V 4 → E} (h : IsCd k f) : NilCd k (fun _ => f) :=
  ⟨fun _ => h.at_zero, fun hx => (h.contDiffAt hx).comp _ contDiffAt_snd⟩

lemma add (hu : NilCd k u) (hv : NilCd k v) : NilCd k (fun t => u t + v t) :=
  ⟨fun t => by rw [Pi.add_apply, hu.at_zero, hv.at_zero, add_zero],
    fun hx => (hu.cd hx).add (hv.cd hx)⟩

lemma sub (hu : NilCd k u) (hv : NilCd k v) : NilCd k (fun t => u t - v t) :=
  ⟨fun t => by rw [Pi.sub_apply, hu.at_zero, hv.at_zero, sub_self],
    fun hx => (hu.cd hx).sub (hv.cd hx)⟩

lemma axis {x} {u : Nil E} (h : ContDiffAt ℝ 1 (Function.uncurry u) (0, x)) :
    DifferentiableAt ℝ (fun t => u t x) 0 :=
  (h.differentiableAt one_ne_zero).comp (f := fun t => (t, x)) 0
    (differentiableAt_id.prodMk (differentiableAt_const x))

lemma diff (h : NilCd 1 u) (x) : DifferentiableAt ℝ (fun t => u t x) 0 := by
  by_cases hx : x = 0
  · simp only [hx, h.at_zero]
    exact differentiableAt_const _
  exact axis (h.cd hx)

lemma pd_x {x} {l : ℕ∞ω} (h : ContDiffAt ℝ (l+1) (Function.uncurry u) (0, x))
    (j : Fin 4) :
    ContDiffAt ℝ l (Function.uncurry (fun t => pd j (u t))) (0, x) := by
  have hu : ContDiffAt ℝ (l+1)
      (Function.uncurry (fun a : V 2 × V 4 => u a.1)) ((0,x),x) :=
    h.comp (f := fun p => (p.1.1,p.2)) ((0,x),x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hu.fderiv contDiffAt_snd le_rfl).clm_apply contDiffAt_const

lemma jet_cd (h : NilCd (k+1) u) {x} (hx : x ≠ 0) :
    ContDiffAt ℝ k (Function.uncurry (fun t => rj1 (u t))) (0, x) := by
  have hu := h.cd hx
  rw [Nat.cast_add, Nat.cast_one] at hu
  exact ((h.mono (Nat.le_succ _)).cd hx).prodMk
    (contDiffAt_pi.mpr fun j =>
      ((contDiffAt_rad hx).comp _ contDiffAt_snd).smul (pd_x hu j))

protected lemma gaugeC {g : Nil (V 10)} {B : BlockField}
    (hg : NilCd (k+1) g) (hb : IsCd ((k+1 : ℕ) : ℕ∞ω) B) :
    NilCd k (fun t => gaugeC B (g t)) where
  at_zero _ := gaugeC_at_zero ..
  cd hx := by
    apply (Gravity.cJet_cd ((const hb).jet_cd hx) (hg.jet_cd hx)).congr_of_eventuallyEq
    exact (continuous_snd.continuousAt.eventually (eventually_ne_nhds hx)).mono
      fun _ h => by rw [Function.uncurry_apply_pair, gaugeC, puncture_eq _ h]; rfl

end NilCd

/-! ### Taking a first variation -/

/-- Coordinate path through the test origin. -/
def axisPath (i : Fin 2) (s : ℝ) : V 2 := s • Pi.single i 1

lemma path_zero (i) : axisPath i 0 = 0 := zero_smul ..

/-- Velocity of a field path in direction `i`. -/
def Velocity (i : Fin 2) (u : Nil E) (v : V 4 → E) : Prop :=
  ∀ x, HasDerivAt (fun s => u (axisPath i s) x) (v x) 0

namespace Velocity

variable {i : Fin 2} {u w : Nil E} {v p : V 4 → E}

lemma path (i) : HasDerivAt (axisPath i) (Pi.single i 1) 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).smul_const (Pi.single i 1 : V 2)
  rw [one_smul] at h
  exact h

lemma congr (h : Velocity i u v) (e : u =ᶠ[𝓝 0] w) : Velocity i w v := by
  intro x
  apply (h x).congr_of_eventuallyEq
  have ht := (path i).continuousAt.tendsto
  rw [path_zero] at ht
  exact (ht.eventually e).mono fun _ he => congrFun he.symm x

lemma unique (h : Velocity i u v) (h' : Velocity i u p) : v = p :=
  funext fun x => (h x).unique (h' x)

lemma const (v : V 4 → E) : Velocity i (fun _ => v) 0 :=
  fun _ => hasDerivAt_const ..

lemma sub (h : Velocity i u v) (g : Velocity i w p) :
    Velocity i (fun t => u t - w t) (v - p) :=
  fun x => (h x).sub (g x)

lemma add (h : Velocity i u v) (g : Velocity i w p) :
    Velocity i (fun t => u t + w t) (v + p) :=
  fun x => (h x).add (g x)

lemma mask (h : Velocity i u v) (χ : Scalar) :
    Velocity i (fun t => χ • u t) (χ • v) :=
  fun x => (h x).const_smul (χ x)

private lemma along (i) {x} (h : DifferentiableAt ℝ (fun t => u t x) 0) :
    HasDerivAt (fun s => u (axisPath i s) x) (vari i u x) 0 := by
  have hh := h.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (l := fun t => u t x)
    (l' := fderiv ℝ (fun t => u t x) 0) 0 (by rw [path_zero]; exact hh) (path i)

lemma of_cd (h : NilCd 1 u) (i : Fin 2) : Velocity i u (vari i u) :=
  fun x => along i (h.diff x)

private lemma pd_along {x} (h : ContDiffAt ℝ 2 (Function.uncurry u) (0,x)) (i j) :
    HasDerivAt (fun s => pd j (u (axisPath i s)) x) (pd j (vari i u) x) 0 := by
  rw [← vari_pd h i j]
  exact along i (NilCd.axis (NilCd.pd_x h j))

lemma jet1 (h : Velocity i u v) (d : NilCd 2 u) {x} (hx : x ≠ 0) :
    HasDerivAt (fun s => rj1 (u (axisPath i s)) x) (rj1 v x) 0 := by
  have he := h.unique (of_cd (d.mono (by decide)) i)
  subst v
  exact (h x).prodMk (hasDerivAt_pi.mpr fun j => (pd_along (d.cd hx) i j).const_smul (rad x))

lemma jet2 (h : Velocity i u v) (d : NilCd 3 u) {x} (hx : x ≠ 0) :
    HasDerivAt (fun s => rj2 (u (axisPath i s)) x) (rj2 v x) 0 := by
  have d₂ := d.mono (l := 2) (by decide)
  have he := h.unique (of_cd (d.mono (by decide)) i)
  subst v
  have hp (j k) :
      HasDerivAt (fun s => pd j (pd k (u (axisPath i s))) x)
        (pd j (pd k (vari i u)) x) 0 := by
    have e : vari i (fun t => pd k (u t)) =ᶠ[𝓝 x] pd k (vari i u) :=
      (eventually_ne_nhds hx).mono fun _ hy => vari_pd (d₂.cd hy) ..
    rw [← e.pd_eq]
    exact pd_along (NilCd.pd_x (d.cd hx) k) i j
  exact (h.jet1 d₂ hx).prodMk (hasDerivAt_pi.mpr fun j =>
    hasDerivAt_pi.mpr fun k => (hp j k).const_smul (rad x ^ 2))

lemma punctured {f : Nil E} {v : V 4 → E}
    (h : ∀ x, x ≠ 0 → HasDerivAt (fun s => f (axisPath i s) x) (v x) 0) :
    Velocity i (fun t => puncture (f t)) (puncture v) := by
  intro x
  by_cases hx : x = 0
  · simp only [hx, puncture_at_zero]
    exact hasDerivAt_const ..
  simp only [puncture_eq _ hx]
  exact h x hx

private lemma linear [FiniteDimensional ℝ E] {L : E → F} (l : IsLinearMap ℝ L)
    {f : ℝ → E} {b} (h : HasDerivAt f b 0) :
    HasDerivAt (fun s => L (f s)) (L b) 0 :=
  (IsLinearMap.mk' L l).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h

protected lemma action {m n : ℕ} (A : V 4 → Mat m n)
    {u : Nil (V n)} {v} (h : Velocity i u v) :
    Velocity i (fun t => action A (u t)) (action A v) :=
  fun x => linear (mulVecLin (A x)).isLinear (h x)

protected lemma gaugeZ (B) {u : Nil (V 4)} {v} (h : Velocity i u v) (d : NilCd 2 u) :
    Velocity i (fun t => gaugeZ B (u t)) (gaugeZ B v) := by
  unfold gaugeZ
  exact punctured fun x hx => linear (Gravity.zJet_linear (dir x) (B x)) (h.jet1 d hx)

section
variable {a b : Nil (V 10)} {c d : Tensor}

protected lemma gaugeC (B) (h : Velocity i a c) (ha : NilCd 2 a) :
    Velocity i (fun t => gaugeC B (a t)) (gaugeC B c) := by
  unfold gaugeC
  exact punctured fun x hx => linear (Gravity.cJet_linear (rj1 B x)) (h.jet1 ha hx)

lemma divert_right (g) (h : Velocity i a c) (ha : NilCd 2 a) :
    Velocity i (fun t => divert g (a t)) (divert g c) := by
  unfold divert
  exact punctured fun x hx => linear (Gravity.dJet_linear (dir x) (rj1 g x)) (h.jet1 ha hx)

protected lemma gravLin (g) (h : Velocity i a c) (ha : NilCd 3 a) :
    Velocity i (fun t => gravLin g (a t)) (gravLin g c) := by
  unfold gravLin
  exact punctured fun x hx =>
    (fderiv ℝ (ein 0) (rj2 g x)).hasFDerivAt.comp_hasDerivAt _ (h.jet2 ha hx)

protected lemma divertLin (g s) (h : Velocity i a c) (ha : NilCd 2 a) :
    Velocity i (fun t => divertLin g (a t) s) (divertLin g c s) := by
  unfold divertLin
  apply punctured
  intro x hx
  have l : IsLinearMap ℝ (fun A : Mat 4 10 => A *ᵥ s x) :=
    ⟨fun _ _ => add_mulVec .., fun _ _ => smul_mulVec ..⟩
  exact linear l ((fderiv ℝ chr (rj1 g x)).hasFDerivAt.comp_hasDerivAt _ (h.jet1 ha hx))

protected lemma grav (h : Velocity i a c) (ha : NilCd 3 a) (hd : Good (a 0)) :
    Velocity i (fun t => grav (a t)) (gravLin (a 0) c) := by
  intro x
  by_cases hx : x = 0
  · simp only [hx, grav_at_zero, gravLin_at_zero]
    exact hasDerivAt_const ..
  have hg : Good (a (axisPath i 0)) := by rwa [path_zero]
  have hh := grav_deriv (g := fun s => a (axisPath i s)) hx (det_ne_of_good hg hx)
    (h.jet2 ha hx)
  rw [path_zero] at hh
  exact hh

protected lemma divert (h : Velocity i a c) (q : Velocity i b d)
    (ha : NilCd 2 a) (hb : NilCd 2 b) (hd : Good (a 0)) :
    Velocity i (fun t => divert (a t) (b t))
      (divert (a 0) d + divertLin (a 0) c (b 0)) := by
  intro x
  by_cases hx : x = 0
  · simp only [hx, Pi.add_apply, divert_at_zero, divertLin_at_zero, add_zero]
    exact hasDerivAt_const ..
  have hg : Good (a (axisPath i 0)) := by rwa [path_zero]
  have hh := divert_deriv (g := fun s => a (axisPath i s))
    (s := fun s => b (axisPath i s)) hx (det_ne_of_good hg hx)
    (h.jet1 ha hx) (q.jet1 hb hx)
  rw [path_zero] at hh
  exact hh
end

end Velocity

/-! ### Pinning -/

abbrev Pin := Option (Fin 2)

/-- Either taking the value (`none`), or a first variation (`some i`). -/
def pin (σ : Pin) (u : Nil E) : V 4 → E :=
  match σ with
  | none => u 0
  | some i => vari i u

section
variable {u v : Nil E} (σ : Pin)

lemma pin_zero : pin σ (fun _ => 0 : Nil E) = 0 := by
  cases σ with
  | none => rfl
  | some i => exact funext fun _ => pd_const ..

lemma pin_cap {α} (h : ∀ t, Cap α (u t)) : Cap α (pin σ u) := by
  cases σ with
  | none => exact h 0
  | some i =>
    intro x hx
    rw [pin, vari, show (fun t => u t x) = fun _ => 0 from funext fun _ => h _ x hx,
      pd_const]

lemma pin_add (hu : NilCd 1 u) (hv : NilCd 1 v) :
    pin σ (fun t => u t + v t) = pin σ u + pin σ v := by
  cases σ with
  | none => rfl
  | some i =>
    exact (Velocity.of_cd (hu.add hv) i).unique
      ((Velocity.of_cd hu i).add (Velocity.of_cd hv i))

end

def pinPack (σ : Pin) (a : V 2 → Pack) : Pack :=
  (pin σ (fun t => (a t).1), pin σ (fun t => (a t).2.1), pin σ (fun t => (a t).2.2))

def pinForce (σ : Pin) (u : V 2 → Force) : Force :=
  (pin σ (fun t => (u t).1), pin σ (fun t => (u t).2))

structure NilPack (k : ℕ) (a : V 2 → Pack) : Prop where
  metric : NilCd k (fun t => (a t).1)
  stress : NilCd k (fun t => (a t).2.1)
  gauge : NilCd k (fun t => (a t).2.2)

def Speed (i : Fin 2) (u : V 2 → Force) (x : Force) : Prop :=
  Velocity i (fun t => (u t).1) x.1 ∧ Velocity i (fun t => (u t).2) x.2

namespace Speed

variable {i : Fin 2} {u w : V 2 → Force} {x y : Force}

lemma congr (h : Speed i u x) (e : u =ᶠ[𝓝 0] w) : Speed i w x :=
  ⟨h.1.congr (e.mono fun _ ht => congrArg Prod.fst ht),
    h.2.congr (e.mono fun _ ht => congrArg Prod.snd ht)⟩

lemma unique (h : Speed i u x) (g : Speed i u y) : x = y :=
  Prod.ext (h.1.unique g.1) (h.2.unique g.2)

lemma const (x : Force) : Speed i (fun _ => x) 0 :=
  ⟨.const _, .const _⟩

lemma add (h : Speed i u x) (g : Speed i w y) :
    Speed i (fun t => u t + w t) (x + y) :=
  ⟨h.1.add g.1, h.2.add g.2⟩

lemma sub (h : Speed i u x) (g : Speed i w y) :
    Speed i (fun t => u t - w t) (x - y) :=
  ⟨h.1.sub g.1, h.2.sub g.2⟩

protected lemma seam (i B χ) {u : Nil (V 10)} {v : Nil (V 4)}
    (hu : NilCd 1 u) (hv : NilCd 2 v) :
    Speed i (fun t => seam B χ (u t) (v t)) (seam B χ (vari i u) (vari i v)) := by
  have h := Velocity.of_cd hu i
  have g := Velocity.of_cd (hv.mono (by decide)) i
  exact ⟨(h.sub (h.mask χ)).sub (g.action _), (h.sub (g.gaugeZ B hv)).action _⟩

variable (i) {B : BlockField} {a : V 2 → Pack}
    (hb : IsCd 3 B) (ha : NilPack 3 a)

include hb ha

private lemma gauge :
    Velocity i (fun t => gaugeZ B (gaugeC B (a t).1 - (a t).2.2))
      (gaugeZ B (gaugeC B (pinPack (some i) a).1 - (pinPack (some i) a).2.2)) := by
  have h := Velocity.of_cd (ha.metric.mono (by decide)) i
  have g := Velocity.of_cd (ha.gauge.mono (by decide)) i
  exact ((h.gaugeC B (ha.metric.mono (by decide))).sub g).gaugeZ B
    ((ha.metric.gaugeC hb).sub (ha.gauge.mono (by decide)))

protected lemma res (hd : Good (a 0).1) :
    Speed i (fun t => res B (a t)) (lin B (a 0) (pinPack (some i) a)) := by
  have h := Velocity.of_cd (ha.metric.mono (by decide)) i
  have g := Velocity.of_cd (ha.stress.mono (by decide)) i
  exact ⟨((h.grav ha.metric hd).add (gauge i hb ha)).sub g,
    h.divert g (ha.metric.mono (by decide)) (ha.stress.mono (by decide)) hd⟩

protected lemma lin (b : Pack) :
    Speed i (fun t => lin B b (a t)) (lin B b (pinPack (some i) a)) := by
  have h := Velocity.of_cd (ha.metric.mono (by decide)) i
  have g := Velocity.of_cd (ha.stress.mono (by decide)) i
  exact ⟨((h.gravLin b.1 ha.metric).add (gauge i hb ha)).sub g,
    (g.divert_right _ (ha.stress.mono (by decide))).add
      (h.divertLin _ _ (ha.metric.mono (by decide)))⟩

end Speed

/-- Remainder on pinning an approximate solution, after subtracting
macro linearization and (on the value pin) the fixed model seam. -/
def defect (σ : Pin) (B : BlockField) (b : Pack) (f : Force) (v a : V 2 → Pack) : Force :=
  match σ with
  | none => res B (a 0) - lin B b (v 0) - f
  | some i => lin B (a 0) (pinPack (some i) a) - lin B b (pinPack (some i) v)

lemma defect_eq (σ : Pin) {χ : Scalar} {B : BlockField}
    {b : Pack} {f : Force} {v a : V 2 → Pack}
    {q : V 2 → Force} {s z : Nil (V 4)} {u : Nil (V 10)}
    (he : ∀ᶠ t in 𝓝 0, res B (a t) - lin B b (v t) - f =
      q t + seam B χ (u t) (z t) + (0, s t))
    (hb : IsCd 3 B) (ha : NilPack 3 a) (hd : Good (a 0).1)
    (hv : NilPack 3 v)
    (hq : NilCd 1 (fun t => (q t).1)) (hq' : NilCd 1 (fun t => (q t).2))
    (hu : NilCd 1 u) (hz : NilCd 2 z) (hs : NilCd 1 s) :
    defect σ B b f v a =
      pinForce σ q + seam B χ (pin σ u) (pin σ z) + (0, pin σ s) := by
  cases σ with
  | none => exact he.self_of_nhds
  | some i =>
    have g := ((Speed.res i hb ha hd).sub (Speed.lin i hb hv b)).sub (.const f)
    rw [sub_zero] at g
    have p : Speed i q (pinForce (some i) q) :=
      ⟨.of_cd hq _, .of_cd hq' _⟩
    have d : Speed i (fun t => (0, s t)) (0, vari i s) := ⟨.const _, .of_cd hs _⟩
    exact (g.congr he).unique ((p.add (.seam i B χ hu hz)).add d)

end

/-! ### Tilt algebra -/

/-- The two exact identities we track for a nil path, apart from
regularity / estimates. Consequently the value pin echoes, the pair
of derivative pins twists. -/
structure Inclined (p : ℕ) (z : Circle) [Zero E] (u : Nil E) : Prop where
  tilt : Tilt p z u
  at_zero : ∀ t, u t 0 = 0

namespace Inclined

lemma const [Zero E] {f : V 4 → E} (he : Echo p f) (h : f 0 = 0) :
    Inclined p z (fun _ => f) :=
  ⟨fun _ => he, fun _ => h⟩

lemma zero [Zero E] : Inclined p z (fun _ => 0 : Nil E) :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

lemma punctured [Zero E] {u : Nil E} (h : Tilt p z u) :
    Inclined p z (fun t => puncture (u t)) := by
  refine ⟨fun t x => ?_, fun _ => puncture_at_zero _⟩
  by_cases hx : x = 0
  · rw [hx, (dy_eq_zero _).mpr rfl, puncture_at_zero, puncture_at_zero]
  rw [puncture_eq _ ((dy_eq_zero _).not.mpr hx), puncture_eq _ hx, h]

section
variable [AddCommGroup E] {u v : Nil E}

lemma add (hu : Inclined p z u) (hv : Inclined p z v) :
    Inclined p z (fun t => u t + v t) :=
  ⟨fun _ _ => congrArg₂ (· + ·) (hu.tilt ..) (hv.tilt ..),
    fun _ => by rw [Pi.add_apply, hu.at_zero, hv.at_zero, add_zero]⟩

lemma sub (hu : Inclined p z u) (hv : Inclined p z v) :
    Inclined p z (fun t => u t - v t) :=
  ⟨fun _ _ => congrArg₂ (· - ·) (hu.tilt ..) (hv.tilt ..),
    fun _ => by rw [Pi.sub_apply, hu.at_zero, hv.at_zero, sub_self]⟩

variable [Module ℝ E]

lemma const_smul (hu : Inclined p z u) (a : ℝ) :
    Inclined p z (fun t => a • u t) :=
  ⟨fun _ _ => congrArg (a • ·) (hu.tilt ..),
    fun _ => by rw [Pi.smul_apply, hu.at_zero, smul_zero]⟩

lemma mask (hu : Inclined p z u) {χ : Scalar} (hc : Echo p χ) :
    Inclined p z (fun t => χ • u t) :=
  ⟨fun _ _ => congrArg₂ (fun (c : ℝ) y => c • y) (hc _) (hu.tilt ..),
    fun _ => by rw [Pi.smul_apply', hu.at_zero, smul_zero]⟩

private lemma step (hu : Inclined p z u) (t) :
    u (turn z t) = dilate (2^(p:ℤ)) (u t) :=
  (funext (hu.tilt t)).symm

private lemma fixed {e : V 4 → E} (h : Echo p e) : dilate (2^(p:ℤ)) e = e :=
  funext h

end

variable {m h : Nil (V 10)} {B : BlockField}

protected lemma grav (hm : Inclined p z m) :
    Inclined p z (fun t => grav (m t)) := by
  refine ⟨fun t x => ?_, fun _ => grav_at_zero ..⟩
  rw [hm.step, grav_dilate (by positivity)]
  rfl

protected lemma gaugeC (hm : Inclined p z m) (hb : Echo p B) :
    Inclined p z (fun t => gaugeC B (m t)) := by
  refine ⟨fun t x => ?_, fun _ => gaugeC_at_zero ..⟩
  have e := gaugeC_dilate (a := 2^(p:ℤ)) (by positivity) B (m t)
  rw [fixed hb] at e
  rw [hm.step, e]
  rfl

protected lemma gaugeZ {a : Nil (V 4)} (ha : Inclined p z a) (hb : Echo p B) :
    Inclined p z (fun t => gaugeZ B (a t)) := by
  refine ⟨fun t x => ?_, fun _ => gaugeZ_at_zero ..⟩
  have e := gaugeZ_dilate (a := 2^(p:ℤ)) (by positivity) B (a t)
  rw [fixed hb] at e
  rw [ha.step, e]
  rfl

protected lemma jump (hm : Inclined p z m) (hh : Inclined p z h) :
    Inclined p z (fun t => jump (m t) (h t)) :=
  (hm.add hh).grav.sub hm.grav

protected lemma raw (hm : Inclined p z m) (hh : Inclined p z h) (hb : Echo p B) :
    Inclined p z (fun t => raw B (m t) (h t)) :=
  (hm.jump hh).add ((hh.gaugeC hb).gaugeZ hb)

private lemma jet1 (hm : Inclined p z m) : Tilt p z (fun t => rj1 (m t)) := by
  intro t x
  dsimp only
  rw [hm.step, rj1_dilate (by positivity)]
  rfl

private lemma jet2 (hm : Inclined p z m) : Tilt p z (fun t => rj2 (m t)) := by
  intro t x
  dsimp only
  rw [hm.step, rj2_dilate (by positivity)]
  rfl

protected lemma connection (hm : Inclined p z m) :
    Inclined p z (fun t => connection (m t)) :=
  punctured fun t x => congrArg chr (hm.jet1 t x)

protected lemma action {a b : ℕ} {A : Nil (Mat a b)} {u : Nil (V b)}
    (hA : Inclined p z A) (hu : Inclined p z u) :
    Inclined p z (fun t => action (A t) (u t)) :=
  ⟨fun t x => congrArg₂ _ (hA.tilt t x) (hu.tilt t x),
    fun _ => by rw [action, hu.at_zero, mulVec_zero]⟩

variable {v : V 2 → Pack}

protected lemma leak {χ : Scalar} (hm : Inclined p z (fun t => (v t).1))
    (hs : Inclined p z (fun t => (v t).2.1)) (hh : Inclined p z h) (hc : Echo p χ) :
    Inclined p z (fun t => leak χ (v t) (h t)) :=
  ((hm.add hh).connection.sub hm.connection).action (hs.sub (hm.grav.mask hc))

lemma quad₁ (hm : Inclined p z m) (hv : Inclined p z (fun t => (v t).1)) :
    Inclined p z (fun t => (quadratic (m t) (v t)).1) :=
  punctured fun t x => congrArg₂ _ (hm.jet2 t x) (hv.jet2 t x)

lemma quad₂ (hm : Inclined p z m) (hv : Inclined p z (fun t => (v t).1))
    (hs : Inclined p z (fun t => (v t).2.1)) :
    Inclined p z (fun t => (quadratic (m t) (v t)).2) :=
  punctured fun t x =>
    congr (congr (congrArg₂ Gravity.dError (hm.jet1 t x) (hm.grav.tilt t x))
      (hv.jet1 t x)) (hs.tilt t x)

end Inclined

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build
