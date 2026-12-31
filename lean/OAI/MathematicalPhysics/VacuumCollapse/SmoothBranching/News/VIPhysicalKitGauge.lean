module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.Insignia
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.GAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.VIPhysicalZoom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RSky

/-!
# The insignia API
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
namespace SmoothBranching.News
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-!
## Gauge invariance of pointwise insignia

Use the connection of the representative either before or after a
conformal coordinate change; the correction is pure trace. Here we
allow also a change of length unit, finite regularity and one-sided
agreement.
-/

section

open Coord

namespace Insignia

variable {g g' : V 4 → Mat 4 4} {Ω Ω' : V 4 → ℝ}
  {z z' F : V 4 → V 4} {a : V 4 → ℝ}
  {L : ℝ} {p : V 4}

/-! ### Second angular derivative -/

lemma d₂_congr (hp : p ∈ cyl)
    (hz : ContDiffAt ℝ 2 z p) (hz' : ContDiffAt ℝ 2 z' p)
    (e : z =ᶠ[𝓝[cyl] p] z') (i j : Fin 3) :
    d₂ g z i j p = d₂ g z' i j p := by
  have ev : ∀ᶠ r in 𝓝[cyl] p, z =ᶠ[𝓝[cyl] r] z' :=
    eventually_mem_nhdsWithin_iff.mpr e
  have de (i) : da i z =ᶠ[𝓝[cyl] p] da i z' := by
    filter_upwards [eventually_mem_nhdsWithin, ev,
      (hz.eventually (by decide)).filter_mono nhdsWithin_le_nhds,
      (hz'.eventually (by decide)).filter_mono nhdsWithin_le_nhds] with r hr er h h'
    exact da_congr hr er (h.differentiableAt (by decide)) (h'.differentiableAt (by decide)) _
  rw [d₂, d₂, e.eq_of_nhdsWithin hp, (de i).eq_of_nhdsWithin hp, (de j).eq_of_nhdsWithin hp,
    da_congr hp (de j) ((cd_da (m := 1) hz (by decide) j).differentiableAt one_ne_zero)
      ((cd_da (m := 1) hz' (by decide) j).differentiableAt one_ne_zero)]

lemma q_old : q (old L p) = q p := by simp only [q, old_sp]

lemma da_old (hL : 0 < L) (i : Fin 3) :
    da i (z ∘ old L) = da i z ∘ old L := by
  funext p
  rw [Function.comp_apply, da_eq_sum, da_eq_sum, q_old]
  simp only [pd_old hL, Fin.succ_ne_zero, ↓reduceIte, one_smul]

lemma d₂_old (hL : 0 < L) (i j : Fin 3) :
    d₂ g (z ∘ old L) i j p = d₂ g z i j (old L p) := by
  rw [d₂, da_old hL, da_old hL, da_old hL]
  rfl

lemma da_comp (hf : DifferentiableAt ℝ F (z p))
    (hz : DifferentiableAt ℝ z p) (i : Fin 3) :
    da i (F ∘ z) p = fderiv ℝ F (z p) (da i z p) := by
  rw [da, fderiv_comp p hf hz]
  rfl

lemma dda_comp (hf : ContDiffAt ℝ 2 F (z p))
    (hz : ContDiffAt ℝ 2 z p) (i j : Fin 3) :
    da i (da j (F ∘ z)) p = fderiv ℝ F (z p) (da i (da j z) p) +
      fderiv ℝ (fderiv ℝ F) (z p) (da i z p) (da j z p) := by
  have e : da j (F ∘ z) =ᶠ[𝓝 p] fun r => (fderiv ℝ F ∘ z) r (da j z r) := by
    filter_upwards [hz.continuousAt.eventually (hf.eventually (by decide)),
      hz.eventually (by decide)] with r hr hr'
    exact da_comp (hr.differentiableAt (by decide)) (hr'.differentiableAt (by decide)) j
  have d := (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have dz := hz.differentiableAt (by decide)
  rw [da, e.fderiv_eq, fderiv_clm_apply (d.comp p dz)
    ((cd_da (m := 1) hz (by decide) j).differentiableAt one_ne_zero), fderiv_comp p d dz]
  rfl

lemma d₂_pull [CurvatureAPI] (hg' : IsMetricAt 1 g' (F (z p)))
    (hf : ContDiffAt ℝ 2 F (z p)) (hd : (jacmat F (z p)).det ≠ 0)
    (hz : ContDiffAt ℝ 2 z p) (i j : Fin 3) :
    fderiv ℝ F (z p) (d₂ (pullback F g') z i j p) =
      d₂ g' (F ∘ z) i j p := by
  have e := hg'.christApply_pullback hf hd (da i z p) (da j z p)
  rw [jacmat_mulVec, jacmat_mulVec, jacmat_mulVec, fderiv_jacmat_mulVec] at e
  have dc := da_comp (hf.differentiableAt (by decide)) (hz.differentiableAt (by decide))
  rw [d₂, d₂, map_add, e, dc, dc, dda_comp hf hz, Function.comp_apply, add_assoc,
    add_comm (christApply _ _ _ _)]

/-! ### Closure jets -/

lemma same_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f k : V 4 → E} {x : V 4} {S : Set (V 4)}
    (cf : ContDiffAt ℝ 1 f x) (ck : ContDiffAt ℝ 1 k x)
    (hx : x ∈ closure (interior S)) (h : EqOn f k S) :
    f x = k x ∧ fderiv ℝ f x = fderiv ℝ k x := by
  have hm := mem_closure_iff_frequently.mp hx
  refine ⟨tendsto_nhds_unique_of_frequently_eq cf.continuousAt ck.continuousAt
    (hm.mono fun _ hy => h (interior_subset hy)), ?_⟩
  exact tendsto_nhds_unique_of_frequently_eq
    (cf.continuousAt_fderiv one_ne_zero) (ck.continuousAt_fderiv one_ne_zero)
    (hm.mono fun y hy => (show f =ᶠ[𝓝 y] k from
      (show ∀ᶠ q in 𝓝 y, q ∈ S from mem_interior_iff_mem_nhds.mp hy).mono fun _ hz => h hz).fderiv_eq)

def coat (g : V 4 → Mat 4 4) (a : V 4 → ℝ) (x : V 4) := a x ^ 2 • g x

lemma coat_met {x : V 4} (hg : IsMetricAt 1 g x)
    (ha : ContDiffAt ℝ 1 a x) (hn : a x ≠ 0) :
    IsMetricAt 1 (coat g a) x where
  contDiffAt := (ha.pow 2).smul hg.contDiffAt
  eventually_isSymm := hg.eventually_isSymm.mono fun _ h => h.smul _
  det_ne := by
    rw [coat, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hn)) hg.det_ne

lemma trace [ConformalAPI] {w : ℝ} {v : V 4}
    (hg : IsMetricAt 1 g (z p)) (ha : ContDiffAt ℝ 1 a (z p))
    (hn : a (z p) ≠ 0)
    (r : RoundAt g Ω z (fun _ => w) (fun _ => v) p) :
    ∃ c : ℝ, ∀ i j,
      w ^ 2 * bil (g (z p)) v (d₂ (coat g a) z i j p) =
      w ^ 2 * bil (g (z p)) v (d₂ g z i j p) + c * q p i j := by
  let t := bil (g (z p)) v (gradUp (coat g a) a (z p))
  refine ⟨-(a (z p) * t), fun i j => ?_⟩
  have e := congrArg (bil (g (z p)) v) ((coat_met hg ha hn).conformal_christApply hg
    ha hn (Eventually.of_forall fun _ => rfl) (da i z p) (da j z p))
  rw [bil_sub_right, bil_add_right, bil_smul_right, bil_smul_right, bil_smul_right,
    bil_smul_right, r.normal, r.normal, mul_zero, mul_zero, add_zero, zero_sub, coat,
    smul_bil] at e
  rw [← sub_eq_iff_eq_add', ← mul_sub, ← bil_sub_right,
    d₂, d₂, add_sub_add_left_eq_sub, ← r.cut]
  apply mul_left_cancel₀ hn
  rw [mul_left_comm, e]
  unfold t
  simp only [sq, mul_neg, neg_mul, mul_assoc, mul_left_comm, mul_comm]

/-! ### The matched pair of marks -/

structure Pair (g g' : V 4 → Mat 4 4) (Ω Ω' : V 4 → ℝ)
    (z z' F : V 4 → V 4) (a : V 4 → ℝ) (L : ℝ) (p : V 4) : Prop where
  hL : 0 < L
  hp : p ∈ cyl
  hg : IsMetricAt 1 g (z p)
  hg' : IsMetricAt 1 g' (z' (old L p))
  cdΩ : ContDiffAt ℝ 1 Ω (z p)
  cdΩ' : ContDiffAt ℝ 1 Ω' (z' (old L p))
  hz : ContDiffAt ℝ 2 z p
  hz' : ContDiffAt ℝ 2 z' (old L p)
  hF : ContDiffAt ℝ 2 F (z p)
  hd : (jacmat F (z p)).det ≠ 0
  ha : ContDiffAt ℝ 1 a (z p)
  pos : 0 < a (z p)
  zero : Ω (z p) = 0
  pull : z p ∈ closure (interior {x |
    pullback F g' x = a x ^ 2 • g x ∧ Ω' (F x) = L * a x * Ω x})
  face : F ∘ z =ᶠ[𝓝[cyl] p] z' ∘ old L

namespace Pair

local notation "p₁" => old L p
local notation "J" => fderiv ℝ F (z p)
local notation "b" => a (z p)
local notation "B" => bil (g (z p))
local notation "B'" => bil (g' (z' p₁))

variable (h : Pair g g' Ω Ω' z z' F a L p)
include h

lemma mid : F (z p) = z' p₁ := h.face.eq_of_nhdsWithin h.hp

lemma z₁ : ContDiffAt ℝ 2 (z' ∘ old L) p :=
  h.hz'.comp p ((cd_old h.hL).contDiffAt.of_le (by decide))

lemma J_surj : Function.Surjective J := by
  intro y
  obtain ⟨x, hx⟩ := mulVec_surjective_iff_det_ne.mpr h.hd y
  exact ⟨x, by rwa [← jacmat_mulVec]⟩

lemma da₁ (i : Fin 3) : da i z' p₁ = J (da i z p) := by
  have e := da_congr h.hp h.face ((h.hF.comp p h.hz).differentiableAt (by decide))
    (h.z₁.differentiableAt (by decide)) i
  rw [da_comp (h.hF.differentiableAt (by decide)) (h.hz.differentiableAt (by decide)),
    da_old h.hL] at e
  exact e.symm

lemma pd₁ : pd 0 z' p₁ = L • J (pd 0 z p) := by
  have e := pd0_congr h.hp h.face ((h.hF.comp p h.hz).differentiableAt (by decide))
    (h.z₁.differentiableAt (by decide))
  rw [pd_comp (h.hF.differentiableAt (by decide)) (h.hz.differentiableAt (by decide)),
    pd_old h.hL, ite_eq_left rfl] at e
  rw [e, smul_inv_smul₀ h.hL.ne']

lemma met₁ : IsMetricAt 1 g' (F (z p)) := h.mid.symm ▸ h.hg'

lemma jet : pullback F g' (z p) = coat g a (z p) ∧
    fderiv ℝ (pullback F g') (z p) = fderiv ℝ (coat g a) (z p) :=
  same_jet (h.met₁.pullback h.hF h.hd).contDiffAt
    (coat_met h.hg h.ha h.pos.ne').contDiffAt h.pull (fun _ hx => hx.1)

lemma B_eq (x y) : B' (J x) (J y) = b ^ 2 * B x y := by
  rw [← h.mid, ← jacmat_mulVec, ← jacmat_mulVec F (z p) y, ← bil_pullback,
    h.jet.1, coat, smul_bil]

lemma dΩ (x) : fderiv ℝ Ω' (z' p₁) (J x) = L * b * fderiv ℝ Ω (z p) x := by
  have d : ContDiffAt ℝ 1 Ω' (F (z p)) := h.mid.symm ▸ h.cdΩ'
  have da : ContDiffAt ℝ 1 (fun y => L * a y) (z p) := contDiffAt_const.mul h.ha
  rw [← h.mid, ← ContinuousLinearMap.comp_apply,
    ← fderiv_comp _ (d.differentiableAt one_ne_zero) (h.hF.differentiableAt (by decide)),
    (same_jet (d.comp _ (h.hF.of_le (by decide))) (da.mul h.cdΩ) h.pull (fun _ hx => hx.2)).2,
    fderiv_fun_mul (da.differentiableAt one_ne_zero) (h.cdΩ.differentiableAt one_ne_zero),
    h.zero, zero_smul, add_zero]
  rfl

lemma d₂₁ [CurvatureAPI] (i j : Fin 3) :
    d₂ g' z' i j p₁ = J (d₂ (coat g a) z i j p) := by
  have c : christ (pullback F g') (z p) = christ (coat g a) (z p) := by
    unfold christ pd
    rw [h.jet.1, h.jet.2]
  rw [← d₂_old h.hL, ← d₂_congr h.hp (h.hF.comp p h.hz) h.z₁ h.face,
    ← d₂_pull h.met₁ h.hF h.hd h.hz]
  unfold d₂ christApply
  rw [c]

/-! ### Comparing the round conditions -/

variable (w : ℝ) (v : V 4)
local notation "w'" => w / b
local notation "v'" => L⁻¹ • J v

lemma pair₁ (x y) : w' ^ 2 * B' (J x) (J y) = w ^ 2 * B x y := by
  rw [div_pow, h.B_eq, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ h.pos.ne')]

lemma gradient :
    (∀ y, fderiv ℝ Ω (z p) y = w * B (pd 0 z p) y) ↔
    (∀ y, fderiv ℝ Ω' (z' p₁) y = w' * B' (pd 0 z' p₁) y) := by
  nth_rw 2 [h.J_surj.forall]
  refine forall_congr' fun x => ?_
  rw [h.dΩ, h.pd₁, bil_smul_left, h.B_eq,
    mul_left_comm w' L, sq, mul_assoc b, ← mul_assoc w',
    div_mul_cancel₀ _ h.pos.ne', mul_left_comm w b, ← mul_assoc L,
    mul_right_inj' (mul_ne_zero h.hL.ne' h.pos.ne')]

lemma slot (x : V 4) : B v x = 0 ↔ B' v' (J x) = 0 := by
  rw [bil_smul_left, h.B_eq, mul_eq_zero_iff_left (inv_ne_zero h.hL.ne'),
    mul_eq_zero_iff_left (pow_ne_zero _ h.pos.ne')]

lemma round :
    RoundAt g Ω z (fun _ => w) (fun _ => v) p ↔
    RoundAt g' Ω' z' (fun _ => w') (fun _ => v') p₁ := by
  have pos : 0 < w' ↔ 0 < w := div_pos_iff_of_pos_right h.pos
  have cut i j : w' ^ 2 * B' (da i z' p₁) (da j z' p₁) = q p₁ i j ↔
      w ^ 2 * B (da i z p) (da j z p) = q p i j := by rw [h.da₁, h.da₁, h.pair₁, q_old]
  have vn : B v v = 0 ↔ B' v' v' = 0 := by
    rw [h.slot, bil_smul_right, mul_eq_zero_iff_left (inv_ne_zero h.hL.ne')]
  have n i : B v (da i z p) = 0 ↔ B' v' (da i z' p₁) = 0 := by rw [h.slot, h.da₁]
  have t : w' ^ 2 * B' v' (pd 0 z' p₁) = w ^ 2 * B v (pd 0 z p) := by
    rw [h.pd₁, bil_smul_left, bil_smul_right, inv_mul_cancel_left₀ h.hL.ne', h.pair₁]
  exact ⟨fun r => ⟨pos.mpr r.positive, contDiffAt_const, contDiffAt_const,
    fun i j => (cut i j).mpr (r.cut i j), (h.gradient w).mp r.gradient,
    vn.mp r.null, fun i => (n i).mp (r.normal i), t.trans r.transverse⟩,
    fun r => ⟨pos.mp r.positive, contDiffAt_const, contDiffAt_const,
    fun i j => (cut i j).mp (r.cut i j), (h.gradient w).mpr r.gradient,
    vn.mpr r.null, fun i => (n i).mpr (r.normal i), t.symm.trans r.transverse⟩⟩

variable [CurvatureAPI] [ConformalAPI]
variable {σ σ' : News}

/-- In length-scaled variables, shear mismatch is pure trace just as
in the original length unit. -/
lemma shear (r : RoundAt g Ω z (fun _ => w) (fun _ => v) p)
    (hs : AngularAt σ p) (hs' : AngularAt σ' p₁)
    (e : σ p = L • σ' p₁) :
    ShearAt g z (fun _ => w) (fun _ => v) σ p ↔
    ShearAt g' z' (fun _ => w') (fun _ => v') σ' p₁ := by
  obtain ⟨c, tr⟩ := trace h.hg h.ha h.pos.ne' r
  have t i j :
      L * (σ' p₁ i j + w' ^ 2 * B' v' (d₂ g' z' i j p₁)) =
      (σ p i j + w ^ 2 * B v (d₂ g z i j p)) + c * q p i j := by
    rw [e, mul_add, h.d₂₁, bil_smul_left, mul_left_comm L, mul_inv_cancel_left₀ h.hL.ne',
      h.pair₁, tr, ← add_assoc]
    rfl
  constructor
  · rintro ⟨-, k, ht⟩
    refine ⟨hs', (k + c) / L, fun i j => ?_⟩
    apply mul_left_cancel₀ h.hL.ne'
    rw [t, ht, q_old, ← mul_assoc, mul_div_cancel₀ _ h.hL.ne', add_mul]
  · rintro ⟨-, k, ht⟩
    refine ⟨hs, L * k - c, fun i j => ?_⟩
    rw [sub_mul, eq_sub_iff_add_eq, ← t, ht, q_old, mul_assoc]

omit h [CurvatureAPI] [ConformalAPI] in
lemma constants :
    Insignia g Ω z σ p ↔ ∃ k u,
      RoundAt g Ω z (fun _ => k) (fun _ => u) p ∧
      ShearAt g z (fun _ => k) (fun _ => u) σ p := by
  constructor
  · rintro ⟨k, u, r, s⟩
    exact ⟨k p, u p, { r with cdW := contDiffAt_const, cdV := contDiffAt_const }, s⟩
  · rintro ⟨_, _, r, s⟩; exact ⟨_, _, r, s⟩

lemma equivalent (hs : AngularAt σ p) (hs' : AngularAt σ' p₁)
    (e : σ p = L • σ' p₁) :
    Insignia g Ω z σ p ↔ Insignia g' Ω' z' σ' p₁ := by
  have sw : Function.Surjective (fun k => k / b) :=
    fun k => ⟨k * b, mul_div_cancel_right₀ _ h.pos.ne'⟩
  have sv : Function.Surjective (fun u => L⁻¹ • J u) := by
    intro u
    obtain ⟨y, hy⟩ := h.J_surj (L • u)
    exact ⟨y, by dsimp only; rw [hy, inv_smul_smul₀ h.hL.ne']⟩
  rw [constants, constants]
  nth_rw 2 [sw.exists]
  refine exists_congr fun k => ?_
  nth_rw 2 [sv.exists]
  refine exists_congr fun u => ?_
  rw [← h.round]
  exact and_congr_right fun r => h.shear k u r hs hs' e

end Pair

end Insignia

end

/-!
## Canonical auxiliary fields for a round mark

The clock and two-slot tangent frame form a screen for the appropriately
scaled representative. Consequently the transverse vector is unique,
and both auxiliary fields are given by explicit smooth formulas. We can
thus work pointwise and assemble afterwards.
-/

open NP.G

variable {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {z : V 4 → V 4}
  {w w' : V 4 → ℝ} {v v' : V 4 → V 4} {p : V 4}

namespace RoundAt
open SmoothBranching.Extensions

variable (r : RoundAt g Ω z w v p)
include r

lemma slot : LastSlot (w p ^ 2 • g (z p)) (pd 0 z p) (fun i => da i z p) (v p) where
  vl := by rw [smul_bil, r.transverse]
  ve _ := by rw [smul_bil, r.normal, mul_zero]
  vv := by rw [smul_bil, r.null, mul_zero]

lemma screen (hp : p ∈ cyl) (hs : (g (z p)).IsSymm)
    (hz : DifferentiableAt ℝ z p) (hΩ : DifferentiableAt ℝ Ω (z p))
    (zero : Ω ∘ z =ᶠ[𝓝[cyl] p] fun _ => 0) :
    Screen p (w p ^ 2 • g (z p)) (pd 0 z p) (fun i => da i z p) where
  mem := hp
  symm := hs.smul _
  ll := by
    rw [smul_bil, sq, mul_assoc, ← r.gradient, ← pd_comp hΩ hz,
      pd0_congr hp zero (hΩ.comp p hz) (differentiableAt_const _)]
    simp [pd]
  le i := by
    have e := da_congr hp zero (hΩ.comp p hz) (differentiableAt_const _) i
    rw [da, fderiv_comp p hΩ hz] at e
    change fderiv ℝ Ω (z p) (da i z p) = _ at e
    rw [smul_bil, sq, mul_assoc, ← r.gradient, e]
    simp [da]
  ee _ _ := by rw [smul_bil, r.cut]
  tangent := da_tangent z hp

lemma ne (hs : (g (z p)).IsSymm) : fderiv ℝ Ω (z p) ≠ 0 := by
  intro hn
  have t := r.transverse
  rw [bil_comm hs, sq, mul_assoc, ← r.gradient, hn, zero_apply, mul_zero] at t
  exact zero_ne_one t

def depth (g : V 4 → Mat 4 4) (z : V 4 → V 4) (p : V 4) : ℝ :=
  ∑ i, bil (g (z p)) (da i z p) (da i z p)

def weight (g : V 4 → Mat 4 4) (z : V 4 → V 4) (p : V 4) : ℝ :=
  Real.sqrt (2 / depth g z p)

lemma identity (hp : p ∈ cyl) : w p ^ 2 * depth g z p = 2 := by
  rw [depth, Finset.mul_sum]
  simp only [r.cut, q_trace hp]

lemma depth_ne (hp : p ∈ cyl) : depth g z p ≠ 0 :=
  right_ne_zero_of_mul ((r.identity hp).trans_ne two_ne_zero)

lemma weight_eq (hp : p ∈ cyl) : weight g z p = w p := by
  rw [weight, (div_eq_iff (r.depth_ne hp)).mpr (r.identity hp).symm, Real.sqrt_sq r.positive.le]

lemma cd_weight (hp : p ∈ cyl)
    (hz : ContDiffAt ℝ ∞ z p) (hg : ContDiffAt ℝ ∞ g (z p)) :
    ContDiffAt ℝ ∞ (weight g z) p := by
  have dc i := cd_da (m := ∞) hz (by decide) i
  have d : ContDiffAt ℝ ∞ (depth g z) p :=
    ContDiffAt.sum fun i _ => (hg.comp p hz).bil (dc i) (dc i)
  exact (contDiffAt_const.div d (r.depth_ne hp)).sqrt (div_ne_zero two_ne_zero (r.depth_ne hp))

variable [GAPI]

lemma unique (r' : RoundAt g Ω z w' v' p)
    (hp : p ∈ cyl) (hs : (g (z p)).IsSymm)
    (hz : DifferentiableAt ℝ z p) (hΩ : DifferentiableAt ℝ Ω (z p))
    (zero : Ω ∘ z =ᶠ[𝓝[cyl] p] fun _ => 0) :
    w p = w' p ∧ v p = v' p := by
  have e := (r.weight_eq hp).symm.trans (r'.weight_eq hp)
  exact ⟨e, GAPI.lastSlot_unique (r.screen hp hs hz hΩ zero) r.slot (e.symm ▸ r'.slot)⟩

lemma canonical (hp : p ∈ cyl) (hs : (g (z p)).IsSymm)
    (hz : ContDiffAt ℝ ∞ z p) (hg : ContDiffAt ℝ ∞ g (z p))
    (hΩ : DifferentiableAt ℝ Ω (z p)) (zero : Ω ∘ z =ᶠ[𝓝[cyl] p] fun _ => 0) :
    RoundAt g Ω z (weight g z) (last g z (weight g z)) p := by
  have e := r.weight_eq hp
  apply round_last (e.symm ▸ r.positive) (r.cd_weight hp hz hg) hz hg (r.ne hs)
  · rw [e]
    exact r.screen hp hs (hz.differentiableAt (by decide)) hΩ zero
  · intro x
    rw [e]
    exact r.gradient x

end RoundAt

namespace Insignia

public theorem provide [GAPI] [CurvatureAPI] [ConformalAPI] : API where
  gauge {_ _ _ _ _ _ _ _ _ _} hL hp {_ _} hg hg' cdΩ cdΩ' hz hz' hF hd ha hpos h0 pull face hs hs' shear :=
    Pair.equivalent ⟨hL, hp, hg, hg', cdΩ, cdΩ', hz, hz', hF, hd, ha, hpos, h0, pull, face⟩
      hs hs' shear
  unique hp hs hz hΩ zero h h' := h.unique h' hp hs hz hΩ zero
  table {g Ω z σ} cg hs hz hΩ zero h := by
    let w := RoundAt.weight g z
    let v := last g z w
    have e (p : V 4) : Ω ∘ z =ᶠ[𝓝[cyl] p] fun _ => 0 :=
      eventually_mem_nhdsWithin.mono zero
    have r : Round g Ω z w v := by
      intro p hp
      obtain ⟨_, _, r, -⟩ := h p hp
      exact r.canonical hp (hs p hp) (hz p hp) (cg p hp) (hΩ p hp) (e p)
    refine ⟨_, _, r, fun p hp => ?_⟩
    obtain ⟨_, _, r', sh⟩ := h p hp
    obtain ⟨a, b⟩ := (r p hp).unique r' hp (hs p hp)
      ((hz p hp).differentiableAt (by decide)) (hΩ p hp) (e p)
    unfold ShearAt
    rw [a, b]
    exact sh

end Insignia

end SmoothBranching.News

public section
namespace BlackHoleFormation.Assembly.Main
attribute [scoped instance] SmoothBranching.News.Insignia.provide
end BlackHoleFormation.Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse
