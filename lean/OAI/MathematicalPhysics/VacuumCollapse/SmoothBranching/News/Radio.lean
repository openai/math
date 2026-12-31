module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNews
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.GAngle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Reading the same incoming shear mark in different gauges

Covers coordinate change, conformal gauge change and physical length
rescaling at once. For II and VI.

`Pair` says that two marks are related (at one cylinder label and the
corresponding label in rescaled units). Change-of-gauge physical-side
matching of first jets suffices; concretely we ask for matching of values
on some interior with the point in its closure. `round` and `shear`
compare the two pointwise tables. In particular the connection correction
in the geometric shear formula is pure trace.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.Radio

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Rescaling the cylinder -/

@[expose] public section

/-- Map of the reading cylinder induced by multiplying physical
lengths by `L`. Takes labels *after* scaling to labels *before*. -/
def old (L : ℝ) (p : V 4) : V 4 := tx (p 0 / L) (sp p)

@[simp] lemma old_one (p : V 4) : old 1 p = p := by simp [old]

variable {L : ℝ}

@[simp] lemma old_tx (L t : ℝ) (x : V 3) :
    old L (tx t x) = tx (t / L) x := by simp [old]

@[simp] lemma old_sp (L : ℝ) (p : V 4) : sp (old L p) = sp p := sp_tx ..

lemma old_mul (A B : ℝ) (p : V 4) : old B (old A p) = old (A * B) p := by
  simp [old, div_div]

def iso (hL : 0 < L) : V 4 ≃L[ℝ] V 4 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := old L
    map_add' := by
      intro x y
      rw [old, old, old, sp_add, Pi.add_apply, add_div, tx_add]
    map_smul' := by
      intro t x
      rw [old, old, sp_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, tx_smul]
      rfl
    invFun := old L⁻¹
    left_inv x := by rw [old_mul, mul_inv_cancel₀ hL.ne', old_one]
    right_inv x := by rw [old_mul, inv_mul_cancel₀ hL.ne', old_one]
  }

lemma cd_old (hL : 0 < L) : ContDiff ℝ ∞ (old L) := (iso hL).contDiff

lemma pd_old {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hL : 0 < L) (f : V 4 → E) (i : Fin 4) (p : V 4) :
    pd i (f ∘ old L) p = (if i = 0 then L⁻¹ else 1) • pd i f (old L p) := by
  have hv : iso hL (Pi.single i 1) =
      (if i = 0 then L⁻¹ else 1) • (Pi.single i 1 : V 4) := by
    change old L _ = _
    funext j
    induction j using Fin.cases <;> by_cases h : i = 0 <;> simp [h, Ne.symm, old, sp]
  change fderiv ℝ (f ∘ iso hL) p (Pi.single i 1) = _
  rw [(iso hL).comp_right_fderiv]
  change fderiv ℝ f (old L p) (iso hL _) = _
  rw [hv, map_smul]
  rfl

end

open Coord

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

public structure Pair (g g' : V 4 → Mat 4 4) (Ω Ω' : V 4 → ℝ)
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

public lemma J_surj : Function.Surjective J := by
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

public lemma round :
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
public lemma shear (r : RoundAt g Ω z (fun _ => w) (fun _ => v) p)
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

end Pair

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.Radio
