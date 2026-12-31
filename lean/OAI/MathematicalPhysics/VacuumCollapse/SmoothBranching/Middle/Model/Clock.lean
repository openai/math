module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.PowerAPI
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# The linear double-null correction

In far coordinates at flat space, set the linearized DN gauge with
bottom marking fixed. See CLK W5c for the strategy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.Clock

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
  FastInstances FastInstances.Normed FastInstances.Elementwise

local notation "Tensor" => V 4 → Mat 4 4

section

/-- `∂Y`. Incoming partner N at flat space is `-x`. -/
def e : V 4 := Pi.single 0 1

def ρ (x : V 4) := rad (sp x)

def θ (x : V 4) := dir (sp x)

def ℓ (x : V 4) := 1 + x 0 / 2

/-- Dimensionless spatial basis. -/
def lift (x : V 4) (i : Fin 3) := tx 0 (ρ x • Pi.single i 1)

def run (f : V 4 → ℝ) (x : V 4) :=
  ∫ Y in x 0..2, f (tx Y (sp x))

variable (γ : Tensor) (H : V 4 → ℝ)

/-- Displacement of t. -/
def a := run fun x => bil (γ x) e e / 2

/-- Relative displacement of y. Here `H` is a regular representative of
`γ(N,N) / Y³`; using this datum keeps the construction regular at Scri.
For the high-order proxy we only need the operation on the interior. -/
def b (x : V 4) := -(x 0) / 2 * run H x

def push (i : Fin 3) (x : V 4) :=
  (bil (γ x) e (lift x i) + fderiv ℝ (a γ) x (lift x i)) / ℓ x ^ 2

/-- Angular displacement before normalization. -/
def c (x : V 4) : V 3 := fun i => run (push γ i) x

/-- Use an actual family of changes of coordinates. -/
def turn (s : ℝ) (x : V 4) :=
  let f := Real.exp (-s * a γ x)
  tx (x 0 * f * (1 + s * b H x)) ((ρ x * f) • dir (θ x + s • c γ x))

/-- Transformed conformal metric; physical metric pulls back as a tensor. -/
def family (s : ℝ) (x : V 4) :=
  ((1 + s * b H x) ^ 2)⁻¹ • Coord.pullback (turn γ H s) (Static.h 0 + s • γ) x

def velocity (x : V 4) := deriv (fun s => family γ H s x) 0

variable {x : V 4} {k : ℕ∞ω}

lemma ρpos (hx : sp x ≠ 0) : 0 < ρ x := rad_pos_iff.mpr hx

lemma ρcd (hx : sp x ≠ 0) : ContDiffAt ℝ k ρ x :=
  (contDiffAt_rad hx).comp x contDiff_sp.contDiffAt

lemma θcd (hx : sp x ≠ 0) : ContDiffAt ℝ k θ x :=
  (contDiffAt_dir hx).comp x contDiff_sp.contDiffAt

lemma θne (hx : sp x ≠ 0) : θ x ≠ 0 :=
  rad_pos_iff.mp (by rw [θ, rad_dir hx]; exact zero_lt_one)

lemma ℓpos (hx : x ∈ pier) : 0 < ℓ x := add_pos_of_pos_of_nonneg zero_lt_one
  (div_nonneg hx.2.1 (by norm_num))

lemma turn_zero : turn γ H 0 = id := by
  funext x
  have he : ρ x • dir (θ x) = sp x := by
    by_cases hx : sp x = 0
    · simp [ρ, hx]
    · rw [θ, dir_eq (rad_dir hx), ρ, rad_smul_dir]
  simp [turn, he]

lemma family_zero : family γ H 0 = Static.h 0 := by
  funext x
  simp [family, turn_zero, Coord.pullback, jacmat_id, pull_one]

lemma run_bottom (f : V 4 → ℝ) (hx : x 0 = 2) : run f x = 0 := by
  rw [run, hx, intervalIntegral.integral_same]

lemma turn_bottom (s : ℝ) (hx : x 0 = 2) : turn γ H s x = x := by
  have ha : a γ x = 0 := run_bottom _ hx
  have hb : b H x = 0 := by rw [b, run_bottom _ hx, mul_zero]
  have hc : c γ x = 0 := funext fun _ => run_bottom _ hx
  calc
    _ = turn γ H 0 x := by simp [turn, ha, hb, hc]
    _ = x := by rw [turn_zero, id_eq]

lemma turn_seek (hx : sp x ≠ 0) :
    Tendsto (fun s => turn γ H s x) (𝓝 0) (𝓝 x) := by
  have h : ContinuousAt (fun s => turn γ H s x) 0 := by
    have hdir : ContinuousAt (fun s : ℝ => dir (θ x + s • c γ x)) 0 :=
      ((contDiffAt_dir (k := 0) (by simpa using θne hx)).continuousAt.comp
        (continuousAt_const.add (continuousAt_id.smul continuousAt_const)))
    have hf : ContinuousAt (fun s => Real.exp (-s * a γ x)) 0 :=
      Real.continuous_exp.continuousAt.comp (continuousAt_id.neg.mul continuousAt_const)
    unfold turn
    exact ((continuousAt_const.mul hf).mul
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const))).tx
        ((continuousAt_const.mul hf).smul hdir)
  simpa only [turn_zero, id_eq] using h.tendsto

end

/-- Vertical segments to bottom stay inside the domain. -/
def Stable (S : Set (V 4)) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃Y⦄, Y ∈ uIcc (x 0) 2 → tx Y (sp x) ∈ S

lemma channel_stable : Stable channel := fun _ hx _ hY =>
  ⟨by rw [sp_tx]; exact hx.1, ordConnected_Ioo.uIcc_subset hx.2 (by norm_num) hY⟩

lemma pier_stable : Stable pier := fun _ hx _ hY =>
  ⟨by rw [sp_tx]; exact hx.1, ordConnected_Ico.uIcc_subset hx.2 (by norm_num) hY⟩

variable {x : V 4} {γ : Tensor} {H : V 4 → ℝ}

/-! ## Covariance

Simultaneous dilation and scalar amplitude change. Compare at any interior
point. This applies both to homogeneous profiles and in taking scaled
versions of a proxy. We keep it independent of regularity: all integrals
transform by constants, all change-of-variable steps for derivatives use
invertible linear charts. -/

section

open Static (dil sp_dil dil_zero dil_tx)

variable {R k : ℝ} {γ' : Tensor} {H' : V 4 → ℝ}

def dilation (hR : 0 < R) : V 4 ≃L[ℝ] V 4 := LinearEquiv.toContinuousLinearEquiv {
  toFun := dil R
  invFun := dil R⁻¹
  map_add' := by simp [dil, sp_add, smul_add, tx_add]
  map_smul' := by
    intro z x
    rw [dil, dil, sp_smul, smul_comm R]
    exact tx_smul ..
  left_inv := fun x => by simp [dil, hR.ne']
  right_inv := fun x => by simp [dil, hR.ne'] }

lemma jac_dil (hR : 0 < R) (x v : V 4) :
    jacmat (dil R) x *ᵥ v = dil R v := by
  change jacmat (dilation hR) x *ᵥ v = _
  rw [jacmat_mulVec, (dilation hR).fderiv]
  rfl

lemma bil_dil (hR : 0 < R) (g : Mat 4 4) (x v w : V 4) :
    bil (pull g (jacmat (dil R) x)) v w = bil g (dil R v) (dil R w) := by
  rw [bil_pull, jac_dil hR, jac_dil hR]

def byPull (hR : 0 < R) (x : V 4) : Mat 4 4 ≃L[ℝ] Mat 4 4 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun g => pull g (jacmat (dil R) x)
    invFun := fun g => pull g (jacmat (dil R⁻¹) x)
    map_add' := fun _ _ => add_pull ..
    map_smul' := fun _ _ => smul_pull ..
    left_inv := fun g => bil_ext fun v w => by
      rw [bil_dil (by positivity), bil_dil hR]
      simp [dil, hR.ne']
    right_inv := fun g => bil_ext fun v w => by
      rw [bil_dil hR, bil_dil (by positivity)]
      simp [dil, hR.ne'] }

structure Scales (γ γ' : Tensor) (H H' : V 4 → ℝ) (R k : ℝ) : Prop where
  pos : 0 < R
  metric {x : V 4} : x ∈ channel → Coord.pullback (dil R) γ' x = k • γ x
  radial {x : V 4} : x ∈ channel → H' (dil R x) = k * H x

namespace Scales

lemma dil_e : dil R e = e := by simp [dil, e, sp_single_zero, tx_single_zero]

lemma rhoDil (hR : 0 < R) : ρ (dil R x) = R * ρ x := by
  rw [ρ, sp_dil, rad_smul, abs_of_pos hR, ρ]

lemma runScale {f g : V 4 → ℝ} (hx : x ∈ channel)
    (h : ∀ z ∈ channel, g (dil R z) = k * f z) :
    run g (dil R x) = k * run f x := by
  rw [run, dil_zero, sp_dil, run, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun Y hY => ?_
  rw [← dil_tx, h _ (channel_stable hx hY)]

variable (h : Scales γ γ' H H' R k)
include h

lemma bilScale (hx : x ∈ channel) (v w : V 4) :
    bil (γ' (dil R x)) (dil R v) (dil R w) = k * bil (γ x) v w := by
  rw [← bil_dil h.pos _ x, ← smul_bil, ← h.metric hx]
  rfl

lemma aScale (hx : x ∈ channel) : a γ' (dil R x) = k * a γ x := by
  refine runScale hx fun z hz => ?_
  have hf := h.bilScale hz e e
  rw [dil_e] at hf
  rw [hf, mul_div_assoc]

lemma bScale (hx : x ∈ channel) : b H' (dil R x) = k * b H x := by
  rw [b, dil_zero, runScale hx (fun _ => h.radial), b, mul_left_comm]

lemma daScale (hx : x ∈ channel) (v : V 4) :
    fderiv ℝ (a γ') (dil R x) (dil R v) = k * fderiv ℝ (a γ) x v := by
  have en : (a γ' ∘ dilation h.pos) =ᶠ[𝓝 x] k • a γ :=
    (isOpen_channel.eventually_mem hx).mono fun _ => h.aScale
  have E := en.fderiv_eq (𝕜 := ℝ)
  rw [ContinuousLinearEquiv.comp_right_fderiv, fderiv_const_smul_field] at E
  exact DFunLike.congr_fun E v

lemma cScale (hx : x ∈ channel) : c γ' (dil R x) = k • c γ x := by
  funext i
  refine runScale hx fun z hz => ?_
  have hb := h.bilScale hz e (lift z i)
  rw [dil_e] at hb
  have hl : lift (dil R z) i = dil R (lift z i) := by
    rw [lift, rhoDil h.pos, lift, dil_tx, smul_smul]
  rw [push, push, hl, hb, h.daScale hz, ℓ, dil_zero, ← mul_add, mul_div_assoc]
  rfl

lemma turnScale (hx : x ∈ channel) (s : ℝ) :
    turn γ' H' s (dil R x) = dil R (turn γ H (k*s) x) := by
  dsimp only [turn]
  rw [h.aScale hx, h.bScale hx, h.cScale hx, dil_tx, dil_zero,
    rhoDil h.pos, θ, sp_dil, dir_smul h.pos, smul_smul, smul_smul]
  rw [show -s * (k * a γ x) = -(k*s) * a γ x by ring,
    ← mul_assoc s k, mul_comm s k, mul_assoc R, θ]

lemma jacScale (hx : x ∈ channel) (s : ℝ) :
    jacmat (turn γ' H' s) (dil R x) * jacmat (dil R) x =
      jacmat (dil R) (turn γ H (k*s) x) * jacmat (turn γ H (k*s)) x := by
  have en : turn γ' H' s ∘ dilation h.pos =ᶠ[𝓝 x] dilation h.pos ∘ turn γ H (k*s) :=
    (isOpen_channel.eventually_mem hx).mono fun _ hy => h.turnScale hy s
  have E := en.fderiv_eq (𝕜 := ℝ)
  rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearEquiv.comp_fderiv] at E
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    jac_dil h.pos, jac_dil h.pos, jacmat_mulVec, jacmat_mulVec]
  exact DFunLike.congr_fun E _

variable [Static.API]

lemma sumScale (hx : x ∈ channel) (s : ℝ) :
    Coord.pullback (dil R) (Static.h 0 + s • γ') x =
      (Static.h 0 + (k*s) • γ) x := by
  have h₀ := (Static.API.zoneFacts (zone_pier (channel_pier hx))).pull_dil h.pos
  rw [mul_zero, Coord.pullback] at h₀
  have h₁ := h.metric hx
  rw [Coord.pullback] at h₁
  rw [Coord.pullback, Pi.add_apply, Pi.smul_apply, add_pull, smul_pull, h₀, h₁,
    smul_smul, mul_comm s k]
  rfl

lemma familyScale (hx : x ∈ channel) :
    (byPull h.pos x ∘ fun s => family γ' H' s (dil R x)) =ᶠ[𝓝 0]
      fun s => family γ H (k*s) x := by
  have ht : Tendsto (fun s => k*s) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := k)).mul (tendsto_id (α := ℝ) (x := 𝓝 0))
  filter_upwards [((turn_seek γ H hx.1).comp ht).eventually
    (isOpen_channel.eventually_mem hx)] with s hs
  change turn γ H (k*s) x ∈ channel at hs
  have he := h.sumScale hs s
  rw [Coord.pullback] at he
  change pull (family γ' H' s _) _ = _
  rw [family, smul_pull, h.bScale hx, ← mul_assoc s k, mul_comm s k,
    Coord.pullback, ← pull_mul, h.jacScale hx, pull_mul, h.turnScale hx, he]
  rfl

lemma velocityScale (hx : x ∈ channel) :
    Coord.pullback (dil R) (velocity γ' H') x = k • velocity γ H x := by
  have he := (h.familyScale hx).deriv_eq
  rw [deriv_comp_mul_left k (fun s => family γ H s x),
    mul_zero, deriv, ContinuousLinearEquiv.comp_fderiv] at he
  exact he

end Scales

end

/-! ## Continuity of the operation

Use `TendsCAt`, the same notion of convergence with derivatives as in the
middle evolution. We include an extra real parameter in these statements:
this enables tracking differences via interpolation (`Pair.eval`).
-/

section Continuity

variable {ι : Type} {l : Filter ι} {S : Set (V 4)}
  {G : ι → ℝ → (Tensor)} {J : ι → ℝ → V 4 → ℝ} {k : ℕ∞ω}

/-- Convergence with the extra parameter. -/
def Arrives {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ∞ω) (l : Filter ι) (S : Set (V 4)) (f : ι → ℝ → V 4 → F) (g : V 4 → F) : Prop :=
  ∀ r x, x ∈ S →
    TendsCAt k l (fun i p => f i p.1 p.2) (fun p => g p.2) (r,x)

namespace Arrives

lemma of_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → ℝ → V 4 → F} {g : V 4 → F}
    (hf : Arrives k l S f g) {m : ℕ∞ω} (hm : m ≤ k) : Arrives m l S f g :=
  fun r x hx => (hf r x hx).of_le hm

variable (hs : Stable S) (hd : S ⊆ pier)
include hs

lemma running (h : Arrives k l S J H) (hk : k ≤ ∞) :
    Arrives k l S (fun i r => run (J i r)) (run H) := by
  intro r x hx
  unfold run
  refine TendsCAt.integral (x := (r,x)) (tendsCAt_snd.apply 0) tendsCAt_fixed
    (r := fun i p => J i p.1.1 (tx p.2 (sp p.1.2)))
    (r₀ := fun p => H (tx p.2 (sp p.1.2))) (fun Y hY => ?_) (hk.trans_lt (by decide)).ne
  have he : ContDiffAt ℝ k (fun p : (ℝ × V 4) × ℝ => (p.1.1, tx p.2 (sp p.1.2))) ((r,x),Y) :=
    contDiffAt_fst.fst.prodMk (contDiffAt_snd.tx contDiffAt_fst.snd.sp)
  exact he.tendsCAt.andThen (h _ _ (hs hx hY))

lemma a_op (h : Arrives k l S G γ) (hk : k ≤ ∞) :
    Arrives k l S (fun i r => a (G i r)) (a γ) := by
  unfold a
  refine running hs (fun r x hx => (h r x hx).post
    ((contDiffAt_id.bil contDiffAt_const contDiffAt_const).div_const _)) hk

lemma b_op (h : Arrives k l S J H) (hk : k ≤ ∞) :
    Arrives k l S (fun i r => b (J i r)) (b H) := by
  intro r x hx
  unfold b
  exact ((tendsCAt_snd.apply 0).neg.div tendsCAt_fixed (by norm_num)).mul
    (running hs h hk r x hx)

include hd

lemma push_op (h : Arrives (k+1) l S G γ) (hk : k ≤ ∞) (j : Fin 3) :
    Arrives k l S (fun i r => push (G i r) j) (push γ j) := by
  intro r x hx
  have ha := (a_op hs h (add_le_add_left hk 1) r x hx).fderiv2 le_rfl
  have hl : ContDiffAt ℝ k (fun x => lift x j) x :=
    contDiffAt_const.tx ((ρcd (hd hx).1).smul contDiffAt_const)
  have he : ContDiffAt ℝ k ℓ x :=
    contDiffAt_const.add ((contDiff_apply ..).contDiffAt.div_const _)
  have hl' := (hl.tendsCAt (l := l)).snd' (y := r)
  unfold push
  exact (((((h r x hx).of_le le_self_add).prodMk hl').post
    (contDiffAt_fst.bil contDiffAt_const contDiffAt_snd)).add (ha.clm_apply hl')).div
      (he.tendsCAt.snd'.pow _) (pow_ne_zero _ (ℓpos (hd hx)).ne')

lemma c_op (h : Arrives (k+1) l S G γ) (hk : k ≤ ∞) :
    Arrives k l S (fun i r => c (G i r)) (c γ) :=
  fun r x hx => TendsCAt.pi fun j => running hs (push_op hs hd h hk j) hk r x hx

lemma turn_op (hg : Arrives (k+1) l S G γ) (hh : Arrives k l S J H)
    (hk : k ≤ ∞) (r : ℝ) (hx : x ∈ S) :
    TendsCAt k l
      (fun i (p : (ℝ × ℝ) × V 4) => turn (G i p.1.2) (J i p.1.2) p.1.1 p.2)
      (fun p => turn γ H p.1.1 p.2) ((0,r),x) := by
  have he := (tendsCAt_fst (p := (((0 : ℝ),r),x)) (l := l) (n := k))
  have hs' := he.fst
  have hr := he.snd.prodMk tendsCAt_snd
  have ha := hr.andThen (a_op hs (hg.of_le le_self_add) hk r x hx)
  have hb := hr.andThen (b_op hs hh hk r x hx)
  have hc := hr.andThen (c_op hs hd hg hk r x hx)
  have hf := (hs'.neg.mul ha).post Real.contDiff_exp.contDiffAt
  have hd' := ((θcd (hd hx).1).tendsCAt.snd'.add (hs'.smul hc)).post (contDiffAt_dir (by
    simpa using θne (hd hx).1))
  dsimp only [turn]
  exact ((((tendsCAt_snd.apply 0).mul hf).mul
    (tendsCAt_fixed.add (hs'.mul hb))).prodMk
      (((ρcd (hd hx).1).tendsCAt.snd'.mul hf).smul hd')).post
        (contDiffAt_fst.tx contDiffAt_snd)

lemma family_op [Static.API] (hg : Arrives (k+1+1) l S G γ)
    (hh : Arrives (k+1+1) l S J H)
    (hk : k ≤ ∞) (r : ℝ) (hx : x ∈ S) :
    TendsCAt k l
      (fun i (p : (ℝ × ℝ) × V 4) => family (G i p.1.2) (J i p.1.2) p.1.1 p.2)
      (fun p => family γ H p.1.1 p.2) ((0,r),x) := by
  have hk' : k ≤ k+1+1 := le_self_add.trans le_self_add
  have ht := turn_op hs hd hg (hh.of_le le_self_add) (add_le_add_left hk 1) r hx
  have hj := (ht.fderiv2 le_rfl).post (matCL 4 4).symm.contDiff.contDiffAt
  have jm (f : V 4 → V 4) (x : V 4) :
      (matCL 4 4).symm (fderiv ℝ f x) = jacmat f x := by rw [← matCL_jacmat]; simp
  simp only [jm] at hj
  have he := (tendsCAt_fst (p := (((0 : ℝ),r),x)) (l := l) (n := k))
  have ht' := ht.of_le (m := k) le_self_add
  have hh₀ : ContDiffAt ℝ k (Static.h 0) (turn γ H 0 x) := by
    rw [turn_zero]
    exact (Static.API.zoneFacts (zone_pier (hd hx))).metric.contDiffAt.of_le hk
  have hm := (ht'.post hh₀).add (he.fst.smul
    ((he.snd.prodMk ht').andThen (hg.of_le hk' r (turn γ H 0 x) (by rwa [turn_zero]))))
  have hb := (he.snd.prodMk tendsCAt_snd).andThen (b_op hs (hh.of_le hk') hk r x hx)
  have hc := (((tendsCAt_fixed (c := (1:ℝ))).add (he.fst.mul hb)).pow 2).inv (by simp)
  exact hc.smul ((hm.prodMk hj).post (contDiffAt_fst.pull contDiffAt_snd))

lemma velocity_op [Static.API] (hg : Arrives (k+1+1+1) l S G γ)
    (hh : Arrives (k+1+1+1) l S J H)
    (hk : k ≤ ∞) :
    Arrives k l S (fun i r => velocity (G i r) (J i r)) (velocity γ H) := by
  intro r x hx
  have hp : ContDiffAt ℝ (k+1)
      (fun p : ℝ × ℝ × V 4 => ((p.1,p.2.1),p.2.2)) (0,r,x) :=
    (contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd
  have ha := hp.tendsCAt.andThen (family_op hs hd hg hh (add_le_add_left hk 1) r hx)
  exact ((tendsCAt_fixed (c := (0:ℝ))).prodMk tendsCAt_id).andThen
    ((ha.fderiv1 le_rfl).clm_apply (tendsCAt_fixed (c := (1:ℝ))))

end Arrives

lemma constant_arrives {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : V 4 → F} (h : ∀ x ∈ S, ContDiffAt ℝ k g x) :
    Arrives k (⊤ : Filter ℝ) S (fun _ _ => g) g :=
  fun _ x hx => (h x hx).tendsCAt.snd'

lemma Arrives.cd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → ℝ → V 4 → F} {g : V 4 → F}
    (hf : Arrives k l S f g) (hx : x ∈ S) : ContDiffAt ℝ k g x :=
  (hf 0 x hx).contDiffAt.comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma velocity_cd [Static.API] (hs : Stable S) (hd : S ⊆ pier)
    (hk : k ≤ ∞)
    (hg : ∀ x ∈ S, ContDiffAt ℝ (k+1+1+1) γ x)
    (hh : ∀ x ∈ S, ContDiffAt ℝ (k+1+1+1) H x)
    (hx : x ∈ S) : ContDiffAt ℝ k (velocity γ H) x :=
  (Arrives.velocity_op hs hd (constant_arrives hg) (constant_arrives hh) hk).cd hx

end Continuity

/-! ## Verifying the linear gauge -/

structure Prepared (γ : Tensor) (H : V 4 → ℝ) : Prop where
  cd : ∀ x ∈ pier, ContDiffAt ℝ 900 γ x
  cdH : ∀ x ∈ pier, ContDiffAt ℝ 900 H x
  vanish {x : V 4} : x ∈ channel → bil (γ x) x x = (x 0)^3 * H x
  scales {R : ℝ} : 0 < R → Scales γ γ H H R (R⁻¹)

namespace Prepared

variable (h : Prepared γ H)
include h

lemma a_cd (hx : x ∈ pier) : ContDiffAt ℝ 900 (a γ) x :=
  (Arrives.a_op pier_stable (constant_arrives h.cd) (by decide)).cd hx

lemma b_cd (hx : x ∈ pier) : ContDiffAt ℝ 900 (b H) x :=
  (Arrives.b_op pier_stable (constant_arrives h.cdH) (by decide)).cd hx

lemma push_cd (i : Fin 3) (hx : x ∈ pier) : ContDiffAt ℝ 899 (push γ i) x :=
  (Arrives.push_op (k := 899) pier_stable (by exact subset_rfl)
    (constant_arrives h.cd) (by decide) i).cd hx

lemma c_cd (hx : x ∈ pier) : ContDiffAt ℝ 899 (c γ) x :=
  (Arrives.c_op (k := 899) pier_stable (by exact subset_rfl)
    (constant_arrives h.cd) (by decide)).cd hx

lemma turn_cd (hx : x ∈ pier) :
    ContDiffAt ℝ 899 (Function.uncurry (turn γ H)) (0,x) := by
  have ht := Arrives.turn_op (k := 899) pier_stable subset_rfl
    (constant_arrives h.cd) ((constant_arrives h.cdH).of_le (by decide))
    (by decide) 0 hx
  exact ht.contDiffAt.comp (0,x)
    ((contDiffAt_fst.prodMk (contDiffAt_const (c := (0:ℝ)))).prodMk contDiffAt_snd)

lemma family_cd [Static.API] (hx : x ∈ pier) :
    ContDiffAt ℝ 898 (Function.uncurry (family γ H)) (0,x) := by
  have ht := Arrives.family_op (k := 898) pier_stable subset_rfl
    (constant_arrives h.cd) (constant_arrives h.cdH) (by decide) 0 hx
  exact ht.contDiffAt.comp (0,x)
    ((contDiffAt_fst.prodMk (contDiffAt_const (c := (0:ℝ)))).prodMk contDiffAt_snd)

lemma vel [Static.API] (hx : x ∈ pier) :
    HasDerivAt (fun s => family γ H s x) (velocity γ H x) 0 :=
  ((h.family_cd hx).comp 0 (contDiffAt_id.prodMk (contDiffAt_const (c := x)))).differentiableAt
    (by decide) |>.hasDerivAt

end Prepared

/-! The displacement equations. -/

lemma runFTC {f : V 4 → ℝ} (hf : ContinuousOn f channel) (hx : x ∈ channel) :
    HasDerivAt (fun Y => run f (tx Y (sp x))) (- f x) (x 0) := by
  have hc : ContinuousOn (fun Y => f (tx Y (sp x))) (Ioo 0 (9/4)) :=
    hf.comp (continuous_id.tx continuous_const).continuousOn
      (fun _ hY => ⟨by rw [sp_tx]; exact hx.1, hY⟩)
  have hs : uIcc (x 0) 2 ⊆ Ioo 0 (9/4) :=
    ordConnected_Ioo.uIcc_subset hx.2 (by norm_num)
  simpa only [run, tx_zero, sp_tx, tx_sp] using intervalIntegral.integral_hasDerivAt_left
    (hc.mono hs).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioo _ hx.2)
    (hc.continuousAt (isOpen_Ioo.mem_nhds hx.2))

lemma d_vert {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V 4 → F}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun Y => f (tx Y (sp x))) (fderiv ℝ f x e) (x 0) := by
  have ht : HasDerivAt (fun Y => tx Y (sp x)) e (x 0) := by
    simpa only [e, tx_single_zero] using (hasDerivAt_id' (x 0)).tx (hasDerivAt_const _ (sp x))
  exact HasFDerivAt.comp_hasDerivAt _ (by rw [tx_sp]; exact hf.hasFDerivAt) ht

namespace Prepared

variable (h : Prepared γ H)
include h

lemma e_a (hx : x ∈ channel) :
    fderiv ℝ (a γ) x e = -(bil (γ x) e e / 2) :=
  (d_vert ((h.a_cd (channel_pier hx)).differentiableAt (by decide))).unique
    (runFTC (fun _ hy =>
      (((h.cd _ (channel_pier hy)).bil contDiffAt_const contDiffAt_const).div_const _)
        |>.continuousAt.continuousWithinAt) hx)

lemma e_c (hx : x ∈ channel) (i : Fin 3) :
    fderiv ℝ (c γ) x e i = -push γ i x := by
  have hv := d_vert ((h.c_cd (channel_pier hx)).differentiableAt (by decide))
  exact (hasDerivAt_pi.mp hv i).unique
    (runFTC (fun _ hy => (h.push_cd i (channel_pier hy)).continuousAt.continuousWithinAt) hx)

lemma x_b (hx : x ∈ channel) :
    fderiv ℝ (b H) x x = (x 0)^2 / 2 * H x := by
  have hd : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
  have hd' : HasDerivAt (fun t : ℝ => b H (t • x)) (fderiv ℝ (b H) x x) 1 :=
    show HasDerivAt (b H ∘ _) _ _ from HasFDerivAt.comp_hasDerivAt _
      (show HasFDerivAt (b H) (fderiv ℝ (b H) x) ((1:ℝ) • x) by
        rw [one_smul]
        exact ((h.b_cd (channel_pier hx)).differentiableAt (by decide)).hasFDerivAt)
      hd
  have hf := runFTC (f := H)
    (fun _ hy => (h.cdH _ (channel_pier hy)).continuousAt.continuousWithinAt) hx
  have he : HasDerivAt (fun t : ℝ => t * x 0) (x 0) 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).mul_const (x 0)
  have hh : HasDerivAt (fun t => run H (tx (t * x 0) (sp x))) (-H x * x 0) 1 :=
    HasDerivAt.comp (h₂ := fun Y => run H (tx Y (sp x))) _ (by rwa [one_mul]) he
  rw [show (x 0)^2 / 2 * H x = -(x 0) / 2 * (-H x * x 0) by ring]
  refine hd'.unique ((hh.const_mul _).congr_of_eventuallyEq ?_)
  filter_upwards [he.continuousAt.eventually
    (isOpen_Ioo.eventually_mem (show (1:ℝ) * x 0 ∈ Ioo 0 (9/4) by rw [one_mul]; exact hx.2)),
    lt_mem_nhds zero_lt_one] with t hy ht
  have hq : tx (t * x 0) (sp x) ∈ channel := ⟨by rw [sp_tx]; exact hx.1, hy⟩
  have heq : t • x = Static.dil t (tx (t * x 0) (sp x)) := by
    rw [Static.dil_tx, tx_smul, tx_sp]
  rw [heq, (h.scales ht).bScale hq, b, tx_zero]
  field_simp

end Prepared

/-! Differentiate the metric. The simple finite transformation formulas
for t, y and θ simplify changes in their differentials. -/

namespace Prepared

section Slot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinate one-form evaluated on a transported vector. -/
def one (γ : Tensor) (H : V 4 → ℝ) (x : V 4) (f : V 4 → E) (v : V 4) (s : ℝ) :=
  fderiv ℝ f (turn γ H s x) (fderiv ℝ (turn γ H s) x v)

lemma one_zero (f : V 4 → E) (v : V 4) :
    one γ H x f v 0 = fderiv ℝ f x v := by
  simp [one, turn_zero]

end Slot

variable (h : Prepared γ H)
include h

lemma coordinates (hx : x ∈ channel) :
    ∀ᶠ p : ℝ × V 4 in 𝓝 (0,x),
      Far.t (turn γ H p.1 p.2) = Far.t p.2 + p.1 * a γ p.2 ∧
      Far.y (turn γ H p.1 p.2) = Far.y p.2 + p.1 * (Far.y p.2 * b H p.2) ∧
      θ (turn γ H p.1 p.2) = dir (θ p.2 + p.1 • c γ p.2) := by
  have snd : ContinuousAt Prod.snd ((0:ℝ),x) := continuousAt_snd
  have hc : ContinuousAt (fun p : ℝ × V 4 => θ p.2 + p.1 • c γ p.2) (0,x) :=
    ((θcd (k := 0) hx.1).continuousAt.comp snd).add (continuousAt_fst.smul
      ((h.c_cd (channel_pier hx)).continuousAt.comp snd))
  filter_upwards [hc.eventually_ne (by simpa using θne hx.1),
    continuousAt_snd.eventually (isOpen_channel.eventually_mem hx)]
  rintro ⟨s,z⟩ hn hz
  dsimp only at hn hz ⊢
  have hp := mul_pos (ρpos hz.1) (Real.exp_pos (-s * a γ z))
  have ht : Far.t (turn γ H s z) = Far.t z + s * a γ z := by
    rw [Far.t]
    dsimp only [turn]
    rw [sp_tx, rad_smul, abs_of_pos hp, rad_dir hn, mul_one,
      Real.log_mul (ρpos hz.1).ne' (Real.exp_ne_zero _), Real.log_exp, Far.t, ρ]
    ring
  refine ⟨ht, ?_, ?_⟩
  · rw [Far.y, ht, Far.y]
    dsimp only [turn]
    rw [tx_zero, Real.exp_add, neg_mul, Real.exp_neg]
    field_simp
  · rw [θ]
    dsimp only [turn]
    rw [sp_tx, dir_smul hp, dir_eq (rad_dir hn)]

lemma dtTurn (hx : x ∈ channel) :
    DifferentiableAt ℝ (fun s => turn γ H s x) 0 :=
  ((h.turn_cd (channel_pier hx)).comp 0
    (contDiffAt_id.prodMk (contDiffAt_const (c := x)))).differentiableAt (by decide)

lemma dJac (hx : x ∈ channel) (v : V 4) :
    DifferentiableAt ℝ (fun s => fderiv ℝ (turn γ H s) x v) 0 :=
  (((h.turn_cd (channel_pier hx)).fderiv contDiffAt_const
    (by decide : (1:ℕ∞ω)+1 ≤ 899)).clm_apply contDiffAt_const).differentiableAt (by decide)

lemma slot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hx : x ∈ channel) (v : V 4)
    (f : V 4 → E) (r : ℝ → V 4 → E)
    (hf : ContDiffAt ℝ 1 f x)
    (hr : ∀ᶠ p : ℝ × V 4 in 𝓝 (0,x), f (turn γ H p.1 p.2) = r p.1 p.2) :
    one γ H x f v =ᶠ[𝓝 0] fun s => fderiv ℝ (r s) x v := by
  have ht : Tendsto (fun s : ℝ => (s,x)) (𝓝 0) (𝓝 (0,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually hr.eventually_nhds,
    ht.eventually ((h.turn_cd (channel_pier hx)).eventually (by decide)),
    (turn_seek γ H hx.1).eventually (hf.eventually (by decide))]
  intro s he hs hc
  have eg : (f ∘ turn γ H s) =ᶠ[𝓝 x] r s :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he
  have hd : DifferentiableAt ℝ (turn γ H s) x :=
    (hs.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
  rw [← eg.fderiv_eq, fderiv_comp _ (hc.differentiableAt (by decide)) hd]
  rfl

lemma scalar (hx : x ∈ channel) (v : V 4) (f g : V 4 → ℝ)
    (hf : ContDiffAt ℝ 1 f x) (hg : DifferentiableAt ℝ g x)
    (hr : ∀ᶠ p : ℝ × V 4 in 𝓝 (0,x), f (turn γ H p.1 p.2) = f p.2 + p.1 * g p.2) :
    HasDerivAt (one γ H x f v) (fderiv ℝ g x v) 0 := by
  have ha : HasDerivAt (fun s => fderiv ℝ f x v + s * fderiv ℝ g x v) (fderiv ℝ g x v) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (fderiv ℝ g x v)).const_add (fderiv ℝ f x v)
  refine ha.congr_of_eventuallyEq
    ((h.slot hx v f (fun s p => f p + s * g p) hf hr).trans ?_)
  refine .of_forall fun s => ?_
  change fderiv ℝ (f + s • g) x v = _
  rw [fderiv_add (hf.differentiableAt (by decide)) (hg.const_smul s),
    fderiv_const_smul_field]
  rfl

lemma dtRule (hx : x ∈ channel) (v : V 4) :
    HasDerivAt (one γ H x Far.t v) (fderiv ℝ (a γ) x v) 0 :=
  h.scalar hx v _ _ (Far.contDiffAt_t hx.1)
    ((h.a_cd (channel_pier hx)).differentiableAt (by decide))
    ((h.coordinates hx).mono fun _ he => he.1)

lemma dyRule (hx : x ∈ channel) (v : V 4) :
    HasDerivAt (one γ H x Far.y v)
      (fderiv ℝ Far.y x v * b H x + Far.y x * fderiv ℝ (b H) x v) 0 := by
  have dy := Far.differentiableAt_y hx.1
  have db := (h.b_cd (channel_pier hx)).differentiableAt (by decide)
  have ht := h.scalar hx v _ (Far.y * b H) (Far.contDiffAt_y hx.1) (dy.mul db)
    ((h.coordinates hx).mono fun _ he => he.2.1)
  rw [fderiv_mul dy db] at ht
  rw [mul_comm _ (b H x), add_comm]
  exact ht

lemma dAng (hx : x ∈ channel) (v : V 4) :
    DifferentiableAt ℝ (one γ H x θ v) 0 :=
  (DifferentiableAt.comp _ (by
    rw [turn_zero]
    exact ((θcd (k := 2) hx.1).fderiv_right
      (by decide : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by decide))
    (h.dtTurn hx)).clm_apply (h.dJac hx v)

lemma angRule (hx : x ∈ channel) (v : V 4) (hv : fderiv ℝ θ x v = 0) :
    HasDerivAt (one γ H x θ v)
      (fderiv ℝ dir (θ x) (fderiv ℝ (c γ) x v)) 0 := by
  have he := h.slot hx v θ (fun s => dir ∘ (θ + s • c γ)) (θcd hx.1)
    ((h.coordinates hx).mono fun _ ht => ht.2.2)
  have hn : θ x + (0:ℝ) • c γ x ≠ 0 := by simpa using θne hx.1
  have df : DifferentiableAt ℝ (fun s : ℝ => θ x + s • c γ x) 0 :=
    by fun_prop
  have dd := ((contDiffAt_dir (k := 2) hn).fderiv_right
    (by decide : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by decide)
  have ht := ((hasDerivAt_id' (0:ℝ)).smul
    ((dd.comp 0 df).clm_apply (differentiableAt_const (fderiv ℝ (c γ) x v))).hasDerivAt)
  simp only [zero_smul, one_smul, zero_add, add_zero, Function.comp_apply] at ht
  have dθ := (θcd (k := 1) hx.1).differentiableAt (by decide)
  have dc := (h.c_cd (channel_pier hx)).differentiableAt (by decide)
  refine ht.congr_of_eventuallyEq (he.trans ?_)
  filter_upwards [df.continuousAt.eventually_ne hn] with s hs
  have hd : DifferentiableAt ℝ dir ((θ + s • c γ) x) :=
    (contDiffAt_dir (k := 1) hs).differentiableAt (by decide)
  rw [fderiv_comp x hd (dθ.add (dc.const_smul s)), fderiv_add dθ (dc.const_smul s),
    fderiv_const_smul_field, ContinuousLinearMap.comp_apply, add_apply,
    hv, zero_add, Pi.smul_apply, smul_apply, map_smul]
  rfl

variable [Static.API]

omit h in
lemma bil_flat (hx : x ∈ pier) (v w : V 4) :
    bil (Static.h 0 x) v w =
      ρ x * (fderiv ℝ Far.t x v * fderiv ℝ Far.y x w +
             fderiv ℝ Far.y x v * fderiv ℝ Far.t x w) +
      ℓ x ^ 2 * (fderiv ℝ θ x v ⬝ᵥ fderiv ℝ θ x w) := by
  rw [(Static.API.zoneFacts (zone_pier hx)).bil_h, Static.API.lap_flat,
    Static.API.L_flat (zone_pier hx), one_mul,
    Far.fderiv_t, Far.fderiv_t, Far.fderiv_y, Far.fderiv_y]
  rfl

lemma formula (hx : x ∈ channel) (v w : V 4) (hv : fderiv ℝ θ x v = 0)
    (hn : fderiv ℝ Far.t x v * fderiv ℝ Far.y x w +
          fderiv ℝ Far.y x v * fderiv ℝ Far.t x w = 0) :
    bil (velocity γ H x) v w =
      ρ x * (fderiv ℝ (a γ) x v * fderiv ℝ Far.y x w +
        fderiv ℝ Far.t x v *
          (fderiv ℝ Far.y x w * b H x + Far.y x * fderiv ℝ (b H) x w) +
        ((fderiv ℝ Far.y x v * b H x + Far.y x * fderiv ℝ (b H) x v) *
          fderiv ℝ Far.t x w + fderiv ℝ Far.y x v * fderiv ℝ (a γ) x w)) +
      ℓ x ^ 2 * (fderiv ℝ dir (θ x) (fderiv ℝ (c γ) x v) ⬝ᵥ fderiv ℝ θ x w) +
      bil (γ x) v w := by
  have hd := h.dtTurn hx
  have hr : DifferentiableAt ℝ (fun s => ρ (turn γ H s x)) 0 :=
    DifferentiableAt.comp (g := ρ) 0 (by
      rw [turn_zero]; exact (ρcd (k := 1) hx.1).differentiableAt (by decide)) hd
  have ds := hr.hasDerivAt.mul (((h.dtRule hx v).mul (h.dyRule hx w)).add
    ((h.dyRule hx v).mul (h.dtRule hx w)))
  have hl : DifferentiableAt ℝ (fun s => ℓ (turn γ H s x) ^ 2) 0 :=
    DifferentiableAt.comp (g := fun z => ℓ z ^ 2) 0 (by unfold ℓ; fun_prop) hd
  have da := hl.hasDerivAt.mul ((h.angRule hx v hv).dotProduct (h.dAng hx w).hasDerivAt)
  have hg : DifferentiableAt ℝ (fun s => γ (turn γ H s x)) 0 :=
    DifferentiableAt.comp 0 (by
      rw [turn_zero]; exact (h.cd x (channel_pier hx)).differentiableAt (by decide)) hd
  have dg := (hasDerivAt_id' (0:ℝ)).mul ((hg.bil (h.dJac hx v) (h.dJac hx w)).hasDerivAt)
  have de : DifferentiableAt ℝ (fun s : ℝ => ((1 + s * b H x)^2)⁻¹) 0 :=
    (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => (1 + s * b H x)^2) 0).inv (by simp)
  have dc := de.hasDerivAt.mul ((ds.add da).add dg)
  simp only [Pi.add_apply, Pi.mul_apply, one_zero, turn_zero, id_eq, fderiv_id,
    ContinuousLinearMap.id_apply, hn, hv, zero_dotProduct, zero_mul, mul_zero,
    add_zero, zero_add, one_pow, inv_one, one_mul] at dc
  have dh : HasDerivAt (fun s => bil (family γ H s x) v w) (bil (velocity γ H x) v w) 0 := by
    simpa only [bil_zero_left, bil_zero_right, add_zero] using
      (h.vel (channel_pier hx)).bil (hasDerivAt_const _ v) (hasDerivAt_const _ w)
  refine dh.unique (dc.congr_of_eventuallyEq ?_)
  filter_upwards [(turn_seek γ H hx.1).eventually (isOpen_channel.eventually_mem hx)] with s hs
  rw [family, Coord.pullback, smul_bil, bil_pull, jacmat_mulVec, jacmat_mulVec, Pi.add_apply,
    Pi.smul_apply, add_bil, smul_bil, bil_flat (channel_pier hs)]
  rfl

end Prepared

/-! Close the two gauge slots. -/

lemma fdθ (hx : sp x ≠ 0) (v : V 4) :
    fderiv ℝ θ x v = (ρ x)⁻¹ • (sp v - (θ x ⬝ᵥ sp v) • θ x) := by
  change fderiv ℝ (dir ∘ spCLM 3) x v = _
  have hd : DifferentiableAt ℝ dir (spCLM 3 x) :=
    (contDiffAt_dir (k := 1) hx).differentiableAt (by decide)
  rw [fderiv_comp x hd (spCLM 3).differentiableAt, (spCLM 3).fderiv,
    ContinuousLinearMap.comp_apply, spCLM_apply, spCLM_apply, fderiv_dir hx]
  rfl

lemma ang_tangent (hx : sp x ≠ 0) {v : V 4} (hv : Far.dt x ⬝ᵥ v = 0) :
    θ x ⬝ᵥ sp v = 0 := by
  have hp : rad (sp x) ≠ 0 := (ρpos hx).ne'
  rw [Far.dt_dot hx, div_eq_zero_iff, neg_eq_zero] at hv
  rw [θ, dir, smul_dotProduct, hv.resolve_right (pow_ne_zero _ hp), smul_zero]

lemma dθ_tangent (hx : sp x ≠ 0) {v : V 4} (hv : Far.dt x ⬝ᵥ v = 0) :
    fderiv ℝ θ x v = (ρ x)⁻¹ • sp v := by
  rw [fdθ hx, ang_tangent hx hv, zero_smul, sub_zero]

lemma project (hx : sp x ≠ 0) (w : V 3) {v : V 4} (hv : Far.dt x ⬝ᵥ v = 0) :
    fderiv ℝ dir (θ x) w ⬝ᵥ fderiv ℝ θ x v = w ⬝ᵥ fderiv ℝ θ x v := by
  have hr : rad (θ x) = 1 := rad_dir hx
  rw [dθ_tangent hx hv, fderiv_dir (θne hx), hr, inv_one, one_smul, dir_eq hr, sub_dotProduct,
    smul_dotProduct, dotProduct_smul _ (θ x), ang_tangent hx hv, smul_zero, smul_zero, sub_zero]

lemma sum_basis (hx : sp x ≠ 0) {v : V 4} (hv : Far.dt x ⬝ᵥ v = 0) :
    ∑ i, fderiv ℝ θ x v i • lift x i = v - v 0 • e := by
  rw [dθ_tangent hx hv]
  funext j
  rw [Finset.sum_apply]
  cases j using Fin.cases with
  | zero => simp [lift, e]
  | succ j =>
    simp [lift, e, Pi.single_apply, sp]
    field_simp [(ρpos hx).ne']

lemma dy_vec (hx : sp x ≠ 0) (v : V 4) :
    fderiv ℝ Far.y x v = (v 0 + x 0 * (Far.dt x ⬝ᵥ v)) / ρ x := by
  rw [Far.fderiv_y, Far.dy_dot hx, Far.t, Real.exp_neg, Real.exp_log (rad_pos_iff.mpr hx),
    mul_comm, div_eq_mul_inv, ρ]

namespace Prepared

variable (h : Prepared γ H)
include h

lemma c_slot (hx : x ∈ channel) {v : V 4} (hv : Far.dt x ⬝ᵥ v = 0) :
    ℓ x ^ 2 * (fderiv ℝ (c γ) x e ⬝ᵥ fderiv ℝ θ x v) =
      -(bil (γ x) e (v - v 0 • e) + fderiv ℝ (a γ) x (v - v 0 • e)) := by
  rw [← sum_basis hx.1 hv, bil_sum_right, map_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.e_c hx, push, bil_smul_right, map_smul, smul_eq_mul]
  field_simp [(ℓpos (channel_pier hx)).ne']

variable [Static.API]

lemma outgoing (hx : x ∈ channel) (v : V 4) (hv : Far.dt x ⬝ᵥ v = 0) :
    bil (velocity γ H x) e v = 0 := by
  have he : Far.dt x ⬝ᵥ e = 0 := by rw [Far.dt_dot hx.1, e, sp_single_zero]; simp
  rw [h.formula hx e v (by rw [dθ_tangent hx.1 he, e, sp_single_zero, smul_zero])
      (by rw [Far.fderiv_t, he, Far.fderiv_t, hv, mul_zero, zero_mul, add_zero]),
    project hx.1 _ hv, h.c_slot hx hv, bil_sub_right, bil_smul_right, map_sub, map_smul,
    h.e_a hx, dy_vec hx.1, dy_vec hx.1, Far.fderiv_t, Far.fderiv_t, he, hv]
  simp [show e 0 = 1 by simp [e]]
  field_simp [(ρpos hx.1).ne']
  ring

lemma incoming (hx : x ∈ channel) : bil (velocity γ H x) x x = 0 := by
  have hr : rad (sp x) ≠ 0 := (ρpos hx.1).ne'
  have ht : Far.dt x ⬝ᵥ x = -1 := by
    rw [Far.dt_dot hx.1, ← rad_sq, neg_div, div_self (pow_ne_zero _ hr)]
  have hy : fderiv ℝ Far.y x x = 0 := by rw [dy_vec hx.1, ht, mul_neg_one, add_neg_cancel, zero_div]
  have hy' : Far.y x = (x 0) / ρ x := by
    rw [Far.y, Far.t, Real.exp_neg, Real.exp_log (rad_pos_iff.mpr hx.1),
      mul_comm, div_eq_mul_inv, ρ]
  have hz : fderiv ℝ θ x x = 0 := by
    have hp : θ x ⬝ᵥ sp x = rad (sp x) := by
      rw [θ, dir, smul_dotProduct, ← rad_sq, smul_eq_mul]
      field_simp
    rw [fdθ hx.1, hp, θ, rad_smul_dir, sub_self, smul_zero]
  rw [h.formula hx x x hz (by simp [hy]), hz, hy, Far.fderiv_t, ht, h.vanish hx, h.x_b hx, hy']
  simp
  field_simp [(ρpos hx.1).ne']
  ring

end Prepared

lemma velocity_symm [Static.API]
    (h : ∀ z ∈ channel, (γ z).IsSymm) (hx : x ∈ channel) : (velocity γ H x).IsSymm := by
  have hm : ∀ᶠ s in 𝓝 0, (family γ H s x).IsSymm := by
    filter_upwards [(turn_seek γ H hx.1).eventually (isOpen_channel.eventually_mem hx)] with s hs
    exact (((Static.API.zoneFacts (zone_pier (channel_pier hs))).metric.isSymm.add
      ((h _ hs).smul s)).pull _).smul _
  exact fderiv_symm hm _

/-! ## Transfer of estimates to the corrected profile -/

section

open Static (dil)

def radial (γ : Tensor) (x : V 4) := bil (γ x) x x / (x 0)^3

def Vanish (γ : Tensor) (H : V 4 → ℝ) : Prop :=
  ∀ x ∈ channel, bil (γ x) x x = (x 0)^3 * H x

lemma radial_vanish (γ : Tensor) : Vanish γ (radial γ) := by
  intro x hx
  unfold radial
  field_simp [hx.2.1.ne']

variable {γ' : Tensor} {R k : ℝ}

lemma scales_of_metric {H' : V 4 → ℝ} (hR : 0 < R)
    (hm : ∀ x ∈ channel, Coord.pullback (dil R) γ' x = k • γ x)
    (h : Vanish γ H) (h' : Vanish γ' H') : Scales γ γ' H H' R k := by
  refine ⟨hR, fun hx => hm _ hx, ?_⟩
  intro x hx
  have eo : bil (γ' (dil R x)) (dil R x) (dil R x) = k * bil (γ x) x x := by
    rw [← bil_dil hR _ x, ← smul_bil, ← hm x hx]
    rfl
  rw [h' _ (dil_channel hR hx), Static.dil_zero, h x hx, mul_left_comm k] at eo
  exact mul_left_cancel₀ (pow_ne_zero _ hx.2.1.ne') eo

def corrected (γ : Tensor) := velocity γ (radial γ)

variable [Static.API]

lemma amplitude (h : Vanish γ H) (k : ℝ) (hx : x ∈ channel) :
    corrected (k • γ) x = k • velocity γ H x := by
  have e (m : Tensor) : Coord.pullback (dil 1) m = m := by
    rw [show dil 1 = id by funext z; simp [dil]]
    funext z
    rw [Coord.pullback, jacmat_id, pull_one, id_eq]
  have hs := scales_of_metric zero_lt_one (k := k) (fun x _ => by rw [e]; rfl)
    h (radial_vanish (k • γ))
  simpa only [corrected, e] using hs.velocityScale hx

lemma proxy (hR : 0 < R) (hx : x ∈ channel) :
    corrected (Coord.pullback (dil R) γ') x =
      Coord.pullback (dil R) (corrected γ') x := by
  have hs := scales_of_metric hR (k := 1) (fun x _ => by rw [one_smul])
    (radial_vanish (Coord.pullback (dil R) γ')) (radial_vanish γ')
  simpa only [corrected, one_smul] using (hs.velocityScale hx).symm

lemma Arrives.correct {ι : Type} {l : Filter ι} {j : ℕ∞ω}
    {G : ι → ℝ → (Tensor)} (hj : j ≤ ∞)
    (hg : Arrives (j+1+1+1) l channel G γ) :
    Arrives j l channel (fun i r => corrected (G i r)) (corrected γ) := by
  refine Arrives.velocity_op channel_stable channel_pier hg (fun r x hx => ?_) hj
  unfold radial
  exact (((hg r x hx).prodMk tendsCAt_snd).post
    (contDiffAt_fst.bil contDiffAt_snd contDiffAt_snd)).div
      ((tendsCAt_snd.apply 0).pow 3) (pow_ne_zero _ hx.2.1.ne')

lemma corrected_cd {j : ℕ∞ω}
    (hj : j ≤ ∞) (hg : ∀ x ∈ channel, ContDiffAt ℝ (j+1+1+1) γ' x) (hx : x ∈ channel) :
    ContDiffAt ℝ j (corrected γ') x :=
  ((constant_arrives hg).correct hj).cd hx

lemma transfer {j : ℕ∞ω} (hj : j ≤ ∞) {w amp : ℝ → ℝ}
    (hw : Weight atTop w) (h : Vanish γ H)
    (ht : ∀ x ∈ channel,
      Pair (j+1+1+1+1) atTop w
        (fun R => amp R • γ)
        (fun R => Coord.pullback (dil R) γ') 0 x)
    (hx : x ∈ channel) :
    Tracks j atTop w
      (fun R => amp R • velocity γ H)
      (fun R => Coord.pullback (dil R) (corrected γ')) x := by
  let G := interp w (fun R => amp R • γ) (fun R => Coord.pullback (dil R) γ')
  have hg : Arrives (j+1+1+1+1) atTop channel G 0 :=
    fun r x hx => (ht x hx).interp r
  have hc := hg.correct (add_le_add_left hj 1)
  have hp := Pair.eval hw hj (A := fun R r => corrected (G R r)) (fun r => hc r x hx)
  refine hp.track.congr ?_ ?_
  · filter_upwards [tendsto_snd.eventually (isOpen_channel.eventually_mem hx)]
    rintro ⟨R,y⟩ hy
    have e₀ : G R 0 = amp R • γ := by funext; simp [G, interp]
    dsimp only
    rw [e₀, amplitude h _ hy]
    rfl
  · filter_upwards [tendsto_snd.eventually (isOpen_channel.eventually_mem hx),
      tendsto_fst.eventually hw.1, tendsto_fst.eventually (eventually_gt_atTop 0)]
    rintro ⟨R,y⟩ hy hw' hR
    have e₁ : G R (w R)⁻¹ = Coord.pullback (dil R) γ' := by
      funext; simp [G, interp, inv_smul_smul₀ hw']
    dsimp only
    rw [e₁, proxy hR hy]

lemma low_est {w : ℝ → ℝ} (hw : Weight atTop w)
    (h : Prepared γ H)
    (ht : ∀ x ∈ channel,
      Tracks 900 atTop w (fun R => R⁻¹ • γ) (fun R => Coord.pullback (dil R) γ') x)
    (hx : x ∈ channel) :
    Tracks 800 atTop w
      (fun R => R⁻¹ • velocity γ H)
      (fun R => Coord.pullback (dil R) (corrected γ')) x := by
  refine transfer (by decide) hw (fun _ => h.vanish) (fun z hz => ?_) hx
  have hs := (tendsCAt_const (ι := ℝ) tendsto_inv_atTop_zero).smul
    (h.cd _ (channel_pier hz)).tendsCAt
  have hs' : TendsCAt 900 atTop (fun R : ℝ => R⁻¹ • γ) 0 z :=
    hs.congr (.of_forall fun _ => rfl) (.of_forall fun _ => zero_smul ..)
  exact Pair.of_le ⟨hs', (ht z hz).tends hw hs', ht z hz⟩ (by decide)

lemma high_est {j : ℕ∞ω} (hj : j ≤ ∞) {w : ℝ → ℝ} (hw : Weight atTop w)
    (ht : ∀ x ∈ channel,
      Tracks (j+1+1+1+1) atTop w 0 (fun R => Coord.pullback (dil R) γ') x)
    (hx : x ∈ channel) :
    Tracks j atTop w 0 (fun R => Coord.pullback (dil R) (corrected γ')) x := by
  have hp := transfer (x := x) hj hw (amp := fun _ => 0) (γ' := γ') (radial_vanish 0)
  simp only [zero_smul] at hp
  exact hp (fun z hz =>
    ⟨tendsCAt_fixed, (ht z hz).tends hw tendsCAt_fixed, ht z hz⟩) hx

end

lemma Prepared.physical (h : Prepared γ H) (hx : x ∈ channel) :
    ∀ᶠ p : ℝ × V 4 in 𝓝 (0,x),
      Far.phys (family γ H p.1) p.2 = Coord.pullback (turn γ H p.1)
        (Far.phys (Static.h 0 + p.1 • γ)) p.2 := by
  filter_upwards [h.coordinates hx] with p hp
  have he : Far.y (turn γ H p.1 p.2) = Far.y p.2 * (1 + p.1 * b H p.2) := by
    rw [hp.2.1]; ring
  rw [Far.phys, family, Coord.pullback, Coord.pullback, Far.phys, smul_pull,
    he, mul_inv, mul_pow, smul_smul, inv_pow]
  simp only [inv_pow]

lemma weight {w : ℝ → ℝ} (h : Tendsto w atTop atTop) : Weight atTop w :=
  ⟨(h.eventually (eventually_gt_atTop 0)).mono fun _ h => h.ne', _,
    tendsto_inv_atTop_zero.comp h⟩

lemma ripple [Static.API] {B : Bass} {γ' : Tensor} (r : Ripple B γ γ') :
    ∃ ν ν' m, Pulse B ν ν' m := by
  obtain ⟨H, hcd, hv⟩ := r.van
  have h : Prepared γ H :=
    ⟨fun _ => r.cd, hcd, fun hx => hv _ hx, fun hR =>
      scales_of_metric hR (fun _ hx => r.scale hx hR) hv hv⟩
  have j : ((B.j + 50 : ℕ) : ℕ∞ω) ≤ ∞ :=
    WithTop.coe_le_coe.mpr le_top
  have j4 : ((B.j + 50 : ℕ) : ℕ∞ω) + 1+1+1+1 ≤ (B.j + 100 : ℕ) := by
    exact_mod_cast (show B.j + 50 + 1+1+1+1 ≤ B.j + 100 from by omega)
  refine ⟨velocity γ H, corrected γ', family γ H, {
    cd := fun hx => velocity_cd pier_stable subset_rfl (by decide)
      (fun _ hy => (r.cd hy).of_le (by decide)) (fun _ hy => (hcd _ hy).of_le (by decide)) hx
    symm := fun hx => velocity_symm (fun _ => r.symm) hx
    scale := fun hx hR => (h.scales hR).velocityScale hx
    cd' := fun hx => corrected_cd j (fun _ hy =>
      (r.cd' hy).of_le (le_self_add.trans j4)) hx
    symm' := fun hx => velocity_symm (fun _ => r.symm') hx
    high := fun hx => high_est j (weight Real.tendsto_sqrt_atTop)
      (fun _ hy => (r.high hy).of_le j4) hx
    low := fun hx => low_est (weight (tendsto_id.atTop_mul_atTop₀ Real.tendsto_sqrt_atTop))
      h (fun _ => r.low) hx
    outgoing := h.outgoing
    incoming := h.incoming
    trial_cd := fun hx => (h.family_cd (channel_pier hx)).of_le (by decide)
    trial_zero := fun _ => congrFun (family_zero γ H) _
    vel := fun hx => h.vel (channel_pier hx)
    laws := r.propagate (turn γ H) _
      (fun _ _ => congrFun (turn_zero γ H) _)
      (fun _ _ => .of_forall fun _ => turn_bottom γ H _ rfl)
      (fun _ hx => (h.turn_cd (channel_pier hx)).of_le (by decide))
      (fun _ => h.physical)
  }⟩

public section

theorem clock [Static.API] [PowerAPI] : ClockAPI where
  pulse B := by
    obtain ⟨_, _, r⟩ := PowerAPI.ripple B
    exact ripple r

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Middle.Model.Clock.clock

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.Clock
