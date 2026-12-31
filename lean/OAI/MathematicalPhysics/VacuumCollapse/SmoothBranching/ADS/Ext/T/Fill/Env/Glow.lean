module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Env.Coves
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.Scenario
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Edge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Axis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Prepared
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.JTrainerLease
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBEEZoom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Sheltered width

Width guarantees for metrics made according to the recipe.

* We can **serve finalization** by giving the quiet metric choice both
  for main and (after the main iteration) for disks. We can keep all the
  weather guarantees we needed.
* The global rate and quiet vacuity conclusions can also be reached
  in a late continuation (`Climate.rate`, `Climate.packed_vacuum`).
* Particular care for satellite disks: patching there uses the actual
  solution through the end of the main run. Around the disk glider we
  have it really stationary, and an elliptic window large enough to
  do the width computation. For the mood price, we combine the drift
  estimate of the main run with the fact that we are sealing in the
  predicted frame (see also the more delicate junction estimates in J).
* Combining with the fee accounting gives the promised estimates
  in **all** scenarios (last part of file), interfacing with iteration
  and preparation for the first-year anchor.

See ADS `tglide` (finalization, sealing and wages); `tprivate` for the patch
with the main solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Env

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open Filter Ultra ZoomCalc Stage Silo Glide
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-! ## Raw calculus in units of a width

On the reservoir sleeve the workload is combining rates for the
several factors in the blend. We'll do this by measuring the ordinary
smooth sections on a rescaled patch.
-/

section
variable [Zoom]

def dilate [UIdx] (p : ℝ) : V 4 ≃L[ℝ] V 4 :=
  Units.mk0 (stepR p) (stepR_pos p).ne' • ContinuousLinearEquiv.refl ℝ _

theorem dilate_apply [UIdx] (p) (y) : dilate p y = stepR p • y := rfl

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem step_n [UIdx] (p : ℝ) (n : ℕ) :
    stepR (n * p) = (stepR p)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, stepR_add, ih, pow_succ]

private theorem scale_norm [UIdx] (p : ℝ) (n) (f : V 4 → F) (x) :
    ‖iteratedFDeriv ℝ n (f ∘ dilate p) ((dilate p).symm x)‖ =
      stepR (n * p) * ‖iteratedFDeriv ℝ n f x‖ := by
  have h := (dilate p).iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (x := (dilate p).symm x) (Set.mem_univ _) n
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ,
    ContinuousLinearEquiv.apply_symm_apply] at h
  have e : iteratedFDeriv ℝ n (f ∘ dilate p) ((dilate p).symm x)
      = stepR (n * p) • iteratedFDeriv ℝ n f x := by
    rw [h]
    ext v
    simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearEquiv.coe_coe,dilate_apply,smul_apply,
      step_n,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (iteratedFDeriv ℝ n f x).map_smul_univ (fun _ => stepR p) v
  rw [e,norm_smul,Real.norm_of_nonneg (stepR_pos _).le]

private theorem times_step (p : ℝ) (z : Hy ℝ) :
    (stepR p * z ≲[thin] 1) ↔ (z ≲[thin] stepR (0 - p)) := by
  simp only [zero_sub,stepR_neg]
  have c [UIdx] : stepR p ≠ 0 := (stepR_pos p).ne'
  have l [UIdx] := inv_mul_cancel_left₀ c z
  have r [UIdx] := mul_inv_cancel₀ c
  constructor
  · intro h
    simpa only [l,mul_one] using
      (Budget.Bound.refl (x := (stepR p)⁻¹)).mul h
  · intro h
    simpa only [r] using
      (Budget.Bound.refl (x := stepR p)).mul h

/-- Width estimate at the representative. -/
def Soft (p : ℝ) (x : Hy (V 4)) (f : Hy (V 4 → F)) : Prop :=
  AllJetAt thin 1 (f ∘ dilate p) ((dilate p).symm x)

theorem soft_iff (p : ℝ) (x : Hy (V 4)) (f : Hy (V 4 → F)) :
    Soft p x f ↔ ∀ n : ℕ, Ev (ContDiffAt ℝ n f x) ∧
      ‖iteratedFDeriv ℝ n f x‖ ≲[thin] stepR (0 - n*p) := by
  simp only [Soft,allJetAt_iff,scale_norm,ContinuousLinearEquiv.contDiffAt_comp_iff,times_step]

namespace Soft
variable {p : ℝ} {x : Hy (V 4)} {f g : Hy (V 4 → F)}

theorem add (h : Soft p x f) (k : Soft p x g) : Soft p x (fun y => f y + g y) :=
  AllJetAt.add h k

theorem sub (h : Soft p x f) (k : Soft p x g) : Soft p x (fun y => f y - g y) :=
  AllJetAt.sub h k

theorem smul {s : Hy (V 4 → ℝ)} (h : Soft p x s) (k : Soft p x g) :
    Soft p x (fun y => s y • g y) := by
  unfold Soft
  simpa only [mul_one,Function.comp_def] using AllJetAt.smul h k

theorem congr (h : Soft p x f) (e : Ev (g =ᶠ[𝓝 x] f)) : Soft p x g := by
  apply AllJetAt.congr h
  filter_upwards [e] with _ a
  exact a.comp_tendsto (by simpa using (dilate p).continuous.tendsto ((dilate p).symm x))

theorem const {a : Hy F} (h : ‖a‖ ≲[thin] 1) : Soft p x (fun _ => a) :=
  AllJetAt.const h

theorem scalar (a : ℝ) : Soft p x (fun _ => a) :=
  const (.const _)

theorem matrix {a : Hy (Cloth ℝ)}
    (h : ∀ i j, Soft p x (fun y => a y i j)) : Soft p x a :=
  AllJetAt.pi fun i => AllJetAt.pi fun j => h i j

theorem entry {a : Hy (Cloth ℝ)} (h : Soft p x a) (i j) :
    Soft p x (fun y => a y i j) :=
  (AllJetAt.apply h i).apply j

open scoped Matrix

theorem transpose {a : Hy (Cloth ℝ)} (h : Soft p x a) : Soft p x (fun y => (a y)ᵀ) :=
  matrix fun i j => h.entry j i

theorem sum {I : Type} [Fintype I] {g : Hy (I → V 4 → F)} (h : ∀ i, Soft p x (g i)) :
    Soft p x (fun y => ∑ i, g i y) :=
  AllJetAt.sum (f := fun i => g i ∘ dilate p) (fun i _ => h i)

theorem mmul {a b : Hy (Cloth ℝ)} (h : Soft p x a) (k : Soft p x b) :
    Soft p x (fun y => a y * b y) :=
  matrix fun i j => sum (g := fun m y => a y i m * b y m j)
    (fun m => (h.entry i m).smul (k.entry m j))

theorem coord {i} (hp : 0 ≤ p) (hx : x i ≲[thin] 1) : Soft p x (fun y => y i) := by
  let P : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change AllJetAt thin 1 (fun y => (stepR p • P : V 4 →L[ℝ] ℝ) y) ((dilate p).symm x)
  apply AllJetAt.of_clm
  · have h := stepR_thin_iff.mpr hp
    simpa only [norm_smul,Real.norm_eq_abs,mul_one,stepR_zero] using
      h.abs.mul (Budget.Bound.const (b := thin) ‖P‖)
  · change ‖(dilate p ((dilate p).symm x)) i‖ ≲[thin] 1
    simpa only [Real.norm_eq_abs,ContinuousLinearEquiv.apply_symm_apply] using hx.abs

theorem roll {c : Hy (Screw ℝ)} (ha : c.a ≲[thin] 1) (hb : c.b ≲[thin] 1)
    (hp : 0 ≤ p) (hx : x 1 ≲[thin] 1) (hy : x 2 ≲[thin] 1) : Soft p x c.roll := by
  have b : Soft p x (fun _ => c.b) := const hb.abs
  have e : Soft p x (fun y => -(c.b * y 2)) :=
    AllJetAt.neg (b.smul (coord hp hy))
  apply matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact const ha.abs
  · exact scalar 0
  · exact scalar 0
  · exact scalar 0
  · exact e
  · exact scalar 1
  · exact scalar 0
  · exact scalar 0
  · exact b.smul (coord hp hx)
  · exact scalar 0
  · exact scalar 1
  · exact scalar 0
  · exact scalar 0
  · exact scalar 0
  · exact scalar 0
  · exact scalar 1

theorem mask_comp {a : Hy (V 4 → ℝ)} (h : Soft p x a) (ha : Ev (|a x| < 0.01)) :
    Soft p x (mask ∘ a) :=
  AllJetAt.comp_left (g := mask) h <|
    .of_compact (isCompact_Icc (a := (-0.01:ℝ)) (b := 0.01))
      (fun _ _ => mask_smooth.contDiffAt)
      (ha.mono fun k => by simpa using (abs_le.mp k.le))

end Soft
end

theorem raw_soft [Zoom] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (V 4 → F)} {u : Set (KV 4)} {p} (h : RateZ f u 0 p)
    {x} (hx : x ∈ u) {xr : Hy (V 4)} (hr : Reads x xr) : Soft p xr f :=
  (soft_iff ..).mpr (h hx hr)

theorem null_rate [Zoom] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (V 4 → F)} {u : Set (KV 4)} {p q}
    (h : ∀ x ∈ u, ∀ xr : Hy (V 4), Reads x xr → Ev (f =ᶠ[𝓝 xr] 0))
    (hq : q ≤ 0) : RateZ f u q p := by
  apply RateZ.weaken _ hq le_rfl
  intro x hx xr hr
  have z : Soft p xr (fun _ => (0 : F)) := AllJetAt.zero
  exact (soft_iff ..).mp (z.congr (h x hx xr hr))

/-! ## The width guarantee -/

section
variable [Request] [Design] [Block]

theorem input_pos (l) : 0 < inputWidth l := by cases l <;> rw [inputWidth] <;> eprice []

theorem seed_input (l) : seed l ≤ inputWidth l := by
  cases l <;> simp only [seed,inputWidth] <;> eprice []

variable [Forecast] [Table] [Flask] [Vista]

namespace Climate

variable [Zoom] {w : ℝ} {u : Hy UIdx} {M : Magnitude} (c : Climate u M w)
include c

theorem bed_rate (l) : RateZ (atWorld u (bed l)) (Set.univ : Set (KV 4)) 0 (w * inputWidth l) :=
  (c.bed l).weaken le_rfl (mul_le_mul_of_nonneg_left (seed_input l) c.valid.weight)

variable {i : DiskID}
local notation "p" => w * inputWidth (Lane.disk i)
local notation "G" => atWorld u (Flask.gate i)
local notation "C" => atWorld u (Table.screw i)

theorem gate_rate : RateZ G (Set.univ : Set (KV 4)) 0 p := by
  refine (c.gate i).weaken le_rfl (mul_le_mul_of_nonneg_left ?_ c.valid.weight)
  rw [inputWidth]
  eprice []

theorem patch (x) : Ell.Patch M.h p x := by
  refine Or.inl ((c.valid.exactPrice _).low.mono ?_)
  rw [inputWidth, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by unfold hVal; eprice []) c.valid.weight

variable {x : KV 4} {xr : Hy (V 4)}

theorem spread [ArcTheory] [TransferTheory] (hx : Reads x xr)
    (near : Ev (|G xr| ≤ 0.006)) {y} (hy : y ∈ disc p x)
    {yr : Hy (V 4)} (hyr : Reads y yr) : Ev (|G yr| < 0.01) := by
  have r := (c.gate_rate (i := i)).mono (Set.subset_univ (disc p x))
  let g := shadowZ (KV 4) K G
  have m : ModelsOn g G (disc p x) := r.tame.models_shadowZ
  have z : |g x| ≤ 0.006 := (m mem_disc_self hx).abs.le (dec 6 3) near
  have d : High 0 (g y - g x) :=
    (m.hol_of_rate r).mapsTo_disc (fun _ h => r.price_shadowZ h) hy
  have a : |g y - g x| < 1/(1000:K) := by
    have e : ExactPrice 0 (1/(1000:K)) := by
      have z := (Reads.real (1/(1000:ℝ))).uniq
        (Reads.one.div (.ofNat 1000) (by norm_num))
      exact z ▸ ExactPrice.real (by norm_num)
    simpa using d.abs_lt e.low
  exact (m hy hyr).abs.ev_lt (dec 1 2) (by linarith only [abs_sub_abs_le_abs_sub (g y) (g x),a,z])

theorem active_radius (near : Ev (|G xr| ≤ 0.006)) :
    Ev (|Ax.srad xr - 3| ≤ 0.1) :=
  (c.clean.and near).mono fun ⟨a,b⟩ =>
    @Clean.support _ _ _ _ _ _ _ u a i _ (le_trans (by norm_num) (abs_le.mp b).1)

theorem active_belt [AxK.Theory] (hx : Reads x xr)
    (near : Ev (|G xr| ≤ 0.006)) : x ∈ Ell.kBelt := by
  have e := ((AxK.model_srad (Set.mem_univ _) hx).sub (.ofNat 3)).abs.le (dec 1 1)
    (c.active_radius near)
  exact Or.inl ⟨by linarith only [(abs_le.mp e).1], by linarith only [(abs_le.mp e).2]⟩

theorem roll_soft (near : Ev (|G xr| ≤ 0.006)) : Soft p xr (Screw.roll C) := by
  have h := c.screw i
  have k := c.mild i
  have z (j) : sp xr j ≲[thin] 1 := by
    refine Budget.Bound.trans (.of_abs_le ?_) (.const 4)
    filter_upwards [c.active_radius near] with _ hx
    have le : |sp xr j| ≤ Ax.srad xr := (norm_le_pi_norm _ _).trans (norm_le_rad _)
    exact le.trans (by linarith only [(abs_le.mp hx).2, le_abs_self (4:ℝ)])
  refine Soft.roll ?_ ?_ (mul_nonneg c.valid.weight (input_pos _).le) (z 0) (z 1)
  · simpa only [stepR_zero] using h.1.price_iff.mp k.a.price
  · simpa only [stepR_zero] using h.2.price_iff.mp k.b

variable [ArcTheory] [TransferTheory] [AxK.Theory]
  [Ell.Respond] [Ell.Threshold] [Ell.KRespond] [Ell.SealTheory]

local notation "scale" => atWorld u h
local notation "spin" => atWorld u holeSpin
local notation "Λ" => atWorld u (-3 * m ^ 2)

/-- The reservoir metric itself has the needed width on the active gate. -/
theorem shelter {g : Hy (Cloth ℝ)}
    (hg : Ev (atWorld u (Reservoir i) g)) (hx : Reads x xr)
    (near : Ev (|G xr| ≤ 0.006)) : Soft p xr g := by
  obtain ⟨S,b⟩ := ev_exists.mp hg
  obtain ⟨H,s⟩ := ev_exists.mp b
  have ready : Ell.OnBench M.h scale spin Λ S H :=
    ⟨c.pow _, c.valid.pos _, s.left, s.right.left⟩
  have quiet (y) (hy : y ∈ disc p x)
      (yr : Hy (V 4)) (hyr : Reads y yr) :
      Ev ((g =ᶠ[𝓝 yr] Ell.cr scale spin Λ S H) ∧
        (S =ᶠ[𝓝 yr] 0) ∧ (H =ᶠ[𝓝 yr] 0)) := by
    filter_upwards [c.spread hx near hy hyr, c.clean, s] with _ a k ks
    have cd : Continuous G := (@Clean.gate _ _ _ _ _ _ _ u k i).continuous
    have ev := (cd.abs.continuousAt.eventually_lt_const a).mono ks.2.2
    exact ⟨ev.mono fun _ z => z.1,ev.mono fun _ z => z.2.1,
      ev.mono fun _ z => z.2.2.1⟩
  have hp : 0 ≤ p := mul_nonneg c.valid.weight (input_pos _).le
  have width := Ell.SealTheory.rate ready (c.active_belt hx near) hp (c.patch _)
    (null_rate (fun y hy yr h => (quiet y hy yr h).right.left) (by linarith only [hp]))
    (null_rate (fun y hy yr h => (quiet y hy yr h).right.right) (by linarith only [hp]))
  exact (raw_soft width mem_disc_self hx).congr (quiet x mem_disc_self xr hx).left

theorem blend_soft {g : Hy (Cloth ℝ)}
    (hg : Ev (atWorld u (Reservoir i) g)) (hx : Reads x xr) :
    Soft p xr (atWorld u (blend i) g) := by
  have b := raw_soft (c.bed_rate (.disk i)) (Set.mem_univ _) hx
  by_cases near : Ev (|G xr| ≤ 0.006)
  · have z := c.roll_soft near
    have e := (raw_soft c.gate_rate (Set.mem_univ _) hx).mask_comp
      (near.mono fun h => h.trans_lt (by norm_num))
    exact b.add (e.smul (((z.transpose.mmul (c.shelter hg hx near)).mmul z).sub b))
  · apply b.congr
    filter_upwards [c.clean,ev_not.mpr near] with _ k a
    have cd : Continuous G := (@Clean.gate _ _ _ _ _ _ _ u k i).continuous
    filter_upwards [cd.abs.continuousAt.eventually_const_lt (lt_of_not_ge a)] with _ lt
    exact @blend_off _ _ _ _ u _ _ _ _ _ lt.le

theorem rate {f : Hy (Cloth ℝ)} {l} (hf : Ev (atWorld u (Recipe l) f)) :
    RateZ f (Set.univ : Set (KV 4)) 0 (w * inputWidth l) := by
  intro X _ Xr hX
  apply (soft_iff ..).mp
  cases l with
  | main =>
    apply (raw_soft (c.bed_rate .main) (Set.mem_univ _) hX).congr
    exact hf.mono fun e => EventuallyEq.of_eq e
  | disk i =>
    obtain ⟨g,hg⟩ := ev_exists.mp hf
    exact (c.blend_soft hg.left hX).congr (hg.right.mono EventuallyEq.of_eq)
end Climate

end

/-! ## Symmetries and vacuum -/

open scoped Matrix

theorem shadow_equal [Zoom] [TransferTheory] {f : Hy (Cloth ℝ)}
    (t : TameZ f (Set.univ : Set (KV 4))) :
    shadowMetric f = readCloth f :=
  funext fun x => readExt_eq (t.models_shadowZ (Set.mem_univ _) (.rep x))

theorem natural_sym [Zoom] [AxK.Theory] {f : Hy (Cloth ℝ)} {g : Cloth K}
    (h : ModelsOn g f Set.univ) (s : Ev (Ell.SymM f)) (D) :
    Symmetries g D where
  symm {x} _ := by
    have a := h (Set.mem_univ _) (.rep x)
    have b : Reads (g x)ᵀ (f (rep x))ᵀ := fun i j => a j i
    exact b.eq a (s.mono fun e => e.symm _)
  toric {x} _ := by
    have a := h (Set.mem_univ _) (.rep x)
    constructor
    · intro t
      have b := AxK.model_shiftT (Set.mem_univ _) ((Reads.rep t).pair (.rep x))
      exact (h (Set.mem_univ _) b).eq a (s.mono fun e => (e.toric _).time _)
    · intro z
      have b := AxK.model_rot (Set.mem_univ _) ((Reads.rep z).pair (.rep x))
      have c := AxK.model_rotM (Set.mem_univ _) (.rep z)
      have d : Reads (AxK.rotM z)ᵀ (Ax.rotM (rep z))ᵀ := fun i j => c j i
      exact (h (Set.mem_univ _) b).eq ((c.mul a).mul d) (s.mono fun e => (e.toric _).axial _)
  rev {x} _ := by
    have a := h (Set.mem_univ _) (.rep x)
    have b := AxK.model_rev (Set.mem_univ _) (.rep x)
    exact (h (Set.mem_univ _) b).eq ((AxK.reads_revM.mul a).mul AxK.reads_revM)
      (s.mono fun e => e.rev _)

section
variable [Request] [Design] [Forecast] [Block] [Table] [Flask] [Vista]

section
variable [ArcTheory] [TransferTheory] [AxK.Theory]
  [Ell.Respond] [Ell.Threshold] [Ell.KRespond] [Ell.SealTheory]

namespace Climate

variable [Zoom] {w : ℝ} {u : Hy UIdx} {M : Magnitude} (c : Climate u M w)
include c

section
variable {l} {f : Hy (Cloth ℝ)} (hf : Ev (atWorld u (Recipe l) f))
include hf

theorem models : ModelsOn (shadowMetric f) f Set.univ := by
  have t := (c.rate hf).tame
  rw [shadow_equal t]
  exact t.models_shadowZ

theorem sym [Screw.Theory] [EE.Theory] (D) : Symmetries (shadowMetric f) D := by
  refine natural_sym (c.models hf) ?_ D
  filter_upwards [c.clean,hf] with _ h k
  exact (@Recipe.basic _ _ _ _ u _ _ _ _ _ _ _ h _ _ _ _ k).2

theorem vacuum {x} (hd : (shadowMetric f x).det ≠ 0)
    (v : Ev (Vac (atWorld u (-3 * m ^ 2)) f (rep x))) :
    EE.Spot.ricci (shadowMetric f) x = lambda M • shadowMetric f x := by
  have d := (c.models hf).drawsAt (a := x) (c.rate hf).tame .univ
  exact ((d.spot_ricci hd).reads (.rep _)).eq (c.lambda_read.smul (d.reads (.rep _)))
    (v.mono Vac.ricci)

end

variable [Aperture]

/-- Consuming the quiet part of the raw test. -/
theorem packed_vacuum {l} {r : Hy (Ann ℝ)} (h : Ev (atWorld u (Packed l) r))
    {q} (g : (Ann.shadow r).Regular q) (k : (Ann.shadow r).Link r) :
    (Ann.shadow r).toSpine.Vacuum (lambda M) := by
  intro x hx
  have t := tube_mem g.toRegular (le_of_lt hx)
  refine c.vacuum (l := l) (f := r.gCart) ?_ (g.cart_det t).ne ?_
  · exact h.mono fun e => (@Packed.recipe _ _ _ _ _ _ _ _ _ _ u _ _ e)
  have rad := ((AxK.model_srad (Set.mem_univ _) (.rep x)).sub (.ofNat 3)).abs.ev_lt (dec 38 2)
    ((tube_radius g.toRegular t).trans (by norm_num))
  filter_upwards [h, rad, quiet_ev k.toLink hx (.rep x)] with _ a b d
  exact @Packed.calm _ _ _ _ _ _ _ _ _ _ u _ _ a _ b.le d

end Climate
end

/-! ## Preparing finalization -/

open Room.Station (Backdrop)

variable [Ridge] [Loop] [Fleet] [Backdrop] [Ell.Respond] [Ell.Threshold] [Full]

section

variable [Warden.LowTheory]

theorem fit_healthy {l} {g : Cloth K} {x} (hx : x ∈ (Belt.base l).area)
    (h : NearCost l g x) (s : (g x).IsSymm) :
    Healthy (g x) := by
  have low : Low 0 (1e-6 : K) := by
    rw [← (Reads.real (1e-6:ℝ)).uniq (dec 1 6)]
    exact (ExactPrice.real (by norm_num)).low
  apply (((Full.holds.venue l).wholes x).healthy (by norm_num) low).transfer s
  have c := Full.venue l x hx
  unfold NearCost at h c
  have d := h.sub c
  rw [sub_sub_sub_cancel_right] at d
  exact d.high (by cases l <;> simp [charge, firstF, Lane.startWt] <;> eprice [])

variable [ArcTheory] [TransferTheory] [AxK.Theory] [Ell.KRespond] [Ell.SealTheory]
  [Screw.Theory] [EE.Theory] [Cap] [FleetPadding]

theorem Meal.final {l} {f : Hy (Cloth ℝ)} (h : Meal l f) : FinalSpec l f where
  raw := by
    have e := (base_climate.rate (l := l) h.recipe).mono
      (Set.subset_univ (Belt.base l).areaPad)
    rw [one_mul] at e
    exact e.weaken (neg_nonpos.mpr (input_pos _).le) le_rfl
  symmetries := base_climate.sym (l := l) h.recipe _
  close hx := by
    have e := h.fit (pad_sub _ hx)
    unfold NearCost at e
    exact e.mono (by cases l <;> simp [charge, firstF, Lane.startWt] <;> eprice [])
  vacuum {x} hx := by
    obtain ⟨t,b⟩ := double_quiet hx
    have p := FleetPadding.pad _ b
    have a := pad_sub _ p
    have s := base_climate.sym (l := l) h.recipe (Belt.base l).areaPad
    exact base_climate.vacuum (l := l) h.recipe
      (fit_healthy a (h.fit a) (s.symm p)).det_neg.ne (h.quiet (.rep x) t)

end

section

variable [TransferTheory] [AxK.Theory] [GenericTheory] [Belt.Geometry] [Loop.Layout]

theorem main_meal : Meal .main Table.q := by
  have e : shadowMetric Table.q = readCloth Table.q :=
    shadow_equal (Full.holds.bed .main).tame
  constructor
  · exact .of_forall rfl
  · rw [e]
    exact fun hx => Full.soft .main _ hx
  · rw [e]
    intro x _
    rw [mood,sub_self]
    exact Price.zero
  · intro x xr hx k
    have t : x ∈ (ship .main).tube := by
      change |(ship .main).pitch x - _| < _
      rw [← tick_mul, abs_mul, abs_of_pos (quiet_stamp _).pos]
      exact (mul_le_mul_of_nonneg_right (k.trans (by norm_num))
        (quiet_stamp _).pos.le).trans_lt (quiet_narrow _)
    obtain ⟨a,b⟩ := abs_le.mp k
    refine Full.region hx ?_ (b.trans (by norm_num)) ?_
    · exact (tube_radius (Fleet.good .main).regular.toRegular t).le.trans (by norm_num)
    · by_contra! c
      linarith only [a,main_of_core (le_trans (by norm_num) c.le)]

variable [ArcTheory] [Warden.LowTheory] [Ell.KRespond] [Ell.SealTheory]
  [Screw.Theory] [EE.Theory] [Cap] [FleetPadding]

@[instance_reducible]
def main : FinalMain := ⟨Table.q, main_meal.final⟩

attribute [local instance] main in
theorem main_served : MainServed :=
  ⟨main_meal⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Fill.Env.main SmoothBranching.ADS.Ext.T.Fill.Env.main_served

/-! ## Filling the reservoirs -/

open Room.Station (Wink DawnStock rawShell finalMetric)
open Silo.Rain (River mainHall)

/-- River facts we'll need in calculating the price of a disk blend. -/
def RainPrice [River] : Prop :=
  Ev (∀ x ∈ Rain.shell, ‖River.g x - Vista.venue .main x‖ ≤ d ^ s 640)

section
variable [Play] [Aperture] [MainEnv]

local notation "Λ" => (-3 * m ^ 2)

section
variable [TransferTheory] [AxK.Theory] [GenericTheory] [Loop.Layout] [Belt.Geometry]
  [Cap] [Forecast.Ready]
  (fed : Fed .main MainEnv.env.ann)
include fed

/-- On satellite gates we really land on the solution, with stationary
matching. Both bounds for `off` are used; see also the patching kit. -/
theorem landing {i} (hi : i ≠ 1) : Ev (∀ x, |gate i x| < 0.01 →
    x ∈ Rain.shell ∧ x ∈ rawShell 0.36 ∧
    Rain.lower mainHall x ∧ Rain.clear mainHall x ∧
    -0.27 * Rain.span mainHall < mainHall.level x) := by
  refine ev_forall.mpr fun xr => ev_imp.mpr fun hx => ?_
  filter_upwards [fed.bumped, fed.tube_pos, off_gate hi hx] with _ n p off
  obtain ⟨a,b⟩ : mainHall.off xr ∈ Set.Icc (-0.099) 0.048 := off
  obtain ⟨r,_,l⟩ := n xr (le_trans (by norm_num) a)
  refine ⟨⟨?_,?_⟩, r.trans (by norm_num), Or.inr ⟨le_trans (by norm_num) a,
    b.trans (by norm_num)⟩, fun _ => max_lt ?_ (b.trans_lt (by norm_num)),?_⟩
  · linarith only [(abs_le.mp r).1]
  · linarith only [(abs_le.mp r).2]
  · linarith only [r]
  · exact lt_trans (mul_lt_mul_of_pos_right (by norm_num) p) l

variable [Script] [MainLog] [DawnStock] [River] [Harbor.Shed] [Wink] [Rain.Flow]

/-- Sealing: the solution is here a generator-free elliptic response. -/
theorem satellite {i} (hi : i ≠ 1) :
    Ev (Reservoir i River.g) := by
  filter_upwards [clean, Full.core, landing fed hi, Full.gauge i hi,
    Wink.afterRun, Rain.Flow.state, Rain.Flow.stitch, Rain.Flow.source]
    with _ k core land gauge w g st src
  obtain ⟨_,_,_,f,_⟩ := core
  refine ⟨Wink.S, Backdrop.H, w.safe, f, fun x hx => ?_⟩
  obtain ⟨s,b,l,c,d⟩ := land x hx
  have eq : finalMetric Wink.S =ᶠ[𝓝 x] River.g := by
    filter_upwards [(k.gate i).continuous.abs.continuousAt.eventually_lt_const hx]
      with y hy
    obtain ⟨t,_,h,_⟩ := land y hy
    exact (st.low y t h).symm
  have e : Coord.ricci River.g x = Λ • River.g x := g.equation x s c d
  have z : Wink.S x = 0 := by
    rw [← src x b]
    exact ⟨(g.cd x s).congr_of_eventuallyEq eq,
      by rw [eq.eq_of_nhds]; exact (g.sliced x s).toLorentz,
      by rw [Coord.ricci_congr eq,eq.eq_of_nhds,e]⟩
  have t : EE.Spot.IsMetricAt River.g x := by
    rw [EE.Spot.isMetricAt_real]
    filter_upwards [Rain.isOpen_shell.mem_nhds s] with y hy
    exact ⟨g.cd y hy,(Rain.isOpen_shell.eventually_mem hy).mono
      (fun u hu => (g.sliced u hu).isSymm), (g.sliced y hy).det_ne⟩
  exact ⟨(st.low x s l), z, gauge x hx,
    t, (EE.Spot.ricci_real t.nice t.det_ne).trans e⟩

theorem tap_reservoir (i) : Ev (Reservoir i (tap i)) := by
  unfold tap
  by_cases h : i = 1
  · subst i; simpa using Full.core
  · simpa only [ite_eq_right h] using satellite fed h
end
end

end

/-! ## Price versus forecast -/

private theorem serial [Zoom] {x y z : KMat 4 4} {p}
    (h : Price p (x-y)) (k : Price p (y-z)) : Price p (x-z) :=
  (sub_add_sub_cancel x y z) ▸ h.add k

private theorem mix [Zoom] {b z x : KMat 4 4} {p} {m : K}
    (h : Price p (b-x)) (k : Price p (z-x)) (s : Price 0 m) :
    Price p (b + m • (z-b) - x) := by
  have t := s.smul (k.sub h)
  rw [zero_add,sub_sub_sub_cancel_right] at t
  rw [add_sub_right_comm]
  exact h.add t

private theorem paid [Zoom] {p : ℝ} {A : Hy (Mat 4 4)} {b : Hy ℝ}
    (hx : Ev (‖A‖ ≤ b)) (h : Reads (mon p) b) :
    ∃ a : KMat 4 4, Reads a A ∧ Price p a := by
  have small : Ev (|‖A‖| ≤ |b|) := hx.mono fun k =>
    (abs_of_nonneg (norm_nonneg _)).trans_le (k.trans (le_abs_self _))
  obtain ⟨a,ha⟩ := (h.moderate.of_bound (.of_abs_le small)).exists_norm_value (A := KMat 4 4)
  exact ⟨a,ha,ha.price_norm_iff.mpr <|
    Budget.Bound.trans (.of_abs_le small) (h.price_iff.mp (.mon _))⟩

private theorem mask_price [Zoom] (z : Hy ℝ) :
    ∃ a : K, Reads a (mask z) ∧ Price 0 a := by
  have small : Ev (|mask z| ≤ |(1:ℝ)|) := .of_forall (by
    intro; rw [mask,abs_of_nonneg (Real.smoothTransition.nonneg _),abs_one]
    exact Real.smoothTransition.le_one _)
  obtain ⟨a,ha⟩ := ((Moderate.const 1).of_bound (.of_abs_le small)).exists_value
  exact ⟨a,ha,ha.price_iff.mpr (by simp only [stepR_zero]; exact .of_abs_le small)⟩

open Room.Station (Backdrop Wink DawnStock)
open Silo.Rain (River)

variable [Request] [Design] [Forecast] [Block] [Table] [Flask] [Vista]
  [Ridge] [Loop] [Fleet] [Backdrop] [Ell.Respond] [Ell.Threshold] [Full]

/-- Forecast in original (physical) frame. -/
def source (i : DiskID) : Cloth K :=
  if i = 1 then readCloth Table.q else readCloth (Vista.venue .main)

variable [TransferTheory]

theorem read_bed (l) : ModelsOn (readCloth (bed l)) (bed l) Set.univ :=
  (Full.holds.bed l).tame.models_shadowZ

theorem source_toric [AxK.Theory] (i) (x) :
    AxK.ToricAt (source i) x := by
  unfold source
  split
  · have s : Ev (Ell.SymM (bed .main)) := clean.mono fun h => (h.bed _).2
    exact (natural_sym (read_bed .main) s _).toric (Set.mem_univ x)
  · exact (Full.holds.venue .main).toric rfl x

variable [River]

section

variable (rp : RainPrice) {x : KV 4} {i : DiskID} {xr : Hy (V 4)}
include rp

/-- On satellites we don't appeal to through-renewals comparisons of
response *width*; instead, pointwise value control from the main run
already suffices (also for the very high junction price). -/
theorem tap_reads (hx : Reads x xr) (b : Ev (xr ∈ Rain.shell)) :
    ∃ t : KMat 4 4, Reads t (tap i xr) ∧ Price (s 640) (t - source i x) := by
  unfold tap source
  by_cases h : i = 1
  · simp only [ite_eq_left h]
    exact ⟨readCloth Table.q x, read_bed .main (Set.mem_univ _) hx, by rw [sub_self]; exact Price.zero⟩
  · simp only [ite_eq_right h]
    have s : Reads (mon (s 640)) (d ^ s 640) :=
      (T.mon_reads _).congr (.of_forall (Real.rpow_natCast _ _))
    obtain ⟨a,w,p⟩ := paid (A := River.g xr - Vista.venue .main xr)
      ((b.and rp).mono fun ⟨c,d⟩ => d _ c) s
    have k : ModelsOn (readCloth (Vista.venue .main)) (Vista.venue .main) Set.univ :=
      (Full.holds.venue .main).models
    exact ⟨_, (w.add (k (Set.mem_univ _) hx)).congr (.of_forall (sub_add_cancel ..)),
      by rwa [add_sub_cancel_right]⟩

variable [AxK.Theory] [Screw.Theory]

/-- Rolling the discrepancy costs nothing in price. -/
theorem roll_tap (hx : Reads x xr) (hy : Ev (|gate i xr| ≤ 0.006)) :
    ∃ z : KMat 4 4, Reads z ((Table.screw i).pullToro (tap i) xr)
      ∧ Price (s 640) (z - mood (.disk i) x) := by
  have b : Ev (xr ∈ Rain.shell) := (base_climate.active_radius hy).mono fun e =>
    let ⟨l,u⟩ := abs_le.mp e
    show 2.7398 < Ax.srad xr ∧ Ax.srad xr < 3.2602 from
    ⟨by linarith only [l], by linarith only [u]⟩
  have p : Price 0 (ksp x) := by
    apply AxK.price_srad_iff.mp
    exact (Price.ofNat 4).of_le (AxK.srad_nonneg _)
      ((AxK.model_srad (Set.mem_univ _) hx).le (.ofNat 4)
        (b.mono fun h => h.2.le.trans (by norm_num)))
  obtain ⟨t,r,fee⟩ := tap_reads rp (i := i) hx b
  let c := Screw.read (Table.screw i)
  have w : Reads (c.roll x) ((Table.screw i).roll xr) :=
    Screw.Theory.models_roll (Full.holds.screw i) (Set.mem_univ _) hx
  have u : Reads (c.roll x)ᵀ ((Table.screw i).roll xr)ᵀ := fun j k => w k j
  refine ⟨_, (u.mul r).mul w, ?_⟩
  change Price _ (_ - c.pull (source i) x)
  rw [Screw.pull_toro _ (source_toric i x) (fun _ => source_toric ..),
    Screw.pullToro, ← sub_mul, ← mul_sub]
  have z : Price 0 (c.roll x) := Screw.Theory.roll_price (Full.holds.mild i) p
  have zz : Price 0 (c.roll x)ᵀ := fun j k => z k j
  simpa only [zero_add,add_zero] using ((zz.mul fee).mul z)

end

/-! ## Disk finalization -/

variable [AxK.Theory] [Screw.Theory] [EE.Theory] [ArcTheory]
  [Ell.KRespond] [Ell.SealTheory] [Forecast.Ready]

def kettle (i : DiskID) : Hy (Cloth ℝ) :=
  blend i (tap i)

theorem brew (rp : RainPrice) {i} (rs : Ev (Reservoir i (tap i))) :
    Meal (.disk i) (kettle i) := by
  have r : Ev (Recipe (.disk i) (kettle i)) := rs.mono fun h => ⟨_, h, rfl⟩
  have m := base_climate.models (l := .disk i) r
  refine ⟨r, ?_, ?_, ?_⟩
  · intro x hx
    have r := m (Set.mem_univ _) (.rep x)
    have b := read_bed (.disk i) (Set.mem_univ _) (.rep x)
    have hb := Full.soft (.disk i) x hx
    unfold NearCost at *
    by_cases hy : Ev (|gate i (rep x)| ≤ 0.006)
    · obtain ⟨z,g,p⟩ := roll_tap rp (.rep x) hy
      obtain ⟨_,s,t⟩ := mask_price (gate i (rep x))
      rw [r.uniq (b.add (s.smul (g.sub b)))]
      refine mix hb (serial (p.mono ?_) (Full.sleeve _ _ ?_)) t
      · simp [charge,firstF,Lane.startWt]
        eprice []
      · have h := ((Frame.of_reads (.rep x)).gate_read i).abs.le (dec 6 3) hy
        exact ((sensor_band 0.006 (by norm_num)).mp h).trans (by norm_num)
    · rw [r.eq b ((ev_not.mpr hy).mono fun h => blend_off _ (lt_of_not_ge h).le)]
      exact hb
  · intro x hx
    have h := (Frame.of_reads (.rep x)).gate_small (hx.trans (by norm_num))
    obtain ⟨z,g,p⟩ := roll_tap rp (i := i) (.rep x)
      (h.mono fun a => a.le.trans (by norm_num))
    rw [(m (Set.mem_univ _) (.rep x)).eq g (h.mono fun a => blend_on _ a.le)]
    apply p.mono
    simp [firstF,Lane.startWt]
    eprice []
  · intro x xr hx ht
    filter_upwards [clean, rs, (Frame.of_reads hx).gate_small ht] with _ k a b
    exact blend_vac k a b

variable [Play] [Aperture] [MainEnv] [Script] [MainLog] [DawnStock]
  [Harbor.Shed] [Wink] [Rain.Flow]
  [GenericTheory] [Loop.Layout] [Belt.Geometry] [Cap] [FinalMain] [MainServed]
  [Early] [Writer.Main] [Writer.Main.ann.Packed]

theorem disk_meal (i) : Meal (.disk i) (kettle i) :=
  brew (Rain.Flow.state.mono fun h x hx =>
    (norm_le_jnorm _ (River.g - dawnVenue) x).trans (h.close x hx))
    (tap_reservoir main_fed i)

variable [Warden.LowTheory] [FleetPadding]

@[instance_reducible]
def disk : FinalDisk := ⟨kettle, fun i => (disk_meal i).final⟩

attribute [local instance] disk in
theorem disk_served : DiskServed where
  meal := disk_meal
  by_tap i := (tap_reservoir main_fed i).mono fun h => ⟨rfl,h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Fill.Env.disk SmoothBranching.ADS.Ext.T.Fill.Env.disk_served

end

/-! ## Through iteration

All scenarios. Distinguish three obligations:

* When late, affording the glider estimates to start with.
* Reading off fees at the current step, possibly without good
  prices (cf. `Fees`, `Coves`).
* Startup. Requires the particularly good sleeve price.
-/

section

open Filter Ultra ZoomCalc Stage Silo Glide
open scoped Topology ContDiff Matrix.Norms.Elementwise

open Stage.Scenario
open Room.Station (Backdrop)

variable [Request] [Design] [Forecast] [Block] [Script]

open Calendar (slip)
attribute [local instance] Scenario.calendar

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

theorem world_dawn (h : ¬ Desk.Late) :
    (fun [UIdx] => world) = @dawn := by
  funext u; exact actual h

theorem cost_eq : costNow = magWt * cost lane := by
  unfold costNow magWt
  split <;> simp

theorem width_eq : spineWidth = magWt * cost lane := by
  rw [← cost_eq]
  simp only [spineWidth, costNow, annWidth_eq]

theorem spot_zero [Bell] [AlmanacTables] (h : (slip 0).age = 0) :
    (spot 0).pJ = (Spot.shadow (point.env.spot 0)).pJ := by
  apply readExt_congr
  filter_upwards [Calendar.today.start h] with _ a
  rw [a]

end

variable [Table] [Flask] [Vista]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

theorem late_climate [Reused] (h : Desk.Late) : Climate world mag 0 :=
  ⟨Reused.holds h, mag_reads, by simpa only [magWt, ite_eq_left h] using mag_valid⟩

end

variable [Ridge] [Loop] [Ell.Respond] [Ell.Threshold]

section
variable [Aperture] [Belt.Geometry] [fresh.Read]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

theorem fresh_ev : Ev (fresh point) := point_good.mono (fresh.Read.get _)

theorem weather : Weather world lane point.env.ann :=
  fresh_ev.mono fun e => e.2

theorem belt_geo : belt.Regular (magWt * DVal) := by
  apply Belt.Geometry.small.choose_spec.2 _ _ mag_valid
  exact (mag_reads _).le (.real _) (fresh_ev.mono fun e => e.1)

end

variable [Reused] [Cap] [ArcTheory] [TransferTheory] [AxK.Theory]
  [Ell.KRespond] [Ell.SealTheory] [Screw.Theory] [EE.Theory]

/-- Bootstrapping Glide in late scenarios. -/
theorem kick : Kick where
  start h := by
    have c := late_climate h
    have e : Ev (atWorld world (Recipe lane) point.env.ann.gCart) :=
      weather.mono fun k => Packed.recipe (u := world) k
    have y := c.rate e
    rw [zero_mul] at y
    refine ⟨y.mono (Set.subset_univ _), c.sym e _, ?_⟩
    exact fun g k _ _ => c.packed_vacuum weather g k

end

variable [Cap] [Echo] [Fleet]

section
variable [atTable.Read] [Inner]

/-- Recovery of block data (block zoom in force). -/
theorem now_fed [Desk] [Desk.Compact] [Scenario] (h : ¬ Desk.Late) :
    Fed lane point.env.ann := by
  refine ⟨atTable.Read.get _ _ (extra h), ?_, _, Inner.related h⟩
  have e := Echo.holds
  rw [belt, mag_eq h, spineWidth, ite_eq_right h] at e
  exact e

end

variable [Backdrop] [Full]

section
variable [atTable.Read] [Inner] [Forecast.Ready]
variable [z : Zoom] [Desk] [Desk.Compact] [Scenario]

theorem now_ticket (h : ¬ Desk.Late) : Ticket world lane point.env.ann := by
  have := zoom h; subst z
  rw [world_dawn h]
  exact (now_fed h).ticket

end

variable [Aperture]

section
variable [Reused] [Belt.Geometry] [fresh.Read]

theorem surf [z : Zoom] [Desk] [Desk.Compact] [Scenario] :
    Surf world mag magWt lane point.env.ann := by
  refine ⟨⟨?_, width_eq ▸ Echo.holds⟩, belt_geo, weather⟩
  by_cases h : Desk.Late
  · rw [magWt, ite_eq_left h]
    exact late_climate h
  have := zoom h; subst z
  rw [world_dawn h, mag_eq h, magWt, ite_eq_right h]
  exact base_climate

variable [AxK.Theory] [GenericTheory]

theorem axis : Axis :=
  ⟨fun hl x hx => (surf.disk hl x hx).2⟩

variable [Forecast.Ready] [TransferTheory]

theorem edge [Bell] [AlmanacTables] : Edge where
  depth := surf.depth
  scan hl := by
    have r : ann.Regular costNow := by rw [cost_eq]; exact surf.regular
    exact surf.scan hl (slip_pos _) (front_lt r Calendar.today).le

variable [atTable.Read] [Inner] [ArcTheory] [Warden.RepairTheory]

theorem entry : Entry where
  holds := by intros; rw [cost_eq]; exact surf.upon now_ticket
  budget _ hi := (budget hi).1
  gap _ hi := gap (by rw [cost_eq]; exact surf.regular) hi
  charge _ hi := charge_start hi

end

/-! ## First-year anchor -/

variable [Bell] [J.Anchor.Oracle] [Bridge.Prepared] [AlmanacTables]
  [atTable.Read] [Inner]

theorem startup [z : Zoom] [Desk] [Desk.Compact] [Scenario] (h : (slip 0).age = 0) :
    J.Anchor.Startup (slip 0).year.junction ((slip 0).junction hall.mz)
      ann (spot 0).pJ hall.lam venue := by
  have e := Calendar.today.early (h ▸ by decide)
  have := zoom e; subst z
  have f := now_fed e
  have v : venue = fieldK world lane := rfl
  have m (r : Hy (Ann ℝ)) : (arenaK lane dawn r).mz = order dawn lane := by
    by_cases b : lane = .main <;> simp [arenaK, order, arena, b, atWorld]
  rw [spot_zero h, Calendar.dawn Calendar.today h, hall, v, world_dawn e,
    m, base_climate.hall_lam]
  exact Bridge.Prepared.startup f.echo (Inner.related e) f.meal.match_mood

theorem exhibits [Entry] [Forecast.Ready] : J.Trainer.Exhibits where
  axle _ hi := axle (Calendar.run hi)
  vac := Entry.holds.vacuum
  startup := startup

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Fill.Env.kick
  SmoothBranching.ADS.Ext.T.Fill.Env.entry
  SmoothBranching.ADS.Ext.T.Fill.Env.axis
  SmoothBranching.ADS.Ext.T.Fill.Env.edge
  SmoothBranching.ADS.Ext.T.Fill.Env.exhibits

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Env
