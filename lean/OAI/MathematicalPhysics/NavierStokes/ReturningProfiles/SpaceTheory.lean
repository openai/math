module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.VelocitySpaces

/-!
# Spatial prerequisites for Paper V

`SpaceTheory` packages properties of H, E, heat, and the action of Euclidean
similarities. Proof: `SpaceProof.proof`, in `SpaceEstimates.lean`.

* `E` has the L⁴ norm. Raw evaluation `f.val x` uses a Lebesgue space
  representative. For continuous representatives use `E.bcf` and
  `GoodRep`.
* `translate` uses the plus convention. Dilation includes velocity scaling.
* As in Base, use heat for nonnegative times, Stokes-divergence for positive.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.BoundedMild
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open _root_.MeasureTheory Filter Set
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open scoped ENNReal Topology BoundedContinuousFunction

/-- Has a bounded continuous representative (`E.bcf`). -/
def GoodRep (f : E) : Prop := f.val =ᵐ[volume] f.bcf

def Sim3.reverse (p : Sim3) : Sim3 :=
  (p.1⁻¹, p.2.1⁻¹, p.1⁻¹ • p.2.1⁻¹ (-p.2.2))

open Sim3

class SpaceTheory : Prop where
  mem_Hsub {f : Sobolev 3 R3} : f ∈ Hsub ↔ Solenoidal f
  mem_Esub {f : Leb 4 R3} : f ∈ Esub ↔ Solenoidal f
  incl_ae (f : H) : (incl f).val =ᵐ[volume] f.val
  goodRep_incl (f : H) : GoodRep (incl f)
  bcf_incl (f : H) (x : R3) : (incl f).bcf x = f.val x
  incl_injective : Function.Injective incl
  denseRange_incl : DenseRange incl
  dense_test : Dense {f : H | f.IsTest}
  exists_testSub : ∃ M : Submodule ℝ H, ∀ f : H, f ∈ M ↔ f.IsTest
  eval_surjective (x : R3) : Function.Surjective (fun f : H => f.val x)
  -- Similarities
  action_rep (p : Sim3) {u : R3 → R3} {f : E} (h : f.val =ᵐ[volume] u) :
    (action p f).val =ᵐ[volume] act p u
  bcf_action (p : Sim3) (f : E) (x : R3) : (action p f).bcf x = act p f.bcf x
  norm_action (p : Sim3) (f : E) : ‖action p f‖ = |p.1| ^ (1/4 : ℝ) * ‖f‖
  continuous_action : Continuous (fun q : Sim3 × E => action q.1 q.2)
  action_inv (p : Sim3) (hp : p.1 ≠ 0) (f : E) : action p.reverse (action p f) = f
  -- Heat and Stokes-divergence
  heatE_val {t : ℝ} (ht : 0 ≤ t) (f : E) : (heatE t f).val = heatLp 4 4 t f.val
  stokesE_val {t : ℝ} (ht : 0 < t) (f : Tensor2) : (stokesE t f).val = stokesLp 2 4 t f
  heatE_zero (f : E) : heatE 0 f = f
  heatE_heatE {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (f : E) :
    heatE t (heatE s f) = heatE (t+s) f
  heatE_stokesE {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (f : Tensor2) :
    heatE t (stokesE s f) = stokesE (t+s) f
  norm_heatE_le_one {t : ℝ} (ht : 0 ≤ t) : ‖heatE t‖ ≤ 1
  stokesE_bound : ∃ C > 0, ∀ t > 0, ‖stokesE t‖ ≤ C * t ^ (-7/8 : ℝ)
  continuousOn_stokesE : ContinuousOn stokesE (Ioi 0)
  continuousOn_heatE_apply (f : E) : ContinuousOn (fun t => heatE t f) (Ici 0)
  -- Covariance
  heatE_action {t : ℝ} {p : Sim3} (ht : 0 ≤ t) (hp : 0 < p.1) (f : E) :
    heatE t (action p f) = action p (heatE (p.1^2 * t) f)
  stokesE_action {t : ℝ} {p : Sim3} (ht : 0 < t) (hp : 0 < p.1) (f : E) :
    stokesE t (outerE (action p f) (action p f)) =
      p.1^2 • action p (stokesE (p.1^2 * t) (outerE f f))

export SpaceTheory
  (mem_Hsub mem_Esub incl_ae goodRep_incl bcf_incl incl_injective denseRange_incl dense_test
    exists_testSub action_rep bcf_action norm_action continuous_action action_inv heatE_val
    stokesE_val heatE_zero heatE_heatE heatE_stokesE norm_heatE_le_one stokesE_bound
    continuousOn_stokesE continuousOn_heatE_apply heatE_action stokesE_action)

attribute [simp] SpaceTheory.heatE_zero

theorem E.ext {f g : E} (h : f.val =ᵐ[volume] g.val) : f = g :=
  Subtype.ext (Lp.ext h)

theorem GoodRep.ae {f : E} (h : GoodRep f) : f.val =ᵐ[volume] f.bcf := h

theorem E.bcf_eq {f : E} {u : R3 →ᵇ R3} (h : f.val =ᵐ[volume] u) : f.bcf = u :=
  f.bcf_eq_contRep.trans (contRep_eq h)

theorem goodRep_of_ae {f : E} {u : R3 →ᵇ R3} (h : f.val =ᵐ[volume] u) : GoodRep f := by
  rwa [GoodRep, E.bcf_eq h]

theorem outerE_ae (f g : E) :
    outerE f g =ᵐ[volume] fun x => outer (f.val x) (g.val x) :=
  outerLp_ae (by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_add]) f.val g.val

variable [SpaceTheory]

theorem H.solenoidal (f : H) : Solenoidal f.val := SpaceTheory.mem_Hsub.mp f.property

theorem E.solenoidal (f : E) : Solenoidal f.val := SpaceTheory.mem_Esub.mp f.property

/-! ### Actions -/

variable (Q R : O3) (z w : R3) (r s : ℝ) (f g : E)

theorem GoodRep.action {f : E} (h : GoodRep f) (p : Sim3) : GoodRep (action p f) :=
  (SpaceTheory.action_rep p h.ae).trans (Eventually.of_forall fun _ => (SpaceTheory.bcf_action ..).symm)

theorem rotate_rep {f : E} {u : R3 → R3} (h : f.val =ᵐ[volume] u) :
    (rotate Q f).val =ᵐ[volume] fun x => Q (u (Q⁻¹ x)) := by
  refine (SpaceTheory.action_rep (1, Q, 0) h).trans ?_
  filter_upwards with x; simp [act]

theorem bcf_rotate (x : R3) : (rotate Q f).bcf x = Q (f.bcf (Q⁻¹ x)) := by
  simp [rotate, bcf_action, act]

theorem GoodRep.rotate {f : E} (h : GoodRep f) : GoodRep (rotate Q f) :=
  h.action _

theorem continuous_rotate : Continuous fun p : O3 × E => rotate p.1 p.2 :=
  continuous_action.comp (f := fun p : O3 × E => ((1, p.1, 0), p.2)) (by fun_prop)

theorem translate_rep {f : E} {u : R3 → R3} (h : f.val =ᵐ[volume] u) :
    (translate z f).val =ᵐ[volume] fun x => u (x + z) := by
  refine (SpaceTheory.action_rep (1, 1, z) h).trans ?_
  filter_upwards with x; simp [act]

theorem bcf_translate (x : R3) : (translate z f).bcf x = f.bcf (x + z) := by
  simp [translate, bcf_action, act]

theorem GoodRep.translate {f : E} (h : GoodRep f) : GoodRep (translate z f) :=
  h.action _

theorem continuous_translate : Continuous fun p : R3 × E => translate p.1 p.2 :=
  continuous_action.comp (f := fun p : R3 × E => ((1, 1, p.1), p.2)) (by fun_prop)

theorem dilate_rep {f : E} {u : R3 → R3} (h : f.val =ᵐ[volume] u) :
    (dilate r f).val =ᵐ[volume] fun x => r • u (r • x) := by
  refine (SpaceTheory.action_rep (r, 1, 0) h).trans ?_
  filter_upwards with x; simp [act]

theorem bcf_dilate (x : R3) : (dilate r f).bcf x = r • f.bcf (r • x) := by
  simp [dilate, bcf_action, act]

theorem GoodRep.dilate {f : E} (h : GoodRep f) : GoodRep (dilate r f) :=
  h.action _

theorem continuous_dilate : Continuous fun p : ℝ × E => dilate p.1 p.2 :=
  continuous_action.comp (f := fun p : ℝ × E => ((p.1, 1, 0), p.2)) (by fun_prop)

theorem heatE_translate {t : ℝ} (ht : 0 ≤ t) (z : R3) (f : E) :
    heatE t (translate z f) = translate z (heatE t f) := by
  simpa [translate] using SpaceTheory.heatE_action ht (p := (1, 1, z)) one_pos f

@[simp] theorem norm_rotate : ‖rotate Q f‖ = ‖f‖ := by rw [rotate, SpaceTheory.norm_action]; simp

@[simp] theorem norm_translate : ‖translate z f‖ = ‖f‖ := by rw [translate, SpaceTheory.norm_action]; simp

theorem norm_dilate_abs : ‖dilate r f‖ = |r| ^ (1/4 : ℝ) * ‖f‖ := SpaceTheory.norm_action _ _

@[simp] theorem dist_rotate : dist (rotate Q f) (rotate Q g) = dist f g := by
  simp only [dist_eq_norm, ← map_sub, norm_rotate]

@[simp] theorem dist_translate : dist (translate z f) (translate z g) = dist f g := by
  simp only [dist_eq_norm, ← map_sub, norm_translate]

theorem norm_dilate {r : ℝ} (hr : 0 ≤ r) (f : E) :
    ‖dilate r f‖ = r ^ (1/4 : ℝ) * ‖f‖ := by
  rw [norm_dilate_abs, abs_of_nonneg hr]

theorem dist_dilate {r : ℝ} (hr : 0 ≤ r) (f g : E) :
    dist (dilate r f) (dilate r g) = r ^ (1/4 : ℝ) * dist f g := by
  rw [dist_eq_norm, ← map_sub, norm_dilate hr, dist_eq_norm]

theorem action_id : action (1, 1, 0) f = f := by
  refine E.ext ((SpaceTheory.action_rep _ .rfl).trans ?_)
  filter_upwards with x; simp [act]

@[simp] theorem rotate_one : rotate 1 f = f := action_id f

@[simp] theorem translate_zero : translate 0 f = f := action_id f

@[simp] theorem dilate_one : dilate 1 f = f := action_id f

theorem action_action (p q : Sim3) :
    action p (action q f) =
    action (p.1 * q.1, p.2.1 * q.2.1, q.1 • p.2.2 + p.2.1 q.2.2) f := by
  refine E.ext ((SpaceTheory.action_rep p (SpaceTheory.action_rep q .rfl)).trans
    (EventuallyEq.trans ?_ (SpaceTheory.action_rep _ .rfl).symm))
  filter_upwards with x
  simp [act, smul_add, smul_smul, add_assoc, mul_comm q.1 p.1]

theorem rotate_rotate : rotate Q (rotate R f) = rotate (Q * R) f := by
  simp [rotate, action_action]

theorem translate_translate : translate z (translate w f) = translate (z + w) f := by
  simp [translate, action_action]

theorem dilate_dilate : dilate r (dilate s f) = dilate (r * s) f := by
  simp [dilate, action_action]

theorem rotate_translate : rotate Q (translate z f) = translate (Q z) (rotate Q f) := by
  simp [rotate, translate, action_action]

theorem rotate_dilate : rotate Q (dilate r f) = dilate r (rotate Q f) := by
  simp [rotate, dilate, action_action]

theorem translate_dilate : translate z (dilate r f) = dilate r (translate (r • z) f) := by
  simp [translate, dilate, action_action]

@[simp] theorem rotate_inv_rotate : rotate Q⁻¹ (rotate Q f) = f := by
  simp [rotate_rotate]

@[simp] theorem rotate_rotate_inv : rotate Q (rotate Q⁻¹ f) = f := by
  simp [rotate_rotate]

@[simp] theorem translate_neg_translate : translate (-z) (translate z f) = f := by
  simp [translate_translate]

@[simp] theorem translate_translate_neg : translate z (translate (-z) f) = f := by
  simp [translate_translate]

theorem dilate_inv_dilate {r : ℝ} (hr : r ≠ 0) (f : E) : dilate r⁻¹ (dilate r f) = f := by
  simp [dilate_dilate, hr]

theorem dilate_dilate_inv {r : ℝ} (hr : r ≠ 0) (f : E) : dilate r (dilate r⁻¹ f) = f := by
  simp [dilate_dilate, hr]

theorem rotate_bijective : Function.Bijective (rotate Q) :=
  ⟨Function.LeftInverse.injective (rotate_inv_rotate Q),
    fun y => ⟨_, rotate_rotate_inv Q y⟩⟩

theorem translate_bijective : Function.Bijective (translate z) :=
  ⟨Function.LeftInverse.injective (translate_neg_translate z),
    fun y => ⟨_, translate_translate_neg z y⟩⟩

theorem dilate_bijective {r : ℝ} (hr : r ≠ 0) : Function.Bijective (dilate r) :=
  ⟨Function.LeftInverse.injective (dilate_inv_dilate hr),
    fun y => ⟨_, dilate_dilate_inv hr y⟩⟩

attribute [fun_prop] continuous_rotate continuous_translate continuous_dilate

@[fun_prop]
theorem continuousAt_dilate {x : ℝ × E} :
    ContinuousAt (fun p => dilate p.1 p.2) x :=
  continuous_dilate.continuousAt

@[fun_prop]
theorem continuousAt_rotate {x : O3 × E} :
    ContinuousAt (fun p => rotate p.1 p.2) x :=
  continuous_rotate.continuousAt

@[fun_prop]
theorem continuousAt_translate {x : R3 × E} :
    ContinuousAt (fun p => translate p.1 p.2) x :=
  continuous_translate.continuousAt

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
