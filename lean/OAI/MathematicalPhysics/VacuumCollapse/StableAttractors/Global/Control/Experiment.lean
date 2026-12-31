-- Paper V (rank ≥ 2 per time).
module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Trial
public import Mathlib.MeasureTheory.Measure.Hausdorff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Pulse.Pulse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control.Flight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntSlice -- internal
import Mathlib.MeasureTheory.Measure.Haar.Disintegration -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Local crossing experiments ([V] R5.2 and R6.1)

Using optical pulses, we give a rank lower bound for variation of tidal
readings in the local experiments of `Generator`. We then assemble these
experiments up to a horizon-null set.

Main theorem: `experiments`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control

set_option autoImplicit false
open scoped Accelerate FastAdditive
open Set MeasureTheory

-- begin internal

section
open Correction Torus ER Wave Filter Topology

variable {Λ t : ℝ} {n : ℕ} {U : Set (X 3)} {F : Front Λ n}

/-! ## Almost-everywhere coverage

For almost every time we can start the experiment at that time.
The usable patch reaches points locally **strictly** above the slice.
This suffices: any uncovered horizon point at a good time is a local
maximizer of time among uncovered points; the values at such local
maxima are countable. To relate null sets of times to null sets on the
horizon we project onto a tangent space preserving time.
-/

namespace Front

private theorem preimage_null {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : E →ₗ[ℝ] ℝ) (hm : Function.Surjective M) {s : Set ℝ} (hs : volume s = 0) :
    μH[Module.finrank ℝ E] (M ⁻¹' s) = 0 := by
  obtain ⟨c, _, he⟩ := M.exists_map_addHaar_eq_smul_addHaar μH[Module.finrank ℝ E] volume hm
  exact nonpos_iff_eq_zero.mp ((Measure.le_map_apply
    M.continuous_of_finiteDimensional.measurable.aemeasurable s).trans (by rw [he]; simp [hs]))

private theorem plane (L : X 4 →ₗ[ℝ] ℝ) {v : X 4} (hv : v 0 = 0) (hl : L v = -1)
    {s : Set ℝ} (hs : volume s = 0) :
    μH[3] {x : LinearMap.ker L | x.val 0 ∈ s} = 0 := by
  have hd : Module.finrank ℝ (LinearMap.ker L) = 3 := by
    have hr : LinearMap.range L = ⊤ :=
      LinearMap.range_eq_top.mpr fun a => ⟨-a • v, by simp [hl]⟩
    have := L.finrank_range_add_finrank_ker
    rw [hr] at this
    have e : 1 + Module.finrank ℝ (LinearMap.ker L) = 4 := by simpa [X] using! this
    omega
  let M : LinearMap.ker L →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp (LinearMap.ker L).subtype
  have hm : Function.Surjective M := by
    intro a
    let y : X 4 := fun _ => a
    refine ⟨⟨y + L y • v, LinearMap.mem_ker.mpr (by simp [hl])⟩, ?_⟩
    change a + L y * v 0 = _
    simp [hv]
  simpa [hd] using! preimage_null M hm hs

theorem horizon_null (F : Front Λ n) {s : Set ℝ} (hs : volume s = 0) :
    μH[3] {x | x ∈ F.W ∧ F.d x = 0 ∧ x 0 ∈ s} = 0 := by
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨v, hv, hl⟩ := F.horizontal hx.1 hx.2.1
  let L := fderiv ℝ F.d x
  -- Project along v to ker L, preserving time. Locally on the horizon,
  -- this is close to the identity in Lipschitz seminorm.
  let planeSpace := LinearMap.ker L.toLinearMap
  obtain ⟨V, hV, V', hV', est⟩ := mem_nhds_prod_iff.mp
    (((F.regD _ hx.1).hasStrictFDerivAt (by decide)).smul_const v |>.isLittleO.bound
      (show (0:ℝ) < 1/2 by norm_num))
  let Z := (V ∩ V') ∩ {y | F.d y = 0}
  let proj (y : Z) : planeSpace := ⟨y + L y • v, LinearMap.mem_ker.mpr (by simp [L, hl])⟩
  have hp : AntilipschitzWith 2 proj := by
    refine .of_le_mul_dist fun y z => ?_
    change dist y.val z.val ≤ _ * dist (y.val + L y • v) (z.val + L z • v)
    rw [NNReal.coe_ofNat, dist_eq_norm_sub, dist_eq_norm_sub, add_sub_add_comm]
    have e := @est (y, z) ⟨y.property.1.1, z.property.1.2⟩
    have a : ‖L y • v - L z • v‖ ≤ 1/2 * ‖y.val - z.val‖ := by
      have hz (y : Z) : F.d y = 0 := y.property.2
      simpa only [mem_ofPred, hz, zero_smul, sub_self, zero_sub, norm_neg, map_sub] using! e
    linarith only [a, norm_sub_le_norm_add (y.val - z.val) (L y • v - L z • v)]
  refine ⟨Subtype.val '' (proj ⁻¹' {y | y.val 0 ∈ s}), ?_, ?_⟩
  · refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [hV, hV'] with y h h' hy
    exact ⟨⟨y, ⟨h, h'⟩, hy.2.1⟩, by simpa [proj, hv] using hy.2.2, rfl⟩
  · rw [isometry_subtype_coe.hausdorffMeasure_image (.inl (by norm_num))]
    exact nonpos_iff_eq_zero.mp ((hp.hausdorffMeasure_preimage_le (by norm_num) _).trans
      (by rw [plane L.toLinearMap hv hl hs, mul_zero]))

theorem traces_ae (F : Front Λ n) : ∀ᵐ t, F.Traces t := by
  filter_upwards [ae_hAt_slice (n+4) F.g,
    eventually_all.mpr fun i => ae_hAt_slice (n+3) (pd i F.g)] with t ht ht' x hx
  have h := F.high _ hx
  exact ⟨ht x h, fun i => ht' i x (h.pder ((F.metric _ hx).reg.lower (by decide)) i)⟩

open TopologicalSpace in
theorem coverage {P : X 4 → Prop}
    (h : ∀ {t U} (A : Generator Λ t n U) (C : Loc.Harm) (x : X 3), Shelter F A C x →
      ∀ᶠ y in 𝓝 (X.cons t x), t < y 0 → P y) :
    ∀ᵐ y ∂(μH[3]), y ∈ F.W → F.d y = 0 → P y := by
  let last (B : Set (X 4)) := sSup ((fun y => y 0) '' (B ∩ {y | ¬P y}))
  let s := {t | ¬ F.Traces t} ∪ last '' countableBasis (X 4)
  have hs : volume s = 0 :=
    measure_union_null (ae_iff.mp F.traces_ae)
      (((countable_countableBasis _).image last).measure_zero _)
  refine (ae_iff.mpr (measure_mono_null ?_ (F.horizon_null hs)))
  intro y hy
  push Not at hy
  refine ⟨hy.1, hy.2.1, ?_⟩
  by_cases ht : F.Traces (y 0)
  swap
  · exact .inl ht
  obtain ⟨_, A, C, hC⟩ := crossing ht (K := {y.tail}) isCompact_singleton
    (by simpa using And.intro hy.1 hy.2.1)
    (singleton_subset_iff.mpr (Metric.mem_ball_self (by norm_num)))
  have e := h A C _ (hC _ (mem_singleton y.tail))
  rw [X.cons_tail] at e
  obtain ⟨B, hB, hyB, hmax⟩ := (isBasis_countableBasis _).mem_nhds_iff.mp e
  refine .inr ⟨B, hB, IsGreatest.csSup_eq ⟨⟨y, ⟨hyB, hy.2.2⟩, rfl⟩, ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact not_lt.mp fun hlt => hz.2 (hmax hz.1 hlt)

end Front

/-! ## Aiming the pulse -/

variable {W : Set (X 4)} {A : Generator Λ t n U} {p : Knob n U}

section
variable {g : X 4 → Mat 4} {f : X 4 → ℝ}
  (r : ∀ y ∈ W, Rising g f y)
  {I : Set ℝ} {x v : ℝ → X 4}
include r

theorem light_curve (hi : Convex ℝ I)
    (h : ∀ s ∈ I, x s ∈ W ∧ HasDerivAt x (v s) s ∧ Lightlike (g (x s)) dtCov (v s)) :
    MonotoneOn (fun s => f (x s)) I :=
  let d := fun s hs => (r _ (h s hs).1).diff.hasFDerivAt.comp_hasDerivAt s (h s hs).2.1
  monotoneOn_of_hasDerivWithinAt_nonneg hi
    (fun s hs => (d s hs).continuousAt.continuousWithinAt)
    (fun s hs => (d s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs => (r _ (h s (interior_subset hs)).1).light _ (h s (interior_subset hs)).2.2)

theorem time_curve (hi : Convex ℝ I)
    (h : ∀ s ∈ I, x s ∈ W ∧ HasDerivWithinAt x (v s) I s ∧ Timelike (g (x s)) dtCov (v s)) :
    StrictMonoOn (fun s => f (x s)) I :=
  let d := fun s hs => (r _ (h s hs).1).diff.hasFDerivAt.comp_hasDerivWithinAt s (h s hs).2.1
  strictMonoOn_of_hasDerivWithinAt_pos hi
    (fun s hs => (d s hs).continuousWithinAt)
    (fun s hs => (d s (interior_subset hs)).mono interior_subset)
    (fun s hs => (r _ (h s (interior_subset hs)).1).time _ (h s (interior_subset hs)).2.2)

end

/-- We can aim from the point x into W: both phases are monotone
(with opposite senses) and have correct signs at x. -/
def Target (A : Generator Λ t n U) (p : Knob n U) (W : Set (X 4)) (x : X 4) : Prop :=
  ∃ B B', Stereo A p W B B' ∧ 0 ≤ B.plus x ∧ B.back x ≤ 0

namespace Shelter
variable {C : Loc.Harm} {x : X 3} (h : Shelter F A C x)
include h

theorem f_fixed : C.F (X.cons t x) = X.cons t x :=
  h.right.self_of_nhds.fixed rfl

theorem f_tendsto : Tendsto C.F (𝓝 (X.cons t x)) (𝓝 (X.cons t x)) := by
  have hc := h.right.self_of_nhds.reg.continuousAt.tendsto
  rwa [h.f_fixed] at hc

theorem gap : Loc.NullGap C.H (fun y => -F.d (C.F y)) (Ici t) (X.cons t x) :=
  Loc.gap_coords h.right (F.gap h.mem h.cut (by simp))

/-- On a slightly smaller neighborhood, signal phases automatically
have the correct signs at horizon points. Indeed we can run a horizon
generator of the background chart from the slice. -/
theorem targeting (hd : COn 30 F.d F.W) :
    ∃ W ∈ 𝓝 (X.cons t x), ∀ᶠ z in 𝓝 (0, X.cons t x),
      t < z.2 0 → F.d (C.F z.2) = 0 → Target A z.1 W z.2 := by
  obtain ⟨W, hW, sig⟩ := Pulse.steering A (F.d ∘ X.cons t) x
    ((hd _ h.mem).comp x (cAt_cons t x)) (F.cut h.mem h.cut) h.pre h.region
  obtain ⟨D, hD, V, hV, e⟩ := mem_nhds_prod_iff.mp h.agree
  let v := {y | Loc.Right (level n) F.g t C y}
  have hh : W ∩ V ∩ v ∈ 𝓝 (X.cons t x) := inter_mem (inter_mem hW hV) h.right
  obtain ⟨a, b, hi, gen⟩ := h.gap.generator
    (h.right.self_of_nhds.temp.of_le (F.width (by decide))) ordConnected_Ici hh
  refine ⟨W, hW, ?_⟩
  filter_upwards [(((eventually_mem_set.mpr hD).and sig).prod_nhds gen)] with ⟨p, y⟩ hz ht hd
  obtain ⟨⟨hp, B, B', beam, hS⟩, hg⟩ := hz
  obtain ⟨hy, γ, V', he, hγ⟩ := hg ht.le
  dsimp only at hd ht he hy hγ

  -- It's lightlike also in our experimental metric, by agreement.
  let I := Ioo a b ∩ Ici t
  have zero s (hs : s ∈ I) : F.d (C.F (γ s)) = 0 := by
    have hsign := (hγ s hs).2.2.2.2
    rw [hd, neg_zero, sign_zero, sign_eq_zero_iff] at hsign
    exact neg_eq_zero.mp hsign
  have path s (hs : s ∈ I) :
      γ s ∈ W ∧ HasDerivAt γ (V' s) s ∧ Lightlike ((A.out p).g (γ s)) dtCov (V' s) := by
    obtain ⟨ht', ⟨⟨hw, hv⟩, _⟩, hd, hl, _⟩ := hγ s hs
    refine ⟨hw, hd, ?_⟩
    have eq : (A.out p).g (γ s) = C.H (γ s) :=
      @e (p, γ s) ⟨hp, hv⟩ (show t ≤ γ s 0 from ht'.symm ▸ hs.2) (zero s hs).le
    exact eq.symm ▸ hl
  -- The horizon path starts where both phases vanish.
  have hc : Convex ℝ I := (convex_Ioo a b).inter (convex_Ici t)
  have it : t ∈ I := ⟨hi, le_refl t⟩
  have iy : y 0 ∈ I := ⟨hy, ht.le⟩
  obtain ⟨h0, ⟨⟨hw, _⟩, hr⟩, _⟩ := hγ t it
  have fix : C.F (γ t) = γ t := Loc.Right.fixed hr h0
  have e0 : X.cons t (γ t).tail = γ t :=
    (congrArg (fun s => X.cons s (γ t).tail) h0.symm).trans (X.cons_tail _)
  have both := hS (γ t).tail
  simp only [Function.comp_apply, e0, show F.d (γ t) = 0 by rw [← fix]; exact zero t it] at both
  refine ⟨B, B', beam, (both hw).1 ▸ ?_, (both hw).2 ▸ ?_⟩
  · simpa only [he] using light_curve (fun y hy => (beam.left.clear y hy).up) hc path it iy ht.le
  · simpa only [he, neg_le_neg_iff] using light_curve (fun y hy => (beam.left.clear y hy).down)
      hc path it iy ht.le

end Shelter

/-! ## The curvature symbol

Record the connection and curvature in terms of packed jets: curvature
is affine linear in second derivatives, with constant linear part.
-/

namespace Shape
open scoped TensRing

abbrev First := T × (Fin 4 → T)
abbrev Second := Fin 4 → Fin 4 → T

def lo (x : X 4) : Shape →L[ℝ] First :=
  (eval x).prod (.pi fun i => read [i] (by simp) x)

def hi (x : X 4) : Shape →L[ℝ] Second :=
  .pi fun i => .pi fun j => read [i, j] (by simp) x

theorem lo_reg : ContDiff ℝ 1 (fun z : Shape × X 4 => lo z.2 z.1) :=
  (joint.prodMk (contDiff_pi.mpr fun i => joint_pds [i] (by simp))).of_le (by decide)

theorem hi_reg : ContDiff ℝ 1 (fun z : Shape × X 4 => hi z.2 z.1) :=
  (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => joint_pds [i, j] (by simp)).of_le (by decide)

def gamma (z : First) : Arr3 4 :=
  fun k i j => ∑ l, (unpackL z.1).inv k l *
    (unpackL (z.2 i) j l + unpackL (z.2 j) i l - unpackL (z.2 l) i j) / 2

theorem gamma_reg {z : First} (h : (unpackL z.1).det ≠ 0) : CAt 1 gamma z := by
  have hu : CAt 1 (fun x : First => unpackL x.1) z :=
    unpackL.contDiff.contDiffAt.comp z contDiffAt_fst
  have hi := hu.thenPost ((Mat.smoothAt_inv h).lower le_top)
  unfold gamma CAt
  fun_prop

def lowR (z : First) : Arr4 4 :=
  fun a b i j => ∑ c, ∑ k, unpackL z.1 c k * (gamma z c a j * gamma z k b i -
    gamma z c a i * gamma z k b j)

theorem lowR_reg {z : First} (h : (unpackL z.1).det ≠ 0) : CAt 1 lowR z := by
  have hg := gamma_reg h
  unfold lowR CAt
  fun_prop

def highR (z : Second) : Arr4 4 :=
  fun a b i j =>
    (unpackL (z i b) a j - unpackL (z i a) b j -
      unpackL (z j b) a i + unpackL (z j a) b i) / 2

def highL : Second →L[ℝ] Arr4 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := highR
      map_add' v w := by
        funext a b i j
        simp only [highR, Pi.add_apply, map_add]
        tens_ring
      map_smul' c v := by
        funext a b i j
        simp only [highR, Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
        tens_ring }

theorem gamma_eq (u : Shape) (x : X 4) :
    christ u.g x = gamma (lo x u) := by
  have e i : pd i u.g x = unpackL (pd i u x) :=
    pd_clm i unpackL (u.reg.differentiable (by decide) x)
  unfold christ
  simp only [e]
  rfl

theorem metric {u : Shape} {x : X 4} (h : Temporal (u.g x)) : MetricAt 2 u.g x := by
  exact ⟨u.reg_g.contDiffAt.of_le (by decide), .of_forall fun _ => unpack_swap _, h.lorentz.det⟩

theorem curve_eq {u : Shape} {x : X 4} (h : Temporal (u.g x)) :
    riem u.g x = highL (hi x u) + lowR (lo x u) := by
  have e i j : pd i (pd j u.g) x = unpackL (pds [i, j] u x) :=
    pds_clm unpackL [i, j] (u.reg.contDiffAt.of_le (show 2 ≤ _ by decide))
  funext a b i j
  rw [riem_formula (metric h), e, e, e, e, gamma_eq]
  rfl

/-- The curvature principal symbol, evaluated on a transverse plane. -/
theorem eval_high {b ξ : X 4} (h : ∑ i, b i * ξ i = 0) (v : X 4) (a : T) :
    (highL (fun i j => (ξ i * ξ j) • a)).eval v b v b =
      - (∑ i, v i * ξ i)^2 * (unpackL a).bil b b / 2 := by
  change (highR _).eval .. = _
  unfold Arr4.eval Mat.bil highR
  simp only [map_smul, Pi.smul_apply]
  tens_ring [h]

theorem see (E : Mat 4) (R : Arr4 4) (v : X 4) :
    R.eval (E.col 0) (E.mv v) (E.col 0) (E.mv v) =
      (projectTide E R).bil v v := by
  rw [projectTide_apply]
  unfold Arr4.pull Arr4.eval Mat.bil Mat.col Mat.mv
  tens_ring

private theorem independent {A : Fin 2 → Mat 4} (b c : X 4)
    (h : (A 0).bil b b * (A 1).bil c c - (A 0).bil c c * (A 1).bil b b ≠ 0) :
    LinearIndependent ℝ A := by
  rw [linearIndependent_fin2]
  constructor
  · intro hz; apply h; rw [hz, Mat.zero_bil, Mat.zero_bil]; ring
  · intro r e; apply h; rw [← e, Mat.smul_bil, Mat.smul_bil, smul_eq_mul, smul_eq_mul]; ring

theorem detect {f : X 4 → ℝ} {a a' : X 4 → T} {y : X 4} {E : Mat 4} {A : Fin 2 → Mat 4}
    (he : E.det ≠ 0) (ht : 0 < fderiv ℝ f y (E.col 0)) (ha : Polar f a a' y)
    (h0 : A 0 = projectTide E (highL (symbol f a (f y) y)))
    (h1 : A 1 = projectTide E (highL (symbol f a' (f y) y))) :
    LinearIndependent ℝ A := by
  obtain ⟨b, c, hb, hc, hn⟩ := ha
  obtain ⟨v, rfl⟩ := Mat.mv_surjective he b
  obtain ⟨w, rfl⟩ := Mat.mv_surjective he c
  have d b : (∑ i, b i * pd i f y) = fderiv ℝ f y b := (fderiv_eq_sum f y b).symm
  apply independent v w
  rw [h0, h1]
  unfold symbol
  simp only [↓reduceIte, ← see, eval_high ((d _).trans hb), eval_high ((d _).trans hc), d]
  change (unpackL (a y)).bil _ _ * (unpackL (a' y)).bil _ _ -
    (unpackL (a y)).bil _ _ * (unpackL (a' y)).bil _ _ ≠ 0 at hn
  refine ne_of_eq_of_ne ?_ (mul_ne_zero
    (div_ne_zero (pow_ne_zero 4 ht.ne') (by norm_num : (4:ℝ) ≠ 0)) hn)
  ring

end Shape

namespace Generator
open CAt.Extensions StableAttractors.Extensions Control.Extensions
open Control.Shape
variable (A : Generator Λ t n U)

/-- Joint regularity via the jet formulas. -/
theorem geom (hp : p ∈ A.dom) {x : X 4} (ht : Temporal ((A.out p).g x)) :
    CAt 1 (fun z => christ (A.out z.1).g z.2) (p, x) ∧
    CAt 1 (fun z => riem (A.out z.1).g z.2) (p, x) := by
  have i : CAt 1 id (p, x) := contDiffAt_id
  have j := (i.fst.thenPost (A.reg p hp)).prodMk i.snd
  have lo := j.thenPost lo_reg.contDiffAt
  constructor
  · simp only [gamma_eq]
    exact lo.thenPost (gamma_reg ht.lorentz.det)
  · refine (((j.thenPost hi_reg.contDiffAt).thenPost highL.contDiff.contDiffAt).add
      (lo.thenPost (lowR_reg ht.lorentz.det))).congr_of_eventuallyEq ?_
    exact ((A.joint hp).continuousAt.eventually (open_temporal.eventually_mem ht)).mono
      fun _ => curve_eq

/-- Connection variation is locally uniformly small.
Curvature variation converges pointwise (away from the back pulse)
to the desired signal. -/
theorem flash {q : ℝ → Knob n U} {y : X 4} (hp : p ∈ A.dom)
    (ht : Temporal ((A.out p).g y)) {B : Beam} {s : ℝ}
    (h : B.Flash s (fun r => A.vary p (q r)) y) :
    Tendsto (fun z => fderiv ℝ (fun a => christ (A.out a).g z.2) p (q z.1))
      (thin ×ˢ 𝓝 y) (𝓝 0) ∧
    (B.back y ≠ s → Tendsto (fun r => fderiv ℝ (fun a => riem (A.out a).g y) p (q r))
      thin (𝓝 (highL (symbol B.plus B.amplitude s y)))) := by
  have d := (A.reg p hp).diff1.hasFDerivAt
  have d1 x := d.thenPost (lo x).hasFDerivAt
  have v : Tendsto (fun z => lo z.2 (A.vary p (q z.1))) (thin ×ˢ 𝓝 y) (𝓝 0) :=
    h.faint.val.prodMk_nhds (tendsto_pi_nhds.mpr fun i => h.faint.jet [i] (by simp))

  constructor
  · simp only [gamma_eq]
    refine (limit_post_zero (p := p) (l := thin ×ˢ 𝓝 y) (d := fun z => q z.1)
      (x := fun z a => lo z.2 (A.out a))
      (gamma_reg (z := lo y (A.out p)) ht.lorentz.det) ?_
      (.of_forall fun z => (d1 z.2).differentiableAt)
      (v.congr fun z => ((d1 z.2).fderiv_apply (q z.1)).symm) : _)
    exact ((lo_reg.continuous.tendsto (A.out p, y)).comp
      (tendsto_const_nhds.prodMk_nhds tendsto_snd) : _)

  · intro ne
    let w := symbol B.plus B.amplitude s y
    have v' : Tendsto (fun r => hi y (A.vary p (q r))) thin (𝓝 w) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h.limit ne i)
    have ll := v.comp (tendsto_id.prodMk tendsto_const_nhds)
    have lim := ((highL.continuous.tendsto w).comp v').add
      (tendsto_const_nhds.clm_apply_zero (a := fderiv ℝ lowR (lo y (A.out p))) ll)
    rw [add_zero] at lim
    have dh := (d.thenPost (hi y).hasFDerivAt).thenPost highL.hasFDerivAt
    have dl := (d1 y).thenPost (lowR_reg (z := lo y (A.out p)) ht.lorentz.det).diff1.hasFDerivAt
    have ev := ((A.reg p hp).clm (Shape.eval y)).continuousAt.eventually
      (open_temporal.eventually_mem ht)
    have eq := (dh.add dl).congr_of_eventuallyEq (f₁ := fun a => riem (A.out a).g y)
      (ev.mono fun _ => curve_eq)
    exact lim.congr fun r => (eq.fderiv_apply (q r)).symm

end Generator

/-! ## Rank

Positive-time readings along the observer are independently variable:
target one at a time via the plus phase there.
-/

theorem keeps {u : Shape} {x : X 4} {E₀ : Mat 4}
    {γ : ℝ → X 4} {E : ℝ → Mat 4} {r : ℝ}
    (h : Carries u.g W x E₀ r γ E)
    (hg : ∀ y ∈ W, Temporal (u.g y))
    (ho : OrthoFrame (u.g x) E₀) (ht : Timelike (u.g x) dtCov (E₀.col 0))
    (s : ℝ) (hs : s ∈ uIcc 0 r) :
    (E s).det ≠ 0 ∧ Timelike (u.g (γ s)) dtCov ((E s).col 0) := by
  rw [← h.start, ← h.frame] at ho ht
  have hg s hs := hg (γ s) (h.mem hs)
  have hm s hs := (Shape.metric (hg s hs)).lower (by decide : (1 : ℕ∞) ≤ 2)
  have pair i j := (h.parallel i).bil (h.parallel j) hm h.geodesic.deriv
    ordConnected_uIcc left_mem_uIcc hs
  have os : OrthoFrame (u.g (γ s)) (E s) := by
    funext i j
    rw [← ho.bil_col, ← pair, Mat.pull_eq_bil]
  have hf := (h.parallel 0).future hm h.geodesic.deriv h.geodesic.continuousOn_vel
    continuousOn_const hg ordConnected_uIcc left_mem_uIcc hs ht.future
  have hn := (pair 0 0).trans_lt ht.1
  refine ⟨os.det, hn, (hg s hs).dot_pos hf (fun e => ?_)⟩
  simp [e] at hn

/-- Exact independent variations from asymptotic ones. -/
private theorem reach {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : ℕ} (d : Fin m → P →L[ℝ] Mat 4) (q : ℝ → P) {M : Fin m → Mat 4}
    (h : ∀ j, Tendsto (fun r => d j (q r)) (𝓝[>] 0) (𝓝 (M j))) :
    ∃ v, ∀ j, d j v = M j := by
  let L := (ContinuousLinearMap.pi d).toLinearMap
  have lim : Tendsto (fun r => L (q r)) (𝓝[>] 0) (𝓝 M) := tendsto_pi_nhds.mpr h
  obtain ⟨v, rfl⟩ := L.range.closed_of_finiteDimensional.mem_of_tendsto lim
    (Eventually.of_forall fun r => ⟨q r, rfl⟩)
  exact ⟨v, fun _ => rfl⟩

/-- Working patch for the rank argument. -/
structure Box (A : Generator Λ t n U) where
  dom : Set (Knob n U)
  open_dom : IsOpen dom
  nonempty : dom.Nonempty
  sub : dom ⊆ A.dom
  W : Set (X 4)
  openW : IsOpen W
  temp : ∀ p ∈ dom, ∀ y ∈ W, Temporal ((A.out p).g y)

namespace Box
variable (B : Box A)

def family : Family where
  P := Knob n U
  U := B.dom
  W := B.W
  g p := (A.out p).g
  openU := B.open_dom
  openW := B.openW
  nonempty := B.nonempty
  regΓ _ h := (A.geom (B.sub h.1) (B.temp _ h.1 _ h.2)).1
  regR _ h := (A.geom (B.sub h.1) (B.temp _ h.1 _ h.2)).2

theorem rank {x : X 4} {E₀ : Mat 4} {m : ℕ} {r : Fin m → ℝ}
    (hp : p ∈ B.dom) (target : Target A p W x) (sub : B.W ⊆ W)
    (ho : OrthoFrame ((A.out p).g x) E₀)
    (ht : Timelike ((A.out p).g x) dtCov (E₀.col 0))
    (hr : Function.Injective r) (hpos : ∀ i, 0 < r i)
    (hgo : ∀ i, Travels (A.out p).g B.W x E₀ (r i)) (i : Fin m) :
    let d := fun j => fderiv ℝ (fun q => B.family.readout q x E₀ (r j)) p
    ∃ v : Fin 2 → _, LinearIndependent ℝ (fun k => d i (v k)) ∧
      ∀ j, j ≠ i → ∀ k, d j (v k) = 0 := by
  intro d
  obtain ⟨beam, beam', S, hf, hb⟩ := target
  have clear y (hy : y ∈ B.W) := S.left.clear y (sub hy)
  -- Use a single observer path up to the last reading.
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image r ⟨i, Finset.mem_univ _⟩
  have mem j : r j ∈ uIcc 0 (r k) := by
    rw [uIcc_of_le (hpos k).le]
    exact ⟨(hpos j).le, hk j (Finset.mem_univ _)⟩
  obtain ⟨γ, E, h⟩ := hgo k
  have hh := keeps h (B.temp p hp) ho ht
  have path s hs := And.intro (h.mem hs) (And.intro (h.geodesic.deriv s hs) (hh s hs).2)
  have plus := time_curve (fun y hy => (clear y hy).up) (convex_uIcc ..) path
  have back := time_curve (fun y hy => (clear y hy).down) (convex_uIcc ..) path

  -- Target the i-th reading point.
  rw [← h.start] at hf hb
  have pos := hf.trans_lt (plus left_mem_uIcc (mem i) (hpos i))
  let s := beam.plus (γ (r i))
  let M a j := projectTide (E (r j)) (Shape.highL (symbol beam.plus a s (γ (r j))))
  have hit {b} (S : Signal A p W b) (hf : b.plus = beam.plus) (he : b.back = beam.back) :
      ∃ v, ∀ j, d j v = M b.amplitude j := by
    obtain ⟨q, hq⟩ := S.send s pos
    have flash y (hy : y ∈ B.W) := A.flash (B.sub hp) (B.temp p hp y hy) (hq y (sub hy))
    have quiet : Quiet B.family p thin q := fun y hy => (flash y hy).1
    refine reach d q fun j => ?_
    have ne : b.back (γ (r j)) ≠ s := by
      rw [he]
      exact ((neg_lt_neg_iff.mp (back left_mem_uIcc (mem j) (hpos j))).trans (hb.trans_lt pos)).ne
    unfold M
    rw [← hf]
    exact quiet.readout_limit hp (h.shorter (mem j)) ((flash _ (h.mem (mem j))).2 ne)

  obtain ⟨v, hv⟩ := hit S.left rfl rfl
  obtain ⟨w, hw⟩ := hit S.right S.plus S.back
  have hy := h.mem (mem i)
  obtain ⟨he, ht⟩ := hh _ (mem i)
  refine ⟨![v, w], Shape.detect he ((clear _ hy).up.time _ ht) (S.polar _ (sub hy)) (hv i) (hw i),
    fun j hj l => ?_⟩
  have hne : beam.plus (γ (r j)) ≠ s := fun e => hj (hr (plus.injOn (mem j) (mem i) e))
  have hz a : M a j = 0 := by
    have h : symbol beam.plus a s (γ (r j)) = 0 := funext fun _ => funext fun _ => ite_eq_right hne
    simp [M, h]
  fin_cases l
  · exact (hv j).trans (hz _)
  · exact (hw j).trans (hz _)

end Box

/-! ## Assembly -/

theorem Shelter.trial {C : Loc.Harm} {x : X 3}
    (h : Shelter F A C x) (hd : COn 30 F.d F.W) :
    ∃ T : Trial Λ (n+4), T.Sits F.W F.g F.d C.F ∧
      ∀ᶠ y in 𝓝 (X.cons t x), t < y 0 → y ∈ C.F '' T.W := by
  obtain ⟨W, hW, aim⟩ := h.targeting hd
  -- Collect all our germ statements in an open box D × V.
  have spatial := ((h.right.and (eventually_mem_set.mpr hW)).and
    ((h.f_tendsto.eventually (F.openW.eventually_mem h.mem)).and h.gap.null))
  have joint := ((A.eventually_ready A.zero (x := X.cons t x) rfl).and h.vacuum).and
    (h.agree.and aim)
  obtain ⟨D, V, oD, zD, oV, zV, box⟩ := mem_nhds_prod_iff'.mp
    (((A.open_dom.eventually_mem A.zero).prod_nhds spatial).and joint)
  simp only [prod_subset_iff, mem_ofPred, forall_and] at box
  obtain ⟨⟨sub, ⟨right, small⟩, maps, null⟩, ⟨ready, vac⟩, agree, target⟩ := box
  specialize right 0 zD
  specialize maps 0 zD
  let patch := V ∩ {y : X 4 | t < y 0}
  let B : Box A := ⟨D, oD, ⟨_, zD⟩, fun p hp => sub p hp _ zV, patch,
    oV.inter (isOpen_lt continuous_const (continuous_apply 0)),
    fun p hp y hy => (ready p hp y hy.1).temp⟩
  have e p (hp : p ∈ D) y (hy : y ∈ patch) := agree p hp y hy.1 (show t < y 0 from hy.2).le

  -- The trial sees only the open patch strictly above the slice.
  let T : Trial Λ (n+4) := {
    toFamily := B.family
    d := F.d ∘ C.F
    regD y hy := (hd _ (maps y hy.1)).comp y ((right y hy.1).reg.lower (F.width (by decide)))
    reg p _ _ _ := (A.out p).reg_g.contDiffAt
    high _ hp _ _ := A.high_g (B.sub hp)
    temporal := B.temp
    vacuum p hp y hy := vac p hp y hy.1 hy.2
    null p hp y hy hz := by
      change Lightlike ((A.out p).g y) _ (-((A.out p).g y).inv.mv _)
      rw [e p hp y hy hz.le, ← negative_grad]
      exact null p hp y hy.1 (show t < y 0 from hy.2).le (neg_eq_zero.mpr hz)
    rank₂ hp hy hz := B.rank hp (target _ hp _ hy.1 hy.2 hz) (fun _ hz => small _ hp _ hz.1)
  }
  have sits : T.Sits F.W F.g F.d C.F := {
    reg y hy := (right y hy.1).reg.lower (F.width (by decide))
    jac_det y hy := (right y hy.1).iso.det
    maps _ hy := maps _ hy.1
    inj := (show LeftInvOn C.Y C.F patch from fun y hy => (right y hy.1).inverse).injOn
    depth _ _ := rfl
    pull p hp y hy hz := (right y hy.1).iso.pull.trans (e p hp y hy hz).symm
    future p hp y hy hz v hv := ((right y hy.1).iso.future v).mpr
      ((e p hp y hy hz) ▸ (hv : Future ((A.out p).g y) _ _))
  }
  refine ⟨T, sits, ?_⟩
  filter_upwards [h.left, h.y_tendsto.eventually (oV.eventually_mem zV)]
    with y l hy ht using ⟨_, ⟨hy, l.strict.mpr ht⟩, l.inverse⟩

end

-- end internal

/-- Almost every point of a regular null horizon patch admits a controlled
vacuum continuation, on which tidal readings satisfy the rank condition
`Trial.rank₂`. -/
public theorem experiments {Λ : ℝ} {J : ℕ} (hJ : 200 ≤ J)
    {W : Set (X 4)} (hW : IsOpen W) {G : X 4 → Mat 4} {d : X 4 → ℝ}
    (ht : ∀ x ∈ W, Temporal (G x))
    (high : ∀ x ∈ W, HAt J G x)
    (hv : ∀ x ∈ W, d x ≤ 0 → ric G x = Λ • G x)
    (hd : COn 30 d W)
    (hn : ∀ x ∈ W, d x = 0 →
      Lightlike (G x) dtCov (-(G x).inv.mv (fun i => pd i d x))) :
    ∀ᵐ x ∂(μH[3]), x ∈ W → d x = 0 →
      ∃ (B : Trial Λ J) (φ : X 4 → X 4),
        B.Sits W G d φ ∧ x ∈ φ '' B.W := /-impl-/ by
  obtain ⟨n, rfl⟩ : ∃ n, J = n + 4 := ⟨J-4, by omega⟩
  let F : Front Λ n := ⟨W, hW, G, d, by omega, ht, high, hv,
    fun y hy => (hd y hy).of_le (by decide), hn⟩
  refine Front.coverage (F := F) fun _ C _ h => ?_
  obtain ⟨T, sits, he⟩ := h.trial hd
  exact he.mono fun _ hy ht => ⟨T, C.F, sits, hy ht⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control
