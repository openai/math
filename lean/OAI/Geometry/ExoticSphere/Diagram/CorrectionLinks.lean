import OAI.Geometry.ExoticSphere.Diagram.RegionEmbedding
import OAI.Geometry.Skein.ColoredLinks
import OAI.Geometry.Skein.FramedCurve.ProductHeight

/-!
Pairs of complex-valued functions encode the framing and meridian data of a correction link.
First-order constraints permit local pairs to be glued.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc Skein.TangleCategory

variable {M : OpenManifold 3} {o : Orientation.Field M}

abbrev CubeEmbedding (o : Orientation.Field M) := RegionEmbedding spaceOrientation cube.block o

/-- Local change in such a chart. -/
structure LocalSwitch (p : CubeEmbedding o) (m n : ColoredLink M) : Prop where
  blue_eq : m.blue = n.blue
  outside : m.red =ᶠ[𝓝ˢ (p.f '' cube.center)ᶜ] n.red

/-- Red support near this box is planar. Near the box boundary, axial ends at the given
y-coordinates. Frames unrestricted. -/
structure PlanarRedSupport (p : CubeEmbedding o) (m : ColoredLink M) (l r : Set ℝ) : Prop where
  plane : ∀ᶠ x : Solid in 𝓝ˢ cube.block, p.f x ∈ Skein.TangleCategory.support m.red → x.2 = 0
  ends : ∀ᶠ x : Solid in 𝓝ˢ (cube.block \ cube.center), p.f x ∈ Skein.TangleCategory.support m.red ↔
    x.1.2 ∈ (if x.1.1 < 0 then l else r) ∧ x.2 = 0

def PlanarRed (o : Orientation.Field M) (m n : ColoredLink M) : Prop :=
  ∃ p : CubeEmbedding o, LocalSwitch p m n ∧ Disjoint p.area (Skein.TangleCategory.support m.blue) ∧
    ∃ l r : Set ℝ, l.Finite ∧ r.Finite ∧ l ⊆ sides.op ∧ r ⊆ sides.op ∧
      PlanarRedSupport p m l r ∧ PlanarRedSupport p n l r

/-- Shape of projected red strand in switch (against blue x-axis). -/
structure TransverseGraph (f : ℝ → ℝ) : Prop where
  smoothAt : ∀ x, SmoothAt R R f x
  left : ∀ᶠ x in 𝓝 (-1 : ℝ), f x = -1/2
  right : ∀ᶠ x in 𝓝 (1 : ℝ), f x = 1/2
  inner : MapsTo f sides.cl sides.op
  zero (x) : f x = 0 ↔ x = 0
  deriv : 0 < deriv f 0

/-- Height of red strand. -/
structure RedHeight (p : CubeEmbedding o) (m : ColoredLink M) (f z : ℝ → ℝ) : Prop where
  smoothAt : ∀ x, SmoothAt R R z x
  left : ∀ᶠ x in 𝓝 (-1 : ℝ), z x = 0
  right : ∀ᶠ x in 𝓝 (1 : ℝ), z x = 0
  inner : MapsTo z sides.cl sides.op
  shape : ∀ᶠ x : Solid in 𝓝ˢ cube.block, p.f x ∈ Skein.TangleCategory.support m.red ↔
    x.1.2 = f x.1.1 ∧ x.2 = z x.1.1

/-- Blue-red crossing change. -/
def Switch (o : Orientation.Field M) (m n : ColoredLink M) : Prop :=
  ∃ p : CubeEmbedding o, LocalSwitch p m n ∧
    (∀ᶠ x : Solid in 𝓝ˢ cube.block, p.f x ∈ Skein.TangleCategory.support m.blue ↔ x.1.2 = 0 ∧ x.2 = 0) ∧
    ∃ f z w : ℝ → ℝ, TransverseGraph f ∧ RedHeight p m f z ∧ RedHeight p n f w ∧ z 0 * w 0 < 0

inductive RedMove (o : Orientation.Field M) : ColoredLink M → ColoredLink M → Prop where
  | run {m n} : (∃ t : ℝ → ColoredLink M, t 0 = m ∧ t 1 = n ∧ ColoredLink.SmoothFamily t ∧
      ∀ i ∈ seg, (t i).blue = m.blue) → RedMove o m n
  | reframe {m n : ColoredLink M} : m.blue = n.blue → SameOrientation m.red n.red → RedMove o m n
  | planar {m n} : PlanarRed o m n → RedMove o m n
  | switch {m n} : Switch o m n → RedMove o m n

abbrev RedConnected (o : Orientation.Field M) := Relation.EqvGen (RedMove o)

structure ChargeRealization : Prop where

  /-- Realization of any charge. -/
  evade {M : OpenManifold 3} [T2Space M.X] [SecondCountableTopology M.X]
    {L : Line M.X} {u} (rep : IsLineClass L u)
    {K : Set M.X} (compact : IsCompact K) {g} (triv : L.SectionOn g K)
    {t : Set (Set M.X)} (fin : t.Finite) (thin : ∀ s ∈ t, CompactCurve M s) :
    ∃ w, CompactFraming M w ∧ cohomologyClass M w = u ∧
      Disjoint (Skein.TangleCategory.support w) K ∧ ∀ s ∈ t, Disjoint (Skein.TangleCategory.support w) s

structure RedCorrectionInvariant : Prop extends ChargeRealization where

  red {M : OpenManifold 3} [T2Space M.X] [SecondCountableTopology M.X] (o : Orientation.Field M)
    {m n : ColoredLink M} (blue : m.blue = n.blue)
    (charge : cohomologyClass M m.red = cohomologyClass M n.red) :
    RedConnected o m n

variable [T2Space M.X] [SecondCountableTopology M.X]

lemma ChargeRealization.exists_disjoint_representative (C : ChargeRealization) (u : Hc M.X 2)
    {t : Set (Set M.X)} (fin : t.Finite) (thin : ∀ s ∈ t, CompactCurve M s) :
    ∃ w, CompactFraming M w ∧ cohomologyClass M w = u ∧ ∀ s ∈ t, Disjoint (Skein.TangleCategory.support w) s := by
  obtain ⟨L, h, k, rfl⟩ := lineClass_surj u
  have o : L.SectionOn 1 ∅ := fun _ m => m.elim
  obtain ⟨w, a, b, _, d⟩ := C.evade (lineClass_spec L h k) isCompact_empty o fin thin
  exact ⟨w, a, b, d⟩

lemma ChargeRealization.allClasses (C : ChargeRealization) (u : Hc M.X 2) :
    ∃ w, CompactFraming M w ∧ cohomologyClass M w = u :=
  let ⟨w, a, b, _⟩ := C.exists_disjoint_representative u finite_empty (fun _ m => m.elim)
  ⟨w, a, b⟩

end Diagram

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

namespace ComplexFrame
open Skein Skein.TangleCategory OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Skein.SeparatingCut.Phases (unitDirection inPlane)

abbrev C := OpenManifold.self ℂ Complex.finrank_real_complex

variable {n : ℕ} {M : OpenManifold n} {x : M.X} {f g : M.X → ℂ}

abbrev jet (M : OpenManifold n) (f : M.X → ℂ) (x : M.X) : ModelSpace M →L[ℝ] ℂ := derivAt M C f x

lemma smoothAt_mul (hf : SmoothAt M C f x) (hg : SmoothAt M C g x) :
    SmoothAt M C (fun y => f y * g y) x :=
  (hf.prodVec hg).post _ (contDiff_fst.mul contDiff_snd) _

lemma smoothAt_inv (hg : SmoothAt M C g x) (ne : g x ≠ 0) :
    SmoothAt M C (fun y => ((g y)⁻¹ : ℂ)) x :=
  hg.comp_smoothMap ((smoothAt_self_iff ..).mpr
    (eventually_of_mem (isOpen_ne.mem_nhds ne) fun _ hn => contDiffAt_inv ℝ hn))

lemma jet_mul (hf : SmoothAt M C f x) (hg : SmoothAt M C g x) :
    jet M (fun y => f y * g y) x = f x • jet M g x + g x • jet M f x :=
  (HasMFDerivAt.mul (F' := ℂ) hf.diff.hasMFDerivAt hg.diff.hasMFDerivAt).mfderiv

def argument (z : ℂ) := unitDirection (inPlane.symm z)

lemma argument_coe {z} (ne : z ≠ 0) : (argument z : ℂ) = ‖z‖⁻¹ • z := by
  rw [argument, SeparatingCut.Phases.coe_unitDirection (by simpa), inPlane.apply_symm_apply,
      inPlane.symm.norm_map]

lemma argument_circle (z : Circle) : argument z = z :=
  Circle.ext (by rw [argument_coe (Circle.coe_ne_zero _)]; simp)

lemma argument_zero : argument 0 = 1 := by simp [argument]

lemma argument_mul {z w} (a : z ≠ 0) (b : w ≠ 0) :
    argument (z*w) = argument z * argument w := by
  apply Circle.ext
  rw [Circle.coe_mul, argument_coe a, argument_coe b, argument_coe (mul_ne_zero a b), norm_mul]
  simp; ring

lemma argument_cont {z} (ne : z ≠ 0) : ContinuousAt argument z :=
  (SeparatingCut.Phases.contAt_unitDirection (show inPlane.symm z ≠ 0 by simpa)).comp
    inPlane.symm.continuous.continuousAt

lemma argument_plane (v : Skein.Euclidean 2) : argument (inPlane v) = unitDirection v := by
  rw [argument, inPlane.symm_apply_apply]

def positiveProjection (z : ℂ) (q : Circle) := 0 < (z / (q : ℂ)).re

lemma positiveProjection_ne {z q} (h : positiveProjection z q) : z ≠ 0 := by
  rintro rfl; simp [positiveProjection] at h

lemma positiveProjection_argument {z q} (ne : z ≠ 0) :
    positiveProjection z q ↔ 0 < ((argument z / q : Circle) : ℂ).re := by
  rw [Circle.coe_div, argument_coe ne]
  rw [smul_div_assoc, Complex.smul_re, smul_eq_mul]
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr ne))).symm

lemma positiveProjection_mix {z w q} (a : positiveProjection z q) (b : positiveProjection w q) {r}
    (h : r ∈ seg) :
    positiveProjection ((1-r) • z + r • w) q := by
  rw [positiveProjection, add_div, smul_div_assoc, smul_div_assoc, Complex.add_re, Complex.smul_re,
      Complex.smul_re]
  exact convex_Ioi (0 : ℝ) a b (sub_nonneg.mpr h.2) h.1 (sub_add_cancel ..)

abbrev encode (T : ModelSpace M →L[ℝ] ℂ) : ModelSpace M →L[ℝ] Skein.Euclidean 2 :=
  inPlane.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp T

def phaseFrame (M : OpenManifold n) (f g : M.X → ℂ) : Frame M :=
  open Classical in
  fun x => if f x = 0 then encode ((g x)⁻¹ • jet M f x) else 0

def phaseSection {X : Type} (f g : X → ℂ) (x : X) : Circle :=
  open Classical in
  if f x = 0 then argument (g x) else argument (f x)

structure RegularAt (M : OpenManifold n) (f : M.X → ℂ) (x : M.X) : Prop where
  smoothAt : SmoothAt M C f x
  surj : f x = 0 → Surjective (jet M f x)

lemma RegularAt.near (h : RegularAt M f x) : ∀ᶠ y in 𝓝 x, RegularAt M f y := by
  by_cases e : f x = 0
  · filter_upwards [h.smoothAt.near, h.smoothAt.surjective_near (h.surj e)] with _ a b using ⟨a,
        fun _ => b⟩
  · filter_upwards [h.smoothAt.near, h.smoothAt.continuous.eventually (isOpen_ne.mem_nhds e)]
      with y a b using ⟨a, fun q => (b q).elim⟩

structure TransversePair (M : OpenManifold n) (f g : M.X → ℂ) (x : M.X) :
    Prop extends RegularAt M f x where
  hsmooth' : SmoothAt M C g x
  no_common_zero : f x = 0 → g x ≠ 0

namespace TransversePair

lemma near (h : TransversePair M f g x) : ∀ᶠ y in 𝓝 x, TransversePair M f g y := by
  by_cases e : f x = 0
  · filter_upwards [h.toRegularAt.near, h.hsmooth'.near, h.hsmooth'.continuous.eventually
        (isOpen_ne.mem_nhds (h.no_common_zero e))]
      with y a b c using ⟨a, b, fun _ => c⟩
  · filter_upwards [h.toRegularAt.near, h.hsmooth'.near, h.smoothAt.continuous.eventually
        (isOpen_ne.mem_nhds e)]
      with y a b c using ⟨a, b, fun q => (c q).elim⟩

lemma phaseFrame_jet (_h : TransversePair M f g x) (e : f x = 0) (v) :
    inPlane (phaseFrame M f g x v) = (g x)⁻¹ * jet M f x v := by
  rw [phaseFrame, ite_eq_left e]
  exact inPlane.apply_symm_apply _

lemma phaseFrame_surj (h : TransversePair M f g x) (e : f x = 0) :
    Surjective (phaseFrame M f g x) := by
  intro y
  obtain ⟨v, k⟩ := h.surj e (g x * inPlane y)
  exact ⟨v, inPlane.injective
      (by rw [h.phaseFrame_jet e, k, inv_mul_cancel_left₀ (h.no_common_zero e)])⟩

lemma test (h : TransversePair M f g x) :
    x ∈ TangleCategory.support (phaseFrame M f g) ↔ f x = 0 := by
  refine ⟨fun m => by_contra fun e => m (by rw [phaseFrame, ite_eq_right e]), fun e => ?_⟩
  obtain ⟨p, p0⟩ := exists_ne (0 : Skein.Euclidean 2)
  obtain ⟨v, rfl⟩ := h.phaseFrame_surj e p
  exact fun z => p0 (by rw [z]; rfl)

def normal (f g : M.X → ℂ) : M.X → Skein.Euclidean 2 :=
  fun y => inPlane.symm ((g y)⁻¹ * f y)

lemma smoothAt_normal (h : TransversePair M f g x) (ne : g x ≠ 0) :
    SmoothAt M (TangleCategory.Euclidean 2) (normal f g) x :=
  (smoothAt_mul (smoothAt_inv h.hsmooth' ne) h.smoothAt).post _
    inPlane.symm.toContinuousLinearEquiv.contDiff _

lemma normal_zero (h : TransversePair M f g x) (ne : g x ≠ 0) :
    normal f g x = 0 ↔ x ∈ TangleCategory.support (phaseFrame M f g) := by
  simp [h.test, normal, ne]

lemma normal_jet (h : TransversePair M f g x) (e : f x = 0) :
    derivAt M (TangleCategory.Euclidean 2) (normal f g) x = phaseFrame M f g x := by
  have k := smoothAt_inv h.hsmooth' (h.no_common_zero e)
  have m := jet_mul k h.smoothAt
  erw [e, zero_smul ℂ (A := ModelSpace M →L[ℝ] ℂ), add_zero] at m
  exact ((smoothAt_mul k h.smoothAt).d_post
    inPlane.symm.toContinuousLinearEquiv.toContinuousLinearMap (TangleCategory.Euclidean 2).atlas.dim).trans
    (by rw [phaseFrame, ite_eq_left e]; exact congrArg (encode (M := M)) m)

lemma regularFrame (h : TransversePair M f g x) : RegularFrameAt M (phaseFrame M f g) x := by
  by_cases e : f x = 0
  · refine ⟨_, h.smoothAt_normal (h.no_common_zero e), ?_⟩
    filter_upwards [h.near, h.hsmooth'.continuous.eventually (isOpen_ne.mem_nhds
          (h.no_common_zero e))]
      with y k ne using ⟨k.normal_zero ne, fun m =>
        ⟨k.phaseFrame_surj (k.test.mp m), k.normal_jet (k.test.mp m)⟩⟩
  apply regularFrameAt_zero.congr
  filter_upwards [h.smoothAt.continuous.eventually (isOpen_ne.mem_nhds e)] with y ne
  rw [phaseFrame, ite_eq_right ne]; rfl

lemma phaseSection_div_normal (ne : g x ≠ 0) :
    phaseSection f g x / unitDirection (normal f g x) = argument (g x) := by
  rw [div_eq_iff_eq_mul, phaseSection]
  split
  · rename_i e; simp [normal, e]
  · rename_i e
    change _ = argument (g x) * argument ((g x)⁻¹ * f x)
    rw [← argument_mul ne (mul_ne_zero (inv_ne_zero ne) e), mul_inv_cancel_left₀ ne]

lemma sectionAt (h : TransversePair M f g x) :
    (phaseLine M (phaseFrame M f g)).SectionAt (phaseSection f g) x := by
  by_cases e : f x = 0
  · have ne := h.no_common_zero e
    have gne := h.hsmooth'.continuous.eventually (isOpen_ne.mem_nhds ne)
    have t := h.regularFrame.phase (h.test.mpr e)
      ⟨(h.smoothAt_normal ne).cOneAt,
        (h.near.and gne).mono fun _ ⟨k, n⟩ => (k.normal_zero n).mpr,
        h.normal_jet e⟩
    apply t.sectionWithinAt_iff_ratio.mpr
    rw [continuousWithinAt_univ]
    refine ((argument_cont ne).comp h.hsmooth'.continuous).congr ?_
    exact gne.mono fun _ n => (phaseSection_div_normal n).symm
  refine (phaseLine_off (h.test.not.mpr e)).sectionWithinAt_iff_ratio.mpr ?_
  rw [div_one, continuousWithinAt_univ]
  exact ((argument_cont e).comp h.smoothAt.continuous).congr
    ((h.smoothAt.continuous.eventually (isOpen_ne.mem_nhds e)).mono fun _ n => (ite_eq_right n).symm)

end TransversePair

structure RealizesFrameAt (M : OpenManifold n) (w : Frame M) (q : M.X → Circle)
    (f g : M.X → ℂ) (x : M.X) : Prop where
  smoothAt : SmoothAt M C f x
  hsmooth' : SmoothAt M C g x
  off : x ∉ TangleCategory.support w → positiveProjection (f x) (q x)
  hit : x ∈ TangleCategory.support w → f x = 0
  positive_on_support : x ∈ TangleCategory.support w → positiveProjection (g x) (q x)
  slope : x ∈ TangleCategory.support w → ∀ v, jet M f x v = g x * inPlane (w x v)

namespace RealizesFrameAt

variable {w : Frame M} {q : M.X → Circle}

lemma test (h : RealizesFrameAt M w q f g x) : x ∈ TangleCategory.support w ↔ f x = 0 :=
  ⟨h.hit, fun e => by_contra fun off => positiveProjection_ne (h.off off) e⟩

lemma nonzero (h : RealizesFrameAt M w q f g x) (e : f x = 0) : g x ≠ 0 :=
  positiveProjection_ne (h.positive_on_support (h.test.mpr e))

lemma transversePair (h : RealizesFrameAt M w q f g x) (nice : RegularFrameAt M w x) :
    TransversePair M f g x := by
  refine ⟨⟨h.smoothAt, ?_⟩, h.hsmooth', h.nonzero⟩
  intro e z
  have m := h.test.mpr e
  obtain ⟨v, hv⟩ := nice.surjective m (inPlane.symm ((g x)⁻¹ * z))
  exact ⟨v, by rw [h.slope m, hv, inPlane.apply_symm_apply, mul_inv_cancel_left₀ (h.nonzero e)]⟩

lemma phaseFrame_eq (h : RealizesFrameAt M w q f g x) : phaseFrame M f g x = w x := by
  rw [phaseFrame]
  split
  · rename_i e
    refine ContinuousLinearMap.ext (fun v => inPlane.injective ?_)
    exact (inPlane.apply_symm_apply ((g x)⁻¹ * jet M f x v)).trans
      (by rw [h.slope (h.test.mpr e), inv_mul_cancel_left₀ (h.nonzero e)])
  · rename_i e; exact (zero_of_off (h.test.not.mpr e)).symm

lemma phaseSection_ratio_re_pos (h : RealizesFrameAt M w q f g x) :
    0 < ((phaseSection f g x / q x : Circle) : ℂ).re := by
  rw [phaseSection]
  split
  · rename_i e
    exact (positiveProjection_argument (h.nonzero e)).mp (h.positive_on_support (h.test.mpr e))
  · rename_i e
    exact (positiveProjection_argument e).mp (h.off (h.test.not.mpr e))

lemma around (nice : RegularFrameAt M w x) (hq : (phaseLine M w).SectionAt q x) :
    ∃ f g, ∀ᶠ y in 𝓝 x, RealizesFrameAt M w q f g y := by
  obtain ⟨F, hF, cut⟩ := nice
  have normal : (phaseLine M w).SectionAt (unitDirection ∘ F) x := by
    by_cases m : x ∈ TangleCategory.support w
    · exact RegularFrameAt.phase ⟨F, hF, cut⟩ m
        ⟨hF.cOneAt, cut.mono (fun _ h => h.1.mpr), (cut.self_of_nhds.2 m).2⟩
    apply (phaseLine_off m).sectionWithinAt_iff_ratio.mpr
    rw [div_one, continuousWithinAt_univ]
    exact (SeparatingCut.Phases.contAt_unitDirection (cut.self_of_nhds.1.not.mpr m)).comp
      hF.continuous
  let c := q x / unitDirection (F x)
  have ev : ∀ᶠ y in 𝓝 x, 0 < ((c * unitDirection (F y) / q y : Circle) : ℂ).re := by
    have ct : ContinuousAt (fun y => c * unitDirection (F y) / q y) x := by
      simp_rw [mul_div_assoc]
      exact continuousAt_const.mul (normal.continuousAt hq)
    have cr : Continuous (fun z : Circle => (z:ℂ).re) := by fun_prop
    exact (cr.continuousAt.comp ct).eventually (isOpen_Ioi.mem_nhds (by simp [c]))
  refine ⟨fun y => c * inPlane (F y), fun _ => (c : ℂ), ?_⟩

  filter_upwards [ev, hF.near, cut] with y e k hy
  let L : Skein.Euclidean 2 →L[ℝ] ℂ :=
    (c : ℂ) • inPlane.toContinuousLinearEquiv.toContinuousLinearMap
  have cn := Circle.coe_ne_zero c
  refine ⟨k.post L L.contDiff _, smoothAt_const (B := C) _, ?_, ?_, ?_, ?_⟩
  · intro m
    have z : inPlane (F y) ≠ 0 := (map_ne_zero_iff _ inPlane.injective).mpr (hy.1.not.mpr m)
    apply (positiveProjection_argument (mul_ne_zero cn z)).mpr
    rw [argument_mul cn z, argument_circle, argument_plane]; exact e
  · intro m
    rw [hy.1.mpr m, map_zero, mul_zero]
  · intro m
    rw [hy.1.mpr m, SeparatingCut.Phases.unitDirection_zero, mul_one] at e
    exact (positiveProjection_argument cn).mpr (by rw [argument_circle]; exact e)
  · intro m v
    have d := k.d_post L C.atlas.dim
    erw [(hy.2 m).2] at d
    exact DFunLike.congr_fun d v

lemma congr (h : RealizesFrameAt M w q f g x) {f' g'}
    (e : f =ᶠ[𝓝 x] f') (d : g =ᶠ[𝓝 x] g') : RealizesFrameAt M w q f' g' x := by
  refine ⟨h.smoothAt.congr e, h.hsmooth'.congr d,
    e.eq_of_nhds ▸ h.off, e.eq_of_nhds ▸ h.hit, d.eq_of_nhds ▸ h.positive_on_support, ?_⟩
  intro m v
  rw [jet, ← d_congr e, ← d.eq_of_nhds]
  exact h.slope m v

private lemma jet_scale (hf : SmoothAt M C f x) (z : f x = 0) {r : M.X → ℝ}
    (hr : SmoothAt M R r x) (v) :
    jet M (fun y => r y • f y) x v = r x • jet M f x v := by
  have d := DFunLike.congr_fun (hr.d_smul hf) v
  refine d.trans ?_
  change r x • jet M f x v + ((show ℝ from derivAt M R r x v)) • f x = _
  rw [z, smul_zero, add_zero]

lemma mix (h : RealizesFrameAt M w q f g x) {f' g'} (h' : RealizesFrameAt M w q f' g' x)
    {r : M.X → ℝ} (hr : SmoothAt M R r x) (hx : r x ∈ seg) :
    RealizesFrameAt M w q (fun y => (1-r y) • f y + r y • f' y)
      (fun y => (1-r y) • g y + r y • g' y) x := by
  have s := (smoothAt_const (B := R) (1 : ℝ)).sub hr
  refine ⟨(s.smul h.smoothAt).add (hr.smul h'.smoothAt),
    (s.smul h.hsmooth').add (hr.smul h'.hsmooth'),
    (fun m => positiveProjection_mix (h.off m) (h'.off m) hx),
    (fun m => by simp [h.hit m, h'.hit m]),
    (fun m => positiveProjection_mix (h.positive_on_support m) (h'.positive_on_support m) hx), ?_⟩
  intro m v
  refine (DFunLike.congr_fun ((s.smul h.smoothAt).d_add (hr.smul h'.smoothAt)) v).trans ?_
  refine (congrArg₂ (· + ·) (jet_scale h.smoothAt (h.hit m) s v)
    (jet_scale h'.smoothAt (h'.hit m) hr v)).trans ?_
  rw [h.slope m, h'.slope m, add_mul, smul_mul_assoc, smul_mul_assoc]

lemma extend [T2Space M.X] [SecondCountableTopology M.X] {K U : Set M.X}
    (compact : IsCompact K) (openU : IsOpen U) (sub : K ⊆ U)
    (nice : ∀ x ∈ K, RegularFrameAt M w x) (hq : ∀ x ∈ K, (phaseLine M w).SectionAt q x) :
    ∀ f g, ∃ f' g', EqOn f' f Uᶜ ∧ EqOn g' g Uᶜ ∧
      (∀ x, RealizesFrameAt M w q f g x → RealizesFrameAt M w q f' g' x) ∧
      ∀ᶠ x in 𝓝ˢ K, RealizesFrameAt M w q f' g' x := by
  refine compact.induction_on ?_ ?_ ?_ ?_
  · exact fun f g => ⟨f, g, eqOn_refl .., eqOn_refl .., fun _ => id, by simp⟩
  · intro _ _ le h f g
    obtain ⟨_, _, a, b, c, d⟩ := h f g
    exact ⟨_, _, a, b, c, d.filter_mono (nhdsSet_mono le)⟩
  · intro _ _ h k f g
    obtain ⟨_, _, a, b, c, d⟩ := h f g
    rename_i A B p q'
    obtain ⟨_, _, a', b', c', d'⟩ := k p q'
    refine ⟨_, _, a'.trans a, b'.trans b, fun x m => c' _ (c _ m), ?_⟩
    rw [nhdsSet_union, eventually_sup]
    exact ⟨d.mono c', d'⟩

  intro x m
  obtain ⟨p, t, h⟩ := around (nice x m) (hq x m)
  obtain ⟨V, a, o, xv⟩ := eventually_nhds_iff.mp (h.and (openU.eventually_mem (sub m)))
  obtain ⟨r, hr, b, h0, h1⟩ := bump M o.isClosed_compl (isClosed_singleton (x := x))
    (disjoint_left.mpr fun _ hv e => hv ((show _ = x from e) ▸ xv))
  rw [nhdsSet_singleton] at h1
  obtain ⟨W, c, ow, xw⟩ := eventually_nhds_iff.mp (h.and h1)
  refine ⟨W, nhdsWithin_le_nhds (ow.mem_nhds xw), ?_⟩
  let F (f p : M.X → ℂ) := fun y => (1-r y) • f y + r y • p y
  have off (f p) (y) (n : y ∉ V) : f =ᶠ[𝓝 y] F f p := by
    filter_upwards [h0.filter_mono (nhds_le_nhdsSet n)] with z e
    change r z = 0 at e
    simp [F, e]
  have eq (f p) : EqOn (F f p) f Uᶜ := fun _ n =>
    (off _ _ _ (fun m => n (a _ m).2)).symm.eq_of_nhds
  have center (f p) (y) (m : y ∈ W) : p =ᶠ[𝓝 y] F f p := by
    filter_upwards [ow.eventually_mem m] with z l
    simp [F, show r z = 1 from (c _ l).2]

  intro f g
  refine ⟨F f p, F g t, eq .., eq .., ?_, ?_⟩
  · intro y h
    by_cases d : y ∈ V
    · exact h.mix (a y d).1 (hr y) (b y)
    exact h.congr (off _ _ _ d) (off _ _ _ d)
  · exact eventually_nhdsSet_iff_forall.mpr (fun _ m =>
      (ow.eventually_mem m).mono fun _ n =>
        (c _ n).1.congr (center _ _ _ n) (center _ _ _ n))

variable [T2Space M.X] [SecondCountableTopology M.X]

theorem compact {K : Set M.X} (hK : IsCompact K)
    (nice : ∀ x ∈ K, RegularFrameAt M w x) (hq : ∀ x ∈ K, (phaseLine M w).SectionAt q x) :
    ∃ f g, ∀ᶠ x in 𝓝ˢ K, RealizesFrameAt M w q f g x := by
  obtain ⟨_, _, _, _, _, h⟩ := extend hK isOpen_univ (subset_univ _) nice hq 1 1
  exact ⟨_, _, h⟩

theorem global (k : CompactFraming M w) (zero : cohomologyClass M w = 0) :
    ∃ f g, (∀ x, TransversePair M f g x) ∧ phaseFrame M f g = w ∧ f =ᶠ[cocompact M.X] 1 := by
  have := locallyCompact M
  obtain ⟨q, hq, t⟩ := k.pic.eq_zero.mp zero
  obtain ⟨K, hK, a⟩ := mem_cocompact.mp (t.and
    (eventually_mem_set.mpr k.compact.compl_mem_cocompact))
  obtain ⟨L, hL, sub, _⟩ := exists_compact_between hK isOpen_univ (subset_univ _)
  obtain ⟨f, g, off, _, pres, h⟩ := extend hK isOpen_interior sub
    (fun _ _ => k.frameRegularity _) (fun _ _ => hq _) 1 1
  have all (x) : RealizesFrameAt M w q f g x := by
    by_cases m : x ∈ K
    · exact (h.filter_mono (nhds_le_nhdsSet m)).self_of_nhds
    have e : q x = 1 := (a m).1
    have n : x ∉ TangleCategory.support w := (a m).2
    exact pres x ⟨smoothAt_const (B := C) _, smoothAt_const (B := C) _,
      (by simp [positiveProjection,e]), fun z => (n z).elim,fun z => (n z).elim,fun z => (n z).elim⟩
  exact ⟨_, _, fun x => (all x).transversePair (k.frameRegularity x),
      funext (fun x => (all x).phaseFrame_eq),
    eventually_of_mem hL.compl_mem_cocompact (fun _ m => off (fun d => m (interior_subset d)))⟩

end RealizesFrameAt

end ComplexFrame
end Diagram

end

end OAI.Geometry.ExoticSphere
