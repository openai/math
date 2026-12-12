import OAI.Geometry.ExoticSphere.Charge.PhasedTangles
import OAI.Geometry.ExoticSphere.VertexCharge.ProductFraming

/-!
A gauge on the seam computes the winding class of the lower half-band and its transport to the
torus.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.PhasedTangles

open Manifold.Gluing
open Set Function Filter _root_.Topology
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X]

def upperHalfPhase (u : X → Circle) (z : X × Band) :=
  if 0 ≤ z.2.val then u z.1 else 1

lemma realizes_upperHalfPhase {a : Hc X 1} {u} (s : IsPhase u a) :
    IsLineClass (Line.of (upperHalfPhase u)) (VertexCharge.bandSuspension (by decide) a) := by
  rw [VertexCharge.bandSuspension, AddEquiv.trans_apply, tr_eq_pull]
  have e : upperHalfPhase u = step u ∘ (VertexCharge.bandProdHomeomorph X).symm := by
    ext1 z
    dsimp only [upperHalfPhase, comp_apply, step]
    have f : (VertexCharge.bandOrderIso 0).val = 0 := by
      rw [show VertexCharge.bandOrderIso 0 = VertexCharge.bandHomeomorph 0 from rfl,
          VertexCharge.bandHomeomorph_val]
      simp [angle]
    have iff : 0 ≤ z.2.val ↔ 0 ≤ VertexCharge.bandOrderIso.symm z.2 :=
      by rw [OrderIso.le_symm_apply,show VertexCharge.bandOrderIso 0 = 0 from Subtype.ext f]; rfl
    simp only [iff]
    rfl
  rw [e, ← Line.pull_of (VertexCharge.bandProdHomeomorph X).symm.continuous]
  exact s.step_lineClass.pull _

theorem windingClass {a : Hc X 1} {b : Hc (X × Band) 2} {m : X × Band → Circle}
    (s : IsPhase (fun x => m (x, 0)) a) (h : m =ᶠ[cocompact _] 1)
    {L} (p : IsLineClass L b)
    (lo : L.SectionOn m {z | z.2.val ≤ 0})
    (hi : L.EqOn 1 {z | 0 ≤ z.2.val}) :
    b = VertexCharge.bandSuspension (by decide) a := by
  let u := fun x => m (x, 0)
  let v : X × Band → Circle := fun z => if 0 ≤ z.2.val then u z.1 else m z
  have g : L.IsSection v := by
    rw [← Line.on_univ, show univ = {z : X × Band | z.2.val ≤ 0} ∪ {z | 0 ≤ z.2.val} from
      (eq_univ_of_forall (fun z : X × Band => le_total z.2.val 0)).symm]
    have c : Continuous (fun z : X × Band => z.2.val) := by fun_prop
    refine Line.SectionOn.union (lo.congr ?_) (.matched ?_ hi.symm) (isClosed_le c continuous_const)
      (isClosed_le continuous_const c)
    · intro z hz
      unfold v
      split_ifs with k
      · exact congrArg m (Prod.ext rfl (Subtype.ext (le_antisymm k hz)))
      rfl
    · rw [Line.on_one]
      exact (s.continuous.comp continuous_fst).continuousOn.congr (fun _ hz => ite_eq_left hz)
  apply sub_eq_zero.mp
  refine (p.div (realizes_upperHalfPhase s)).eq_zero.mpr ⟨_, g.div (Line.has_of _), ?_⟩

  filter_upwards [h] with z hz
  apply div_eq_one.mpr
  simp only [v, upperHalfPhase, u, hz, Pi.one_apply]

end Charge.PhasedTangles

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.PhasedTangles

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Decomposition Skein.FramedFamily Skein Skein.TangleCategory Skein.FramedCurve
  OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Skein.TorusSlopes
open scoped VertexCharge.CohomologyCharts

open Skein.EnhancedSewing Manifold.TorusGluing Collar

abbrev Torus := Circle × Circle

abbrev torusSlab := thickenedTorus.withoutBoundary

def windingEquiv : Hc PhasedTangles.Torus 1 ≃+ (ℤ × ℤ) :=
  (VertexCharge.bandSuspension (by decide)).trans VertexCharge.torusBandChargeClass

def HasWinding (u : PhasedTangles.Torus → Circle) (p : ℤ × ℤ) := IsPhase u (windingEquiv.symm p)

namespace HasWinding

lemma add {u v : PhasedTangles.Torus → Circle} {p q} (h : HasWinding u p) (k : HasWinding v q) :
    HasWinding (u*v) (p+q) := by
  rw [HasWinding, map_add]
  exact IsPhase.mul h k

lemma exists_of_continuous {u : PhasedTangles.Torus → Circle} (h : Continuous u) :
    ∃ p, HasWinding u p := by
  have tail : u =ᶠ[cocompact PhasedTangles.Torus] 1 := by simp [Filter.EventuallyEq]
  exact ⟨windingEquiv (phase u h tail), by
    rw [HasWinding, windingEquiv.symm_apply_apply]
    exact phase_spec ..⟩

end HasWinding

structure FramedLabel extends FramedSlope where
  frame : Frame thickenedTorus.toOpenManifold
  tidy : CompactFraming _ frame
  fits : toFramedSlope.link.CompatibleFrame frame

namespace FramedLabel

variable (n : FramedLabel)

lemma snd_eq_height {x} (h : x ∈ TangleCategory.support n.frame) : x.2 = n.height :=
  n.toFramedSlope.snd (n.fits.supp ▸ h)

lemma apart (m : FramedLabel) (h : n.height ≠ m.height) :
    Disjoint (TangleCategory.support n.frame) (TangleCategory.support m.frame) :=
  Set.disjoint_left.mpr fun _ a b => h ((n.snd_eq_height a).symm.trans (m.snd_eq_height b))

def transport (e : Manifold.Collars.OrientedEmbedding thickenedTorus thickenedTorus)
    (a : FramedSlope) (h : n.toFramedSlope.link.place e = a.link) :
    FramedLabel where
  toFramedSlope := a
  frame := pushFrame e n.frame
  tidy := n.tidy.pushesFrame e
  fits := h ▸ n.fits.place e

def twist (t : TorusMatrix) : FramedLabel :=
  n.transport (turn t) (n.toFramedSlope.twisted t) (n.toFramedSlope.turn_link t)

def windingClass := VertexCharge.torusBandChargeClass (cohomologyClass _ n.frame)

end FramedLabel

def PrimitiveRealization (S : PhasedCategories) : Prop :=
  ∀ p : ℤ × ℤ, Primitive p →
    ∃ (x : PhasedTangles.PhasedTangle torusSlab) (l u : FramedLabel),
      Retracts S EnhancedSewing.emptyTangle x ∧
      l.height.val = -1/2 ∧ u.height.val = 1/2 ∧
      x.frame = l.frame + u.frame ∧
      HasWinding (fun a => x.phase (a, 0)) p

lemma hasWinding_nibs (x : PhasedTangles.PhasedTangle torusSlab) (l u : FramedLabel)
    (hl : l.height.val < 0) (hu : 0 < u.height.val)
    (h : x.frame = l.frame + u.frame) :
    HasWinding (fun a => x.phase (a, 0)) l.windingClass := by
  have noL (z : VertexCharge.TorusBand) (hz : 0 ≤ z.2.val) : z ∉ TangleCategory.support l.frame :=
    fun e => (not_le.mpr hl) ((l.snd_eq_height e) ▸ hz)
  have noU (z : VertexCharge.TorusBand) (hz : z.2.val ≤ 0) : z ∉ TangleCategory.support u.frame :=
    fun e => (not_le.mpr hu) ((u.snd_eq_height e) ▸ hz)
  have d := l.apart u (fun e => not_le.mpr hu (e ▸ hl.le))
  have c : Continuous (fun a : PhasedTangles.Torus => x.phase (a, 0)) := by
    rw [continuous_iff_continuousAt]
    intro a
    refine (x.phase_cont ?_).comp (f := fun a => (a, 0)) (by fun_prop)
    erw [h, supp_join d]
    exact not_or.mpr ⟨noL _ le_rfl, noU _ le_rfl⟩
  obtain ⟨p, hp⟩ := HasWinding.exists_of_continuous c
  suffices l.windingClass = p by rwa [this]
  apply Eq.trans _ (windingEquiv.apply_symm_apply p)
  apply congrArg VertexCharge.torusBandChargeClass
  refine windingClass (X := PhasedTangles.Torus) hp x.u_tail l.tidy.pic ?_ (phaseLine_off_eqOn noL)
  apply (x.phase_mem.on _).matched
  erw [h, l.tidy.normalMap_add u.tidy d]
  intro z hz
  erw [map_mul, view_phaseLine_off (noU _ hz), mul_one]

end Charge.PhasedTangles

end

end OAI.Geometry.ExoticSphere

/-! Straightening the phase on disjoint seams. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.PhasedTangles
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Decomposition Skein.FramedFamily Skein.EnhancedSewing Skein Skein.TangleCategory
  Skein.FramedCurve OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
open Skein.PhasedTangle hiding Fiber

variable {M N : Manifold.Collars.CollaredPiece 2}

variable {S : PhasedCategories}

lemma PhaseInvariance.straighten_seam (r : PhaseInvariance S) (x : PhasedTangles.PhasedTangle M)
    {A : Type} [TopologicalSpace A] [T2Space A] {i : A → M.inside.X}
    (ei : IsClosedEmbedding i) (off : ∀ a, i a ∉ TangleCategory.support x.frame)
    {g : A → ℝ} (c : Continuous g) (t : g =ᶠ[cocompact _] 0)
    (lg : Circle.exp ∘ g = x.phase ∘ i) :
    ∃ y : PhasedTangles.PhasedTangle M, PhasedTangles.Retracts S x y ∧ y.frame = x.frame ∧ ∀ a,
      i a ∉ tsupport y.field := by
  let : LocallyCompactSpace M.inside.X := locallyCompact _
  let j := ((range i)ᶜ : Set M.inside.X).domRestrict id
  have P : OpenClosedPair j i := by
    refine ⟨ei.isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal, ei, ?_⟩
    exact Subtype.range_val
  let u := unitCochain x.phase x.u_tail
  have dues : Hc.d 2 u ∈ range (cochainPush P.openEmbedding 3) := by
    rw [P.push_iff]
    intro a
    apply Cochain.outside_iff.mpr

    filter_upwards [(x.tidy.frameRegularity _).off (off a)] with z hz
    change (Line.of x.phase).val z = 1
    erw [Line.has_iff_eq.mp x.phase_mem, ← Line.view_univ]
    exact view_phaseLine_off hz
  obtain ⟨w, _, dw⟩ := P.relative_boundary_one u (realCochain g c t) dues ((d_real_eq ..).mpr lg)
  obtain ⟨y, pr, f, e⟩ := r.divide_phase x w.real w.continuous w.real_compactlySupported
  refine ⟨y, pr, f, fun a => notMem_tsupport_iff_eventuallyEq.mpr ?_⟩
  filter_upwards [(x.tidy.frameRegularity _).off (off a),
    Cochain.outside_iff.mp ((P.push_iff _).mp dw a)] with z hz h
  refine Fiber.ext ?_ ?_
  · change y.frame z = 0
    rw [f, zero_of_off hz]
  · change y.phase z = 1
    rw [e, Pi.div_apply]
    exact div_eq_one.mpr (div_eq_one.mp h).symm

theorem PhaseInvariance.straighten_seams (r : PhaseInvariance S) (x : PhasedTangles.PhasedTangle M)
    {J : Type} [Finite J] {i : J → PhasedTangles.Torus → M.inside.X}
    (c : ∀ j, Continuous (i j)) (inj : Injective (uncurry i))
    (off : ∀ j a, i j a ∉ TangleCategory.support x.frame)
    (pitch : ∀ j, HasWinding (x.phase ∘ i j) 0) :
    ∃ y : PhasedTangles.PhasedTangle M, PhasedTangles.Retracts S x y ∧ y.frame = x.frame ∧
      ∀ j a, i j a ∉ tsupport y.field := by
  let : TopologicalSpace J := ⊥
  let : DiscreteTopology J := ⟨rfl⟩

  have unc {Y : Type} [TopologicalSpace Y] {f : J → PhasedTangles.Torus → Y}
      (h : ∀ j, Continuous (f j)) : Continuous (uncurry f) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨j, a⟩
    apply ((h j).comp continuous_snd).continuousAt.congr
    filter_upwards [continuous_fst.continuousAt (show {j} ∈ 𝓝 j from (isOpen_discrete _).mem_nhds
          rfl)] with z hz
    rw [comp_apply, uncurry_apply_pair, show z.1 = j from hz]
  choose g cg _ eg using fun j => (IsPhase.eq_zero (pitch j)).mp (map_zero _)
  obtain ⟨y, p, h, k⟩ := r.straighten_seam x ((unc c).isClosedEmbedding inj)
    (fun _ => off _ _) (unc cg) (by simp [Filter.EventuallyEq])
    (funext fun z => congrFun (eg z.1) z.2)
  exact ⟨y, p, h, fun j a => k (j, a)⟩

end Charge.PhasedTangles

end

end OAI.Geometry.ExoticSphere
