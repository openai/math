module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift

/-!
# Certification of smoothness and generic irreducibility

A positive primary certificate on each affine of the chosen
cover plus a common-point certificate. We are content to
deduce irreducibility over ℚ: geometric connectedness will
then follow using a rational point. For completeness, the
test always succeeds in the smooth geometrically integral
case.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data

open AlgebraicGeometry CategoryTheory BSD.Common

variable {M : Data} {n N : ℕ} {R F L : Type} [CommRing R] [Field F] [Field L]

structure Certified (M : Data) (N : ℕ) (A : Album) (r : Ribbon) : Prop where
  atlas (i) : M.Atlas N i (M.leaf A i)
  primary (i) : ∀ p ∈ M.leaf A i, Primary N M.g (pageSurface p)
  meeting : M.Meeting N A r

lemma Valid.certified {c} (h : M.Valid N c) : M.Certified N c.2.1 c.2.2 :=
  let ⟨_,_,_,a,p,m⟩ := h
  ⟨a,p,m⟩

/-! ## Density -/

lemma dense_proj (X : Sch R) [Smooth X.scheme.hom] {f : R →+* F}
    (hf : Function.Injective f) : DenseRange (X.bcProj f) := by
  have e := Scheme.image_preimage_eq_of_isPullback (X.isPullback_bc f).flip Set.univ
  rw [Set.preimage_univ,Set.image_univ,Set.image_univ] at e
  rw [DenseRange,e]
  refine Dense.preimage ?_ X.scheme.hom.isOpenMap
  change DenseRange (PrimeSpectrum.comap f)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,(RingHom.injective_iff_ker_eq_bot f).mp hf]
  exact bot_le

lemma denseSupport (X : Sch R) [Smooth X.scheme.hom] [IsAlgClosed F] {f : R →+* F}
    (hf : Function.Injective f) : DenseRange (X.support (f := f)) := by
  have : Smooth (X.bc f).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc f) inferInstance
  have := (dense_proj X hf).dense_image (X.bcProj f).continuous Sch.dense_support
  refine this.mono ?_
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨x,(Sch.support_bc ..).symm⟩

lemma slot_injective [CharZero F] (f : Base N →+* F) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨⟨a,k⟩,rfl⟩ := ink_slot_surjective x
  rw [map_ink]
  have ne := (IsUnit.of_mul_eq_one _ (slot_sent f)).ne_zero
  simp [ink,ne]
  intro e
  simp [e]

lemma base_domain (hN : 0 < N) : IsDomain (Base N) := by
  obtain ⟨f,_⟩ := exists_base_hom (inv_mul_cancel₀ (show (N:ℚ) ≠ 0 by positivity))
  exact (slot_injective f).isDomain f

lemma base_principal : IsPrincipalIdealRing (Base N) := by
  refine ⟨fun I => ?_⟩
  rw [← IsLocalization.map_under (.powers (N:ℤ)) _ I]
  infer_instance

/-! ## Reading chart properties -/

section

variable {X : Sch R} (c : X.AffChart)

private lemma chart_nonempty :
    (c.opens : Set X.scheme.left).Nonempty ↔ Nontrivial c.S := by
  change (Set.range (X.probe c.pt)).Nonempty ↔ _
  rw [Set.range_nonempty_iff_nonempty]
  exact PrimeSpectrum.nonempty_iff_nontrivial

private lemma chart_red [AlgebraicGeometry.IsReduced X.scheme.left] : _root_.IsReduced c.S :=
  (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion (X.probe c.pt))

private lemma chart_nzd [AlgebraicGeometry.IsIntegral X.scheme.left] : NoZeroDivisors c.S := by
  cases subsingleton_or_nontrivial c.S
  · infer_instance
  · have := (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion (X.probe c.pt))
    exact inferInstanceAs (NoZeroDivisors (CommRingCat.of c.S))

private lemma chart_irr (h : IsDomain c.S) : IsIrreducible (c.opens : Set X.scheme.left) := by
  have := (affine_isIntegral_iff (.of c.S)).mpr h
  change IsIrreducible (Set.range (X.probe c.pt))
  rw [← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ (X.probe c.pt).continuous.continuousOn

private lemma irr_cover {I : Type} {c : I → X.AffChart} (cover : Sch.IsAtlas c)
    (domain : ∀ i, IsDomain (c i).S) (meet : ∃ x, ∀ i, x ∈ (c i).opens) :
    IrreducibleSpace X.scheme.left := by
  obtain ⟨x,hx⟩ := meet
  obtain ⟨i,hi⟩ := cover x
  have irr (j) := chart_irr _ (domain j)
  have dense : Dense ((c i).opens : Set X.scheme.left) := by
    intro y
    obtain ⟨j,hj⟩ := cover y
    have := subset_closure_inter_of_isPreirreducible_of_isOpen (irr j).isPreirreducible
      (c i).opens.isOpen ⟨x,hx j,hi⟩ hj
    exact closure_mono Set.inter_subset_right this
  rw [irreducibleSpace_def, Set.top_eq_univ,← dense.closure_eq,isIrreducible_iff_closure]
  exact irr i

end

variable {A : Album} {r : Ribbon}

/-! ## The intersection -/

namespace Shape

variable {X : Sch R} (b : M.Shape X)

def Meet (A : Album) (z : R) : Prop :=
  ∃ x, ∀ l : M.Leaves A, x ∈ (b.panels z A l).opens

lemma meet_iff {f : R →+* F} {v : M.Tuple F} {x : X.pt f} (hv : b.coords x v) (z : R) :
    (∀ l : M.Leaves A, X.support x ∈ (b.panels z A l).opens) ↔ M.Passes (f z) A v := by
  rw [Passes,and_iff_right (show M.OK v from ⟨hv.ne,hv.lies⟩)]
  simp only [panels,Sigma.forall,Subtype.forall, panel_iff _ hv]

lemma meet_general [CharZero F] [IsAlgClosed F] (h : M.Meeting N A r)
    (hN : 0 < N) {z : R} (hz : z*N=1) (f : R →+* F) : b.Meet A z := by
  obtain ⟨v,hv⟩ := h.entry hN F
  obtain ⟨x,hx⟩ := (b.range_coords f v).mpr ⟨span_coords_iff.mpr hv.1.1,hv.1.2⟩
  refine ⟨X.support x,(b.meet_iff hx _).mpr ?_⟩
  rw [eq_inv_of_mul_eq_one_left (sent hz f)]
  exact hv

end Shape

/-! ## Soundness -/

namespace Shape

variable {X : Sch ℚ} (b : M.Shape X) (h : M.Certified N A r) {z : ℚ} (hz : z*N=1)

private lemma pos (hz : z*N=1) : 0 < N := by
  by_contra! h
  simp [show N = 0 by omega] at hz

include h hz

lemma meet : b.Meet A z :=
  b.meet_general h.meeting (pos hz) hz (algebraMap ℚ K)

lemma panel_domain (l : M.Leaves A) : IsDomain (b.panels z A l).S := by
  have := b.smooth h.atlas hz
  have := SmoothOfRelativeDimension.smooth M.g X.scheme.hom
  have := SmoothIntegral.reduced X.scheme.hom
  obtain ⟨e⟩ := M.rings_equivalent ((h.atlas _).1 _ l.2.2) hz
  obtain ⟨x,hx⟩ := b.meet h hz
  let T := M.FaceRing l.1 z l.2.1.1
  have : Nontrivial T := (chart_nonempty (b.panels z A l)).mp ⟨x,hx l⟩
  have : _root_.IsReduced T := chart_red (b.panels z A l)
  have := isReduced_of_injective _ e.symm.injective
  have := (h.primary _ _ l.2.2).noZeroDivisors hz
  have : NoZeroDivisors T :=
    e.injective.noZeroDivisors _ (map_zero e) (map_mul e)
  exact NoZeroDivisors.to_isDomain T

include b in
theorem generic : IrreducibleSpace X.scheme.left :=
  irr_cover (b.cover h.atlas hz) (b.panel_domain h hz) (b.meet h hz)

end Shape

/-! ## Completeness -/

private lemma leaves_finite : Finite (M.Leaves A) := by
  have h (i) : Finite {p : Page // p ∈ M.leaf A i} := (M.leaf A i).finite_toSet
  infer_instance

namespace Shape

variable {X : Sch (Base N)} [GeometricallyIntegral X.scheme.hom]
    (b : M.Shape X)
include b

/-- The factor test on every page. -/
lemma primary {i p} (hp : M.SoundPage N i p) :
    Primary N M.g (pageSurface p) := by
  intro F _ _ z hz
  obtain ⟨f,_⟩ := exists_base_hom hz
  have : GeometricallyIntegral (X.bc f).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc f) inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton (X.bc f).scheme.hom
  have : NoZeroDivisors (M.FaceRing i z p.1) :=
    chart_nzd ((b.bc f).panel i z p)
  obtain ⟨e⟩ := M.rings_equivalent hp hz
  have := e.symm.injective.noZeroDivisors _ (map_zero _) (map_mul _)
  exact together_of_noZeroDivisors

lemma ribbon [Smooth X.scheme.hom] (hN : 0 < N)
    (h : ∀ i, ∀ p ∈ M.leaf A i, Nontrivial (M.FaceRing i (slot N) p.1)) :
    ∃ r, M.Meeting N A r := by
  have := base_domain hN
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian X.scheme.hom
  let c := b.panels (slot N) A
  have η (l : M.Leaves A) : genericPoint _ ∈ (c l).opens := by
    obtain ⟨x,hx⟩ := (chart_nonempty (c l)).mpr (h _ _ l.2.2)
    exact (genericPoint_specializes x).mem_open (c l).opens.isOpen hx
  have : Finite (M.Leaves A) := leaves_finite
  obtain ⟨f,hf⟩ := exists_base_hom (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne' : (N:K) ≠ 0))
  obtain ⟨x,hx⟩ := (denseSupport X (slot_injective f)).exists_mem_open
    (isOpen_iInter_of_finite (fun l => (c l).opens.isOpen)) ⟨_,Set.mem_iInter.mpr η⟩
  obtain ⟨v,hv⟩ := b.local_coords x
  let : Algebra ℚ K := AlgebraicClosure.instAlgebra ℚ
  apply exists_meeting (v := v)
  rw [Ticket,← hf]
  exact (b.meet_iff hv _).mp (Set.mem_iInter.mp hx)

theorem certified [SmoothOfRelativeDimension M.g X.scheme.hom] (hN : 0 < N) :
    ∃ A r, M.Certified N A r := by
  have := SmoothOfRelativeDimension.smooth M.g X.scheme.hom
  obtain ⟨A,atlas,h⟩ := b.exists_album
  obtain ⟨r,hr⟩ := b.ribbon hN h
  exact ⟨A,r,atlas,fun i _ hp => b.primary ((atlas i).1 _ hp),hr⟩

end Shape

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
