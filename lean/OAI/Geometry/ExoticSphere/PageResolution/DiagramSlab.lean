import OAI.Geometry.ExoticSphere.Diagram.CrossingStencil
import OAI.Geometry.ExoticSphere.PageResolution.MulticurveLabels

/-!
The slab over a punctured plane provides the ambient space for drawing the framed multicurve
associated to a page label.
-/

/-! The slab over the punctured plane as drawing ambient. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PageResolution
open Set Function Filter _root_.Topology
open Skein.EnhancedSewing Skein.FramedCurve
open Pages.PlanarCurves Manifold.PlanarMulticurve

open Manifold.Gluing Manifold.Gluing.Rounding Manifold.PlanarIsotopy Diagram

abbrev SlabDiagram := Ribbon (ComplexPlane.prod Skein.FramedFamily.R)

abbrev region (n : ℕ) := puncturedPlane n ×ˢ (univ : Set ℝ)

variable {n : ℕ}

lemma region_open : IsOpen (region n) :=
  (open_puncturedPlane n).prod isOpen_univ

open Classical in
def tuck (n : ℕ) (x : ℂ) : (page n).X :=
  if h : x ∈ puncturedPlane n then ⟨x, h⟩ else ⟨Complex.I, by
    change Complex.I ∈ puncturedPlane n
    rw [puncturedPlane_iff]
    intro i e; replace e := congrArg Complex.im e; simp at e⟩

lemma tuck_eq {x : ℂ} (h : x ∈ puncturedPlane n) : tuck n x = ⟨x, h⟩ := dite_eq_left h

lemma tuck_positive {x : ℂ} (h : x ∈ puncturedPlane n) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation
      (page n).orientation (tuck n) x := by
  apply ((positive_val n).pointwise _).of_comp_left Subtype.val_injective
  apply ((Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.complexOrientation).pointwise x).germ
  filter_upwards [(open_puncturedPlane n).mem_nhds h] with y hy
  rw [comp_apply, tuck_eq hy]; rfl

lemma tuck_inj : InjOn (tuck n) (puncturedPlane n) :=
  LeftInvOn.injOn (f₁' := Subtype.val) (fun _ hx => by rw [tuck_eq hx])

def diagramChart (n : ℕ) :
    RegionEmbedding (productOrientation Manifold.Orientation.complexOrientation) (region n)
      (slab n).inside.orientation where
  f := Prod.map (tuck n) bandEquiv.symm
  positive p h := by
    rw [show (slab n).inside.orientation = Manifold.Orientation.rightFirst
        (page n).orientation
        Manifold.Orientation.bandOrientation from Manifold.Orientation.withBand_eq _]
    exact (tuck_positive h.1).prod (positive_WIDE_symm.pointwise p.2)
  inj := tuck_inj.prodMap (bandEquiv.symm.injective.injOn)

lemma diagramChart_apply {x : ℂ} (h : x ∈ puncturedPlane n) (z : ℝ) :
    (diagramChart n).f (x, z) = (⟨x, h⟩, bandEquiv.symm z) :=
  Prod.ext (tuck_eq h) rfl

lemma diagramChart_area : (diagramChart n).area = univ := by
  apply eq_univ_of_forall
  rintro ⟨⟨x, h⟩, z⟩
  exact ⟨(x, bandEquiv z), ⟨h, trivial⟩, by rw [diagramChart_apply h, bandEquiv.symm_apply_apply]⟩

open Skein.FramedFamily Manifold.Cutting
open scoped Real

lemma d_prod_apply {a b c e : ℕ} {A : OpenManifold a} {B : OpenManifold b} {C : OpenManifold c}
    {D : OpenManifold e}
    {f : A.X → C.X} {g : B.X → D.X} {p : A.X × B.X}
    (h : SmoothAt A C f p.1) (k : SmoothAt B D g p.2)
    (v : ModelSpace A) (w : ModelSpace B) :
    derivAt (A.prod B) (C.prod D) (Prod.map f g) p (v, w) =
      (derivAt A C f p.1 v, derivAt B D g p.2 w) := by
  have h' : SmoothAt (A.prod B) C (f ∘ Prod.fst) p := h.comp smoothAt_fst
  have k' : SmoothAt (A.prod B) D (g ∘ Prod.snd) p := k.comp smoothAt_snd
  have d := h'.d_pair k'
  rw [h.d_comp smoothAt_fst, k.d_comp smoothAt_snd, d_fst, d_snd] at d
  exact DFunLike.congr_fun d (v, w)

lemma d_compress_positive (z : ℝ) :
    @LT.lt ℝ _ 0 (derivAt R openBand bandEquiv.symm z (1 : ℝ) : ℝ) := by
  have g : SmoothAt openBand R Subtype.val (bandEquiv.symm z) :=
    LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular _)
  have d := g.d_comp
    (LocalDiffeoAt.smoothAt (positive_WIDE_symm.regular z))
  rw [d_band_val] at d
  have e : fderiv ℝ compress z 1 = derivAt R openBand bandEquiv.symm z (1 : ℝ) :=
    DFunLike.congr_fun ((d_self ..).symm.trans d) _
  rw [← e, fderiv_eq_smul_deriv, (show deriv compress z = _ from
    ((Real.hasDerivAt_arctan z).div_const (π/2)).deriv), one_smul]
  positivity

/-- In page coordinates the vector is vertical positive, not unit. -/
lemma diagramChart_v {a : SlabDiagram} (h : a.s ⊆ region n) (v : a.Vertical)
    {x} (hx : x ∈ ((diagramChart n).link a h).s) :
    ∃ r : ℝ, 0 < r ∧ ((diagramChart n).link a h).v x = (0, r) := by
  obtain ⟨p, hp, rfl⟩ := hx
  refine ⟨_, d_compress_positive p.2, ?_⟩
  rw [RegionEmbedding.link_v _ _ hp, v _ hp]
  have e := d_prod_apply (p := p) (LocalDiffeoAt.smoothAt (tuck_positive (h hp).1).regular)
    (LocalDiffeoAt.smoothAt (positive_WIDE_symm.regular _)) 0 (1 : ℝ)
  rw [map_zero] at e
  exact e

variable {γ : Set ℂ}

private local instance : T2Space ComplexPlane.X := inferInstanceAs (T2Space ℂ)

lemma contours (p : Multicurve n γ) : ClosedCurve ComplexPlane γ :=
  ⟨p.compact, p.mid⟩

def line (p : Multicurve n γ) : SlabDiagram :=
  (contours p).layer 0

lemma line_s (p : Multicurve n γ) :
    (line p).s = γ ×ˢ {(0 : ℝ)} := rfl

lemma line_v (p : Multicurve n γ) : (line p).Vertical :=
  fun _ hx => (contours p).layer_v 0 hx

lemma line_in (p : Multicurve n γ) :
    (line p).s ⊆ region n :=
  fun _ hx => ⟨p.sub hx.1, trivial⟩

def mark (p : Multicurve n γ) :=
  (diagramChart n).link (line p) (line_in p)

lemma compress_zero : bandEquiv.symm 0 = 0 := by
  apply bandEquiv.injective
  rw [bandEquiv.apply_symm_apply, zero_WIDE]

lemma mark_mem (p : Multicurve n γ) (x : PageCylinder n) :
    x ∈ (mark p).s ↔ x.1.val ∈ γ ∧ x.2 = 0 := by
  constructor
  · rintro ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
    cases (show z = 0 from hz)
    rw [diagramChart_apply (p.sub hx), compress_zero]
    exact ⟨hx, rfl⟩
  rintro ⟨hx, hz⟩
  refine ⟨(x.1.val, 0), ⟨hx, rfl⟩, ?_⟩
  rw [diagramChart_apply x.1.property, compress_zero, ← hz]
  rfl

lemma mark_v (p : Multicurve n γ) {x} (hx : x ∈ (mark p).s) :
    ∃ r : ℝ, 0 < r ∧ (mark p).v x = (0, r) :=
  diagramChart_v _ (line_v p) hx

end PageResolution

end

end OAI.Geometry.ExoticSphere
