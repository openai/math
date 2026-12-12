import OAI.Geometry.ExoticSphere.Pages.PlanarPages
import OAI.Geometry.Skein.FramedFamily.FramedPoints
import OAI.Geometry.Skein.FramedFamily.TubularCoordinates
import OAI.Geometry.Skein.FramingClass

/-!
Defining functions on the page produce tangle frames with prescribed behavior near the punctures.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Pages.PlanarCurves
open Set Function Filter _root_.Topology
open Skein.FramedFamily Skein Skein.TangleCategory Skein.EnhancedSewing Manifold.Gluing
  Manifold.Gluing.Rounding OAI.Topology.HermitianLine

section Compact

variable (M : Manifold.Collars.CollaredPiece 2)

abbrev VacuumTangle := Tangle M (FramedPoints.empty _)

def tangleOfFrame {w : Frame M.inside.toOpenManifold} (h : ∀ x, RegularFrameAt _ w x)
    (c : IsCompact (TangleCategory.support w)) : VacuumTangle M :=
  ofRegularFrameAt h (by
    obtain ⟨a, ha⟩ := M.avoid c
    refine ⟨a, ?_⟩
    rintro ⟨x, z⟩ hz
    have t : w (M.body.innerCollar (x, z)) = 0 := by
      by_contra he
      exact (ha _ he).not_ge ((M.interiorDepth_innerCollar x z).trans_le hz.le)
    have v : (FramedPoints.empty M.bd).w x = 0 := by simp [FramedPoints.w,FramedPoints.empty]
    simp only [pullFrame, t, v]
    rfl)
    ⟨_, c.image M.interiorInclusion_embedding.continuous, Subset.rfl⟩

variable {M}

def phasedTangle (a : VacuumTangle M) {u : M.inside.X → Circle}
    (h : (phaseLine _ a.w).IsSection u)
    (s : u =ᶠ[cocompact M.inside.X] 1) : PhasedTangle (nil .lifted M) where
  tangle := a
  phase := u
  compatiblePhase := (compatiblePhase_lit_iff (fun x _ _ => regularFrameAt_tangle a x)).mpr
    (fun x _ => (h x).within univ)
  collar := by
    obtain ⟨_, hK, K⟩ := mem_cocompact.mp s
    obtain ⟨a, ha⟩ := M.avoid hK
    exact ⟨a, fun ⟨x, z⟩ hz => K fun he =>
      (ha _ he).not_ge ((M.interiorDepth_innerCollar x z).trans_le hz.le)⟩
  compactSupport := by
    obtain ⟨_, hK, K⟩ := mem_cocompact.mp s
    have c := hK.image M.interiorInclusion_embedding.continuous
    apply c.of_isClosed_subset isClosed_closure
    exact closure_minimal (image_mono fun _ hx => by_contradiction fun he => hx (K he)) c.isClosed

end Compact

open Skein.SeparatingCut.Phases

lemma turn_radialPhase (x : Skein.Euclidean 2) : unitDirection x = radialPhase (inPlane x) := by
  rcases eq_or_ne x 0 with rfl|hn
  · simp [radialPhase]
  apply Subtype.ext
  apply mul_left_cancel₀ (show (‖inPlane x‖ : ℂ) ≠ 0 by rw [inPlane.norm_map]; simp [hn])
  rw [radialPhase_mul_norm, inPlane.norm_map, ←unitDirection_pull, Complex.real_smul]

lemma turn_zip (x y : ℝ) : unitDirection (zip2 (x, y)) = radialPhase ⟨x, y⟩ := by
  rw [turn_radialPhase, inPlane, Complex.orthonormalBasisOneI_repr_symm_apply,
    zip2_fst, zip2_snd, Complex.mk_eq_add_mul_I]

abbrev slab (n : ℕ) := (page n).cylinder

abbrev smoothPage (n : ℕ) := (page n).toOpenManifold

abbrev smoothSlab (n : ℕ) := (smoothPage n).prod openBand

abbrev complexPlane := OpenManifold.self ℂ Complex.finrank_real_complex

theorem val_here {n : ℕ} (x : (page n).X) :
    LocalDiffeoAt (smoothPage n) complexPlane Subtype.val x :=
  (positive_val n).regular x

theorem WIDE_here (z : Manifold.Gluing.Band) : LocalDiffeoAt openBand R bandEquiv z :=
  positive_WIDE.regular z

structure DefiningFunction (n : ℕ) (γ : Set ℂ) where
  f : ℂ → ℝ
  smoothAt : ∀ x, SmoothAt complexPlane R f x
  cut : ∀ x, f x = 0 ↔ x ∈ γ
  reg : ∀ x ∈ γ, Surjective (derivAt complexPlane R f x)
  holes : ∀ i : Fin n, f i.val ≠ 0
  locally_one : ∀ i : Fin n, 0 < f i.val → f =ᶠ[𝓝 (i.val : ℂ)] 1
  one_at_infinity : f =ᶠ[cocompact ℂ] 1

namespace DefiningFunction

variable {n : ℕ} {γ : Set ℂ} (P : DefiningFunction n γ)

lemma continuous_function : Continuous P.f :=
  continuous_iff_continuousAt.mpr fun x => (P.smoothAt x).continuous

include P in lemma sub : γ ⊆ puncturedPlane n := by
  intro x hx
  rw [puncturedPlane_iff]
  rintro i rfl
  exact P.holes i ((P.cut _).mpr hx)

include P in lemma isCompact_zeroSet : IsCompact γ := by
  obtain ⟨_, hk, k⟩ := mem_cocompact.mp P.one_at_infinity
  have e : γ = {x | P.f x = 0} := ext fun x => (P.cut x).symm
  rw [e]
  exact hk.of_isClosed_subset (isClosed_eq P.continuous_function continuous_const)
    (fun _ hx => by_contradiction fun he =>
      (zero_ne_one' ℝ) (Eq.trans (Eq.symm hx) (k he)))

def scalar (x : (page n).X) : ℝ := P.f x.1

lemma scalar_smoothAt (x : (page n).X) : SmoothAt (smoothPage n) R P.scalar x :=
  (P.smoothAt _).comp (val_here x).smoothAt

lemma scalar_reg (x : (page n).X) (hx : x.1 ∈ γ) :
    Surjective (derivAt (smoothPage n) R P.scalar x) := by
  change Surjective (derivAt (smoothPage n) R (P.f ∘ Subtype.val) x)
  rw [(P.smoothAt _).d_comp (val_here x).smoothAt]
  exact (P.reg _ hx).comp (val_here x).bij.2

def definingPair (p : PageCylinder n) : Skein.Euclidean 2 := zip2 (bandEquiv p.2, P.scalar p.1)

lemma definingPair_zero (p : PageCylinder n) : P.definingPair p = 0 ↔ p.1.1 ∈ γ ∧ p.2 = 0 := by
  rw [definingPair, ← zip2_zero, zip2.injective.eq_iff, Prod.mk.injEq, and_comm]
  simp only [scalar, P.cut]
  rw [show (bandEquiv p.2 = 0) = (p.2 = 0) by rw [← zero_WIDE, bandEquiv.injective.eq_iff]]

lemma definingPair_smoothAt (p : PageCylinder n) :
    SmoothAt (smoothSlab n) (TangleCategory.Euclidean 2) P.definingPair p := by
  have b : SmoothAt (smoothSlab n) R (bandEquiv ∘ Prod.snd) p :=
    (WIDE_here p.2).smoothAt.comp smoothAt_snd
  have c : SmoothAt (smoothSlab n) R (P.scalar ∘ Prod.fst) p :=
    (P.scalar_smoothAt p.1).comp smoothAt_fst
  exact (smoothAt_zip _).comp (b.pair c)

lemma definingPair_d (p : PageCylinder n) (v : ModelSpace (smoothPage n)) (r : ℝ) :
    derivAt (smoothSlab n) (TangleCategory.Euclidean 2) P.definingPair p (v, r) =
      zip2 (derivAt openBand R bandEquiv p.2 r, derivAt (smoothPage n) R P.scalar p.1 v) := by
  have b : SmoothAt (smoothSlab n) R (bandEquiv ∘ Prod.snd) p :=
    (WIDE_here p.2).smoothAt.comp smoothAt_snd
  have c : SmoothAt (smoothSlab n) R (P.scalar ∘ Prod.fst) p :=
    (P.scalar_smoothAt p.1).comp smoothAt_fst
  have e := (b.prodVec c).d_post zip2.toContinuousLinearMap (TangleCategory.Euclidean 2).atlas.dim
  rw [b.d_prodVec c,
    (WIDE_here p.2).smoothAt.d_comp smoothAt_snd, (P.scalar_smoothAt p.1).d_comp smoothAt_fst,
    d_snd, d_fst] at e
  exact DFunLike.congr_fun e (v, r)

lemma definingPair_surj {p : PageCylinder n} (hp : P.definingPair p = 0) :
    Surjective (derivAt (smoothSlab n) (TangleCategory.Euclidean 2) P.definingPair p) := by
  intro y
  obtain ⟨⟨z, x⟩, rfl⟩ := zip2.surjective y
  obtain ⟨v, rfl⟩ := P.scalar_reg _ ((P.definingPair_zero _).mp hp).1 x
  obtain ⟨r, rfl⟩ := (WIDE_here p.2).bij.2 z
  exact ⟨_, P.definingPair_d p v r⟩

open Classical in
def frame : Frame (smoothSlab n) :=
  fun p => if P.definingPair p = 0 then derivAt (smoothSlab n) (TangleCategory.Euclidean 2)
    P.definingPair p else 0

lemma frame_mem (p : PageCylinder n) : p ∈ TangleCategory.support P.frame ↔ P.definingPair p = 0 := by
  change P.frame p ≠ 0 ↔ _
  rw [frame]
  split
  · rename_i hz; exact iff_of_true (surjective_nonzero (P.definingPair_surj hz)) hz
  · exact iff_of_false (not_not.mpr rfl) ‹_›

lemma frame_eq {p : PageCylinder n} (hp : p ∈ TangleCategory.support P.frame) :
    P.frame p = derivAt (smoothSlab n) (TangleCategory.Euclidean 2) P.definingPair p :=
  ite_eq_left ((P.frame_mem _).mp hp)

lemma regular_frame (p : PageCylinder n) : RegularFrameAt (smoothSlab n) P.frame p :=
  ⟨P.definingPair, P.definingPair_smoothAt p, Eventually.of_forall fun q =>
    ⟨(P.frame_mem q).symm, fun h => by
      rw [P.frame_eq h]
      exact ⟨P.definingPair_surj ((P.frame_mem _).mp h), rfl⟩⟩⟩

lemma normal {p : PageCylinder n} (hp : p ∈ TangleCategory.support P.frame) :
    NormalEquation P.frame p P.definingPair :=
  ⟨(P.definingPair_smoothAt p).cOneAt, Eventually.of_forall fun q => (P.frame_mem q).mp,
    (P.frame_eq hp).symm⟩

lemma frame_compact : IsCompact (TangleCategory.support P.frame) := by
  have c : IsCompact (Subtype.val ⁻¹' γ : Set ↥(puncturedPlane n)) :=
    IsEmbedding.subtypeVal.isCompact_iff.mpr (by
      rw [image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact P.sub)]
      exact P.isCompact_zeroSet)
  have e : TangleCategory.support P.frame = (Subtype.val ⁻¹' γ : Set ↥(puncturedPlane n)) ×ˢ {0} :=
    ext fun p => (P.frame_mem p).trans (P.definingPair_zero p)
  rw [e]
  exact c.prod isCompact_singleton

lemma phaseLine_eq :
    phaseLine (smoothSlab n) P.frame = Line.of (Checker.fieldPhase P.f ∘ ambientEmbedding n) := by
  rw [show Checker.fieldPhase P.f ∘ ambientEmbedding n = SeparatingCut.Phases.unitDirection ∘
      P.definingPair from
    funext fun p => (turn_zip ..).symm]
  symm
  apply Line.has_iff_eq.mp
  intro p
  by_cases hp : p ∈ TangleCategory.support P.frame
  · exact (P.regular_frame p).phase hp (P.normal hp)
  · apply (phaseLine_off hp).sectionWithinAt_iff_ratio.mpr
    rw [div_one]
    exact ((contAt_unitDirection ((P.frame_mem p).not.mp hp)).comp
        (P.definingPair_smoothAt p).continuous).continuousWithinAt

open OAI.Topology.HermitianLine.Hc

def marks (i : Fin n) : ℤ := if P.f i.val < 0 then 1 else 0

def cohomologyClass : Hc (PageCylinder n) 2 := (picardIso n).symm P.marks

theorem realizes_coloring :
    IsLineClass (X := PageCylinder n) (phaseLine (smoothSlab n) P.frame) P.cohomologyClass := by
  rw [P.phaseLine_eq]
  exact Checker.realizes_checkerboard P.f P.continuous_function P.one_at_infinity P.holes

def PositiveAtPunctures : Prop := ∀ i : Fin n, 0 < P.f i.val

theorem positiveAtPunctures_iff : P.PositiveAtPunctures ↔ P.cohomologyClass = 0 := by
  rw [cohomologyClass, (picardIso n).symm.map_eq_zero_iff, funext_iff]
  exact forall_congr' fun i => by
    simp only [marks, Pi.zero_apply]
    have := P.holes i
    split <;> simp <;> grind

theorem positiveAtPunctures_of_double {x : Hc (PageCylinder n) 2} (e : P.cohomologyClass = x + x) :
    P.PositiveAtPunctures := by
  rw [cohomologyClass] at e
  have m : P.marks = picardIso n x + picardIso n x := by
    rw [← map_add, ← e, AddEquiv.apply_symm_apply]
  intro i
  by_contra! bad
  have := congrFun m i
  rw [marks, ite_eq_left (lt_of_le_of_ne bad (P.holes i)), Pi.add_apply] at this
  omega

lemma scalar_oneAtInfinity (q : P.PositiveAtPunctures) :
    P.scalar =ᶠ[cocompact ↥(puncturedPlane n)] 1 := by
  let U := interior {x | P.f x = 1}
  have holes : punctures n ⊆ U := by
    rintro _ ⟨i, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (P.locally_one i (q i))
  obtain ⟨K, hK, k⟩ := mem_cocompact.mp P.one_at_infinity
  have c : IsCompact (Subtype.val ⁻¹' (K \ U) : Set ↥(puncturedPlane n)) := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [image_preimage_eq_of_subset]
    · exact hK.diff isOpen_interior
    · rw [Subtype.range_val]
      exact fun x hx hx' => hx.2 (holes hx')
  filter_upwards [c.compl_mem_cocompact] with x hx
  by_cases h : x.val ∈ U
  · exact (interior_subset h : x.val ∈ {x | P.f x = 1})
  · exact k (fun he => hx ⟨he, h⟩)

def tangle : VacuumTangle (slab n) :=
  tangleOfFrame _ P.regular_frame P.frame_compact

def wire (q : P.PositiveAtPunctures) : PhasedTangle (nil .lifted (slab n)) :=
  phasedTangle P.tangle
    (Line.has_iff_eq.mpr
      ((Checker.line_ambientEmbedding _ P.continuous_function).trans P.phaseLine_eq.symm))
    (Checker.correctedPhase_oneAtInfinity_ambientEmbedding _ (P.scalar_oneAtInfinity q))

end DefiningFunction

open Manifold.Cutting
open scoped Real

lemma d_band_val (z : Manifold.Gluing.Band) :
    derivAt openBand R Subtype.val z = .id ℝ ℝ := Orientation.mfderiv_band z

lemma d_WIDE (x : ℝ) :
    derivAt openBand R bandEquiv 0 x = x * (π / 2) := by
  change derivAt openBand R (widen ∘ Subtype.val) 0 x = _
  have s : SmoothAt R R widen (0 : Manifold.Gluing.Band).val :=
    mem_of_superset ((show IsOpen Manifold.Gluing.Band from isOpen_Ioo).mem_nhds (0:Manifold.Gluing.Band).2) <| fun {t} ht => (widen_smooth t ht).contMDiffAt
  have g : SmoothAt openBand R Subtype.val 0 :=
    LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular 0)
  rw [s.d_comp g, d_band_val, Band.zero_val]
  have e : derivAt R R widen 0 = fderiv ℝ widen 0 := d_self ..
  rw [e]
  change fderiv ℝ widen 0 x = _
  rw [fderiv_eq_smul_deriv]
  have h := (Real.hasDerivAt_tan (by simp)).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).mul_const (π/2))
  have e : deriv widen 0 = π / 2 := by
    rw [show deriv widen 0 = _ from h.deriv]; simp
  rw [e, smul_eq_mul]

namespace DefiningFunction

theorem frame_apply {n : ℕ} {γ} (P : DefiningFunction n γ)
    (x : (page n).X) (hx : x.val ∈ γ) (v : ModelSpace (smoothPage n)) (r : ℝ) :
    P.frame (x, 0) (v, r) =
      zip2 (r * (π / 2), derivAt (smoothPage n) R P.scalar x v) := by
  have m : (x, 0) ∈ TangleCategory.support P.frame :=
    (P.frame_mem _).mpr ((P.definingPair_zero _).mpr ⟨hx, rfl⟩)
  rw [P.frame_eq m, ←d_WIDE r]; exact P.definingPair_d _ _ _

def blank (n : ℕ) : DefiningFunction n ∅ where
  f _ := 1
  smoothAt _ := smoothAt_const _
  cut _ := by simp
  reg _ h := h.elim
  holes _ := one_ne_zero
  locally_one _ _ := EventuallyEq.rfl
  one_at_infinity := EventuallyEq.rfl

variable (n : ℕ)

lemma blank_frame : (blank n).frame = 0 := by
  funext p
  by_contra h
  have m := ((blank n).frame_mem p).mp h
  exact ((blank n).definingPair_zero p |>.mp m).1

lemma blank_positiveAtPunctures : (blank n).PositiveAtPunctures := fun _ => zero_lt_one

lemma blank_wire : (blank n).wire (blank_positiveAtPunctures n) = EnhancedSewing.emptyTangle := by
  apply PhasedTangle.ext (blank_frame n)
  funext p
  exact Checker.correctedPhase_out (blank n).f (ambientEmbedding n p) (Or.inl le_rfl)

end DefiningFunction

end Pages.PlanarCurves

end

end OAI.Geometry.ExoticSphere
