import OAI.Geometry.ExoticSphere.Annulus.ParallelCores
import OAI.Geometry.ExoticSphere.Jet.CupCap
import OAI.Geometry.ExoticSphere.Jet.HochschildDetector
import OAI.Geometry.ExoticSphere.MeridianTrace.GeneratorAgreement
import OAI.Geometry.ExoticSphere.MeridianTrace.ThroughClosure
import OAI.Geometry.Skein.SignedDisk.Generators.AlternatingBoundary

/-!
The saddle multiplication table and annular closure detect the Massey product of an oppositely
oriented through pair.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Jet.ThroughPair.SaddleAlgebra
open Module Function
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.Algebra.Graded.KoszulDuality MeridianTrace.CupCap MeridianTrace.CupCap.Diagram

namespace SaddleBasis
open Skein.Lee

variable {a b c : Diagram}

def coloredProduct (x : SaddleBasis a b) (y : SaddleBasis b c) : List (SaddleBasis a c) :=
  match a,b,c,x,y with
  | _,_,_,identityWord,v => [v]
  | _,_,_,u,identityWord => [u]
  | _,_,_,dot i,dot j => if i = j then [identityWord] else [top]
  | _,_,_,top,dot i
  | _,_,_,dot i,top => [dot (!i)]
  | _,_,_,top,top => [identityWord]
  | _,_,_,top,forward | _,_,_,forward,top | _,_,_,dot _,dottedForward | _,_,_,dottedForward,dot _ => [forward]
  | _,_,_,top,backward | _,_,_,backward,top | _,_,_,dot _,dottedBackward | _,_,_,dottedBackward,dot _ => [backward]
  | _,_,_,top,dottedForward | _,_,_,dottedForward,top | _,_,_,dot _,forward | _,_,_,forward,dot _ => [dottedForward]
  | _,_,_,top,dottedBackward | _,_,_,dottedBackward,top | _,_,_,dot _,backward | _,_,_,backward,dot _ => [dottedBackward]
  | _,_,_,forward,backward | _,_,_,backward,forward | _,_,_,dottedForward,dottedBackward | _,_,_,dottedBackward,dottedForward => [dot false, dot true]
  | _,_,_,forward,dottedBackward | _,_,_,dottedForward,backward | _,_,_,backward,dottedForward | _,_,_,dottedBackward,forward => [identityWord, top]

lemma coloredProduct_grade (x : SaddleBasis a b) (y : SaddleBasis b c) :
    ∀ z ∈ coloredProduct x y, q z ≤ q x + q y ∧ (q x + q y - q z) % 4 = 0 := by
  cases x <;> cases y <;> simp [coloredProduct, q]
  split_ifs <;> simp

lemma coloredProduct_zero (x : SaddleBasis a b) (y : SaddleBasis b c) :
    ((coloredProduct x y).map (fun z => if q z = q x + q y then ⌜z⌝ else 0)).sum = comp x y := by
  cases x <;> cases y <;> simp [coloredProduct, comp, q]
  split_ifs <;> simp

def colorValue (p : Bool → Color) : SaddleBasis a b → ℂ
  | identityWord => 1
  | top => Skein.Lee.sign (p false) * Skein.Lee.sign (p true)
  | dot i => Skein.Lee.sign (p i)
  | forward | backward => if p false = p true then leeRoot (p true) else 0
  | dottedForward | dottedBackward => if p false = p true then Skein.Lee.sign (p true) * leeRoot (p true) else 0

lemma coloredProduct_colorValue (p : Bool → Color) (x : SaddleBasis a b) (y : SaddleBasis b c) :
    ((coloredProduct x y).map (colorValue p)).sum = colorValue p x * colorValue p y := by
  cases x <;> cases y <;> simp [coloredProduct, colorValue]

  case dot.dot =>
    rename_i i j; cases i <;> cases j <;> simp [colorValue, mul_comm]
  all_goals
    (try cases_type Bool) <;> (try simp only [Bool.not_true, Bool.not_false]) <;>
      cases p false <;> cases p true <;> simp [-sign_of_ne] <;> norm_num

end SaddleBasis
end Jet.ThroughPair.SaddleAlgebra

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Jet.ThroughPair.SaddleAlgebra
open Module Function
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.Algebra.Graded.KoszulDuality MeridianTrace.CupCap MeridianTrace.CupCap.Diagram

open scoped Matrix
open Skein.SignedDisk.WebSector
open Skein.Lee Skein.Lee.Complexes OAI.CategoryTheory.BigradedDG.BarData Skein.Lee.Tangle
  Skein.Lee.Tangle.Boundary Skein.Lee.BasedTangle Skein.Lee.Diagram
  OAI.CategoryTheory.BigradedDG.Morita.ConeBound
open Skein.TangleMovie Skein.TangleMovie.Foam
attribute [-simp] sign_of_ne

variable {a b c : MeridianTrace.CupCap.Diagram} {U V : Type}

def CircleIndex : MeridianTrace.CupCap.Diagram → MeridianTrace.CupCap.Diagram → Type
  | .through, .through | .cupCap, .cupCap => Bool
  | .through, .cupCap | .cupCap, .through => Unit

instance CircleIndex.ft : (a b : MeridianTrace.CupCap.Diagram) → Fintype (CircleIndex a b)
  | .through, .through | .cupCap, .cupCap => inferInstanceAs (Fintype Bool)
  | .through, .cupCap | .cupCap, .through => inferInstanceAs (Fintype Unit)

def circleOfEnd : (a b : MeridianTrace.CupCap.Diagram) → Bool → CircleIndex a b
  | .through, .through | .cupCap, .cupCap => fun x => x
  | .through, .cupCap | .cupCap, .through => fun _ => ()

def representativeEnd : (a b : MeridianTrace.CupCap.Diagram) → CircleIndex a b → Bool
  | .through, .through | .cupCap, .cupCap => fun x => x
  | .through, .cupCap | .cupCap, .through => fun _ => false

lemma circleOfEnd_surjective : Surjective (circleOfEnd a b) := by
  intro i
  exact ⟨representativeEnd a b i, by cases a <;> cases b <;> rfl⟩

lemma sameEnds_comp_circleOfEnd (p : CircleIndex a b → U) :
    Skein.Lee.Complexes.Matching.SameEnds (colors b (p ∘ circleOfEnd a b)) (colors a (p ∘ circleOfEnd a b)) := by
  rw [colors_align]
  cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl

lemma factors_through_circleOfEnd {p : Bool → U} (h : Skein.Lee.Complexes.Matching.SameEnds (colors b p) (colors a p)) :
    ∃ q : CircleIndex a b → U, p = q ∘ circleOfEnd a b := by
  refine ⟨p ∘ representativeEnd a b, ?_⟩
  rw [colors_align] at h
  cases a <;> cases b <;> try rfl
  all_goals
    obtain h|h := h
    · contradiction
    funext t
    cases t
    · rfl
    exact h.symm

private def pairedColoring (p : CircleIndex a b → U) :
    Matching.CompatiblePair (matchingGraph b) (matchingGraph a) U :=
  ⟨_, _, (sameEnds_comp_circleOfEnd p).1, (sameEnds_comp_circleOfEnd p).2⟩

private lemma pairedColoring_bij : Bijective (pairedColoring (a := a) (b := b) (U := U)) := by
  constructor
  · intro p q e
    funext i
    obtain ⟨t, rfl⟩ := circleOfEnd_surjective i
    exact congrFun ((colors b).injective (congrArg Matching.CompatiblePair.source e)) t
  rintro ⟨s, t, l, r⟩
  obtain ⟨p, rfl⟩ := (colors b).surjective s
  obtain ⟨q, rfl⟩ := (colors a).surjective t
  obtain rfl : p = q := colors_diag ⟨l, r⟩
  obtain ⟨z, rfl⟩ := factors_through_circleOfEnd ⟨l, r⟩
  exact ⟨z, rfl⟩

private lemma coloring_ext {d d' : Matching.CompatiblePair (matchingGraph b) (matchingGraph a) U}
    (h : d.source = d'.source) (k : d.target = d'.target) : d = d' := by
  rcases d with ⟨_, _, _, _⟩
  rcases d' with ⟨_, _, _, _⟩
  cases h; cases k; rfl

def doubleColoringEquiv (a b : MeridianTrace.CupCap.Diagram) :
    ((pairSector.diagram (webs b)).pairSystem (pairSector.diagram (webs a))).Coordinates
      (CircleIndex a b) where
  equiv _ := Equiv.ofBijective pairedColoring pairedColoring_bij
  natural f _ := SaddleAlgebra.coloring_ext (map_colors _ f).symm (map_colors _ f).symm

namespace SaddleBasis

def colorAssignment : SaddleBasis a b → Colors (CircleIndex a b)
  | identityWord | forward | backward => fun _ => false
  | @dot i t => fun j => decide (representativeEnd i i j = t)
  | top | dottedForward | dottedBackward => fun _ => true

private def diag (a) : Bool → Bool → SaddleBasis a a
  | false,false => identityWord
  | false,true => dot true
  | true,false => dot false
  | true,true => top

private def ofColors : {a b : MeridianTrace.CupCap.Diagram} → Colors (CircleIndex a b) → SaddleBasis a b
  | Diagram.through,Diagram.through,p | Diagram.cupCap,Diagram.cupCap,p => diag _ (p false) (p true)
  | Diagram.through,Diagram.cupCap,p => cond (p ()) dottedBackward backward
  | Diagram.cupCap,Diagram.through,p => cond (p ()) dottedForward forward

private lemma ofColors_colorAssignment (x : SaddleBasis a b) : ofColors (colorAssignment x) = x := by
  cases x <;> try rfl
  case identityWord => cases a <;> rfl
  case top => cases a <;> rfl
  case dot t => cases a <;> cases t <;> rfl

private lemma colorAssignment_ofColors (p : Colors (CircleIndex a b)) :
    colorAssignment (ofColors p) = p := by
  cases a <;> cases b <;> rw [ofColors] <;> funext i
  · cases i <;> cases p false <;> cases p true <;> rfl
  · cases i; cases p () <;> rfl
  · cases i; cases p () <;> rfl
  · cases i <;> cases p false <;> cases p true <;> rfl

def colorEquiv (a b) : SaddleBasis a b ≃ Colors (CircleIndex a b) where
  toFun := colorAssignment
  invFun := ofColors
  left_inv := ofColors_colorAssignment
  right_inv := colorAssignment_ofColors

lemma colorAssignment_degree (x : SaddleBasis a b) :
    DiskBasis.degree (doubleColoringEquiv a b) (colorAssignment x) = q x := by
  unfold DiskBasis.degree
  have h : Fintype.card PairEnds = 2 := by rw [← Fintype.card_congr pairEndEquiv]; simp
  rw [h]
  cases x <;> try cases a
  all_goals simp [colorAssignment, degree, CircleIndex, dotDegree, q, representativeEnd]
  all_goals rename_i t; cases t <;> decide

lemma colorAssignment_colorValue (x : SaddleBasis a b) (p : Colors (CircleIndex a b)) :
    Skein.Lee.Complexes.Matching.boundaryFactor (colors b (p ∘ circleOfEnd a b)).L * monomial (colorAssignment x) p =
    colorValue (p ∘ circleOfEnd a b) x := by
  unfold Skein.Lee.Complexes.Matching.boundaryFactor
  rw [← pairEndEquiv.prod_comp, Fintype.prod_bool, colors_L, colors_L]
  cases x
  case' dot t => cases t
  all_goals try cases a
  all_goals
    simp [monomial, colorAssignment, CircleIndex, factor, colorValue, representativeEnd, circleOfEnd,
        -leeRoot_sq]
  all_goals field_simp

open scoped Classical

def rawMorphism (x : SaddleBasis a b) : pairSector.matrices (webs b) (webs a) :=
  DiskBasis.basisMatrix (doubleColoringEquiv a b) (colorAssignment x)

lemma rawMorphism_entry (x : SaddleBasis a b) (p q : Bool → Color) :
    rawMorphism x (colors a p) (colors b q) =
      if q = p then colorValue p x else 0 := by
  by_cases h : Skein.Lee.Complexes.Matching.SameEnds (colors b q) (colors a p)
  · obtain rfl : q = p := colors_diag h
    obtain ⟨z, rfl⟩ := factors_through_circleOfEnd h
    have t :=
      DiskBasis.boundaryFactor_mul_normalizedEntries (doubleColoringEquiv a b)
        (DiskBasis.basisMatrix (doubleColoringEquiv a b) (colorAssignment x)) z
    rw [DiskBasis.normalizedEntries_basisMatrix] at t
    rw [ite_eq_left rfl, ← colorAssignment_colorValue x z]
    exact t.symm
  · have zero : rawMorphism x (colors a p) (colors b q) = 0 :=
      DiskBasis.basisMatrix_mem_weighted _ _ _ _ h
    rw [zero]
    split_ifs with hq
    · subst q
      rw [colors_align, not_or] at h
      cases x
      case identityWord => exact absurd rfl h.1
      case dot => exact absurd rfl h.1
      case top => exact absurd rfl h.1
      all_goals simp [colorValue, h.2]
    · rfl

lemma rawMorphism_id : rawMorphism (identityWord (a := a)) = 1 := by
  ext i j
  obtain ⟨p, rfl⟩ := (colors a).surjective i
  obtain ⟨q, rfl⟩ := (colors a).surjective j
  rw [rawMorphism_entry, Matrix.one_apply]
  simp [colorValue, eq_comm]

private lemma rawMorphism_sum (xs : List (SaddleBasis a b)) (p q : Bool → Color) :
    (xs.map rawMorphism).sum (colors a p) (colors b q) =
      if q = p then (xs.map (colorValue p)).sum else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, Matrix.add_apply, rawMorphism_entry, ih]
    split_ifs <;> simp

lemma rawMorphism_mul (x : SaddleBasis a b) (y : SaddleBasis b c) :
    rawMorphism x * rawMorphism y = ((coloredProduct x y).map rawMorphism).sum := by
  ext i j
  obtain ⟨p, rfl⟩ := (colors a).surjective i
  obtain ⟨q, rfl⟩ := (colors c).surjective j
  rw [rawMorphism_sum, coloredProduct_colorValue, Matrix.mul_apply,
    Finset.sum_eq_single_of_mem (colors b p) (Finset.mem_univ _)]
  · rw [rawMorphism_entry, rawMorphism_entry, ite_eq_left rfl]
    split_ifs <;> simp
  · intro k _ hk
    obtain ⟨r, rfl⟩ := (colors b).surjective k
    rw [rawMorphism_entry, ite_eq_right (fun e => hk (congrArg _ e)), zero_mul]

/-- Special-fiber basis adapted to colors. -/
def webBasis (a b) : Basis (SaddleBasis a b) ℂ
    (pairCategory.cohomology (webObject (webs b)) (webObject (webs a))) :=
  ((DottedBasis.basis (doubleColoringEquiv a b) (DottedBasis.special _)).reindex
    (colorEquiv a b).symm).map homologyEquiv

private lemma over_wide {x : SaddleBasis a b} {p : ℤ}
    (h : q x ≤ p ∧ (p - q x) % 4 = 0) :
    IsPolynomialAt p (rawMorphism x) := by
  let n := ((p - q x) / 4).toNat
  have hc : DottedBasis.degree (doubleColoringEquiv a b) (colorAssignment x) n = p := by
    rw [DottedBasis.degree, colorAssignment_degree]
    unfold n
    omega
  rw [← hc]
  exact DottedBasis.inDegree_cell ..

lemma over_rawMorphism (x : SaddleBasis a b) : IsPolynomialAt (q x) (rawMorphism x) :=
  over_wide (by simp)

lemma webBasis_eval (x : SaddleBasis a b) :
    webBasis a b x = homologyEquiv (ofMatrix .special (over_rawMorphism x)) := by
  rw [webBasis, Basis.map_apply, Basis.reindex_apply, DottedBasis.basis_apply, DottedBasis.monomial]
  apply congrArg
  apply ofMatrix_congr
  · change DottedBasis.degree _ (colorAssignment x) 0 = _
    simpa [DottedBasis.degree] using colorAssignment_degree x
  rfl

private lemma webBasis_sum (p : ℤ) (xs : List (SaddleBasis a b))
    (h : ∀ x ∈ xs, q x ≤ p ∧ (p - q x) % 4 = 0) :
    ∃ hsum : IsPolynomialAt p (xs.map rawMorphism).sum,
      homologyEquiv (ofMatrix .special hsum) =
        Algebra.Graded.KoszulDuality.extend ((xs.map fun x => if q x = p then ⌜x⌝ else 0).sum) (webBasis a b) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    refine ⟨isPolynomialAt_zero .., ?_⟩
    rw [show ofMatrix .special _ = (0 : pairModel.homComplex (webs b) (webs a)) from homClass_zero _
        p]
    simp
  | cons x xs ih =>
    obtain ⟨ws, e⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have wx := over_wide (h x (by simp))
    simp only [List.map_cons, List.sum_cons]
    refine ⟨wx.add ws, ?_⟩
    have add : ofMatrix .special (wx.add ws) = ofMatrix .special wx + ofMatrix .special ws :=
      homClass_add _ _ _
    rw [add, map_add, e, Algebra.Graded.KoszulDuality.extend_add]
    split_ifs with he
    · subst p
      rw [← webBasis_eval]
      simp
    have wx' : IsPolynomialAt (p-4) (rawMorphism x) := over_wide (by
      have := h x (by simp)
      omega)
    rw [show ofMatrix .special wx = 0 from (homClass_special wx).2 wx']
    simp

lemma webBasis_mul (x : SaddleBasis a b) (y : SaddleBasis b c) :
    webBasis a b x ⋄ webBasis b c y = Algebra.Graded.KoszulDuality.extend (SaddleBasis.comp x y) (webBasis a c) := by
  rw [webBasis_eval, webBasis_eval, ← homologyEquiv_mul, ofMatrix_mul, ← coloredProduct_zero]
  obtain ⟨w, e⟩ := webBasis_sum _ _ (coloredProduct_grade x y)
  rw [← e]
  exact congrArg _ (ofMatrix_congr _ _ rfl (rawMorphism_mul x y))

def basedWebPair : BasedPair (S := pairCategory) (fun a => webObject (webs a)) where
  basis := webBasis
  gr x := by
    rw [webBasis_eval]
    exact gr_homologyEquiv (loc_ofMatrix _)
  one a := by
    rw [webBasis_eval, ← homologyEquiv_e, e_ofMatrix]
    exact congrArg _ (ofMatrix_congr _ _ rfl rawMorphism_id)
  mul := webBasis_mul

end SaddleBasis

def basedPair : BasedPair (diagramObj generatingFamily) :=
  diagramObj_generatingFamily.symm ▸ SaddleBasis.basedWebPair

end Jet.ThroughPair.SaddleAlgebra

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Jet.ThroughPair

open SaddleAlgebra

private lemma massey_basis :
    MeridianTrace.CupCap.HasDualityBases SaddleAlgebra.generatingFamily where
  concentrated := degreeZero_generatingFamily
  exists_bases m h := SaddleAlgebra.exists_dual_bases m basedPair CircleSplitting.pairing h detects_massey_class

def generatingPair : GeneratingPair Skein.SignedDisk.webSectors.zero.toSector twoPointRow where
  matching := cupCap
  massey_basis := massey_basis
  generates := generatingFamily_gen

end Jet.ThroughPair

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Jet.ThroughPair
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG.Massey

abbrev HasMasseyClass {I : Type} (A : Morita.IndexedCategory I) (x : I) :=
  Nonempty (NonzeroTriple (A.endAlgebra x))

lemma hasMasseyClass_of_fullyFaithful {I J : Type} {A : Morita.IndexedCategory I}
    {B : Morita.IndexedCategory J} {f : I → J}
    (F : Morita.QuasiFunctor A B f) (h : F.FullyFaithful) (x : I) :
    HasMasseyClass B (f x) → HasMasseyClass A x :=
  pullback_nonzeroTriple (F.endAt x) (Morita.ConeBound.of_bij (h x x))

section
open Function
variable {I : Type} {A : Morita.IndexedCategory I} {x y : I} (e : A.bundled.Iso x y)

private def cornerEquiv : Morita.AlgebraMorphism (A.endAlgebra x) (A.endAlgebra y) where
  bimodule := A.diagonal.sub (fun _ => x) (fun _ => y)
  mark _ := e.inv
  degree_mark _ := e.inv_degree
  universal _ _ := show Bijective (fun u : A.cohomHom y y => e.inv ⋄ u) from
    bijective_iff_has_inverse.mpr
      ⟨fun v => e.val ⋄ v,
       fun u => show _ ⋄ _ = u by rw [← Morita.cohomComp_assoc,e.inverse_laws.1,Morita.id_cohomComp],
       fun v => show _ ⋄ _ = v by rw [← Morita.cohomComp_assoc,e.inverse_laws.2,Morita.id_cohomComp]⟩

include e in
lemma hasMasseyClass_of_iso : HasMasseyClass A y → HasMasseyClass A x := by
  let F := cornerEquiv e
  refine pullback_nonzeroTriple F (Morita.ConeBound.of_bij
      ((Bijective.of_comp_iff' (F.universal () ()) _).mp ?_))
  simp only [Function.comp_def, F.lift_mark]
  change Bijective (fun u : A.cohomHom x x => u ⋄ e.inv)
  exact bijective_iff_has_inverse.mpr
    ⟨fun v => v ⋄ e.val,
     fun u => show _ ⋄ _ = u by rw [Morita.cohomComp_assoc,e.inverse_laws.2,Morita.cohomComp_id],
     fun v => show _ ⋄ _ = v by rw [Morita.cohomComp_assoc,e.inverse_laws.1,Morita.cohomComp_id]⟩

end
open MeridianTrace JetBounds Skein.EnhancedSewing Annulus.ParallelCores AnnularWords
  Skein.SignedDisk
variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}

lemma through_pair_of_corner (l : PlateComparison D) (w : CyclicPresentation) (v : w.RealizesJoin R)
    (shine : ∀ p : OrderedConfig, p.boundaryList = twoPointRow →
        HasMasseyClass w.target.bundled.underlying (w.markedObject p)) :
    HasMasseyWitness D := by
  let p := l.keys .lifted dualPair
  have h : p.boundaryList = twoPointRow := by
    rw [show p.boundaryList = (words p).list.map SignedPoint.single by rw [Signs.list, List.map_ofFn]; rfl]
    unfold p
    rw [l.words_eq]
    rfl
  exact hasMasseyClass_of_fullyFaithful (l.op .lifted).underlying (l.fullyFaithful .lifted) ((D.model .lifted).words.obj dualPair) <|
    hasMasseyClass_of_iso (l.iso .lifted dualPair) <|
    hasMasseyClass_of_fullyFaithful v.link v.ff p (shine p h)

end Jet.ThroughPair

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.ThroughPair
open Skein Skein.TangleCategory Skein.SignedDisk Skein.EnhancedSewing OAI.CategoryTheory.DG
open MeridianTrace MeridianTrace.CupCap MeridianTrace.DotAction MeridianTrace.DotAction.CyclicAction

lemma thick : UniversalFullFaithfulness := by
  intro _ p X
  have h := (DGGrothendieck.moritaHocolim_modules (OuterDotAction.firstCocone p X)).mp
    (VertexString.isCocone_first p X)
  exact ⟨h.faithful, h.full⟩

lemma corner_massey_class (w : CyclicPresentation) (p : OrderedConfig)
    (a : DiskTangle p p)
    (b : GeneratorData w.diagram (w.markedArrow a))
    (s : ActionComparison b (w.throughObject p)) :
    HasMasseyClass w.target.bundled.underlying (w.markedObject p) :=
  s.opus thick w.cocone
    (BarGluing.SpanBaseChange.span w.segal w.rigid w.colim _ _).fst

variable {K : BallOperations} {T : TangleOperations} {P : TangleCategories} {p : OrderedConfig}

def pairGenerators (T : TangleOperations) (a : DiskTangle p p) : Multiplicity → DiskTangle p p
  | .zero => T.unit p.config
  | .one => a
  | .two => (T.stack ..).obj a a

section
variable {w : CyclicPresentation} (n : w.RealizesActions T P)

include n in
lemma generators_compatible (a : DiskTangle p p) (i : Multiplicity) :
    (w.action p p).bundled.Isomorphic (w.pin p p (pairGenerators T a i))
      (generator w.diagram (w.markedArrow a) i) := by
  cases i
  · exact (n.unit p).symm
  · exact CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.refl _ _
  · exact (n.composite_iso_stack a a).symm

variable {R : PhasedCategories} {r : EnhancedSewing.FilmEvaluation K R} (o : MeridianModel T P r)

lemma transport_corner_class (a : DiskTangle p p)
    (h : GeneratingDualityBases (S := (P.cell p.config p.config).bundled) (pairGenerators T a)) :
    HasMasseyClass o.cyclicPresentation.target.bundled.underlying
      (o.cyclicPresentation.markedObject p) := by
  have hm := generators_compatible o.realizesActions a
  have z := (generatingDualityBases_iff ⟨_, o.realizesActions.place p p⟩ (o.realizesActions.ff p p)
    (o.realizesActions.gen p p) hm).mp h
  let b : GeneratorData o.cyclicPresentation.diagram (o.cyclicPresentation.markedArrow a) :=
    ⟨o.cyclicPresentation.segal, z.2, z.1⟩
  obtain ⟨s⟩ :=
    nonempty_actionComparison b (o.cyclicPresentation.insertionPair p p)
      (o.realizesSheets.equivalentToTrivial p p)
    (fun t => ⟨_, hm (multiplicity t)⟩)
  exact corner_massey_class o.cyclicPresentation p a b s

end

section
variable {F : SignedDisk.Sector}

lemma image_generator (V : TangleAction K T F)
    (m : PlanarMatching p.boundaryList p.boundaryList) (a : DiskTangle p p)
    (h : (F.field p p).Isomorphic (V.obj a) (F.matching m))
    (i : Multiplicity) :
    (F.field p p).Isomorphic (V.obj (pairGenerators T a i)) (layer F m i) := by
  cases i
  · exact ⟨(V.unit p).symm⟩
  · exact h
  · have l := (V.chainIso (.stack p p p) a a).symm
    exact ⟨l.trans (CategoryTheory.BigradedDG.Morita.CohomologyIso.onPair
          (F.stack p.boundaryList p.boundaryList p.boundaryList) h.some h.some)⟩

variable {z : Placements K} {c : FilmComposition K}
    {V : TangleAction K z.toTangleOperations F}
    {M : TangleComparison c z V}
    {R : PhasedCategories} {r : EnhancedSewing.FilmEvaluation K R}

private lemma transport_basis {I : Type} {A B : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    (k : CategoryTheory.BigradedDG.Morita.QuasiFunctor A B id) (h : k.FullyFaithful)
    {x : Multiplicity → I} (g : GeneratingDualityBases (S := A.bundled) x) :
    GeneratingDualityBases (S := B.bundled) x :=
  (generatingDualityBases_iff (S := A.bundled) (T := B.bundled) ⟨_, k⟩ h (fun _ l i => l i)
    (fun _ => CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.refl ..)).mp g

lemma massey_class_of_generators
    (h : WebComparison M) (s : DiskExtension h.base)
    (o : MeridianModel z.toTangleOperations s.categories r)
    (g : GeneratingPair F p.boundaryList)
    (a : DiskTangle p p)
    (t : (F.field p p).Isomorphic (V.obj a) (F.matching g.matching)) :
    HasMasseyClass o.cyclicPresentation.target.bundled.underlying
      (o.cyclicPresentation.markedObject p) := by
  have gold :
      GeneratingDualityBases (S := (h.base.diagramCategory p.config p.config).bundled)
        (pairGenerators z.toTangleOperations a) :=
    (generatingDualityBases_iff ⟨_, h.read p p⟩ (h.readFF p p) (V.gen p p)
      (image_generator V _ a t)).mpr ⟨g.massey_basis, g.generates⟩
  exact transport_corner_class o a (transport_basis (s.diskComparison _ _) (s.cmpFF _ _) gold)

end

open JetBounds AnnularWords Annulus.ParallelCores

variable {z : Placements K} {c : FilmComposition K}
    {V : TangleAction K z.toTangleOperations webSectors.zero.toSector}
    {M : TangleComparison c z V}
    {R : PhasedCategories} {r : EnhancedSewing.FilmEvaluation K R}
    {b : CylinderOps} {D : AnnularModel R b}

theorem through_pair_of_generators (d : TangleCategory.FramingComparison V)
    (h : WebComparison M) (s : DiskExtension h.base)
    (o : MeridianModel z.toTangleOperations s.categories r)
    (l : PlateComparison D) :
    HasMasseyWitness D := by
  apply through_pair_of_corner l o.cyclicPresentation o.bound
  intro p e
  let g : GeneratingPair webSectors.zero.toSector p.boundaryList := e.symm ▸ generatingPair
  have alt := Generators.constantBoundaryColor_keys p true (by
    rw [e]
    intro i hi
    change i < 2 at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl)
  have := Writhe.framingLaws
  obtain ⟨a, t⟩ := Generators.realize_uniform_matching d alt alt g.matching
  exact massey_class_of_generators h s o g a t

end Jet.ThroughPair

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

set_option backward.isDefEq.respectTransparency false

namespace Jet

theorem through_pair_massey_product : JetBounds.HasMasseyWitness Annulus.parallelCores :=
  ThroughPair.through_pair_of_generators Skein.SignedDisk.markedRealization.toFramingComparison
    Excision.markedDiskTheory Excision.chamberTheory Annulus.ParallelCores.cutTraceData
    Annulus.ParallelCores.plateComparison

end Jet

end OAI.Geometry.ExoticSphere
