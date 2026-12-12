import OAI.Geometry.ExoticSphere.Jet.GeneratingPair
import OAI.Geometry.ExoticSphere.Jet.SaddleAlgebra
import OAI.Geometry.Skein.SignedDisk.WebSector

/-!
The two signed matchings and the stacked cup-cap determine the objects for the saddle calculation.
-/

namespace OAI.Geometry.ExoticSphere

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

abbrev pairGauge := boundaryDegree twoPointRow

abbrev PairMatching := Skein.SignedDisk.PlanarMatching twoPointRow twoPointRow

abbrev PairEnds := BoundaryEnds pairGauge pairGauge

abbrev pairBoundary := boundary pairGauge.size

def incomingEnd : pairBoundary.incoming := ⟨⟨0, by decide⟩, by decide⟩

def outgoingEnd : pairBoundary.outgoing := ⟨⟨1, by decide⟩, by decide⟩

theorem ls_eq : ∀ i : pairBoundary.incoming, i = incomingEnd := by
  rintro ⟨(i : Fin 2), h⟩
  fin_cases i
  · rfl
  · exact absurd h (by decide)

theorem rs_eq : ∀ i : pairBoundary.outgoing, i = outgoingEnd := by
  rintro ⟨(i : Fin 2), h⟩
  fin_cases i
  · exact absurd h (by decide)
  · rfl

def pairEndEquiv : Bool ≃ PairEnds where
  toFun := fun b => cond b (.inr outgoingEnd) (.inl incomingEnd)
  invFun := Sum.elim (fun _ => false) (fun _ => true)
  left_inv := by intro b; cases b <;> rfl
  right_inv := by
    rintro (i|i)
    · exact congrArg Sum.inl (ls_eq i).symm
    · exact congrArg Sum.inr (rs_eq i).symm

private def adjacentPair : PairMatching where
  ok := rfl
  mate := (![1, 0, 3, 2] : Fin 4 → Fin 4)
  symm := by unfold Involutive; decide
  free := by decide
  planar := by decide

private def nestedPair : PairMatching where
  ok := rfl
  mate := (![3, 2, 1, 0] : Fin 4 → Fin 4)
  symm := by unfold Involutive; decide
  free := by decide
  planar := by decide

private def throughMatching : Skein.SignedDisk.WebSector.Matching pairGauge pairGauge where
  arc := .refl _
  balanced := rfl
  planar := (through pairGauge).planar

private theorem exists_cupCap : ∃ m : PairMatching, toMatching m ≠ throughMatching := by
  by_contra! h
  have he : adjacentPair = nestedPair :=
    (Matching.matching ..).symm.injective ((h adjacentPair).trans (h nestedPair).symm)
  exact (show adjacentPair.mate (0 : Fin 4) ≠ nestedPair.mate (0 : Fin 4) by decide)
    (by rw [he])

def cupCap := exists_cupCap.choose

private theorem nontrivial_swaps {x : Skein.SignedDisk.WebSector.Matching pairGauge pairGauge}
    (h : x ≠ throughMatching) (b : Bool) :
    x.arc (pairEndEquiv b) = pairEndEquiv (!b) := by
  obtain ⟨i, hi⟩ := pairEndEquiv.surjective (x.arc (pairEndEquiv false))
  obtain ⟨j, hj⟩ := pairEndEquiv.surjective (x.arc (pairEndEquiv true))
  have hij : i ≠ j :=
    fun e => Bool.false_ne_true (pairEndEquiv.injective (x.arc.injective (by rw [← hi, e, hj])))
  cases i <;> cases j <;> try contradiction
  · exfalso
    apply h
    apply Matching.ext
    ext g
    obtain ⟨(_|_),rfl⟩ := pairEndEquiv.surjective g
    · exact hi.symm
    · exact hj.symm
  cases b
  · exact hi.symm
  · exact hj.symm

def matching :
    MeridianTrace.CupCap.Diagram → Skein.SignedDisk.WebSector.Matching pairGauge pairGauge
  | .through => throughMatching
  | .cupCap => toMatching exists_cupCap.choose

theorem arc_cupCap (b) : (matching Diagram.cupCap).arc (pairEndEquiv b) = pairEndEquiv (!b) :=
  nontrivial_swaps exists_cupCap.choose_spec b

theorem matching_surj : Surjective matching := by
  intro x
  by_cases h : x = throughMatching
  · exact ⟨Diagram.through, h.symm⟩
  refine ⟨Diagram.cupCap, Matching.ext ?_⟩
  ext g
  obtain ⟨i, rfl⟩ := pairEndEquiv.surjective g
  rw [arc_cupCap, nontrivial_swaps h]

abbrev pairSector := rowModel twoPointRow twoPointRow

abbrev pairCategory := pairSector.complexes .special

abbrev pairModel := pairSector.category .special

abbrev webObject := pairSector.web .special

abbrev webs : MeridianTrace.CupCap.Diagram → pairSector.Obj := fun a => (matching a).web

def generatingFamily : MeridianTrace.CupCap.Multiplicity → pairCategory :=
  ThroughPair.layer Skein.SignedDisk.webSectors.zero.toSector cupCap

theorem diagramObj_generatingFamily :
    diagramObj generatingFamily = fun a => webObject (webs a) := by
  funext a
  cases a <;> rfl

theorem generatingFamily_gen : pairCategory.Generates (diagramObj generatingFamily) := by
  rw [diagramObj_generatingFamily]
  intro M h
  apply Skein.SignedDisk.webSectors.zero.gen twoPointRow twoPointRow M
  intro m
  obtain ⟨a, ha⟩ := matching_surj (toMatching m)
  have e : Skein.SignedDisk.webSectors.zero.matching m = webObject (webs a) :=
    congrArg (fun x : Skein.SignedDisk.WebSector.Matching pairGauge pairGauge => webObject x.web)
      ha.symm
  rw [e]
  exact h a

abbrev matchingGraph (a : MeridianTrace.CupCap.Diagram) :
    Complexes.Matching PairEnds PairEnds :=
  (matching a).web.diagram

variable {a b : MeridianTrace.CupCap.Diagram} {U V : Type}

def colors (a : MeridianTrace.CupCap.Diagram) : (Bool → U) ≃ (matchingGraph a).Coloring U where
  toFun p := (matching a).pairingEquiv.coloringEquiv _ (p ∘ pairEndEquiv.symm, Empty.elim)
  invFun s := s.L ∘ pairEndEquiv
  left_inv p := by
    dsimp only
    rw [Matching.Components.left_extend]
    ext; simp
  right_inv s := by
    apply Matching.ThroughMatching.unique (matching a).pairingEquiv
    rw [Matching.Components.left_extend]
    ext; simp

theorem colors_L (p : Bool → U) (t : Bool) :
    (colors a p).L (pairEndEquiv t) = p t :=
  congrFun ((colors a).symm_apply_apply p) _

theorem map_colors (p : Bool → U) (f : U → V) :
    (colors a p).recolor f = colors a (f ∘ p) := by
  apply (colors a).symm.injective
  rw [Equiv.symm_apply_apply]
  funext t
  exact congrArg f (colors_L p t)

theorem colors_RI (p : Bool → U) (t : Bool) :
    (colors Diagram.through p).R (pairEndEquiv t) = p t :=
  ((matching Diagram.through).pairingEquiv.across _ _).symm.trans (colors_L p t)

theorem colors_RC (p : Bool → U) (t : Bool) :
    (colors Diagram.cupCap p).R (pairEndEquiv t) = p (!t) := by
  have h := (matching Diagram.cupCap).pairingEquiv.across (colors Diagram.cupCap p) (pairEndEquiv (!t))
  rw [arc_cupCap, Bool.not_not, colors_L] at h
  exact h.symm

theorem colors_diag {p q : Bool → U}
    (h : Skein.Lee.Complexes.Matching.SameEnds (colors a p) (colors b q)) : p = q := by
  funext t
  rw [← colors_L (a := a) p t, h.1, colors_L]

theorem colors_align (p : Bool → U) :
    Skein.Lee.Complexes.Matching.SameEnds (colors b p) (colors a p) ↔ a = b ∨ p false = p true := by
  constructor
  · intro h
    have e := congrFun h.2 (pairEndEquiv false)
    cases a <;> cases b <;> try exact Or.inl rfl
    · rw [colors_RC, colors_RI] at e; exact Or.inr e.symm
    · rw [colors_RC, colors_RI] at e; exact Or.inr e
  rintro (rfl|h)
  · exact ⟨rfl, rfl⟩
  constructor
  · ext g
    obtain ⟨t, rfl⟩ := pairEndEquiv.surjective g
    rw [colors_L, colors_L]
  · ext g
    obtain ⟨t, rfl⟩ := pairEndEquiv.surjective g
    cases a <;> cases b <;> cases t <;> simp [colors_RC, colors_RI, h]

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

abbrev cup := (matching Diagram.cupCap).web

abbrev doubleCup := cup.stack cup

section

variable {U V : Type}

private def constantBoundary (x : U) : List U :=
  boundaryList (n := pairGauge.size) (fun _ => x)

private theorem constantBoundary_inj : Injective (constantBoundary (U := U)) :=
  fun _ _ e => congrFun (boundaryColors_inj e) (pairEndEquiv false)

private def cupColoring (x y : U) : cup.Coloring U :=
  colors Diagram.cupCap (fun i => cond i y x)

private lemma cupColoring_w (x y : U) : leftBoundary (cupColoring x y) = constantBoundary x := by
  apply congrArg boundaryList
  funext i
  obtain ⟨(_|_),rfl⟩ := pairEndEquiv.surjective i
  · exact colors_L (a := Diagram.cupCap) (fun i => cond i y x) false
  · exact colors_RC (fun i => cond i y x) true

private lemma cupColoring_e (x y : U) : rightBoundary (cupColoring x y) = constantBoundary y := by
  apply congrArg boundaryList
  funext i
  obtain ⟨(_|_),rfl⟩ := pairEndEquiv.surjective i
  · exact colors_RC (fun i => cond i y x) false
  · exact colors_L (a := Diagram.cupCap) (fun i => cond i y x) true

private lemma cupColoring_surj (s : cup.Coloring U) : ∃ x y, cupColoring x y = s := by
  obtain ⟨p, rfl⟩ := (colors Diagram.cupCap).surjective s
  exact ⟨p false, p true, congrArg (colors Diagram.cupCap) (by funext i; cases i <;> rfl)⟩

private lemma map_cupColoring (f : U → V) (x y : U) :
    (cupColoring x y).recolor f = cupColoring (f x) (f y) := by
  rw [cupColoring, cupColoring, map_colors]
  apply congrArg
  funext i; cases i <;> rfl

private def doubleColoring : (PairEnds → U) × (Unit → U) → doubleCup.Coloring U
  | (f,z) => glueColors (cupColoring (f (pairEndEquiv false)) (z ())) (cupColoring (z ()) (f (pairEndEquiv true))) (by rw [cupColoring_e,cupColoring_w])

private lemma doubleColoring_align (f : PairEnds → U) (z) :
    Skein.Lee.Complexes.Matching.SameEnds (doubleColoring (f, z)) (cupColoring (f (pairEndEquiv false)) (f (pairEndEquiv true))) := by
  rw [Skein.SignedDisk.WebSector.aligned_iff, doubleColoring, leftBoundary_stack,
      rightBoundary_stack, leftColors_glueColors, rightColors_glueColors]
  simp [cupColoring_w, cupColoring_e]

private lemma doubleColoring_L (f : PairEnds → U) (z) : (doubleColoring (f, z)).L = f := by
  rw [(doubleColoring_align f z).1]
  funext i
  obtain ⟨t, rfl⟩ := pairEndEquiv.surjective i
  rw [cupColoring, colors_L]
  cases t <;> rfl

private lemma doubleColoring_bij : Bijective (doubleColoring (U := U)) := by
  constructor
  · rintro ⟨f, z⟩ ⟨f', z'⟩ e
    congr 1
    · rw [← doubleColoring_L f z, e, doubleColoring_L]
    funext _
    have h :=
      congrArg (fun s : doubleCup.Coloring U => rightBoundary
          (Skein.SignedDisk.WebSector.leftColors s)) e
    dsimp only [doubleColoring] at h
    rw [leftColors_glueColors, leftColors_glueColors, cupColoring_e, cupColoring_e] at h
    exact constantBoundary_inj h
  intro s
  obtain ⟨x, c, hx⟩ := cupColoring_surj (Skein.SignedDisk.WebSector.leftColors s)
  obtain ⟨d, y, hy⟩ := cupColoring_surj (Skein.SignedDisk.WebSector.rightColors s)
  have e := seam s
  rw [← hx, ← hy, cupColoring_e, cupColoring_w] at e
  obtain rfl := constantBoundary_inj e
  refine ⟨(fun g => cond (pairEndEquiv.symm g) y x, fun _ => c), stack_ext ?_ ?_⟩
  · simpa [doubleColoring, leftColors_glueColors] using hx
  · simpa [doubleColoring, rightColors_glueColors] using hy

def extraCircleEquiv : Skein.Lee.Complexes.Matching.Components doubleCup.diagram (matching Diagram.cupCap).arc Unit where
  coloringEquiv _ := Equiv.ofBijective _ doubleColoring_bij
  left_extend := doubleColoring_L
  right_eq s := by
    obtain ⟨⟨f, z⟩, rfl⟩ := doubleColoring_bij.2 s
    rw [(doubleColoring_align f z).1, (doubleColoring_align f z).2]
    exact (matching Diagram.cupCap).pairingEquiv.right_eq _
  natural g f z := by
    change (doubleColoring (f, z)).recolor g = doubleColoring (g ∘ f, g ∘ z)
    rw [doubleColoring, doubleColoring]
    exact stack_ext (by rw [leftColors_colorMap, leftColors_glueColors, leftColors_glueColors, map_cupColoring]; rfl)
      (by rw [rightColors_colorMap, rightColors_glueColors, rightColors_glueColors, map_cupColoring]; rfl)

end

def webIso : pairCategory.Iso (webObject doubleCup) (double generatingFamily) :=
  (CategoryTheory.TwistedComplex.componentIso₂
      ((operations.stack twoPointRow twoPointRow twoPointRow).gradedCategory .special) cup cup).iso

namespace CircleSplitting
open scoped Classical

def down (a : Colors Unit) : pairSector.matrices cup doubleCup :=
  Matching.ThroughMatching.loopMatrix _ extraCircleEquiv a

def up (a : Colors Unit) : pairSector.matrices doubleCup cup :=
  (down (Matching.ThroughMatching.complement a)).transpose

lemma projection_degree (a) : IsPolynomialAt (degree a) (down a) :=
  inDegree_turn (matching Diagram.cupCap).pairingEquiv extraCircleEquiv _

lemma inclusion_degree (a) : IsPolynomialAt (-degree a) (up a) := by
  rw [← Matching.ThroughMatching.degree_complement]
  exact inDegree_transpose (projection_degree _)

def colorEquiv : Bool ≃ Colors Unit where
  toFun t _ := t
  invFun f := f ()
  left_inv _ := rfl
  right_inv _ := rfl

lemma raw_total :
    down (colorEquiv false) * up (colorEquiv false) + down (colorEquiv true) *
      up (colorEquiv true) = 1 := by
  have h : ∑ a, down a * up a = 1 :=
    Matching.ThroughMatching.sum_loopMatrix (matching Diagram.cupCap).pairingEquiv extraCircleEquiv
  rw [← colorEquiv.sum_comp, Fintype.sum_bool] at h
  rw [add_comm, h]

def inc (i : Bool) : pairCategory.cohomology (webObject cup) (webObject doubleCup) :=
  homologyEquiv (ofMatrix .special (projection_degree (colorEquiv i)))

def pro (i : Bool) : pairCategory.cohomology (webObject doubleCup) (webObject cup) :=
  homologyEquiv (ofMatrix .special (inclusion_degree (colorEquiv i)))

lemma lower_inclusion_degree : Morita.Homogeneous (0, -1) (CircleSplitting.inc false) := by
  rw [show (-1 : ℤ) = degree (colorEquiv false) by simp [degree, colorEquiv, dotDegree]]
  exact gr_homologyEquiv (loc_ofMatrix _)

lemma upper_projection_degree : Morita.Homogeneous (0, -1) (pro true) := by
  rw [show (-1 : ℤ) = -degree (colorEquiv true) by simp [degree, colorEquiv, dotDegree]]
  exact gr_homologyEquiv (loc_ofMatrix _)

lemma composite_degree_zero (a) : IsPolynomialAt 0 (down a * up a) :=
  add_neg_cancel (degree a) ▸ (inclusion_degree a).mul (projection_degree a)

lemma inc_pro (i : Bool) :
    CircleSplitting.inc i ⋄ pro i = homologyEquiv (ofMatrix .special
        (composite_degree_zero (colorEquiv i))) := by
  rw [CircleSplitting.inc, pro, ← homologyEquiv_mul]
  apply congrArg
  exact (ofMatrix_mul (projection_degree _) (inclusion_degree _)).trans
    (ofMatrix_congr _ _ (add_neg_cancel _) rfl)

lemma total :
    CircleSplitting.inc false ⋄ pro false + CircleSplitting.inc true ⋄ pro true =
      pairCategory.one _ := by
  rw [inc_pro, inc_pro, ← map_add, ← homologyEquiv_e, e_ofMatrix]
  apply congrArg
  exact (homClass_add _ (composite_degree_zero _) (composite_degree_zero _)).symm.trans
    (ofMatrix_congr _ _ rfl raw_total)

lemma hop_total :
    (webIso.val ⋄ CircleSplitting.inc false) ⋄ (pro false ⋄ webIso.inv) +
    (webIso.val ⋄ CircleSplitting.inc true) ⋄ (pro true ⋄ webIso.inv) =
    pairCategory.one _ := by
  have e := congrArg (fun z => webIso.val ⋄ z ⋄ webIso.inv) total
  simpa [Morita.cohomComp_assoc, Morita.BundledCategory.one, webIso.inverse_laws.1] using e

def pairing : SaddleAlgebra.Pairing generatingFamily where
  inLo := webIso.val ⋄ CircleSplitting.inc false
  inHi := webIso.val ⋄ CircleSplitting.inc true
  outLo := pro false ⋄ webIso.inv
  outHi := pro true ⋄ webIso.inv
  total := hop_total
  lo_gr := by
    have h := webIso.degree.mul lower_inclusion_degree
    rw [zero_add] at h
    exact h
  hi_gr := by
    have h := upper_projection_degree.mul webIso.inv_degree
    rw [add_zero] at h
    exact h

end CircleSplitting

private lemma degreeZero_webObject {x y : pairSector.Obj} {d : Algebra.BigradedComplex.Degree}
    (u : pairCategory.cohomology (webObject x) (webObject y)) (hu : Morita.Homogeneous d u)
      (hne : d.1 ≠ 0) : u = 0 := by
  let L := (pairCategory.homComplex (webObject x) (webObject y)).coh.cx
  refine (L.mem_component.mp hu).symm.trans ?_
  clear hu
  obtain ⟨w, rfl⟩ := homologyEquiv.surjective u
  induction w using ofMatrix_ind with
  | tag q f hf =>
    have h : Morita.Homogeneous (0, q) (homologyEquiv (ofMatrix .special hf)) :=
      gr_homologyEquiv (loc_ofMatrix _)
    rw [← L.mem_component.mp h]
    exact L.proj_orthogonal _ _ _ (fun e => hne (congrArg Prod.fst e))
  | add w w' h h' => rw [map_add,map_add,h,h',zero_add]

private theorem degreeZero_generatingFamily_webObject (a : MeridianTrace.CupCap.Multiplicity) :
    ∃ x, Nonempty (pairCategory.Iso (webObject x) (generatingFamily a)) := by
  have k (x : pairSector.Obj) : Nonempty (pairCategory.Iso (webObject x) (webObject x)) :=
    ⟨⟨_, pairCategory.underlying.one_degree _, _, pairCategory.underlying.one_degree _, Morita.id_cohomComp _, Morita.id_cohomComp _⟩⟩
  cases a
  · exact ⟨_, k (webs Diagram.through)⟩
  · exact ⟨_, k (webs Diagram.cupCap)⟩
  exact ⟨doubleCup, ⟨webIso⟩⟩

lemma degreeZero_generatingFamily (a b : MeridianTrace.CupCap.Multiplicity)
    (g : Algebra.BigradedComplex.Degree) (u : pairCategory.cohomology (generatingFamily a)
      (generatingFamily b))
    (hu : Morita.Homogeneous g u) (hne : u ≠ 0) : g.1 = 0 := by
  obtain ⟨x, ⟨s⟩⟩ := degreeZero_generatingFamily_webObject a
  obtain ⟨y, ⟨t⟩⟩ := degreeZero_generatingFamily_webObject b
  have h := t.inv_degree.mul (hu.mul s.degree)
  rw [add_zero, zero_add] at h
  by_contra! n
  have w := degreeZero_webObject _ h n
  apply hne
  rw [← Morita.id_cohomComp u, ← t.inverse_laws.1, Morita.cohomComp_assoc, ← Morita.cohomComp_id u,
      ← s.inverse_laws.1,
      ← Morita.cohomComp_assoc u, ← Morita.cohomComp_assoc t.inv, w]
  simp

end Jet.ThroughPair.SaddleAlgebra

end

end OAI.Geometry.ExoticSphere
