import OAI.CategoryTheory.BigradedDG.Morita.ConeEmbedding
import OAI.Geometry.Skein.SignedDisk.Generators.PlanarCriterion

/-!
Removing circles decomposes a web into shifted matchings in both sectors.
-/

namespace OAI.Geometry.Skein.SignedDisk.Generators

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

set_option backward.isDefEq.respectTransparency false
open OAI.CategoryTheory.TwistedComplex OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {t : Base} {S T U : CategoryTheory.BigradedDG.Morita.BundledCategory}

open OAI.CategoryTheory.DGCat.TwistedComplex

variable {I J K : Type}

section

variable {g : I → S} {x y : S}

lemma GeneratedByCones.eLoose (h : unit S x = 0) : GeneratedByCones g x := by
  refine .zero _ ((Represents.unit ..).unique ?_)
  rw [h]
  exact ⟨_, (S.homComplex x x).cl_zero (map_zero _)⟩

lemma GeneratedByCones.turnMove (h : GeneratedByCones g x) (p : S.Iso x y) : GeneratedByCones g y :=
  h.shift (d := 0) ⟨p.val, p.inv, p.degree, by rw [neg_zero]; exact p.inv_degree, p.inverse_laws⟩

lemma GeneratedByCones.map (h : GeneratedByCones g x) {g' : J → T}
    (F : S ⥤₀ T) (l : ∀ i, GeneratedByCones g' (F.obj (g i))) :
    GeneratedByCones g' (F.obj x) := by
  induction h with
  | start => apply l
  | zero x h => exact .zero _ (by rw [← map_one_h,h,map_zero])
  | @shift a b d _ p ih =>
    exact ih.shift (d := d) ⟨StrictFunctor.mapCohomology F p.val,
        StrictFunctor.mapCohomology F p.inv,
      (StrictFunctor.mapCohomology F).map_degree p.gr, (StrictFunctor.mapCohomology F).map_degree p.grInv,
      by rw [← map_mul_h,p.cancel.1,map_one_h],
      by rw [← map_mul_h,p.cancel.2,map_one_h]⟩
  | cone p _ _ a b => exact .cone (CategoryTheory.BigradedDG.Morita.Saturation.MappingCone.map p F) a b

end

namespace GeneratedByCones

variable {g : I → twisted S}

private def ClosedUnderFrame (g : I → twisted S) (J : Type) [Fintype J] : Prop :=
  ∀ (a : J → twisted S) (fee : J → Degree), (∀ j, GeneratedByCones g (a j)) →
    ∃ (x : twisted S) (p : CategoryTheory.TwistedComplex.Decomposition x a fee),
      GeneratedByCones g x ∧ ∀ j, ∂₀ (p.incl j) = 0

private lemma reindex [Fintype J] [Fintype K] (e : J ≃ K)
    (h : ClosedUnderFrame g J) : ClosedUnderFrame g K := by
  intro a fee w
  obtain ⟨x, p, l, d⟩ := h (a ∘ e) (fee ∘ e) (fun _ => w _)
  refine ⟨x, ?_⟩
  rw [show a = (a ∘ e) ∘ e.symm by ext; simp,
    show fee = (fee ∘ e) ∘ e.symm by funext; simp]
  exact ⟨p.reindex e.symm, l, fun _ => d _⟩

private lemma sigma (K : Bool → Type) [∀ i, Fintype (K i)]
    (h : ∀ i, ClosedUnderFrame g (K i)) : ClosedUnderFrame g (Sigma K) := by
  intro a fee s
  choose x p l d using fun i => h i (fun j => a ⟨i, j⟩) (fun j => fee ⟨i, j⟩)
    (fun j => s _)
  obtain ⟨z, o⟩ := CategoryTheory.TwistedComplex.cone (x := x false) (y := x true) 0 (Submodule.zero_mem _) (map_zero _)
  have e :
      ∃ q : CategoryTheory.TwistedComplex.Decomposition z x (fun _ => 0), ∀ i, ∂₀ (q.incl i) =
        0 := by
    rw [show x = (fun i => cond i (x true) (x false)) by funext i; cases i <;> rfl]

    refine ⟨.two o, ?_⟩
    rintro (_|_)
    · exact o.d_inl.trans (map_zero _)
    · exact o.d_inr
  obtain ⟨q, w⟩ := e
  refine ⟨z, (q.sigma p).refit (fun _ => (zero_add _).symm),
    .cone o (l _) (l _), fun ⟨i, j⟩ => ?_⟩
  change ∂₀ (q.incl i ⊚₀ (p i).incl j) = 0
  rw [d_mul (q.degree _), w, d, zero_mul, map_zero, smul_zero, add_zero]

private lemma unit : ClosedUnderFrame g Unit := by
  intro a fee s
  obtain ⟨y, b⟩ := chooseShift (a ()) (fee ())
  rw [show a = (fun _ => a ()) from rfl, show fee = (fun _ => fee ()) from rfl]
  exact ⟨y, .shifted b, (s _).shift (changeOf b), fun _ => b.hom_closed⟩

private lemma bundles (J : Type) [Fintype J] : ClosedUnderFrame g J := by
  refine Fintype.induction_empty_option (P := ClosedUnderFrame g) ?_ ?_ ?_ _
  · intro _ _ _ e h
    exact @reindex _ _ _ _ _ (_) _ e h

  · intro a fee _
    obtain ⟨x, h⟩ := zeroObject S
    let p : CategoryTheory.TwistedComplex.Decomposition x a fee :=
      ⟨fun j => j.elim, fun j => j.elim, fun j => j.elim, fun j => j.elim,
        fun j => j.elim,fun {j} => j.elim,by rw [h,Fintype.sum_empty]⟩
    exact ⟨x, p, .eLoose h, fun j => j.elim⟩
  · intro W _ h
    let K (i : Bool) := cond i Unit W
    let : ∀ i, Fintype (K i) := Bool.rec (motive := fun i => Fintype (K i))
      (inferInstance : Fintype W) (inferInstance : Fintype Unit)

    let e : Sigma K ≃ Option W :=
      ⟨fun | ⟨true,_⟩ => none | ⟨false,j⟩ => some j,
        fun | none => ⟨true,()⟩ | some j => ⟨false,j⟩,
        by rintro ⟨(_|_),_⟩ <;> rfl, by rintro (_|_) <;> rfl⟩
    exact reindex e (sigma _ (fun | false => h | true => GeneratedByCones.unit))

lemma bundle_lift [Fintype J] {a : J → twisted S} {fee : J → Degree} {x : twisted S}
    (p : CategoryTheory.TwistedComplex.Decomposition x a fee) (d : ∀ j, ∂₀ (p.incl j) = 0)
      (h : ∀ j, GeneratedByCones g (a j)) :
    GeneratedByCones g x := by
  obtain ⟨y, q, l, w⟩ := bundles J a fee h
  exact l.turnMove (q.lift p (fun _ _ => by simp [Decomposition.twist, d, w])).iso

lemma complete (h : ∀ x, GeneratedByCones g (singleton x)) : ∀ y, GeneratedByCones g y :=
  induction _ h (fun _ => eLoose) (fun _ _ _ _ => GeneratedByCones.cone)
    (fun _ _ _ p l => l.shift (changeOf p))

end GeneratedByCones

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

set_option backward.isDefEq.respectTransparency false
open OAI.CategoryTheory.TwistedComplex OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {t : Base} {S T U : CategoryTheory.BigradedDG.Morita.BundledCategory}

open Lee Lee.Complexes Lee.Complexes.Matching
open TangleMovie TangleMovie.Foam
open scoped Matrix

private lemma packs (x y : Web a b) (t : Base)
    {J : Type} [Fintype J]
    (leg : J → x.Matrix y) (back : J → y.Matrix x) (fee : J → ℤ)
    (up : ∀ j, IsPolynomialAt (fee j) (leg j)) (dn : ∀ j, IsPolynomialAt (-fee j) (back j))
    (hit : ∀ j, back j * leg j = 1)
    (miss : ∀ {i j}, i ≠ j → back i * leg j = 0)
    (total : ∑ j, leg j * back j = 1) :
    Nonempty (CategoryTheory.TwistedComplex.Decomposition (S := WebCategory t a b) y
        (fun _ : J => x) (qDegree ∘ fee)) := by
  exact ⟨{
    incl j := matrixClass t (up j)
    proj j := matrixClass t (dn j)
    degree j := matrixClass_gr _
    degreeProj j := matrixClass_gr _
    proj_incl_self j := by rw [matrixClass_mul,e_matrixClass]; exact matrixClass_congr _ _ (neg_add_cancel _) (hit j)
    proj_incl_ne {i j} h := by
      rw [matrixClass_mul]
      exact (matrixClass_congr _ _ rfl (miss h)).trans (homClass_zero (S := webModel a b) (x := x)
          (y := x) t _)
    sum_id := by
      simp only [matrixClass_mul, e_matrixClass]
      have ov j : IsPolynomialAt 0 (leg j * back j) := add_neg_cancel (fee j) ▸ (dn j).mul (up j)

      refine Eq.trans (Finset.sum_congr rfl (fun j _ =>
        matrixClass_congr _ (ov j) (add_neg_cancel _) rfl)) ?_
      exact homClass_sum (S := webModel a b) (x := y) (y := y) t _ ov _ total
  }⟩

lemma line_split (y : Web a b) (t : Base) {V : Type} [Fintype V]
    (p : Components y.diagram y.underlyingMatching.arc V) :
    Nonempty (CategoryTheory.TwistedComplex.Decomposition (S := WebCategory t a b) y
        (fun _ : Colors V => y.underlyingMatching.web)
      (fun j => qDegree (Lee.degree j))) := by
  let w := y.underlyingMatching.pairingEquiv
  exact packs _ _ t (fun j => ThroughMatching.loopMatrix _ p j)
    (fun j => (ThroughMatching.loopMatrix _ p (ThroughMatching.complement j)).transpose) Lee.degree
    (fun j => inDegree_turn w p j)
    (fun j => ThroughMatching.degree_complement j ▸ inDegree_transpose (inDegree_turn w p (ThroughMatching.complement j)))
    (fun j => (ThroughMatching.loopMatrix_orthogonal w p j j).trans (ite_eq_left rfl))
    (fun {i j} h => (ThroughMatching.loopMatrix_orthogonal w p i j).trans (ite_eq_right h))
    (ThroughMatching.sum_loopMatrix w p)

lemma GeneratedByCones.line_complete {I : Type} {g : I → WebComplexes t a b}
    (h : ∀ q : WebSector.Matching a b, GeneratedByCones g (webObject t q.web)) :
    ∀ y, GeneratedByCones g y := by
  apply complete
  intro y
  obtain ⟨V, _, ⟨p⟩⟩ := y.hasUnderlyingMatching
  let := Fintype.ofFinite V
  obtain ⟨k⟩ := line_split y t p
  exact bundle_lift (k.push (inclusion _)) (fun _ => d_web (S := webModel a b) _)
    (fun _ => h _)

lemma finite_line : Finite (WebSector.Matching a b) :=
  Finite.of_injective (fun q => ⇑q.arc) (fun _ _ h => Matching.ext (Equiv.coe_fn_injective h))

end

end OAI.Geometry.Skein.SignedDisk.Generators
