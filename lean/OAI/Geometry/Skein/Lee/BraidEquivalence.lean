import OAI.Geometry.Skein.Lee.OrientedDiagrams

/-!
Oriented braids with equal Artin words give equivalent complexes. Invertibility reduces simplicity
of endomorphisms to the identity braid.
-/

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open BasedTangle Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

open Complexes.ChainComplex
open Word (BaseDegreeZero baseDegreeZero_comp)

abbrev BasedDiagram (A B : OrientedBoundary) := BasedComplex A.basedBoundary B.basedBoundary

namespace BraidConjugation
variable {A B C : OrientedBoundary}

lemma post {I J K} {M : BasedComplex I J} {N : BasedComplex J K}
    (u : BasedTangle.BasedEquiv.Thin M) (v : BijectiveEnds N) :
     BasedTangle.BasedEquiv.Thin (M⋆N) := by
 intro x y h
 have g : M.snd N x = M.snd N y :=
   v.right.1 ((colors_comp x.val).2.symm.trans (h.2.trans (colors_comp y.val).2))
 exact M.composedState_ext N
    (u _ _ ⟨(colors_comp x.val).1.symm.trans (h.1.trans (colors_comp y.val).1),
      (M.middle_colors_eq N x).trans ((congrArg N.leftColors g).trans (M.middle_colors_eq N y).symm)⟩) g

lemma pre {I J K} {M : BasedComplex I J} {N : BasedComplex J K}
    (u : BijectiveEnds M) (v : BasedTangle.BasedEquiv.Thin N) :
     BasedTangle.BasedEquiv.Thin (M⋆N) := by
 intro x y h
 have g : M.fst N x = M.fst N y :=
   u.left.1 ((colors_comp x.val).1.symm.trans (h.1.trans (colors_comp y.val).1))
 exact M.composedState_ext N g
   (v _ _ ⟨(M.middle_colors_eq N x).symm.trans ((congrArg M.rightColors g).trans (M.middle_colors_eq N y)),
             (colors_comp x.val).2.symm.trans (h.2.trans (colors_comp y.val).2)⟩)

lemma thin {I J} {M : BasedComplex I J} (u : BijectiveEnds M) :
   BasedTangle.BasedEquiv.Thin M := fun _ _ h => u.left.1 h.1

lemma narrow {d : BasedTangle.BasedResolution A.basedBoundary B.basedBoundary}
    (t : MultiplicityFree (counts (m := A.n) (n := B.n) d.resolution)) :
    BasedTangle.BasedEquiv.Thin d.basedComplex := by
 obtain ⟨_, ⟨v⟩⟩ := exists_throughMatching t
 rintro ⟨⟨⟨⟩, x⟩, _⟩ ⟨⟨⟨⟩, y⟩, _⟩ h
 cases v.unique ((sameEnds_iff x y).mpr h).1
 rfl

lemma exists_based_resolution {M : BasedDiagram A B} {F : Diagram.Resolution A.n B.n}
   (b : BaseDegreeZero M)
   (c : DiagramClass.ofComplex M.complex = DiagramClass.ofComplex (unshifted F)) :
   ∃ _d : BasedTangle.BasedResolution A.basedBoundary B.basedBoundary, _d.resolution = F ∧
     ShiftEquivalent M.complex (unshifted F) 0 0 := by
  obtain ⟨h, ⟨g⟩⟩ := DiagramClass.eq_iff.mp c.symm
  have r := g.left_inv.eq_on_isolated (M.baseState.prop) (M.baseState.prop)
  rw [Matrix.one_apply_eq, Matrix.mul_apply] at r
  obtain ⟨x, _, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_zero_of_eq_one r)
  obtain ⟨w, t⟩ := hom_support g.forward_mem (right_ne_zero_of_mul e)
  change 0 = h+Diagram.homologicalDegree M.complex M.baseState.val at w
  rw [b, add_zero] at w
  subst h
  obtain ⟨l, p⟩ := (sameEnds_iff ..).mp t
  exact ⟨⟨F, x.snd, l.symm.trans M.left, p.symm.trans M.right⟩, rfl, ShiftEquivalent.symm
      ⟨unshiftEquiv g rfl (mul_zero _)⟩⟩

lemma equivalentToResolution_of_thin {M : BasedDiagram A B} {F : Diagram.Resolution A.n B.n}
   (a : BasedTangle.BasedEquiv.Thin M)
   (b : BaseDegreeZero M)
   (e : MultiplicityFree (counts F))
   (c : DiagramClass.ofComplex M.complex = DiagramClass.ofComplex (unshifted F)) :
   EquivalentToResolution M := by
  obtain ⟨d, rfl, ⟨f⟩⟩ := exists_based_resolution b c
  exact ⟨_, (BasedTangle.Equivalent.symm ⟨BasedTangle.BasedEquiv.ofThin (M := d.basedComplex) f
          (narrow e) a⟩)⟩

lemma equivalent_to_unit {A : OrientedBoundary} {M : BasedDiagram A A}
    (a : BasedTangle.BasedEquiv.Thin M)
    (b : BaseDegreeZero M)
    (c : DiagramClass.ofComplex M.complex = DiagramClass.identity A.n) :
    Equivalent M (unit A.basedBoundary) := by
  have t := (exists_based_resolution (F := identityResolution A.n) b c)
  obtain ⟨_, _, ⟨f⟩⟩ := t
  exact BasedTangle.Equivalent.symm ⟨BasedTangle.BasedEquiv.ofThin f (thin (bijectiveEnds_unit _))
      a⟩

open Permutation

lemma crossing_bijective {x y} {i : Position n} {e : Bool} {p : y = x∘swap i} :
    BijectiveEnds (Step.cross i e x y p).basedComplex := by
  let v := (Step.cross i e x y p)
  have C := v.orientationData.directions_mem
  change ∀ k : v.basedComplex.IsolatedState, targetDirections k.val =
    sourceDirections k.val ∘swap i at C
  constructor
  · constructor
    · intro a b r
      have t : sourceDirections a.val = sourceDirections b.val := congrArg (colour _) r
      exact v.orientationData.unique a b t (by rw [C, C, t])
    intro a
    obtain ⟨k, g, _⟩ := v.orientationData.exists_isolated (x := colour _ a) (y := _∘swap i) rfl
    exact ⟨k, (colour _).injective g⟩
  constructor
  · intro a b r
    have t : targetDirections a.val = targetDirections b.val := congrArg (colour _) r
    refine v.orientationData.unique a b ?_ t
    rw [C, C] at t
    exact (swap i).surjective.injective_comp_right t
  intro a
  obtain ⟨k, _, d⟩ := v.orientationData.exists_isolated (x := colour _ a ∘ (swap i).symm)
    (y := colour _ a) (show _ = _∘swap i from by ext;simp)
  exact ⟨k, (colour _).injective d⟩

lemma class_crossing (i : Position n) (e x y) (h : y = x∘swap i) :
    DiagramClass.ofComplex (Step.cross i e x y h).basedComplex.complex =
      DiagramClass.crossing i e := DiagramClass.eq_iff.mpr
    ⟨_, (ShiftEquivalent.orient i e _).cast rfl (by ring)⟩

end BraidConjugation

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open BasedTangle Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

namespace BraidConjugation
open Word (BaseDegreeZero baseDegreeZero_comp)
open DiagramClass

structure InversePair (A B : OrientedBoundary) (z : DiagramClass A.n B.n) where
  forward : BasedDiagram A B
  inverse : BasedDiagram B A
  forward_bijective : BijectiveEnds forward
  inverse_bijective : BijectiveEnds inverse
  forward_degree : BaseDegreeZero forward
  inverse_degree : BaseDegreeZero inverse
  class_eq : ofComplex forward.complex = z
  inverse_comp : ofComplex inverse.complex ≫ₓ z = identity B.n
  comp_inverse : z ≫ₓ ofComplex inverse.complex = identity A.n

namespace InversePair
variable {A B C : OrientedBoundary} {z : DiagramClass A.n B.n}
variable (p : InversePair A B z)

lemma forward_inverse : Equivalent (p.forward⋆p.inverse) (unit A.basedBoundary) :=
  equivalent_to_unit (post (thin p.forward_bijective) p.inverse_bijective)
    (baseDegreeZero_comp p.forward_degree p.inverse_degree)
   ((congrArg (fun r => r ≫ₓ ofComplex p.inverse.complex) p.class_eq).trans p.comp_inverse)

lemma inverse_forward : Equivalent (p.inverse⋆p.forward) (unit B.basedBoundary) :=
  equivalent_to_unit (post (thin p.inverse_bijective) p.forward_bijective)
    (baseDegreeZero_comp p.inverse_degree p.forward_degree)
   ((congrArg (fun r => ofComplex p.inverse.complex ≫ₓ r) p.class_eq).trans p.inverse_comp)

lemma invertible_inverse : InvertibleTangle p.inverse :=
  ⟨p.inverse_bijective, p.forward, p.forward_bijective, p.inverse_forward, p.forward_inverse⟩

lemma invertible_forward : InvertibleTangle p.forward :=
  ⟨p.forward_bijective, p.inverse, p.inverse_bijective, p.forward_inverse, p.inverse_forward⟩

def comp {w : DiagramClass B.n C.n} (t : InversePair B C w) : InversePair A C (z ≫ₓ w) where
 forward := p.forward⋆t.forward
 inverse := t.inverse⋆p.inverse
 forward_bijective := bijectiveEnds_comp _ _ p.forward_bijective t.forward_bijective
 inverse_bijective := bijectiveEnds_comp _ _ t.inverse_bijective p.inverse_bijective
 forward_degree := baseDegreeZero_comp p.forward_degree t.forward_degree
 inverse_degree := baseDegreeZero_comp t.inverse_degree p.inverse_degree
 class_eq:=by change ofComplex _ ≫ₓ ofComplex _=_; rw [p.class_eq,t.class_eq]
 inverse_comp:=by change (ofComplex _ ≫ₓ ofComplex _) ≫ₓ _=_; rw [assoc,←assoc (DiagramClass.ofComplex p.inverse.complex),p.inverse_comp,identity_comp,t.inverse_comp]
 comp_inverse:=by change (_ ≫ₓ _) ≫ₓ (ofComplex _ ≫ₓ ofComplex _)=_; rw [assoc,←assoc w,t.comp_inverse,identity_comp,p.comp_inverse]

def identity (A : OrientedBoundary) : InversePair A A (DiagramClass.identity A.n) :=
 ⟨unit A.basedBoundary, unit A.basedBoundary, bijectiveEnds_unit _, bijectiveEnds_unit _, rfl, rfl,
     rfl, comp_identity _, identity_comp _⟩

open Permutation

def cross (x : Orientations (n+2)) (i : Position n) (e : Bool) :
     InversePair ⟨_, x⟩ ⟨n+2, x∘swap i⟩ (DiagramClass.crossing i e) where
 forward := (Step.cross i e x _ rfl).basedComplex
 inverse := (Step.cross i (!e) (x∘swap i) x (by ext1 r; simp [swap])).basedComplex
 forward_bijective := crossing_bijective
 inverse_bijective := crossing_bijective
 forward_degree := (Step.cross ..).orientationData.degree_baseState
 inverse_degree := (Step.cross ..).orientationData.degree_baseState
 class_eq := class_crossing ..
 inverse_comp:=by rw [class_crossing]; simpa using DiagramClass.cancel_crossings i (!e)
 comp_inverse:=by rw [class_crossing]; exact DiagramClass.cancel_crossings i _

variable {p}

lemma exists_braid_lift (x : Orientations n) (p : Permutation n) :
   ∃y : Orientations n, Nonempty (InversePair ⟨_, x⟩ ⟨_, y⟩ p.braid) := by
  rcases one_or_two_le p with t|d
  · rw [t, braid_one]
    exact ⟨_, ⟨InversePair.identity _⟩⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  suffices ∀ (p : Permutation (n+2)) (x : Orientations (n+2)),
      ∃y : Orientations (n+2), Nonempty (InversePair ⟨_, x⟩ ⟨_, y⟩ p.braid) from this p x
  intro r
  induction r using (measure sortingWeight).wf.induction with
  | h r ih =>
    intro a
    by_cases d : ∃i, r.IsDescent i
    · obtain ⟨j, e⟩ := d
      obtain ⟨_, ⟨q⟩⟩ := ih _ (sortingWeight_lt r e) (a∘swap j)
      rw [braid_descent r j e]; exact ⟨_, ⟨(cross a j false).comp q⟩⟩
    push Not at d
    rw [eq_one_of_no_descent r (strictMono_of_no_descent r d), braid_one];exact ⟨_, ⟨InversePair.identity _⟩⟩

def permutedDirections (A : OrientedBoundary) (p : Permutation A.n) : Orientations A.n :=
   (exists_braid_lift A.directions p).choose

abbrev sorted (A : OrientedBoundary) (p : Permutation A.n) : OrientedBoundary :=
   ⟨A.n, permutedDirections A p⟩

def braid (A : OrientedBoundary) (p : Permutation A.n) : InversePair A (sorted A p) p.braid :=
   Classical.choice (exists_braid_lift A.directions p).choose_spec

end InversePair
end BraidConjugation

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open BasedTangle Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

namespace BraidConjugation
open InversePair Complexes.ChainComplex
variable {A B C D A' B' C' : OrientedBoundary} {z : DiagramClass A.n A'.n}
  {w : DiagramClass B.n B'.n}

def conjugate (M : BasedDiagram A B) (s : InversePair A A' z) (t : InversePair B B' w) :=
  s.inverse⋆M⋆t.forward

open Word (BaseDegreeZero baseDegreeZero_comp)

lemma base {M : BasedDiagram A B} {p : Diagram.Resolution A'.n B'.n}
    (l : InversePair A A' z) (r : InversePair B B' w)
    (b : BaseDegreeZero M)
    (h : BasedTangle.BasedEquiv.Thin M)
    (t : MultiplicityFree (counts p))
    (o : DiagramClass.ofComplex M.complex ≫ₓ w = z ≫ₓ DiagramClass.ofComplex (unshifted p)) :
   EquivalentToResolution (conjugate M l r) :=
   equivalentToResolution_of_thin (pre l.inverse_bijective (post h r.forward_bijective))
     (baseDegreeZero_comp l.inverse_degree (baseDegreeZero_comp b r.forward_degree)) t
     (by change DiagramClass.ofComplex l.inverse.complex ≫ₓ DiagramClass.ofComplex M.complex ≫ₓ DiagramClass.ofComplex r.forward.complex=_
         rw [r.class_eq, o, ← DiagramClass.assoc, l.inverse_comp, DiagramClass.identity_comp])

lemma step {p q} (v : Step A B)
    (h : v.CompatiblePermutations p q) :
    EquivalentToResolution (conjugate v.basedComplex (braid A p) (braid B q)) := by
  suffices ∃ F : Diagram.Resolution A.n B.n, MultiplicityFree (counts F) ∧
     DiagramClass.ofComplex v.basedComplex.complex ≫ₓ q.braid = p.braid ≫ₓ DiagramClass.ofComplex (unshifted F) from
     let ⟨_, e, u⟩ := this
     base (braid A p) (braid B q) v.orientationData.degree_baseState v.orientationData.thin e u
  cases v with
  | cup i x y _ =>
    obtain ⟨k, g⟩ := h
    exact ⟨cupResolution k, counts_cup k ▸ multiplicityFree_cup k, (Permutation.around q p i k g).1⟩
  | cap i x y _ =>
    obtain ⟨k, g⟩ := h
    exact ⟨capResolution k, counts_cap k ▸ multiplicityFree_cap k, (Permutation.around p q i k g).2⟩
  | @cross n i e x y u =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨identityResolution (n+2), counts_identity (n+2) ▸ multiplicityFree_identity _, by rw [class_crossing, p.slide];exact (DiagramClass.comp_identity _).symm⟩

lemma concatenate {l : DiagramClass C.n C'.n} {M : BasedDiagram A B} {N : BasedDiagram B C}
    {r : InversePair A A' z} {s : InversePair B B' w} {t : InversePair C C' l}
    (u : EquivalentToResolution (conjugate M r s)) (v : EquivalentToResolution (conjugate N s t)) :
    EquivalentToResolution (conjugate (M⋆N) r t) := by
  obtain ⟨_, h⟩ := u.row v
  suffices Equivalent (conjugate (M⋆N) r t)
        (conjugate M r s ⋆ conjugate N s t) from ⟨_, this.trans h⟩
  apply BasedTangle.Equivalent.symm
  apply BasedTangle.Equivalent.trans ⟨BasedTangle.associator ..⟩
  apply BasedTangle.Equivalent.comp (BasedTangle.Equivalent.refl _)
  apply BasedTangle.Equivalent.trans ⟨BasedTangle.associator ..⟩
  exact BasedTangle.Equivalent.trans (BasedTangle.Equivalent.comp (BasedTangle.Equivalent.refl _)
     (BasedTangle.Equivalent.trans ⟨(BasedTangle.associator ..).symm⟩ ((BasedTangle.Equivalent.comp s.forward_inverse (BasedTangle.Equivalent.refl _)).trans ⟨BasedTangle.leftUnitor _⟩)))
     ⟨(BasedTangle.associator ..).symm⟩

lemma conjugated_word_reduces {p q} (v : Word A B)
    (h : v.CompatiblePermutations p q) :
    EquivalentToResolution (conjugate v.basedComplex (braid A p) (braid B q)) := by
  induction v with
  | nil A =>
    cases show p = q from h
    exact ⟨BasedTangle.identityResolution _, (BasedTangle.Equivalent.comp
          (BasedTangle.Equivalent.refl _) ⟨BasedTangle.leftUnitor _⟩).trans
        (braid A p).inverse_forward⟩
  | cons f s ih =>
    obtain ⟨_, t, w⟩ := h
    exact concatenate (step f t) (ih w)

end BraidConjugation

namespace Word
variable {A B : OrientedBoundary}

theorem supportRigidity (x y : Word A B) {p q}
   (a : x.CompatiblePermutations p q) (b : y.CompatiblePermutations p q) :
   SupportRigidity x.basedComplex y.basedComplex (BasedTangle.BasedResolution.boundaryCard
       A.basedBoundary B.basedBoundary) :=
 show SupportRigidity _ _ (BasedTangle.BasedResolution.boundaryCard
     (BraidConjugation.InversePair.sorted A p).basedBoundary
     (BraidConjugation.InversePair.sorted B q).basedBoundary) from BasedTangle.supportRigidity _ _ _
   _ (BraidConjugation.InversePair.braid A p).invertible_inverse
   (BraidConjugation.InversePair.braid B q).invertible_forward
  (BraidConjugation.conjugated_word_reduces x a) (BraidConjugation.conjugated_word_reduces y b)

end Word

end

end OAI.Geometry.Skein.Lee.Diagram

/-! ## Comparing actual arbitrarily oriented braid strips with equal Artin words -/

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open BasedTangle Tangle Tangle.Boundary Complexes Complexes.Matching Complexes.ChainComplex Contraction
open Word (BaseDegreeZero baseDegreeZero_comp)
open BraidConjugation Permutation
open scoped Matrix Classical
variable {A B C : OrientedBoundary} {n : ℕ}

inductive IsBraid : ∀{A B}, Word A B → Prop
| home {A : OrientedBoundary} : IsBraid (.nil A)
| cross {A : OrientedBoundary} {n : ℕ} (i:Position n) (e:Bool) (x y:Orientations (n+2)) (p:y=x∘swap i) {w:Word ⟨_,y⟩ A} : IsBraid w →
     IsBraid (.cons (.cross i e x y p) w)
namespace IsBraid
variable {b : Word A B} {c : Word A B}

open DiagramClass

lemma exists_inversePair (h : IsBraid b) :
    ∃d : InversePair A B (ofComplex b.basedComplex.complex), d.forward = b.basedComplex := by
 induction h with
 | home => exact ⟨InversePair.identity _,rfl⟩
 | @cross A n i e x y p w u v=>
    obtain ⟨d, t⟩ := v
    subst y
    let f := InversePair.cross x i e|>.comp d
    change ∃c : InversePair _ _ (ofComplex (Step.cross i e x _ rfl).basedComplex.complex ≫ₓ
        ofComplex w.basedComplex.complex), c.forward = (Step.cross i e x _ rfl).basedComplex ⋆
      w.basedComplex
    rw [class_crossing]
    exact ⟨f, congrArg ((Step.cross i e x _ rfl).basedComplex ⋆ ·) t⟩

lemma invertible (h : IsBraid b) : InvertibleTangle b.basedComplex := by
  obtain ⟨d, e⟩ := h.exists_inversePair; exact e ▸ d.invertible_forward

lemma simple_identity (A : BasedBoundary) :
    UniqueUpToScalar (identityComplex A.toBoundary) (Tangle.identityComplex A.toBoundary) 0 0 :=
   UniqueUpToScalar.singleTerm (SingleTerm.shiftedTerm _ _ _) (SingleTerm.shiftedTerm _ _ _) rfl
        (CircleCoordinates.diagonalCoordinates (Components.throughComponents (Equiv.refl _) Empty)
            (Components.throughComponents (Equiv.refl _) Empty) (by simp))

lemma simple_endo {A B : BasedBoundary} {M : BasedComplex A B} (d : InvertibleTangle M) :
    UniqueUpToScalar M.complex M.complex 0 0 := by
 obtain ⟨x, i, ⟨m⟩, ⟨j⟩⟩ := d.exists_inverse
 refine reflectsSimple j.homotopyEquiv ?_
 have u := UniqueUpToScalar.pre (h := 0) (q := 0) (M := (M⋆x).complex) (N := (unit A).complex) (K := (unit A).complex) m.symm.homotopyEquiv (by change UniqueUpToScalar (Tangle.identityComplex A.toBoundary) (Tangle.identityComplex A.toBoundary) _ _; norm_num; exact simple_identity A)
 exact UniqueUpToScalar.post m.homotopyEquiv (by change UniqueUpToScalar (M⋆x).complex (unit A).complex _ _; norm_num; exact u)

end IsBraid

end

end OAI.Geometry.Skein.Lee.Diagram
