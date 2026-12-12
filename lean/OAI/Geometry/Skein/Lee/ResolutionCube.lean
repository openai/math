import OAI.Geometry.Skein.Lee.GluingSigns

/-!
Slide equivalences transport resolution labels and normalized maps. Single-coordinate changes
connect the resolution cube.
-/

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}
open Complexes.ChainComplex

namespace DiagramClass

def castIdentity (m n : ℕ) (p : m = n) : DiagramClass m n :=
   p ▸ identity m

namespace castIdentity

lemma refl {m} : castIdentity m m rfl = identity m := rfl

end castIdentity

private lemma cancel_braids {m n}  {q : Permutation n}
    {f g : DiagramClass m n} (h : f ≫ₓ q.braid = g ≫ₓ q.braid)
    : f = g := by
  let v := BraidConjugation.InversePair.braid ⟨_, fun _ => false⟩ q
  rw [←comp_identity f, ←comp_identity g, ←v.comp_inverse, ←assoc, h, assoc]

open Permutation

lemma turnback_slide {n} {U V : DiagramClass (n+2) (n+2)} {i k : Position n}
    {p q a : Permutation (n+2)} {v : Permutation n}
    (u : U ≫ₓ a.braid = p.braid)
    (w : V ≫ₓ q.braid = (a.swapAt i).braid)
    (l : ExtendsAcrossPair i k v a)
    {e} (y : a.increasing i = e) (b : Bool) :
  U ≫ₓ (if e = b then identity _ else cap i ≫ₓ DiagramClass.cup i) ≫ₓ V ≫ₓ q.braid =
    p.braid ≫ₓ DiagramClass.crossing k (!e) ≫ₓ (if e = b then identity _ else cap k ≫ₓ
        DiagramClass.cup k) := by
  have s : (a.swapAt i).braid = a.braid ≫ₓ DiagramClass.crossing k (!e) := by
    rw [←slide a i, y, assoc, ←across _ _ i k l.flip, ←assoc, DiagramClass.cancel_crossings,
        identity_comp]
  suffices ∀ (r z : DiagramClass ..), r ≫ₓ (a.swapAt i).braid = (a.swapAt i).braid ≫ₓ z →
      U ≫ₓ r ≫ₓ V ≫ₓ q.braid = p.braid ≫ₓ DiagramClass.crossing k (!e) ≫ₓ z by
    apply this
    split
    · simp
    obtain ⟨c, d⟩ := Permutation.around _ _ _ _ l.flip
    rw [assoc, c, ← assoc (cap _), d, assoc]
  intro r z l
  rw [w, l, s, ←u]
  simp

open FilteredSlide

structure SlideData {m l n : ℕ} (U : DiagramComplex m (n+2)) (V : DiagramComplex (n+2) l)
     (i k : Position n) (p : Permutation m) (q : Permutation l) (e : Bool) : Prop where
  source_width : m = n+2
  target_width : n+2 = l
  exists_braid_factorization : ∃a v,
    ofComplex U ≫ₓ a.braid = p.braid ≫ₓ castIdentity _ _ source_width ∧
    ofComplex V ≫ₓ q.braid = (a.swapAt i).braid ≫ₓ castIdentity _ _ target_width ∧
    ExtendsAcrossPair i k v a ∧ a.increasing i = e

lemma resolutions_eq {m l n} {U : DiagramComplex m (n+2)} {V : DiagramComplex (n+2) l}
    {U' V' i j k p q e}
   (r : SlideData U V i k p q e)
   (t : SlideData U' V' j k p q e) (b : Bool) :
    ofComplex (insertTangle U V (CrossingSlide.summand i e b)) =
      ofComplex (insertTangle U' V' (CrossingSlide.summand j e b)) := by
  obtain ⟨rfl, w, a, v, u, y, z, h⟩ := r
  subst l
  obtain ⟨_, _, a', v', u', y', z', h'⟩ := t
  rw [castIdentity.refl, comp_identity] at u u' y y'

  have f :
      ofComplex (insertTangle U V (if e = b then identityComplex _ else CrossingSlide.turnback i)) =
        ofComplex (insertTangle U' V' (if e = b then identityComplex _ else CrossingSlide.turnback
            j)) := by
    apply cancel_braids (q := q)
    have t := ((turnback_slide u y z h b).trans (turnback_slide u' y' z' h' b).symm)
    rw [show ofComplex (insertTangle ..) = ofComplex U ≫ₓ ofComplex (if e =
          b then identityComplex _ else CrossingSlide.turnback i) ≫ₓ ofComplex V from rfl,
        show ofComplex (insertTangle ..) = ofComplex U' ≫ₓ ofComplex (if e = b then identityComplex _ else CrossingSlide.turnback j) ≫ₓ ofComplex V' from rfl]
    rw [apply_ite ofComplex, apply_ite ofComplex]
    simp only [assoc]
    exact t
  obtain ⟨c, w⟩ := eq_iff.mp f
  exact eq_iff.mpr ⟨c, ( ((CrossingSlide.summand_equivalent _ _ _ |>.append _).prepend _).comp
        (w.comp ((CrossingSlide.summand_equivalent ..).inverse.append V'|>.prepend U'))).cast
      (by ring) (by ring)⟩

lemma exists_filtered_slide {m l n} {U : DiagramComplex m (n+2)} {V : DiagramComplex (n+2) l}
    {U' V' i j k p q e}
   (r : SlideData U V i k p q e)
   (t : SlideData U' V' j k p q e)
   (u : TensorInvertible U) (v : TensorInvertible V)
   (u' : TensorInvertible U') (v' : TensorInvertible V') :
    ∃ c, ∃ z : HomotopyEquiv (insertTangle U V (Diagram.crossing i e))
      (insertTangle U' V' (Diagram.crossing j e)) c (-3*c),
      Contraction.RespectsOrder (P := Bool) (fun i => (middleState U V i).1)
        (fun j => (middleState U' V' j).1) z.forward := by
  obtain ⟨c, ⟨a⟩⟩ := eq_iff.mp (resolutions_eq t r false)
  obtain ⟨d, ⟨b⟩⟩ := eq_iff.mp (resolutions_eq t r true)
  exact ⟨c, FilteredSlide.corner u v u' v' a b⟩

end DiagramClass

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}
open Complexes.ChainComplex

open Contraction

namespace FilteredEquiv

section
variable (i : Position n) (e : Bool) (k : ℤ)
open Complexes.GradedSum Complexes.WeightedEmbedding

set_option backward.isDefEq.respectTransparency false in
private lemma exists_shift_equiv :
 ∃p : HomotopyEquiv (crossing i e) (shiftedCrossing i e k) (-k) (3*k),
 RespectsOrder (P := Bool) Sigma.fst Sigma.fst p.forward ∧
 RespectsOrder (P := Bool) Sigma.fst Sigma.fst p.inverse := by
  let r : GradedEquiv (crossing i e).gradedSum (shiftedCrossing i e k).gradedSum (-k) (3*k) :=
   {vertexEquiv := Equiv.refl Bool
    localEquiv _ := ColoringEquiv.refl _
    degree b:= by change homologicalShift k b=homologicalShift 0 b+_; unfold homologicalShift; ring
    quantumDegree b:= by change quantumShift k b=quantumShift 0 b+_; unfold quantumShift homologicalShift; ring
    scale b := χ ((if (b : Bool) = true then 1 else 0)*k)
    scale_ne_zero b := left_ne_zero_of_mul (ne_zero_of_eq_one (χ_flat _))}
  have h : r.forwardMap ∈ Hom (crossing i e) (shiftedCrossing i e k) (-k) (3*k) := by
    apply GradedEquiv.forward_mem_hom
    intro x y
    change (crossing i e).d x y*χ ((if (y.1 : Bool) = true then 1 else 0)*k) =
      χ (-k)*(χ ((if (x.1 : Bool) = true then 1 else 0)*k)*(crossing i e).d x y)
    by_cases h : (crossing i e).d x y = 0
    · simp [h]
    obtain ⟨g, j, _⟩ := (differential_ne_zero_iff ..).mp h
    rw [j, g, χ_neg]
    simp [←mul_assoc]

  refine ⟨r.homotopyEquiv h, ?_, ?_⟩ <;> intro x y e
  · contrapose! e
    change r.forwardMap _ _ = _
    erw [GradedEquiv.forwardMap, matrix_comp, ite_eq_right]
    rintro rfl
    exact lt_irrefl _ e
  contrapose! e
  change r.inverseMap _ _ = _
  erw [GradedEquiv.inverseMap, matrix_comp, ite_eq_right]
  intro v
  cases show x = _ from r.stateEquiv.symm_apply_eq.mp v
  exact lt_irrefl _ e

end
variable {I J : Boundary}

def HasFilteredEquiv {M N : TangleComplex I J}
    (φ : BasedTangle.State M→Bool) (ψ : BasedTangle.State N→Bool) :=
     ∃ c, ∃z : HomotopyEquiv M N c (-3*c), RespectsOrder φ ψ z.forward

private def cast {M N : TangleComplex I J} {a b a' b'}
    (w : HomotopyEquiv M N a b) (e : a = a') (t : b = b') : HomotopyEquiv M N a' b' :=
    ⟨w.forward, w.inverse, t ▸ e ▸ w.forward_mem, t ▸ e ▸ w.inverse_mem, w.left_inv, w.right_inv⟩

lemma filtered_shift {M N : TangleComplex I J} {f g} {a b} (x : HomotopyEquiv M N a b)
    (e : b = -3*a)
    (u : RespectsOrder f g x.forward) :
   HasFilteredEquiv (I := I) (J := J) f g :=
    ⟨a, cast x rfl e, u⟩

lemma HasFilteredEquiv.trans {M N P : TangleComplex I J} {f : BasedTangle.State M→Bool}
    {g : BasedTangle.State N→Bool}
    {h : BasedTangle.State P→Bool} (x : HasFilteredEquiv f g) (y : HasFilteredEquiv g h) :
    HasFilteredEquiv f h :=
  let ⟨_, u, v⟩ := x; let ⟨_, p, q⟩ := y
  filtered_shift (u.trans p) (mul_add _ _ _).symm (q.mul v)

open FilteredSlide
variable {P Q : DiagramComplex (n+2) (n+2)} {f : BasedTangle.State P→Bool}
  {g : BasedTangle.State Q→Bool}
          (U : TangleComplex I (boundary (n+2))) (V : TangleComplex (boundary (n+2)) J)

lemma HasFilteredEquiv.whisker (r : HasFilteredEquiv f g) :
   HasFilteredEquiv (f ∘ middleState U V) (g ∘ middleState U V) := by
  obtain ⟨k, t, h⟩ := r
  let u : HomotopyEquiv (insertTangle U V P) (insertTangle U V Q) k (-3*k) :=
      (Prepend.attach U).toHomotopyEquiv ((Tangle.attach V).toHomotopyEquiv t)
  refine ⟨_, u, ?_⟩
  intro i j s
  apply h
  contrapose! s
  change tensorMap _ _ (tensorMap _ _ _) j i = 0
  erw [tensorMap_at, tensorMap_at, s];simp

variable {A B : OrientedBoundary} {x y : Word A B}

private lemma exists_isolated_image {M N : TangleComplex I J} {a b} (e : HomotopyEquiv M N a b)
   (h : N.HasMatching) {i} (p : Isolated M.d i) :
    ∃ j, Isolated N.d j ∧ e.forward j i ≠ 0 := by
  have t := e.left_inv.eq_on_isolated p p
  obtain ⟨H, v⟩ := h.complete
  have col := sub_eq_zero.mp (mem_hom_iff _ _ |>.mp e.forward_mem).2
  have col' :=
    congrArg (fun (m : Matrices N M) => χ (-a)•m) (sub_eq_zero.mp
        (mem_hom_iff _ _ |>.mp e.inverse_mem).2)
  have row : e.inverse* N.d=χ (-a) •(M.d*e.inverse):=by simpa only [smul_smul,χ_flat,one_smul] using col'.symm
  unfold IsContraction at v
  rw [Matrix.one_apply_eq,
     ←show (N.d * H + H * N.d + projector N.d)*e.forward=e.forward by rw [v,@Matrix.one_mul _ _ _ _ _ (fun _ _=>Classical.propDecidable _) e.forward]] at t
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add] at t
  have y : (e.inverse*(N.d*H*e.forward)) i i = 0 := by
    rw [←Matrix.mul_assoc, ← Matrix.mul_assoc, row, Matrix.smul_mul, Matrix.smul_mul,
       Matrix.mul_assoc, Matrix.mul_assoc, Matrix.smul_apply, p.incoming, smul_zero]
  have z : (e.inverse*(H*N.d*e.forward)) i i = 0 := by
    rw [Matrix.mul_assoc H, col, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc,
       ← Matrix.mul_assoc, Matrix.smul_apply, p.outgoing, smul_zero]
  rw [Matrix.add_apply, Matrix.add_apply, y, z, zero_add, zero_add, mul_projector_sum] at t
  obtain ⟨i, u, s⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_zero_of_eq_one t)
  exact ⟨i, (Finset.mem_filter.mp u).2, right_ne_zero_of_mul s⟩

theorem HasFilteredEquiv.exists_normalized_map {p : x.State→Bool} {q : y.State→Bool}
  (v : HasFilteredEquiv p q) (l : BasedTangle.BasedEquiv.Thin y.basedComplex) :
 ∃ f : x.basedComplex.complex.Matrices y.basedComplex.complex, f ∈
   x.basedComplex.complex.Hom y.basedComplex.complex 0 0 ∧
    f y.basedComplex.baseState.val x.basedComplex.baseState.val = 1 ∧ RespectsOrder p q f := by
  obtain ⟨d, e, g⟩ := v
  obtain ⟨i, h, w⟩ :=
    exists_isolated_image e y.basedComplex.hasMatching x.basedComplex.baseState.prop
  have v := hom_support e.forward_mem w
  have k :=
    l ⟨i, h⟩ y.basedComplex.baseState (BasedTangle.BasedEquiv.same_cross
        ((sameEnds_iff ..).mp v.ends) (x.basedComplex.basePair y.basedComplex).prop)
  have u:Diagram.homologicalDegree _ y.basedComplex.baseState.val=d+Diagram.homologicalDegree _ x.basedComplex.baseState.val:= by rw [←k];exact v.height
  rw [x.baseDegreeZero, y.baseDegreeZero, add_zero] at u
  rw [show i = _ from congrArg Subtype.val k] at w
  subst d
  exact ⟨_ , Submodule.smul_mem _ _ (BasedTangle.unshiftEquiv e rfl (mul_zero _)).forward_mem,
    (Matrix.smul_apply ..).trans (inv_mul_cancel₀ w),
    fun _ _ s => g (right_ne_zero_of_mul (mt ((Matrix.smul_apply ..).trans ·) s))⟩

abbrev resolutionBit {i : Position n} {e : Bool} {k : ℤ}
 (v : BasedTangle.State (insertTangle U V (shiftedCrossing i e k))) : Bool :=
   (middleState U V v).1

lemma bothways (i : Position n) (e : Bool) (k : ℤ) :
   HasFilteredEquiv (resolutionBit U V (k := k) (i := i) (e := e)) (resolutionBit U V (i := i)
       (e := e) (k := 0))
    ∧ HasFilteredEquiv (resolutionBit U V (i := i) (e := e) (k := 0))
      (resolutionBit U V (k := k) (i := i) (e := e)) :=
   let ⟨v, r, s⟩ := exists_shift_equiv i e k
   ⟨(filtered_shift v.symm (by ring) s).whisker U V, (filtered_shift v (by ring) r).whisker U V⟩

end FilteredEquiv

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}
open Complexes.ChainComplex

namespace Word

def Braid {A B} : Word A B → Prop
  | .nil _=>True
  | @cons u w _ _ v=> u.n=w.n ∧ Braid v

variable {A B : OrientedBoundary} {x : Word A B}

lemma Braid.widths (t : Braid x) : A.n = B.n := by
 induction x with
 | nil => rfl
 | cons f g ih =>
    exact t.1.trans (ih t.2)

lemma Braid.invertible_bijectiveEnds (t : Braid x) :
    TensorInvertible x.basedComplex.complex ∧ BasedTangle.BijectiveEnds x.basedComplex := by
 induction x with
 | nil A =>
    exact ⟨⟨_, ShiftEquivalent.left_unit _, ShiftEquivalent.left_unit _⟩,
        BasedTangle.bijectiveEnds_unit A.basedBoundary⟩
 | cons f g ih =>
    cases f with
    | cross i e a b h =>
       obtain rfl := h
       obtain ⟨c, w⟩ := ih t.2
       let this := BraidConjugation.InversePair.cross a i e
       have h : TensorInvertible this.forward.complex :=
         ⟨_, ⟨(Classical.choice this.forward_inverse).symm.homotopyEquiv⟩,
             ⟨(Classical.choice this.inverse_forward).symm.homotopyEquiv⟩⟩
       exact ⟨h.comp c, BasedTangle.bijectiveEnds_comp _ _ this.forward_bijective w⟩
    | _=>have a:=t.1;simp at a

open DiagramClass

lemma Braid.rank (t : Braid x) {p q} (i : x.CompatiblePermutations p q) :
   ofComplex x.basedComplex.complex ≫ₓ q.braid = p.braid ≫ₓ castIdentity _ _ t.widths := by
 induction x with
 | nil A =>
    cases show p = q from i
    change identity _ ≫ₓ _ = _ ≫ₓ identity _
    simp
 | cons f g ih =>
    cases f with
    | cross j e a b h =>
       obtain ⟨d, w, v⟩ := i
       change d = p.swapAt j ∧ p.increasing j = e at w
       obtain ⟨rfl, rfl⟩ := w
       change (ofComplex (Step.cross ..).basedComplex.complex ≫ₓ ofComplex
           g.basedComplex.complex) ≫ₓ q.braid = _
       rw [BraidConjugation.class_crossing, DiagramClass.assoc, ih t.2 v, ←DiagramClass.assoc, p.slide]
    | _=>have a:=t.1;simp at a

open FilteredEquiv
variable {n : ℕ}

def resolutionBit {i : Position n} {e a b t}
  (u : Word A ⟨_, a⟩) (v : Word ⟨_, b⟩ B)
  (r : Word.State (u.cat (cons (.cross i e a b t) v))) : Bool :=
    (BasedTangle.firstState (u.secondState _ r)).1

inductive DistinguishedCrossing (p : Permutation A.n) (q : Permutation B.n) (e : Bool) :
  ℕ→(v : Word A B)→ (v.State→Bool) → Prop where
  | of {n:ℕ} {i k:Position n} {a b:_} {h:_}
      (u : Word A ⟨_, a⟩) (v : Word ⟨_, b⟩ B)
      (f : u.Braid) (g : v.Braid)
      {s d : _} {r : _}
      (l : u.CompatiblePermutations p s)
      (t : Step.CompatiblePermutations (.cross i e a b h) s d)
      (j : v.CompatiblePermutations d q)
      (w : Permutation.ExtendsAcrossPair i k r s) :
    DistinguishedCrossing p q e k.val (u.cat (cons (.cross i e a b h) v)) (Word.resolutionBit u v)

lemma filtered_crossing_equiv {i : Position n} {e a b h}
    (u : Word A ⟨_, a⟩) (v : Word ⟨_, b⟩ B) :
   HasFilteredEquiv (Word.resolutionBit (i := i) (e := e) (t := h) u v)
       (FilteredEquiv.resolutionBit u.basedComplex.complex v.basedComplex.complex (i := i) (e := e)
           (k := 0)) ∧
    HasFilteredEquiv (FilteredEquiv.resolutionBit u.basedComplex.complex v.basedComplex.complex
        (i := i) (e := e) (k := 0))
        (Word.resolutionBit (i := i) (e := e) (t := h) u v) := by
  let t := u.concatEquiv (cons (.cross i e a b h) v)
  obtain ⟨x, y⟩ :=
    bothways u.basedComplex.complex v.basedComplex.complex i e (CrossingStates.crossingShift i e a)
  refine ⟨(filtered_shift t.symm.basedEquiv.homotopyEquiv (mul_zero _).symm ?_).trans x,
             y.trans (filtered_shift t.basedEquiv.homotopyEquiv (mul_zero _).symm ?_)⟩
  · intro j k w
    have h : t.basedEquiv.homotopyEquiv.inverse k j ≠ 0 := w
    rw [t.inverse_permutation.entry_eq] at h
    split at h
    · subst k
      exact le_rfl
    contradiction
  intro j k w
  suffices j=t.equiv.symm k by subst j;exact le_rfl
  erw [t.forward_permutation.entry_eq] at w
  split at w
  · exact t.equiv.eq_symm_apply.mpr ‹_›
  contradiction

lemma DistinguishedCrossing.filtered_equiv {p q e j k} {y : Word A B}
   {r : x.State→Bool} {d : y.State→Bool}
   (f : DistinguishedCrossing p q e k x r)
   (g : DistinguishedCrossing p q e j y d)
   (h : k = j) : HasFilteredEquiv r d := by
 cases f with
 | @of n i k _ _ t u v b c _ _ _ l m r s =>
   cases g with
   | @of n' i' k' _ _ t' u' v' b' c' _ _ _ l' m' r' s' =>
     have w:n=n':=by have:=b.widths.symm.trans b'.widths;exact Nat.add_right_cancel this
     subst n'
     cases Fin.ext h
     obtain ⟨rfl, me⟩ := m;obtain ⟨rfl, me'⟩ := m'
     have h :
         HasFilteredEquiv (FilteredEquiv.resolutionBit _ _ (i := i) (e := e) (k := 0))
           (FilteredEquiv.resolutionBit _ _ (i := i') (e := e) (k := 0)) :=
       DiagramClass.exists_filtered_slide (U := u.basedComplex.complex) (V := v.basedComplex.complex) (U' := u'.basedComplex.complex) (V' := v'.basedComplex.complex) (p := p) (q := q) (k := k)
         ⟨b.widths, c.widths, _, _, b.rank l, c.rank r, s, me⟩
         ⟨b'.widths, c'.widths, _, _, b'.rank l', c'.rank r', s', me'⟩
         b.invertible_bijectiveEnds.1 c.invertible_bijectiveEnds.1 b'.invertible_bijectiveEnds.1 c'.invertible_bijectiveEnds.1
     exact ((filtered_crossing_equiv ..).1.trans h).trans (filtered_crossing_equiv ..).2

lemma DistinguishedCrossing.exists_normalized_map {p q e k} {y : Word A B}
   {r : x.State→Bool} {d : y.State→Bool}
   (f : DistinguishedCrossing p q e k x r)
   (g : DistinguishedCrossing p q e k y d)
   (b : Braid y) :
 ∃ z : x.basedComplex.complex.Matrices y.basedComplex.complex, z ∈
   x.basedComplex.complex.Hom y.basedComplex.complex 0 0 ∧
    z y.basedComplex.baseState.val x.basedComplex.baseState.val = 1 ∧
      Contraction.RespectsOrder r d z :=
  (f.filtered_equiv g rfl).exists_normalized_map (BraidConjugation.thin b.invertible_bijectiveEnds.2)

end Word

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}
open Complexes.ChainComplex

open Relation
open Complexes.ChainComplex.Vertex

namespace PositiveEdge

private theorem map {X Y : Type} {r : X→X→Prop} {s : Y→Y→Prop} (f : X→Y)
    (h : ∀i j, r i j→s (f i) (f j))
    {x y}(p : EqvGen r x y) :
   EqvGen s (f x) (f y) := by
 induction p with
 | refl=>exact .refl _
 | rel _ _ t=>exact .rel _ _ (h _ _ t)
 | trans _ _ _ _ _ u v=>exact .trans _ _ _ u v
 | symm _ _ _ ih=> exact .symm _ _ ih

private lemma connected_step {A B} (v : Step A B) (i j : Index v.complex) :
   EqvGen PositiveEdge i j := by
 cases v with
 | cross k e x _ _=>
   cases i<;>cases j<;>try exact .refl _
   · exact .rel _ _ (PositiveEdge.start ..)
   exact .symm _ _ (.rel _ _ (PositiveEdge.start ..))
 | _=>
    cases i; cases j; exact .refl _

lemma connected {A B} (x : Word A B) (i j : Index x.basedComplex.complex) :
   EqvGen PositiveEdge i j := by
 induction x with
 | nil => cases i;cases j;exact .refl _
 | cons f g ih =>
    obtain ⟨i, t⟩ := i;obtain ⟨j, u⟩ := j
    exact .trans _ (j, t) _
        (map (fun i => (i, t)) (fun _ _ k => k.left _) (connected_step f i j))
        (map (fun x => (j, x)) (fun _ _ k => k.right _) (ih t u))

end PositiveEdge

theorem Word.connectedCube {A B} (x : Word A B) : ConnectedCube x.basedComplex.complex := by
 intro i j
 exact PositiveEdge.map id (fun _ _ k =>
     let ⟨u, v, h, _⟩ := k.singleton_column
     fun w => h (congrFun (congrFun w v) u)) (PositiveEdge.connected x i j)

end

end OAI.Geometry.Skein.Lee.Diagram
