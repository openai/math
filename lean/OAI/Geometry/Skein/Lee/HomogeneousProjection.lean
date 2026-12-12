import OAI.Geometry.Skein.Lee.HomogeneousDiagrams

/-!
Projecting a comparison map to the required degree modulo four preserves its support on isolated
states and its homotopy class.
-/

namespace OAI.Geometry.Skein.Lee.BasedTangle

open Function Set Equiv Fintype Matrix Finset
open scoped Matrix BigOperators
noncomputable section

namespace MinimumDegree
open Classical
open ModFour ModFour.GradedSum Complexes Complexes.ChainComplex Complexes.GradedSum
  Complexes.Matching Tangle Tangle.Boundary Contraction BasedComplex ColoringSystem
variable {I J K D : BasedBoundary}
variable {M N : BasedComplex I J} {X Y : BasedComplex K D}

private lemma parity {V : Type} [Fintype V] (a : Colors V) :
    (degree a)%2 = (Fintype.card V : Int)%2 := by
 have t : ∀v : Finset V, ((∑i ∈ v, dotDegree (a i)) : ℤ)%2 = (v.card : ℤ)%2 := by
   intro s; induction s using Finset.induction_on with
   | empty=> simp
   | insert i s h ih=> rw [card_insert_of_notMem h,sum_insert h,Nat.cast_add,Nat.cast_one];
                              {
                               by_cases h : a i; have j : dotDegree (a i) = 1 := ite_eq_left h; omega
                               have j : dotDegree (a i) = -1 := ite_eq_right h; omega }
 simpa [degree] using t univ

lemma eq_zero_of_degree_lt {V : Type} [Fintype V] {A : Colors V→Prop}
    {p : Amplitude (Colors V)} {n : ℕ}
    (v : Fintype.card {x//A x} = 2^n)
    (i : p ∈ Lee.filtration V (Fintype.card V - 2*(n : ℤ) - 1))
    (j : ∀ x, p x ≠ 0 → A x) : p = 0 := by
 -- Move weight one lower by parity.
 have f : p ∈ supportFiltration V (n+1) := by
    rw [filtration_iff] at i; rw [supportFiltration, filtration_iff]
    intro x w
    have := MinimumDegree.parity x
    apply i x; omega
 by_contra g
 have e : 2^(n+1) ≤ (univ.filter fun x => p x ≠ 0).card := BasedTangle.supportCard_lower_bound f g
 have z : ∀s, s ∈ univ.filter (fun x => p x ≠ 0) → s ∈ univ.filter A := by
    intro s h; exact Finset.mem_filter.mpr ⟨mem_univ _, j s (Finset.mem_filter.mp h).2⟩
 rw [pow_succ, mul_two] at e
 replace z := Finset.card_le_card z
 rw [← Fintype.card_subtype A, v] at z
 have : 0 < (2 : ℕ)^n := pow_pos (by omega) _
 omega

def VanishesBelow (M N : BasedComplex I J) (m : ℤ) :=
 ∀ ⦃q A f⦄, SupportDegree M N m q A → f ∈ M.complex.Hom N.complex 0 (q-1) →
   (∀ x, atBoth f x ≠ 0 → A x) → M.complex.Homotopic N.complex 0 (q-1) f 0

lemma VanishesBelow.expand (p : SupportTransport M N X Y) {m}
   (r : VanishesBelow X Y m) : VanishesBelow M N m := by
   intro c A f a u v
   let i := Equiv.ofBijective _ p.bijective
   let B := A ∘ i.symm
   have t : ∀ x, B (p.pairs x) ↔ A x := fun x => iff_of_eq (congrArg A (i.symm_apply_apply _))
   have e : SupportDegree X Y m c B := by
      refine ⟨p.map_basePair ▸ (t _).mpr a.basePair, ?_, ?_⟩
      · intro x y
        obtain ⟨k, rfl⟩ := p.bijective.2 x;obtain ⟨l, rfl⟩ := p.bijective.2 y
        rw [←p.nand, t, t, t]; exact a.nand
      · erw [←card_congr i, ←card_congr (i.subtypeEquiv (q := B) (p := A) (fun x => (t _).symm))]
        exact a.card_degree
   exact p.reflects u (r e (p.hom u) (by
      intro x d; obtain ⟨k, rfl⟩ := p.bijective.2 x
      exact (t _).mpr (v k ((not_congr (p.transfers u k)).mpr d))))

lemma VanishesBelow.goes {m} (e : SupportRigidity.Mutual M N X Y) (v : VanishesBelow X Y m) :
    VanishesBelow M N m :=
  v.expand e.forward.some

section
open BasedResolution

private lemma exists_support_dimension (d n : BasedResolution I J) {V : Type} [Fintype V]
    (p : (d.resolution.pairSystem n.resolution).Coordinates V)
    {A q} (h : SupportDegree d.basedComplex n.basedComplex (BasedResolution.boundaryCard I J) q A) :
  ∃ k : ℕ, Fintype.card {z//A (label p z)} = 2^k ∧ q-BasedResolution.boundaryCard I J =
    Fintype.card V-2*(k : ℤ) := by
  obtain ⟨c, k, u, v, w⟩ := h.card_degree
  rw [←Fintype.card_congr (label p)] at u
  replace u : Fintype.card V = c := Nat.pow_right_injective (by decide : 1 < 2)
    (by simpa [Colors] using u)
  exact ⟨k, by erw [Fintype.card_congr ((label p).subtypeEquiv (q := A) (fun _ => Iff.rfl))]; exact v, by omega⟩

lemma vanishing_resolution (d n : BasedResolution I J) :
    VanishesBelow d.basedComplex n.basedComplex (BasedResolution.boundaryCard I J) := by
 intro q A f h w p
 let B := Matching.orbitCoordinates d.resolution n.resolution
 let V := OrbitColoring.Orbits (Matching.closurePermutation d.resolution n.resolution)
 obtain ⟨k, i, v⟩ := MinimumDegree.exists_support_dimension d n B h
 obtain ⟨u, x, rfl⟩ := (mem_unshifted_hom_iff ..).mp w
 obtain ⟨a, b⟩ := Matching.mem_filteredMaps_iff.mp x
 erw [knownFiltration B, ColoringSystem.Coordinates.filtration_eq_pullback] at b
 rw [show q-1-(Fintype.card ((I.toBoundary.incoming) ⊕ J.toBoundary.outgoing) : ℤ) =
     ↑(Fintype.card V)-2*(k : ℤ)-1 from (show _ from ?_)] at b
 rotate_left
 · change q-(Fintype.card (I.incoming⊕J.outgoing) : ℤ) = ↑(Fintype.card V)-2*(k : ℤ) at v; omega
 have g := eq_zero_of_degree_lt (V := V) i b (fun t e => p _ ((normalize_ne_zero_iff B t).mp e))
 apply (homotopic_iff_of_zero_d ..).mpr
 have : u = 0 := by
    ext i j
    by_cases e : SameEnds j i
    · let z : BasedResolution.PairedColorings d n Bool := ⟨j, i, e.1, e.2⟩
      have l := congrFun g ((B.equiv Bool).symm z)
      unfold ColoringSystem.Coordinates.pull at l
      erw [Equiv.apply_symm_apply] at l
      exact (div_eq_zero_iff.mp l).resolve_right (boundaryFactor_ne_zero _)
    exact a j i e
 rw [this];rfl

end

open SupportRigidity

lemma vanishesBelow_of_equivalent (m n : BasedComplex I J)
    (u : BasedComplex K I) (v : BasedComplex J D)
    (b : InvertibleTangle u) (c : InvertibleTangle v)
    (e : EquivalentToResolution (u⋆m⋆v)) (f : EquivalentToResolution (u⋆n⋆v)) :
      VanishesBelow m n (BasedResolution.boundaryCard K D) := by
 obtain ⟨d, x⟩ := e; obtain ⟨g, y⟩ := f
 exact VanishesBelow.goes ((((transport_right _ _ _ c).trans (transport_left _ _ _ b)).trans
       (Mutual.via x y))) (vanishing_resolution d g)

lemma vanishesBelow_word {A B : Diagram.OrientedBoundary} (x y : Diagram.Word A B) {p q}
   (a : x.CompatiblePermutations p q) (b : y.CompatiblePermutations p q) :
     VanishesBelow x.basedComplex y.basedComplex (BasedResolution.boundaryCard A.basedBoundary
       B.basedBoundary) :=
    show VanishesBelow _ _ (BasedResolution.boundaryCard
        (Diagram.BraidConjugation.InversePair.sorted A p).basedBoundary
        (Diagram.BraidConjugation.InversePair.sorted B
          q).basedBoundary) from vanishesBelow_of_equivalent _ _ _ _
      (Diagram.BraidConjugation.InversePair.braid A p).invertible_inverse
      (Diagram.BraidConjugation.InversePair.braid B q).invertible_forward
      (Diagram.BraidConjugation.conjugated_word_reduces x a)
      (Diagram.BraidConjugation.conjugated_word_reduces y b)

end MinimumDegree

end

end OAI.Geometry.Skein.Lee.BasedTangle

namespace OAI.Geometry.Skein.Lee.BasedTangle

open Function Set Equiv Fintype Matrix Finset
open scoped Matrix BigOperators
noncomputable section

namespace MinimumDegree
open Classical
open ModFour ModFour.GradedSum Complexes Complexes.ChainComplex Complexes.GradedSum
  Complexes.Matching Tangle Tangle.Boundary Contraction BasedComplex ColoringSystem
variable {I J K D : BasedBoundary}
variable {M : BasedTangle.BasedComplex I J} {N : BasedTangle.BasedComplex J K}

def flipColors {A B : Type} {P : Complexes.GradedSum A B} (x : P.State) : P.State :=
  ⟨x.1, ModFour.flipColoring _ x.2⟩

lemma flipColors_flipColors {A B : Type}[Fintype A][Finite B] {P : Complexes.GradedSum A B}
    (x : P.State) :
    flipColors (flipColors x) = x :=
  congrArg (Sigma.mk x.1) (flip_involutive x.2)

lemma supports {A B : Type} [Fintype A][Finite B][DecidableEq A]
    {P : Complexes.ChainComplex A B} (u : HomogeneousDifferential P) {v t : P.States} :
    P.d v t ≠ 0 ↔ P.d (flipColors v) (flipColors t) ≠ 0 := by
  suffices ∀ v t, P.d v t ≠ 0→ P.d (flipColors v) (flipColors t) ≠ 0 from ⟨this _ _,
        fun x => by simpa [flipColors_flipColors] using this _ _ x⟩
  intro i j k h
  apply k
  have a := congrFun (congrFun (u i.fst j.fst) i.snd) j.snd
  let m := (0+P.gradedSum.q j.1-P.gradedSum.q i.1)
  change Orientation.correctionSign _ j.2 * Orientation.correctionSign _ i.2 *
    P.d (flipColors i) (flipColors j) = phase m * P.d i j at a
  rwa [h, mul_zero, eq_comm, mul_eq_zero_iff_left (phase_ne_zero _)] at a

namespace BasedComplex

variable (S : BasedTangle.BasedComplex I J)

def NandSelfFlips :=
  ∀ x : S.IsolatedState, (S.nand x x).val = flipColors (P := S.complex.gradedSum) x.val

end BasedComplex
open Classical
variable (S : BasedTangle.BasedComplex I J)

def flipIsolated (h : HomogeneousDifferential S.complex) (x : S.IsolatedState) : S.IsolatedState :=
 ⟨flipColors x.val, by
   constructor
   · intro i; by_contra v
     have e := (supports h).mp v
     rw [flipColors_flipColors, x.prop.1] at e; exact e rfl
   intro i; by_contra v
   have e := (supports h).mp v
   rw [flipColors_flipColors, x.prop.2] at e; exact e rfl⟩

@[simp] lemma rel_same (i j : Bool) : basedNand i j j = !j := by cases i <;> cases j <;> rfl

lemma thin (r : BasedEquiv.Thin S) (h : HomogeneousDifferential S.complex) :
    BasedComplex.NandSelfFlips S := by
 intro x
 refine congrArg Subtype.val (r (S.nand x x) (flipIsolated S h x) ⟨?_, ?_⟩)
 · show leftColors (S.nand x x).val = leftColors (flipColors _)
   rw [S.nandL]; ext k; simp only [rel_same]; cases k<;>rfl
 show rightColors _ = rightColors (flipColors _)
 rw [S.nandR]; ext k; simp only [rel_same]; cases k<;>rfl

namespace Composition
variable {A B C D : Boundary} {M : TangleComplex A B} {N : TangleComplex B C}

lemma flip_components (t : BasedTangle.State (M◇N)) :
    firstState (flipColors t) = flipColors (firstState t) ∧ secondState (flipColors t) =
      flipColors (secondState t) := by
 have x : Boundary.components ((ModFour.flipColoring) _ t.2) = _ :=
   Tangle.components_recolor t.2 Bool.not
 apply And.intro
 · exact Sigma.ext rfl (heq_of_eq (congrArg Prod.fst x))
 exact Sigma.ext rfl (heq_of_eq (congrArg Prod.snd x))

end Composition

include M N in
lemma appendFlip (m : BasedComplex.NandSelfFlips M) (n : BasedComplex.NandSelfFlips N) :
    BasedComplex.NandSelfFlips (M⋆N) := by
 intro x
 apply BasedTangle.state_ext
 · change firstState ((M⋆N).nand _ _).val = _
   erw [(Composition.flip_components x.val).1]
   exact (congrArg Subtype.val (M.fst_glue N _ _ _)).trans (m _)
 erw [(Composition.flip_components x.val).2]; exact (congrArg Subtype.val (M.snd_glue N _ _ _)).trans (n _)

open _root_.OAI.Geometry.Skein.Lee.Diagram

lemma filmFlip {A B : OrientedBoundary} (x : Word A B) :
    BasedComplex.NandSelfFlips x.basedComplex := by
 induction x with
 | nil I => exact thin _ (BraidConjugation.thin (BasedTangle.bijectiveEnds_unit _)) (homogeneous_word _)
 | cons f s i => exact appendFlip (thin _ f.orientationData.thin (homogeneous_step f)) i

section
variable {A B : Type} [Fintype A] [Finite B] [DecidableEq A]
variable {M N : Matching A B} {f : M.StateMatrix N}

omit [Finite B] in
lemma project_entry_zero (P : Decomposition M) (Q : Decomposition N) (q : ℤ) (i : M.State)
    (j : N.State)
   (x : f j i = 0) (y : f (ModFour.flipColoring N j) (ModFour.flipColoring M i) = 0) :
     project P Q q f j i = 0 := by
 have v (f : M.StateMatrix N) (i : M.State)(j : N.State) :
     twistByGrade P Q q f j i = phase (-q)* (Orientation.correctionSign P i *
         Orientation.correctionSign Q j * f (ModFour.flipColoring N j)
         (ModFour.flipColoring M i)) := rfl
 rw [project_apply]; simp only [Matrix.smul_apply, Matrix.add_apply, v, smul_eq_mul]
 erw [flip_involutive, flip_involutive]; simp [x, y]

end

variable {M N : BasedTangle.BasedComplex I J} (m : BasedComplex.NandSelfFlips M)
  (n : BasedComplex.NandSelfFlips N)
include m n
lemma support_projectBlocks {q h : ℤ} {A} (t : SupportDegree M N h q A)
    (f : M.complex.Matrices N.complex)
    (v : ∀ x, atBoth f x ≠ 0 → A x) : ∀ x, atBoth (projectBlocks q f) x ≠ 0 → A x := by
 rintro ⟨⟨i, j⟩, a⟩ k
 classical
 let x : M.CompatiblePairs N := ⟨(i, j), a⟩
 let g := M.nandPair N x x
 by_contra e
 have gx : ¬ A g := fun r => e (by
   have w := t.nand r r
   have t : M.nandPair N g g = x := Subtype.ext (Prod.ext (Subtype.ext (by
    change (M.nand (M.nand i i) (M.nand i i)).val = i.val
    rw [m,m i, flipColors_flipColors])) (Subtype.ext (by
    change (N.nand (N.nand j j) (N.nand j j)).val = j.val
    rw [n, n j, flipColors_flipColors])))
   rwa [t] at w)
 have d : f j.val i.val = 0 := not_not.mp (fun w => e (v x w))
 have h : f (flipColors j.val) (flipColors i.val) = 0 := not_not.mp (fun w => gx (v g ?_))
 · change projectBlocks _ f _ _ ≠ 0 at k
   apply k
   change project _ _ _ _ j.val.snd i.val.snd = 0
   apply project_entry_zero; exacts [d, h]
 change f ((N.nand j j).val) ((M.nand i i).val) ≠ 0
 rwa [m i, n j]

theorem homotopic_projectBlocks {q h : ℤ} {A} (t : SupportDegree M N h q A)
    (x : HomogeneousDifferential M.complex) (y : HomogeneousDifferential N.complex)
      (r : VanishesBelow M N h)
    (f : M.complex.Matrices N.complex) (u : f ∈ M.complex.Hom N.complex 0 q)
    (v : ∀ x, atBoth f x ≠ 0 → A x) : M.complex.Homotopic N.complex 0 q f (projectBlocks q f) := by
 have d : f-projectBlocks q f ∈ M.complex.Hom N.complex 0 (q-1) := by
   apply (mem_hom_iff ..).mpr
   refine ⟨sub_projectBlocks_filtered u.1, ?_⟩
   rw [map_sub, show M.complex.homDifferential N.complex 0 _ =
       _ from (ChainComplex.projectBlocks_mem_hom x y u q).2,
       show M.complex.homDifferential N.complex 0 f = 0 from u.2, sub_zero]
 have k (i : M.CompatiblePairs N) (h : atBoth (f-projectBlocks q f) i ≠ 0) : A i := by
   contrapose! h
   change atBoth f i - atBoth (projectBlocks q f) i = 0
   rw [show atBoth f i = 0 from not_not.mp fun w => h (v i w), show atBoth (projectBlocks q f) i =
       0 from not_not.mp fun w => h (support_projectBlocks m n t f v i w), sub_zero]
 obtain ⟨i, w, e⟩ := r t d k
 exact ⟨i, GradedSum.monotone_filteredMaps _ _ _ (by omega) w, by simpa using e⟩

end MinimumDegree

end

end OAI.Geometry.Skein.Lee.BasedTangle

/-! ## Open reduction retaining all T-weight data -/

namespace OAI.Geometry.Skein.Lee.Diagram

open Function Matrix Finset Equiv Fintype
open scoped Matrix BigOperators
noncomputable section

open ModFour ModFour.GradedSum Complexes Complexes.Matching Complexes.GradedSum Tangle
  Tangle.Boundary Complexes.ChainComplex
open Classical
variable {A B C : OrientedBoundary}
namespace MovieMap

def HomotopicToProjection (p : MovieMap A B) :=
 p.source.basedComplex.complex.Homotopic p.target.basedComplex.complex 0 p.q p.f
   (projectBlocks p.q p.f)

def project (p : MovieMap A B) : MovieMap A B :=
 ⟨p.source, p.target, p.q, projectBlocks p.q p.f, ChainComplex.projectBlocks_mem_hom
     (homogeneous_word _) (homogeneous_word _) p.isChainMap p.q⟩

lemma homogeneous_project (p : MovieMap A B) :
    BlockHomogeneous (MovieMap.project p).q (MovieMap.project p).f :=
  homogeneous_projectBlocks p.isChainMap.1 _

lemma HomotopicToProjection.update (p : MovieMap A B) (u : HomotopicToProjection p) :
    p.Homotopic p.project := by
 rcases p with ⟨p, q, a, v, t⟩
 exact Homotopic.mk u

end MovieMap

end

end OAI.Geometry.Skein.Lee.Diagram
