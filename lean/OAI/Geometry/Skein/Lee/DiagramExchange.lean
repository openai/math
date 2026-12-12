import OAI.Geometry.Skein.Lee.ClosedRealization
import OAI.Geometry.Skein.Lee.MultilinearHomology
import OAI.Geometry.Skein.Lee.ResolutionCube

/-!
The empty diagram gives the vacuum complex. Disjoint union and exchange of diagrams induce the
corresponding maps of complexes and respect homotopies.
-/

namespace OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles

noncomputable section

open Complexes Complexes.Matching Function BasedTangle Diagram Matrix Equiv
open Tangle
open scoped Classical

variable {x y a b : ClosedWord} {X Y A B : FilteredComplex}

abbrev TangleRealization (x : ClosedWord) (X : FilteredComplex) :=
  ClosedTangles.Realization vacuumReference x.basedComplex.complex X

def tensorRealization(w : TangleRealization x X) (v : TangleRealization y Y) :
    TangleRealization (x.cat y) (X.tensor Y) where
 __ := TangleBasisMaps.pair w.toBasisMaps v.toBasisMaps
 basisMaps_inverse := TangleBasisMaps.pair_areInverses _ _ w.basisMaps_inverse v.basisMaps_inverse
 differential_eq := by
    erw [diff_pair, ← transportedTensor_eq_matrix, ←transportedTensor_eq_matrix,
        show ∀(m : TangleBasisMaps (x.cat y) (X.toGradedBasis.tensor Y.toGradedBasis)) f g,
          m.inBasis m (f+g) = m.inBasis m f+m.inBasis m g from
          fun _ _ _=>by simp[ClosedTangles.BasisMaps.inBasis,Matrix.add_mul,Matrix.mul_add]]
    refine (congrArg₂ (·+·)
       (TangleBasisMaps.paired_at w.toBasisMaps v.toBasisMaps w.toBasisMaps v.toBasisMaps 0 (x := x) (y := y) (a := x) (b := y) x.basedComplex.complex.d 1)
       (TangleBasisMaps.paired_at w.toBasisMaps v.toBasisMaps w.toBasisMaps v.toBasisMaps 1 (x := x) (y := y) (a := x) (b := y) 1 y.basedComplex.complex.d)).trans ?_
    rw [
       w.differential_eq, v.differential_eq, BasisMaps.id v.basisMaps_inverse, BasisMaps.id w.basisMaps_inverse]

def vacuumBasisMaps :
    ClosedTangles.BasisMaps vacuumReference emptyWord.basedComplex.complex
      FilteredComplex.unitComplex.toGradedBasis :=
 { shift := 0
   col := fun _ => (1 : vacuumReference.complex.Matrices vacuumReference.complex)
   row := fun _ => (1 : vacuumReference.complex.Matrices vacuumReference.complex)
   col_filtered := fun _ => (ChainComplex.one_mem_hom (M := vacuumReference.complex)).1
   row_filtered := fun _ => (ChainComplex.one_mem_hom (M := vacuumReference.complex)).1 }

private lemma one_apply_unique {R : Type} [Unique R][DecidableEq R] (i j : R) :
    (1 : Matrix R R ℂ) i j = 1 :=
 (Matrix.one_apply ..).trans (ite_eq_left (Subsingleton.elim _ _))

lemma vacuum_matrix(j i) : vacuumBasisMaps.matrix j i = 1 :=
  one_apply_unique (R := vacuumReference.complex.States) _ _

lemma vacuum_inverse(j i) : vacuumBasisMaps.inverseMatrix j i = 1 :=
  one_apply_unique (R := vacuumReference.complex.States) _ _

def vacuumRealization : TangleRealization emptyWord FilteredComplex.unitComplex where
 __ := vacuumBasisMaps
 differential_eq:=by simp[ClosedTangles.BasisMaps.inBasis, show emptyWord.basedComplex.complex.d=0 from rfl]
 basisMaps_inverse := by
    let : Unique emptyWord.basedComplex.complex.States :=
      inferInstanceAs (Unique vacuumReference.complex.States)
    constructor <;>
      ext i j <;> rw[Matrix.mul_apply, Matrix.one_apply, ite_eq_left (Subsingleton.elim _ _ : i = j)]
    all_goals rw[Fintype.sum_unique]; simp [vacuum_matrix, vacuum_inverse]

end

end OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles

namespace OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles

noncomputable section

open Complexes Complexes.Matching Function BasedTangle Diagram Matrix Equiv
open Tangle
open scoped Classical

structure RealizedComplex(X : FilteredComplex) where
  word : ClosedWord
  realization : TangleRealization word X

namespace RealizedComplex
variable {X Y : FilteredComplex}

abbrev pair (u : RealizedComplex X) (v : RealizedComplex Y) : RealizedComplex (X.tensor Y) :=
  ⟨_, tensorRealization u.realization v.realization⟩

abbrev vacuum : RealizedComplex FilteredComplex.unitComplex := ⟨_, vacuumRealization⟩

end RealizedComplex

variable {X Y A B C : FilteredComplex}

inductive Realizes (u : RealizedComplex X) (v : RealizedComplex Y) :
    Operation X Y→MovieMap emptyBoundary emptyBoundary→Prop where
 | def_ (z:Operation X Y)(q:ℤ)(f h)
   (d : z.deg = u.realization.shift+q-v.realization.shift)
   (y : ∀E, z.eval E = u.realization.inBasis v.realization.toBasisMaps f) :
   Realizes u v z ⟨u.word, v.word, q, f, h⟩

namespace Realizes
variable {u : RealizedComplex X} {v : RealizedComplex Y} {m : Operation X Y}
  {p : MovieMap emptyBoundary emptyBoundary}

lemma ends(h : Realizes u v m p) : p.source = u.word ∧ p.target = v.word := by
  cases h;exact ⟨rfl, rfl⟩

lemma degree(h : Realizes u v m p) : m.deg = u.realization.shift+p.q-v.realization.shift := by
  cases h;assumption

lemma exists_realization (u : RealizedComplex X) (v : RealizedComplex Y) (l : p.source = u.word)
    (r : p.target = v.word) :
    ∃z, Realizes u v z p := by
 cases p;cases u;cases v;cases l;cases r
 rename_i x y k f h i j
 exact ⟨.direct _ _ (i.isChainMap_inBasis j h), .def_ _ _ _ _ rfl (fun _ => rfl)⟩

lemma unit (u : RealizedComplex X) : Realizes u u (.unit _) (.identity u.word) :=
 .def_ _ _ _ _ (by rw [Operation.deg];abel) (fun E => by rw [Operation.eval, BasisMaps.id u.realization.basisMaps_inverse])

lemma comp {n : Operation Y A} {r : RealizedComplex A} {q : MovieMap emptyBoundary emptyBoundary}
 (i : Realizes u v m p)(j : Realizes v r n q) :
 Realizes u r (m.comp n) (p.vcomp q) := by
 cases i; cases j
 rename_i a f h d y b g l t z
 rw [MovieMap.vcomp_mk]
 exact .def_ _ _ _ _ (by rw [Operation.deg, d, t];abel)
    (fun E => by erw[Operation.eval, y, z];exact (ClosedTangles.BasisMaps.mul v.realization.basisMaps_inverse _ _ _).symm)

lemma tensor {n : Operation A B} {r : RealizedComplex A} {s : RealizedComplex B}
    {q : MovieMap emptyBoundary emptyBoundary}
 (i : Realizes u v m p)(j : Realizes r s n q) :
 Realizes (u.pair r) (v.pair s) (m.tensor n) (p.horizontalComp q) := by
 cases i; cases j
 rename_i a f h d y b g l t z
 refine .def_ _ (a+b) _ _ ?_ (fun E => ?_)

 · rw[Operation.deg,d,t]; exact show _=u.realization.shift+r.realization.shift+(a+b)-(v.realization.shift+s.realization.shift) from by abel
 erw[Operation.eval, y, z]
 exact (TangleBasisMaps.paired_at u.realization.toBasisMaps r.realization.toBasisMaps
     v.realization.toBasisMaps s.realization.toBasisMaps 0 f g).symm

lemma homotopic {n : Operation X Y} {q : MovieMap emptyBoundary emptyBoundary}
 (i : Realizes u v m p)(j : Realizes u v n q)(e : p.Homotopic q) : m.Homotopic n := by
 cases i;cases j;cases e
 rename_i a f h d y g l t z w
 intro E b
 erw [f, t, y E, h E]
 exact ⟨rfl, u.realization.homotopic_inBasis v.realization w⟩

end Realizes

end

end OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles

namespace OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles

noncomputable section

open Complexes Complexes.Matching Function BasedTangle Diagram Matrix Equiv
open Tangle
open scoped Classical

variable {X Y Z : FilteredComplex}

lemma RealizedComplex.tensor_matrix_apply(u : RealizedComplex X) (v : RealizedComplex Y)
  (j : (u.word.cat v.word).State)(i : (X.tensor Y).Index) :
  (u.pair v).realization.matrix j i =
    u.realization.matrix (u.word.firstState v.word j) i.1 * v.realization.matrix
      (u.word.secondState v.word j) i.2 := by

  erw [TangleBasisMaps.matrix_tensor, submatrix_apply, GradedBasis.gradedTensor, Matrix.of_apply,
      zero_mul, χ_zero, one_mul]
  rfl

namespace Realizes

lemma w_id {u : RealizedComplex X} {v : RealizedComplex Y}
  (m : X.BasisIso Y)
  (d : u.word = v.word)(p : u.realization.shift = v.realization.shift) (k : ∀i, m.scalar i = 1)
  (h : ∀(i : X.Index)(a b), Word.Similar a b→u.realization.matrix a i = v.realization.matrix b
      (m.equiv i)) :
  Realizes u v (.layout m) (.identity u.word) ∧ Realizes v u (.layout m.symm)
    (.identity v.word) := by
 cases u;cases v;cases d;rename_i x u v
 have f : v.matrix*m.matrix = u.matrix := by
    ext j i
    rw[m.col, k i, mul_one]
    exact (h i j j ⟨rfl, rfl⟩).symm
 have g:u.matrix*m.symm.matrix=v.matrix:=by rw [←f,Matrix.mul_assoc,m.inverse_mul,Matrix.mul_one]
 simp only at p
 exact ⟨.def_ _ _ _ _ (by rw[Operation.deg];dsimp; rw[p];simp) (fun E => by
    rw [Operation.eval, ClosedTangles.BasisMaps.inBasis, Matrix.mul_one]; dsimp;rw [←f, ←Matrix.mul_assoc, v.basisMaps_inverse.2, Matrix.one_mul]),
    .def_ _ _ _ _ (by rw[Operation.deg];dsimp;rw[p];simp) (fun E => by
    rw [Operation.eval, ClosedTangles.BasisMaps.inBasis, Matrix.mul_one];dsimp;rw [←g, ←Matrix.mul_assoc, u.basisMaps_inverse.2, Matrix.one_mul])⟩

lemma assoc (u : RealizedComplex X) (v : RealizedComplex Y) (t : RealizedComplex Z) :
 let i := (u.pair v).pair t
 let j := u.pair (v.pair t)
 Realizes i j (.layout (.assoc X Y Z)) (.identity i.word) ∧
 Realizes j i (.layout (FilteredComplex.BasisIso.assoc X Y Z).symm) (.identity j.word) :=
 w_id _ (Word.cat_assoc ..) (add_assoc ..) (fun _ => rfl) (by
   intro i a b h
   change Word.Similar (x' := u.word.cat (v.word.cat t.word)) (x := (u.word.cat v.word).cat t.word)
     a b at h
   rw [RealizedComplex.tensor_matrix_apply, RealizedComplex.tensor_matrix_apply,
       RealizedComplex.tensor_matrix_apply, RealizedComplex.tensor_matrix_apply,
       (Word.assoc u.word v.word t.word h).1, (Word.assoc _ _ _ h).2.1, (Word.assoc _ _ _ h).2.2, mul_assoc]
   rfl)

lemma right (u : RealizedComplex X) :
 let i := u.pair RealizedComplex.vacuum
 Realizes i u (.layout (.right X)) (.identity i.word) ∧
 Realizes u i (.layout (FilteredComplex.BasisIso.right X).symm) (.identity u.word) :=
 w_id _ (Word.cat_nil ..) (add_zero _) (fun _ => rfl) (by
   intro i a b h
   rw [RealizedComplex.tensor_matrix_apply]
   erw [Word.tail_same u.word h, vacuum_matrix, mul_one]; rfl)

lemma left (u : RealizedComplex X) :
 let i := RealizedComplex.vacuum.pair u
 Realizes i u (.layout (.left X)) (.identity i.word) ∧
 Realizes u i (.layout (FilteredComplex.BasisIso.left X).symm) (.identity u.word) :=
 w_id _ rfl (zero_add _) (fun _ => rfl) (by
    intro i a b h
    rw[RealizedComplex.tensor_matrix_apply]
    have m := u.word.state_ext h.1 h.2
    erw [Word.head_same, vacuum_matrix, one_mul, m];rfl)

end Realizes

end

end OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles

namespace OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles

noncomputable section

open Complexes Complexes.Matching Function BasedTangle Diagram Matrix Equiv
open Tangle
open scoped Classical

variable {ι : Type} (k : ι→FilteredComplex)

def realizeList(v : ∀i, RealizedComplex (k i)) : ∀(l : List ι), RealizedComplex (tensorList k l)
 | []=>.vacuum
 | i::l => (v i).pair (realizeList v l)

variable {k}
namespace Realizes

variable (v : ∀i, RealizedComplex (k i))
variable {a b : List ι} {m : Operation (tensorList k a) (tensorList k b)}
  {p : MovieMap emptyBoundary emptyBoundary}

lemma prependIdentities(h : Realizes (realizeList k v a) (realizeList k v b) m p) (l) :
 Realizes (realizeList k v (l++a)) (realizeList k v (l++b))
     (Operation.prependIdentities k l m)
       ((MovieMap.identity (realizeList k v l).word).horizontalComp p) := by
 induction l
 · rwa [show MovieMap.identity (realizeList _ v []).word = MovieMap.unit emptyBoundary from rfl,
       MovieMap.left]
 rename_i i l ih
 rw [show (realizeList k v (i::l)).word = (v i).word.cat (realizeList k v l).word from rfl,
     ←MovieMap.horizontal_identity, MovieMap.horizontal_assoc]
 exact (Realizes.unit _).tensor ih

lemma after {A B : FilteredComplex} {x : RealizedComplex A} {y : RealizedComplex B}
    {p : MovieMap emptyBoundary emptyBoundary} {m : Operation A B}
 (u : Realizes x y m p)
 {X : FilteredComplex}{r : RealizedComplex X}{l : Operation B X}
 (h : Realizes y r l (.identity y.word)) :
    Realizes x r (m.comp l) p := by
 have z := u.comp h
 exact (show p.vcomp (.identity y.word) = p from (u.ends.2 ▸ MovieMap.comp_identity p)) ▸ z

lemma before {A B : FilteredComplex} {x : RealizedComplex A} {y : RealizedComplex B}
    {p : MovieMap emptyBoundary emptyBoundary} {m : Operation A B}
 (u : Realizes x y m p)
 {X : FilteredComplex}{r : RealizedComplex X}{l : Operation X A}
 (h : Realizes r x l (.identity r.word)) :
 Realizes r y (l.comp m) p := by
 have z := h.comp u
 have t : p.source = r.word := u.ends.1.trans h.ends.2.symm
 exact (show MovieMap.vcomp (.identity r.word) p = p from (t ▸ MovieMap.identity_comp p)) ▸ z

lemma splitList (l r) :
 Realizes (realizeList k v (l++r)) ((realizeList k v l).pair (realizeList k v r))
   (Operation.splitList k r l)
   (.identity (realizeList k v (l++r)).word) := by
 induction l
 · exact (Realizes.left _).2

 rename_i a l ih
 have e :=
   ((Realizes.unit (v a)).tensor ih).after ((assoc (v a) (realizeList k v l) (realizeList k v r)).2)
 rw[MovieMap.horizontal_identity] at e;exact e

lemma plug {i : ι} {m : Operation (tensorList k a) (k i)}
 (h : Realizes (realizeList k v a) (v i) m p) (l r) :
 Realizes (realizeList k v (l++(a++r))) (realizeList k v (l++i::r)) (Operation.plug k l r m)
   ((MovieMap.identity (realizeList k v l).word).horizontalComp
       (p.horizontalComp (MovieMap.identity (realizeList k v r).word))) :=
   prependIdentities v ((h.tensor (Realizes.unit (realizeList k v r))).before (splitList v a r)) l

lemma swapped {i j : ι} {p : MovieMap emptyBoundary emptyBoundary}
 (h : Realizes ((v i).pair (v j)) ((v j).pair (v i))
    (.layout (.exchange _ _)) p)(l r) :
 Realizes (realizeList k v (l++ i::j::r)) (realizeList k v (l++j::i::r))
   (Operation.prependIdentities k l (Operation.rotate k i j r))
     ((MovieMap.identity (realizeList k v l).word).horizontalComp
     (p.horizontalComp (MovieMap.identity (realizeList k v r).word))) :=
 prependIdentities (a := i::j::r) (b := j::i::r) v
   (((h.tensor (Realizes.unit (realizeList k v r))).after ((assoc _ _ _).1)).before
     ((assoc _ _ _).2)) l

end Realizes

end

end OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles

namespace OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles

noncomputable section

open Complexes Complexes.Matching Function BasedTangle Diagram Matrix Equiv
open Tangle
open scoped Classical

namespace RealizedComplex
variable {X Y : FilteredComplex} (u : RealizedComplex X) (v : RealizedComplex Y)

def flips :=
 (tensorIndexEquiv u.word v.word).trans <| (prodComm _ _).trans (tensorIndexEquiv v.word u.word).symm

lemma first_flip (i : (u.pair v).word.State) :
    v.word.firstState u.word (flips u v i) = u.word.secondState v.word i :=
 congrArg Prod.fst ((tensorIndexEquiv v.word u.word).apply_symm_apply _)

lemma second_flip (i : (u.pair v).word.State) :
    v.word.secondState u.word (flips u v i) = u.word.firstState v.word i :=
 congrArg Prod.snd ((tensorIndexEquiv v.word u.word).apply_symm_apply _)

def koszulSign (i : (u.pair v).word.State) : ℂ :=
 χ ((wordBasis u.word).h (u.word.firstState v.word i)*(wordBasis v.word).h
     (u.word.secondState v.word i))

def exchange : (u.pair v).word.basedComplex.complex.Matrices (v.pair u).word.basedComplex.complex :=
 Matrix.of fun j i => if j = flips u v i then koszulSign u v i else 0

lemma braid :
 exchange u v *(u.pair v).realization.matrix = (v.pair u).realization.matrix *
   (FilteredComplex.BasisIso.exchange X Y).matrix := by

 ext j i; rw[Matrix.mul_apply, FilteredComplex.BasisIso.col]
 obtain ⟨t, rfl⟩ := (flips u v).surjective j
 erw [Finset.sum_eq_single (t : ChainComplex.States (u.pair v).word.basedComplex.complex)]

 · erw [tensor_matrix_apply, tensor_matrix_apply, first_flip, second_flip]
   simp only [exchange, koszulSign, FilteredComplex.BasisIso.exchange, prodComm_apply, Prod.swap]
   by_cases k : u.realization.matrix (u.word.firstState v.word t) i.1 = 0; simp [k]
   by_cases d : v.realization.matrix (u.word.secondState v.word t) i.2 = 0; simp [d]
   erw [of_apply, ite_eq_left rfl]
   erw[TangleBasisMaps.preservesDegree_inverse _ _ _ k, TangleBasisMaps.preservesDegree_inverse _ _ _ d];ring

 ·
   intro y _ h
   erw [exchange, of_apply, ite_eq_right (fun k => h ((u.flips v).injective k).symm), zero_mul]
 intro h;exact (h (@Finset.mem_univ ((u.pair v).word.basedComplex.complex.gradedSum.State) _ t)).elim

lemma Pin.reveal {x y : ClosedWord}
  (u : TangleRealization x X)(v : TangleRealization y Y)
  {f : x.basedComplex.complex.Matrices y.basedComplex.complex}{m : X.Matrices Y}
  (h : f*u.matrix = v.matrix*m) :
   u.inBasis v.toBasisMaps f = m ∧
   f = u.embed v.toBasisMaps m := by
 constructor
 · rw[ClosedTangles.BasisMaps.inBasis, Matrix.mul_assoc, h, ← Matrix.mul_assoc, v.basisMaps_inverse.2,
       Matrix.one_mul]
 rw[BasisMaps.embed, ←h, Matrix.mul_assoc, u.basisMaps_inverse.1, Matrix.mul_one]

lemma Pin.realizes {x y : ClosedWord}
  (u : TangleRealization x X)(v : TangleRealization y Y)
  {f : x.basedComplex.complex.Matrices y.basedComplex.complex}{m : X.Matrices Y}{c}
  (h : f*u.matrix = v.matrix*m)(l : X.IsChainMap Y c m) :
  f ∈ x.basedComplex.complex.Hom y.basedComplex.complex 0 (c+v.shift-u.shift) := by
 have k := (Pin.reveal u v h).2
 apply (ChainComplex.mem_hom_iff ..).mpr
 refine ⟨k.symm ▸ u.filtered_embed v.toBasisMaps l.1, ?_⟩

 rw [ChainComplex.homDifferential_apply, χ_zero, one_smul]
 apply sub_eq_zero.mpr
 suffices i :
     u.inBasis v.toBasisMaps (y.basedComplex.complex.d*f) = u.inBasis v.toBasisMaps
       (f*x.basedComplex.complex.d) by
   have n := congrArg (fun m => v.matrix*m*u.inverseMatrix) i
   simp only [ClosedTangles.BasisMaps.inBasis, Matrix.mul_assoc, ← Matrix.mul_assoc v.matrix _,
       u.basisMaps_inverse.1, v.basisMaps_inverse.1, Matrix.mul_one, Matrix.one_mul] at n
   exact n
 rw [ClosedTangles.BasisMaps.mul v.basisMaps_inverse, ClosedTangles.BasisMaps.mul u.basisMaps_inverse,
     v.differential_eq, u.differential_eq, (Pin.reveal u v h).1];exact l.2

lemma exchange_mem_hom : exchange u v ∈
   ChainComplex.Hom _ _ 0 0 := by
 have h := Pin.realizes _ _ (braid u v) (FilteredComplex.BasisIso.isMap (.exchange X Y))
 rwa[show (0 : ℤ)+(v.pair u).realization.shift-(u.pair v).realization.shift = 0 by
    change 0+(v.realization.shift+u.realization.shift)-(u.realization.shift+v.realization.shift) = 0;abel] at h

lemma support {i j} (h : exchange u v i j ≠ 0) : i = flips u v j :=
  of_not_not fun k => h (ite_eq_right k)

lemma exchange_baseState (h : (flips u v) (u.pair v).word.basedComplex.baseState.val =
      (v.pair u).word.basedComplex.baseState.val)
    (c : u.word.firstState v.word (u.pair v).word.basedComplex.baseState.val =
        u.word.basedComplex.baseState.val) :
 exchange u v (v.pair u).word.basedComplex.baseState.val
   (u.pair v).word.basedComplex.baseState.val = 1 := by
 erw [exchange, of_apply, ite_eq_left h.symm, koszulSign, c,
    show (wordBasis u.word).h _ = 0 from Word.baseDegreeZero u.word]
 simp

lemma flips_involutive (i) : flips v u (flips u v i) = i :=
  (flips u v).symm_apply_apply _

lemma first_baseState :
    u.word.firstState v.word (u.pair v).word.basedComplex.baseState.val =
      u.word.basedComplex.baseState.val := by

 have k :=
   (Word.concatEquiv u.word v.word).symm.map_isolated (u.word.cat v.word).basedComplex.baseState
 rw [(u.word.concatEquiv v.word).symm.basedEquiv.map_baseState] at k
 exact (congrArg (fun i => firstState (X := u.word.basedComplex.complex)
       (Y := v.word.basedComplex.complex) i) k.symm).trans (congrArg Subtype.val
     (BasedComplex.fst_glue ..))

lemma exchange_inv : v.exchange u*u.exchange v = 1 := by
 let x := ((u.pair v).realization)
 let y := ((v.pair u).realization)
 have e :
     (FilteredComplex.BasisIso.exchange Y X).matrix =
       (FilteredComplex.BasisIso.exchange X Y).symm.matrix := by
   ext i j
   rw [FilteredComplex.BasisIso.matrix, FilteredComplex.BasisIso.matrix, Matrix.of_apply,
       Matrix.of_apply]
   change (if i = (FilteredComplex.BasisIso.exchange Y X).equiv j then χ (Y.h j.1 *
         X.h j.2) else 0) =
       if i = (FilteredComplex.BasisIso.exchange Y X).equiv j then χ (X.h j.2 * Y.h j.1) else 0
   rw [_root_.mul_comm (Y.h _)]
 calc
  _ =v.exchange u*(u.exchange v*(x.matrix*x.inverseMatrix)):=by erw[x.basisMaps_inverse.1,Matrix.mul_one]
  _ = 1 := by
    erw[← Matrix.mul_assoc (u.exchange v), braid u v, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        braid v u, e,
      Matrix.mul_assoc ((u.pair v).realization.matrix), FilteredComplex.BasisIso.round, Matrix.mul_one]
    exact x.basisMaps_inverse.1

end RealizedComplex

end

end OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles

namespace OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles

noncomputable section

open Complexes Complexes.Matching Function BasedTangle Diagram Matrix Equiv
open Tangle
open scoped Classical

namespace RealizedComplex
variable {X Y : FilteredComplex}

lemma realizes_exchange (u : RealizedComplex X) (v : RealizedComplex Y)
  (f : (u.pair v).word.basedComplex.complex.Matrices (v.pair u).word.basedComplex.complex)
  (h : f ∈ ChainComplex.Hom _ _ 0 0)
  (tr : f (v.pair u).word.basedComplex.baseState.val (u.pair v).word.basedComplex.baseState.val = 1)
  (s : ∀i j, f j i ≠ 0 → u.word.firstState v.word i = v.word.secondState u.word j ∧
      u.word.secondState v.word i = v.word.firstState u.word j) :
   Realizes (u.pair v) (v.pair u) (.layout (.exchange X Y)) ⟨_, _, _, f, h⟩ := by
 have r i j (h : f j i ≠ 0) : j = u.flips v i :=
   (tensorIndexEquiv v.word u.word).injective (Prod.ext ((s i j h).2.symm.trans (u.first_flip v i).symm)
      ((s i j h).1.symm.trans (u.second_flip v i).symm))
 have l : v.exchange u*f = 1 := by
   refine ChainComplex.diagonal_unique (Word.connectedCube _) ?_ (ChainComplex.mul_mem_hom
       (v.exchange_mem_hom u) h)
        (i := (u.pair v).word.basedComplex.baseState.val) ?_
   · intro i j n;rw [Matrix.mul_apply]
     exact Finset.sum_eq_zero fun k _ => not_not.mp fun m =>
        n (((v.support u (left_ne_zero_of_mul m)).trans
          (congrArg (v.flips u) (r j k (right_ne_zero_of_mul m)))).trans (u.flips_involutive v j))
   have e := r _ _ (tr.symm ▸ one_ne_zero)
   rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem _ (Finset.mem_univ
         (v.pair u).word.basedComplex.baseState.val)]
   · rw [tr, v.exchange_baseState u (e ▸ u.flips_involutive v _) (v.first_baseState u), mul_one]
   exact fun _ _ n => not_not.mp fun m => n ((r _ _ (right_ne_zero_of_mul m)).trans e.symm)

 have t : f = u.exchange v :=
    (Matrix.one_mul _).symm.trans
      (((congrArg (fun a => a*f) (v.exchange_inv u).symm).trans (Matrix.mul_assoc ..)).trans
         ((congrArg (u.exchange v * ·) l).trans (Matrix.mul_one ..)))

 subst f
 exact .def_ _ _ _ _ (by rw [Operation.deg];
                          change 0 = u.realization.shift+v.realization.shift+0-(v.realization.shift+u.realization.shift);
                          abel)
    (fun _ => (Pin.reveal _ _ (u.braid v)).1.symm)

end RealizedComplex

end

end OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles
