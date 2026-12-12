import OAI.Geometry.Skein.Lee.GluingSigns

/-!
Composing diagram maps vertically and horizontally satisfies interchange. The crossing order
determines the Koszul exponent on edges of the resolution cube.
-/

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

structure MovieMap (A B : OrientedBoundary) where
  source : Word A B
  target : Word A B
  q : ℤ
  f : source.basedComplex.complex.Matrices target.basedComplex.complex
  isChainMap : f ∈ source.basedComplex.complex.Hom target.basedComplex.complex 0 q

namespace MovieMap
variable {A B C D : OrientedBoundary}

def verticalComp {x y : Word A B} (p : x.basedComplex.complex.Matrices y.basedComplex.complex)
    {z : Word A B} (r : y.basedComplex.complex.Matrices z.basedComplex.complex) := r*p

open Complexes.ChainComplex

def vcomp (p q : MovieMap A B) := by
 classical
 exact ({
  source := p.source
  target := q.target
  q := p.q+q.q
  f := if h : p.target = q.source then
     q.f * (show Matrices p.source.basedComplex.complex q.source.basedComplex.complex by
       rw [← h]
       exact p.f) else 0
  isChainMap := by
    split
    · rename_i h
      obtain ⟨_, y, k, f, u⟩ := p
      obtain ⟨_, z, r, g, w⟩ := q
      cases h
      exact add_comm r k ▸ ChainComplex.mul_mem_hom w u
    exact Submodule.zero_mem _ } : MovieMap A B)

variable {x y z w : Word A B} {k l m : ℤ}
variable {f : Matrices x.basedComplex.complex y.basedComplex.complex}
  {g : Matrices y.basedComplex.complex z.basedComplex.complex}
  {h : Matrices z.basedComplex.complex w.basedComplex.complex}
variable {u : f ∈ Hom x.basedComplex.complex y.basedComplex.complex 0 k}
  {v : g ∈ Hom y.basedComplex.complex z.basedComplex.complex 0 l}
variable {r : h ∈ Hom z.basedComplex.complex w.basedComplex.complex 0 m}

abbrev identity (x : Word A B) : MovieMap A B := ⟨x, x, 0, 1, ChainComplex.one_mem_hom⟩

lemma eq_mk {k k' : ℤ} {x y : Word A B} {f g} {u v} (e : k = k') (t : f = g) :
   mk x y k f u=mk x y k' g v := by cases t;subst_vars;rfl

lemma vcomp_mk :
    vcomp ⟨x, y, k, f, u⟩ ⟨y, z, l, g, v⟩ =
      ⟨x,z,k+l,g*f,add_comm l k ▸ ChainComplex.mul_mem_hom v u⟩ := by simp [vcomp]

lemma assoc (p q s : MovieMap A B) (e : p.target = q.source) (i : q.target = s.source) :
   vcomp (vcomp p q) s = vcomp p (vcomp q s) := by
   cases p;cases q;cases s;cases e;cases i
   rw [vcomp_mk, vcomp_mk, vcomp_mk, vcomp_mk]
   exact eq_mk (add_assoc ..) (Matrix.mul_assoc ..).symm

@[simp] lemma identity_comp (p : MovieMap A B) : vcomp (identity p.source) p = p := by
   cases p
   dsimp only [identity]
   rw [vcomp_mk]
   exact eq_mk (zero_add _) (Matrix.mul_one _)

@[simp] lemma comp_identity (p : MovieMap A B) : vcomp p (identity p.target) = p := by
   cases p
   dsimp only [identity]
   rw [vcomp_mk]
   exact eq_mk (add_zero _) (Matrix.one_mul _)

inductive Homotopic : MovieMap A B→MovieMap A B→ Prop where
 | mk {x y:Word A B} {k:_} {f g:_} {u:_} {r:_} (p:ChainComplex.Homotopic x.basedComplex.complex y.basedComplex.complex 0 k f g) : MovieMap.Homotopic ⟨x,y,k,f,u⟩ ⟨x,y,k,g,r⟩

namespace Homotopic

@[refl] lemma refl (p : MovieMap A B) : p.Homotopic p := by
  cases p;exact .mk (ChainComplex.Homotopic.refl _)

@[symm] lemma symm {p q : MovieMap A B} (e : p.Homotopic q) : q.Homotopic p := by
  cases e; exact .mk (ChainComplex.Homotopic.symm ‹_›)

@[trans] lemma trans {p q s : MovieMap A B} (e : p.Homotopic q) (i : q.Homotopic s) :
   p.Homotopic s := by cases e; cases i; exact .mk (ChainComplex.Homotopic.trans ‹_› ‹_›)

open Complexes.ChainComplex

lemma vertical {p q p' q' : MovieMap A B} (e : p.Homotopic p') (i : q.Homotopic q')
    (s : p.target = q.source) :
    (vcomp p q).Homotopic (vcomp p' q') := by
  cases e; cases i; cases s
  rename_i z _ n f g u v d y k a b h t w
  rw [vcomp_mk, vcomp_mk]
  exact .mk ((add_comm k n) ▸ ((d.postcomp h).trans (w.precomp v)))

end Homotopic

lemma equal {p q : MovieMap A B}
    (l : p.source = q.source) (r : p.target = q.target) (m : p.q = q.q)
    (u : ∀{i i' j j'}, Word.Similar i i'→Word.Similar j j'→p.f i j = q.f i' j') :
   p = q := by
 cases p; cases q; cases l;cases r;cases m
 apply eq_mk rfl
 exact Matrix.ext fun _ _ => u ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

end MovieMap

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram.MovieMap

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.ChainComplex
open BasedTangle
open scoped Classical Matrix
variable {A B C D : OrientedBoundary}

def horizontalMatrix (p : MovieMap A B) (q : MovieMap B C) :
    Matrices (p.source.basedComplex ⋆ q.source.basedComplex).complex
      (p.target.basedComplex ⋆ q.target.basedComplex).complex :=
    tensorMap 0 p.f q.f

lemma horizontal_mem_hom (p : MovieMap A B) (q : MovieMap B C) : horizontalMatrix p q ∈
   Hom (p.source.basedComplex ⋆ q.source.basedComplex).complex
     (p.target.basedComplex ⋆ q.target.basedComplex).complex 0 (p.q+q.q) :=
   by
     have u := (A.basedBoundary.toBoundary.gluing ..).tensor_mem_hom p.isChainMap q.isChainMap
     exact u

def horizontalComp (p : MovieMap A B) (q : MovieMap B C) : MovieMap A C where
 source := p.source.cat q.source
 target := p.target.cat q.target
 q := p.q+q.q
 f := (Word.concatEquiv p.target q.target).basedEquiv.homotopyEquiv.forward * (horizontalMatrix p q * (Word.concatEquiv p.source q.source).basedEquiv.homotopyEquiv.inverse)
 isChainMap := by
  have u := horizontal_mem_hom p q
  have v := mul_mem_hom u (Word.concatEquiv p.source q.source).inverse_permutation.chain
  rw [add_zero, add_zero] at v
  simpa using mul_mem_hom (Word.concatEquiv p.target q.target).forward_permutation.chain v

variable (p : MovieMap A B) (q : MovieMap B C)

lemma horizontal_apply (i j) : (p.horizontalComp q).f i j =
    p.f (p.target.firstState q.target i) (p.source.firstState q.source j)*
    q.f (p.target.secondState q.target i) (p.source.secondState q.source j) := by
 dsimp only [horizontalComp]
 erw [←Matrix.mul_assoc, (Word.concatEquiv ..).inverse_permutation.last]
 let u := Word.concatEquiv p.target q.target
 erw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (u.equiv.symm i) (Finset.mem_univ _)]
 · erw [u.forward_permutation.entry_eq, ite_eq_left (by show u.equiv _ = _;exact u.equiv.apply_symm_apply _), one_mul]
   erw [horizontalMatrix, tensorMap_at, zero_mul, χ_zero, one_mul]
   exact rfl
 intro z _ e
 erw [u.forward_permutation.entry_eq, ite_eq_right (fun h => e (u.equiv.eq_symm_apply.mpr h)),
     zero_mul]

lemma horizontal_assoc (r : MovieMap C D) :
   (p.horizontalComp q).horizontalComp r = p.horizontalComp (q.horizontalComp r) := by
  refine equal (Word.cat_assoc ..) (Word.cat_assoc ..) (add_assoc ..) ?_
  intro i i' j j' e d
  change Word.Similar (x := (p.target.cat q.target).cat r.target)
     (x' := p.target.cat (q.target.cat r.target)) i i' at e
  change Word.Similar (x := (p.source.cat q.source).cat r.source)
     (x' := p.source.cat (q.source.cat r.source)) j j' at d
  rw (transparency := .default) [horizontal_apply, horizontal_apply, horizontal_apply,
      horizontal_apply,
    (Word.assoc _ _ _ e).1, (Word.assoc _ _ _ d).1,
    (Word.assoc _ _ _ e).2.1, (Word.assoc _ _ _ d).2.1,
    (Word.assoc _ _ _ e).2.2, (Word.assoc _ _ _ d).2.2,
    mul_assoc]
  rfl

abbrev unit (A : OrientedBoundary) := identity (Word.nil A)

lemma right : p.horizontalComp (unit B) = p := by
 refine equal (Word.cat_nil ..) (Word.cat_nil ..) (add_zero _) ?_
 intro i i' j j' a b
 change Word.Similar (x := p.target.cat (Word.nil B)) i i' at a
 change Word.Similar (x := p.source.cat (Word.nil B)) j j' at b
 rw [horizontal_apply p (unit B)]
 dsimp only [unit, identity];rw [Matrix.one_apply]
 have u := Word.tail_same _ a
 have v := Word.tail_same _ b

 rw [u];erw [v]
 by_cases h : p.f i' j' = 0
 · rw [h, zero_mul]
 rw [ite_eq_left, mul_one]
 have g := (sameEnds_iff ..).mp (hom_support p.isChainMap h).ends
 exact identity_state_eq_iff.mpr (show leftColors (p.target.secondState (Word.nil B) i) =
     leftColors (p.source.secondState (Word.nil B) j) from by
    erw [←Word.shared, ←Word.shared, u, v]; exact g.2.symm)

lemma left : (unit A).horizontalComp p = p := by
 refine eq_mk (zero_add _) ?_
 ext i j
 refine (horizontal_apply (unit A) p i j).trans ?_
 dsimp only [unit, identity];erw [Matrix.one_apply, Word.head_same, Word.head_same]
 by_cases h : p.f i j = 0
 · rw [h, mul_zero]
 rw [ite_eq_left, one_mul]
 have g := (sameEnds_iff ..).mp (hom_support p.isChainMap h).ends
 exact identity_state_eq_iff.mpr (((Word.nil A).first _ i).symm.trans (g.1.symm.trans ((Word.nil A).first p.source j)))

end

end OAI.Geometry.Skein.Lee.Diagram.MovieMap

namespace OAI.Geometry.Skein.Lee.Diagram.MovieMap

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.ChainComplex
open scoped Classical Matrix
variable {A B C D : OrientedBoundary} {p p' : MovieMap A B} {q q' : MovieMap B C}

lemma interchange (x : p.target = p'.source) (y : q.target = q'.source) :
      vcomp (p.horizontalComp q) (p'.horizontalComp q') =
         horizontalComp (p.vcomp p') (q.vcomp q') := by
 rcases p with ⟨b, h, u, f, l⟩; cases p';cases x; rename_i c v g m
 rcases q with ⟨s, z, r, a, t⟩; cases q'; cases y; rename_i d w j h₂
 conv => enter [1]; unfold horizontalComp
 rw [vcomp_mk, vcomp_mk, vcomp_mk]
 have k := (A.basedBoundary.toBoundary.gluing ..).interchange
   ((mem_hom_iff ..).mp l).1 ((mem_hom_iff ..).mp t).1 ((mem_hom_iff ..).mp m).1 ((mem_hom_iff ..).mp h₂).1
 simp only [zero_mul, χ_zero, zero_add, one_smul] at k
 have t := (h.concatEquiv z).inverse_identities
 unfold horizontalComp
 apply eq_mk (by dsimp;omega)
 rw [Matrix.mul_assoc, Matrix.mul_assoc, ←Matrix.mul_assoc
     (Word.concatEquiv _ _).basedEquiv.homotopyEquiv.inverse, t, Matrix.one_mul,
     ←Matrix.mul_assoc (horizontalMatrix _ _)]
 exact congrArg (fun w => (c.concatEquiv d).basedEquiv.homotopyEquiv.forward*
     (w*(b.concatEquiv s).basedEquiv.homotopyEquiv.inverse))
   (show _ = _ from k)

lemma congr (a : p.Homotopic p') (b : q.Homotopic q') :
    (p.horizontalComp q).Homotopic (p'.horizontalComp q') := by
 cases a
 rename_i h j v f g k t s
 cases b
 rename_i i d r a b u z x
 have y := ((A.basedBoundary.toBoundary.gluing ..).homotopic_left s u).trans
    ((A.basedBoundary.toBoundary.gluing ..).homotopic_right t x)
 change ChainComplex.Homotopic (h.basedComplex.comp i.basedComplex).complex
   (j.basedComplex.comp d.basedComplex).complex 0 (v+r) _ _ at y
 have e :=
   (y.precomp (h.concatEquiv i).inverse_permutation.chain).postcomp
     (j.concatEquiv d).forward_permutation.chain
 rw [add_zero, zero_add, zero_add, add_zero] at e
 unfold horizontalComp
 exact .mk e

lemma horizontal_identity (x : Word A B) (y : Word B C) :
    (identity x).horizontalComp (identity y) = identity (x.cat y) := by
 apply eq_mk (by simp)
 have a : horizontalMatrix (identity x) (identity y) = 1 := by
   have k :=
     (A.basedBoundary.toBoundary.gluing ..).tensor_id x.basedComplex.complex.gradedSum
       y.basedComplex.complex.gradedSum
   exact k
 rw [a, Matrix.one_mul]
 exact (x.concatEquiv y).symm.inverse_identities

end

end OAI.Geometry.Skein.Lee.Diagram.MovieMap

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Complexes Tangle Tangle.Boundary Complexes.ChainComplex Complexes.Matching
open scoped Classical Matrix

variable {ι U : Type}

structure CrossingOrder (ι U : Type) where
 crossings : Finset ι
 shift : ι→ℤ
 position : ι→ℝ
 visibleArcs : Set U
 edgeLabel : ι→(U→Bool)→Bool

namespace CrossingOrder
variable (e : CrossingOrder ι U) (b c : ι→Bool)

def localDegree (j) := homologicalShift (e.shift j) (b j)

def homologicalDegree := ∑j ∈ e.crossings, e.localDegree b j

def quantumDegree := ∑j ∈ e.crossings, quantumShift (e.shift j) (b j)

def prefixDegree (y : ℝ):=∑j ∈ e.crossings, if e.position j < y then e.localDegree b j else 0

def base := ∀i ∈ e.crossings, e.localDegree b i = 0

def Edge (l : ι) : Prop :=
   l ∈ e.crossings ∧ b l = false ∧ c l = true ∧ ∀ j ∈ e.crossings, j ≠ l→b j = c j

lemma edge_up {e : CrossingOrder ι U} {b c l}
   (t : e.Edge b c l) : ∀ j ∈ e.crossings, e.localDegree c j = e.localDegree b j+(if l =
       j then 1 else 0) := by
  intro j d; unfold localDegree homologicalShift
  by_cases q : l = j
  · subst j; simp [t.2.1, t.2.2.1]; ring
  simp [q, t.2.2.2 j d (Ne.symm q)]

def inversion (y : ι→ℝ) (i j : ι) : ℤ := if e.position i < e.position j ∧ y j < y i then 1 else 0

def koszulExponent (b : ι→Bool) (y : ι→ℝ) :=
 ∑i ∈ e.crossings, ∑j ∈ e.crossings, e.inversion y i j*e.localDegree b i*e.localDegree b j

def strict := Set.InjOn e.position e.crossings

variable {e b c}

lemma koszulExponent_eq (y) (d : ∀j ∈ e.crossings, b j = c j) :
    e.koszulExponent b y = e.koszulExponent c y := by
   exact Finset.sum_congr rfl fun i a=> Finset.sum_congr rfl fun j h=>by unfold CrossingOrder.localDegree; rw [d i a,d j h]

@[simp] lemma koszulExponent_base {y} (p : e.base b) : e.koszulExponent b y = 0 :=
   Finset.sum_eq_zero fun _ i=>Finset.sum_eq_zero fun _ _=>by rw [p _ i,mul_zero,zero_mul]

lemma koszulExponent_edge (se : e.strict) (y : ι→ℝ)
    (sy : Set.InjOn y e.crossings)
    {l}(h : e.Edge b c l) :
  χ (e.koszulExponent c y)* χ (e.prefixDegree b (e.position l)) =
    χ (e.koszulExponent b y)* χ (({e with position := y}).prefixDegree b (y l)) := by
  let sx := fun j => if e.position j < e.position l then e.localDegree b j else 0
  let ty := fun j => if y j < y l then e.localDegree b j else 0
  let R j := e.inversion y j l * e.localDegree b j
  let L j := e.inversion y l j * e.localDegree b j
  have p :
      e.koszulExponent c y = e.koszulExponent b y+ ((∑ j ∈ e.crossings, L j)+∑ j ∈ e.crossings,
          R j) := by
     calc
      _ = ∑ i ∈ e.crossings, ∑ j ∈ e.crossings,
         (e.inversion y i j*e.localDegree b i*e.localDegree b j+ ((if l = i then L j else 0) + (if l = j then R i else 0))) := by
        refine Finset.sum_congr rfl fun i a => Finset.sum_congr rfl fun j d => ?_
        rw [edge_up h _ a, edge_up h _ d]
        dsimp [L,R]; split_ifs <;>subst_vars <;> solve | ring | simp [inversion]
      _ = _ := by
                   simp only [Finset.sum_add_distrib]; unfold koszulExponent
                   congr 2
                   · rw [Finset.sum_comm]; simp [h.1]
                   simp [h.1]
  rw [p, χ_add, mul_assoc]
  congr 1
  change χ (_+_)*χ (∑j ∈ e.crossings, sx j) = χ (∑j ∈ e.crossings, ty j)
  rw [←χ_add, ←Finset.sum_add_distrib, ←Finset.sum_add_distrib]
  have eq : ∀ s : Finset ι, s ⊆ e.crossings → χ (∑j ∈ s, (L j+R j+sx j)) = χ (∑ j ∈ s, ty j) := by
     intro s; induction s using Finset.induction_on with
     | empty=> simp
     | @insert i s a ih =>
       intro v; have g := v (Finset.mem_insert_self i s)
       rw [Finset.sum_insert a, Finset.sum_insert a, χ_add, χ_add (ty i),
           ih ((Finset.subset_insert ..).trans v)]
       congr 1
       dsimp [L, R, sx, ty, inversion]
       rcases lt_trichotomy (e.position i) (e.position l) with u|u|u
       · rcases lt_trichotomy (y i) (y l) with w|w|w
         · simp [u, w, u.not_gt, w.not_gt]
         · cases sy g h.1 w;exact False.elim ((lt_irrefl _) u)
         simp [u, w, u.not_gt, w.not_gt, χ_add]
       · cases se g h.1 u
         simp
       rcases lt_trichotomy (y i) (y l) with w|w|w
       · simp [u, w, u.not_gt, w.not_gt]
       · cases sy g h.1 w;exact False.elim ((lt_irrefl _) u)
       simp [u, w, u.not_gt, w.not_gt]
  exact eq _ subset_rfl

end CrossingOrder

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein

open Function
open Lee Lee.Complexes Lee.Complexes.Matching
open Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle Lee.Diagram Lee.Diagram.Position
open scoped Classical Matrix
noncomputable section

namespace BoundaryWord
variable {n m k : ℕ}

abbrev SymmetricGroupThree := Equiv.Perm (Fin 3)

def signedLetter (v : (boundary m).Points→ SymmetricGroupThree) (i : Fin m) :=
  if checkerboard i then v ((endpointEquiv m).symm i) else (v ((endpointEquiv m).symm i))⁻¹

def wordProduct (m) (v : (boundary m).Points→SymmetricGroupThree) :=
  (List.ofFn (signedLetter v)).prod

def PreservesProduct (t : Diagram.Resolution m n) :=
  ∀ v : t.Coloring SymmetricGroupThree, wordProduct m (Boundary.sourceColors v) =
    wordProduct n (Boundary.targetColors v)

lemma preservesProduct_comp {a : Diagram.Resolution m n} {b : Diagram.Resolution n k}
    (u : PreservesProduct a) (p : PreservesProduct b) :
    PreservesProduct (a◆b) := fun v =>
  (congrArg _ (colors_components v).1).trans ((u _).trans
      ((congrArg (wordProduct n) (compatible v)).trans
        ((p _).trans (congrArg (wordProduct k) (colors_components v).2).symm)))

lemma preservesProduct_id (m : ℕ) : PreservesProduct (Diagram.identityResolution m) :=
  fun v => congrArg _ (identity_coloring_colors v)

lemma preservesProduct_of_lift {v w : Diagram.Resolution n m} (p :
    ∀ x : w.Coloring SymmetricGroupThree, ∃ y : v.Coloring SymmetricGroupThree, Boundary.sourceColors x = Boundary.sourceColors y ∧ Boundary.targetColors x = Boundary.targetColors y)
    (z : PreservesProduct v) : PreservesProduct w := fun x =>
 let ⟨y, c, d⟩ := p x
 (congrArg _ c).trans ((z y).trans (congrArg _ d).symm)

lemma preservesProduct_endpointMatching {v : Diagram.Resolution n m}
    {f : ((boundary n).incoming ⊕ (boundary m).outgoing)≃((boundary m).incoming⊕
        (boundary n).outgoing)} {U : Type} (w : Components v f U)
    (z : PreservesProduct v) : PreservesProduct (throughWithLoops (V := Empty) f) := by
  apply preservesProduct_of_lift (v := v) _ z
  intro x
  let v := w.coloringEquiv SymmetricGroupThree (x.L, fun _ => 1)
  let p := Components.throughComponents f Empty
  have i : SameEnds x v := (p.aligned w).mpr (w.left_extend _ _).symm
  exact ⟨v, (sameEnds_iff ..).mp i⟩

private lemma eq_of_forall_bool {x y : SymmetricGroupThree} (h : ∀ f : SymmetricGroupThree→ Bool,
      f x = f y) :
    x = y := by
  classical
  by_contra v
  simpa [v] using h (fun z => decide (z = y))

private lemma sourceColor_map (t : Diagram.Resolution m n) (p : t.Coloring SymmetricGroupThree)
    (f : SymmetricGroupThree→Bool) (i) :
    Diagram.sourceColors (p.recolor f) i = f (Boundary.sourceColors p
        ((endpointEquiv m).symm i)) := by
  change Boundary.sourceColors (p.recolor f) ((endpointEquiv m).symm i) = _; cases (endpointEquiv m).symm i <;> rfl

private lemma targetColor_map (t : Diagram.Resolution m n) (p : t.Coloring SymmetricGroupThree)
    (f : SymmetricGroupThree→Bool) (i) :
    Diagram.targetColors (p.recolor f) i = f (Boundary.targetColors p
        ((endpointEquiv n).symm i)) := by
  change Boundary.targetColors (p.recolor f) ((endpointEquiv n).symm i) = _; cases (endpointEquiv n).symm i <;> rfl

private lemma cupColor_eq {i : Position n} {a b} (h : 0 < cupMatrix i a b) :
    b (top i) = b (bot i) ∧ b∘ Position.skipPair i = a := by
  apply exists_extension_iff.mp; rw [cupMatrix_apply] at h; split at h
  rename_i v; exact v
  omega

private lemma signedLetter_mul_eq_one (i : Position n)
    (t : (boundary (n+2)).Points→SymmetricGroupThree) (v : t ((endpointEquiv _).symm (top i)) =
      t ((endpointEquiv _).symm (bot i))) :
    signedLetter t (top i)* signedLetter t (bot i) = 1 := by
  simp only [signedLetter, v, Diagram.edge_opp i]
  cases checkerboard (top i) <;> simp
-- List cancellation in product.
private theorem prod_eq_of_delete_pair (n : ℕ) :
    ∀ (j : Position n) (v : Fin (n+2)→ SymmetricGroupThree), v (top j)*v (bot j) = 1 →
    (List.ofFn v).prod = (List.ofFn (v ∘ skipPair j)).prod := by
  induction n with
  | zero =>
    intro j v p; have z : j = 0 := Fin.ext (by change _ = 0; have := j.isLt; omega); subst j
    change v 0*v 1 = 1 at p
    simp [List.ofFn_succ, p]
  | succ n h=>
    intro j; refine Fin.cases ?_ ?_ j
    · intro v p
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ←mul_assoc]
      change v 0*v (Fin.succ 0) = 1 at p
      rw [p, one_mul]
      congr 2
    intro k v s
    rw [List.ofFn_succ, List.ofFn_succ (f := v ∘ skipPair k.succ), List.prod_cons, List.prod_cons]
    rw [show (v∘skipPair k.succ) 0 = v 0 from congrArg v (show skipPair k.succ 0 =
          0 from Fin.ext (by simp[skipPair]))]
    apply congrArg (v 0 * ·)
    have eqf : ∀ i : Fin n, skipPair k.succ i.succ = Fin.succ (skipPair k i) := fun i => Fin.ext (by
       simp only [skipPair, Fin.val_succ]; split_ifs <;> omega)
    refine (h k (fun i => v i.succ) s).trans ?_
    congr 2
    ext1 i
    exact (congrArg v (eqf _)).symm

private theorem wordProduct_insert_pair (j : Position m)
    {f : (boundary m).Points→SymmetricGroupThree} {g : (boundary (m+2)).Points→SymmetricGroupThree}
    (e : (g ∘ (endpointEquiv _).symm) ∘ skipPair j = f ∘ (endpointEquiv _).symm)
    (h : g ((endpointEquiv _).symm (top j)) = g ((endpointEquiv _).symm (bot j))) :
      wordProduct m f = wordProduct (m+2) g := by
 unfold wordProduct
 rw [prod_eq_of_delete_pair m j _ (signedLetter_mul_eq_one j g h), show signedLetter g ∘
     skipPair j = signedLetter f from ?_]
 ext1 i; simp only [comp_apply, signedLetter, checkerboard_skipPair]
 rw [show g ((endpointEquiv _).symm (skipPair j i)) = f ((endpointEquiv _).symm i) from congrFun e
     i]

lemma preservesProduct_cup (i : Position n) : PreservesProduct (cupResolution i) := by
 intro x
 have j (f : SymmetricGroupThree→Bool) :=
   cupColor_eq (i := i) (a := Diagram.sourceColors (x.recolor f)) (b := Diagram.targetColors
       (x.recolor f)) (counts_cup i ▸ counts_pos_of_state (x.recolor f))
 exact wordProduct_insert_pair i (funext fun s => eq_of_forall_bool fun f => (targetColor_map _ _ f
       _).symm.trans ((congrFun (j f).2 s).trans (sourceColor_map _ _ f _)))
  (eq_of_forall_bool fun f => (targetColor_map _ _ f _).symm.trans ((j f).1.trans (targetColor_map _ _ f _)))

lemma preservesProduct_cap (i : Position n) : PreservesProduct (capResolution i) := by
 intro x
 have j (f : SymmetricGroupThree→Bool) :=
   cupColor_eq (i := i) (b := Diagram.sourceColors (x.recolor f)) (a := Diagram.targetColors
       (x.recolor f)) (show 0 < capMatrix i (Diagram.sourceColors (x.recolor f))
       (Diagram.targetColors (x.recolor f)) from counts_cap i ▸ counts_pos_of_state (x.recolor f))
 symm
 exact wordProduct_insert_pair i (funext fun s => eq_of_forall_bool fun f => (sourceColor_map _ _ f
       _).symm.trans ((congrFun (j f).2 s).trans (targetColor_map _ _ f _)))
  (eq_of_forall_bool fun f => (sourceColor_map _ _ f _).symm.trans ((j f).1.trans (sourceColor_map _ _ f _)))

lemma preservesProduct_crossing (i : Position n) (g p : Bool) :
    PreservesProduct (crossingResolution i g p) := by
 unfold crossingResolution; split
 exact preservesProduct_id _; exact preservesProduct_comp (preservesProduct_cap _) (preservesProduct_cup _)

lemma preservesProduct_step {A B : OrientedBoundary} (v : Step A B) :
    ∀ y : v.basedComplex.complex.gradedSum.Vertex, PreservesProduct
      (v.basedComplex.complex.gradedSum.resolution y) := by
 intro s; cases v with
 | cup i x y h=> exact preservesProduct_cup i
 | cap i x y h=> exact preservesProduct_cap i
 | cross i e x y h=> exact preservesProduct_crossing i e s

end BoundaryWord

end

end OAI.Geometry.Skein
