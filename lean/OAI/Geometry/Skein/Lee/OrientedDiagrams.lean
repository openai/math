import OAI.Geometry.Skein.Lee.StrandSlides

/-!
Boundary orientations specify the base coloring of a cup, cap or crossing. The base state has degree
zero under concatenation.
-/

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open BasedTangle Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

def checkerboardColor (v : Bool) (b : Bool) : Bool := if v then b else !b

@[simp] lemma checkerboardColor_involutive (v b) :
    checkerboardColor v (checkerboardColor v b) = b := by
  cases v <;>simp [checkerboardColor]

def orient (n : ℕ) : Orientations n ≃ Orientations n := {
 toFun := fun f i => checkerboardColor (checkerboard i) (f i)
 invFun := fun f i => checkerboardColor (checkerboard i) (f i)
 left_inv := fun _ => funext fun _ => checkerboardColor_involutive ..
 right_inv := fun _ => funext fun _ => checkerboardColor_involutive .. }

@[simp] lemma orient_involutive (x : Orientations n) : orient _ (orient _ x) = x :=
  (orient n).left_inv _

/-- Raw orientation (true=pointing right). -/
structure OrientedBoundary where
 n : ℕ
 directions : Orientations n

def colour (n : ℕ) : ((boundary n).Points→Bool) ≃ Orientations n :=
  (colorVector n).trans (orient n)

abbrev OrientedBoundary.basedBoundary (D : OrientedBoundary) : BasedBoundary where
 toBoundary := boundary D.n
 base := (colour D.n).symm D.directions

/-- Exact `DiagramComplex` index (intrinsic) h grading of a state. -/
abbrev homologicalDegree {I J : Boundary} (T : TangleComplex I J) (x : BasedTangle.State T) : ℤ :=
  T.gradedSum.h x.1

abbrev pointwiseNand (o a b : Orientations n) : Orientations n :=
  fun i => basedNand (o i) (a i) (b i)

abbrev sourceDirections {m} {M : DiagramComplex m n} (x : BasedTangle.State M) :=
  colour m (leftColors x)

abbrev targetDirections {m} {M : DiagramComplex m n} (x : BasedTangle.State M) :=
  colour n (rightColors x)

lemma checkerboardColor_nand (v x y z : Bool) :
   checkerboardColor v (basedNand x y z) = basedNand (checkerboardColor v x) (checkerboardColor v y)
     (checkerboardColor v z) := by
  cases v <;> simp [checkerboardColor, flip_rel]

lemma orient_nand {a b o : Orientations n} :
    (colour n).symm (pointwiseNand o a b) =
      fun i => basedNand ((colour _).symm o i) ((colour _).symm a i) ((colour _).symm b i) :=
   funext fun _ => checkerboardColor_nand ..

structure OrientedResolutionData (A B : OrientedBoundary)
    (f : Orientations A.n→Orientations B.n→Prop) (T : DiagramComplex A.n B.n) :
    Prop where
 base_mem : f A.directions B.directions
 nand_closed {a b c d} : f a c → f b d → f (pointwiseNand A.directions a b) (pointwiseNand B.directions c d)
 hasMatching : T.HasMatching
 directions_mem (x : IsolatedState T) : f (sourceDirections x.val) (targetDirections x.val)
 exists_isolated {x y} : f x y → ∃ v : IsolatedState T, sourceDirections v.val = x ∧ targetDirections v.val = y
 unique (v w : IsolatedState T) : sourceDirections v.val = sourceDirections w.val → targetDirections v.val = targetDirections w.val →v = w
 base_degree (x : IsolatedState T) : sourceDirections x.val = A.directions → targetDirections x.val = B.directions → Diagram.homologicalDegree T x.val = 0

namespace OrientedResolutionData
variable {A B : OrientedBoundary} {f} {T} (w : OrientedResolutionData A B f T)

include w in
lemma exists_isolated_colors {x y} (l : f x y) :
    ∃ v : IsolatedState T, leftColors v.val = (colour _).symm x ∧ rightColors v.val =
      (colour _).symm y :=
 let ⟨v, a, b⟩ := w.exists_isolated l
 ⟨v, (colour _).eq_symm_apply.mpr a, (colour _).eq_symm_apply.mpr b⟩

def basedComplex : BasedComplex A.basedBoundary B.basedBoundary where
 complex := T
 hasMatching := w.hasMatching
 baseState := (w.exists_isolated_colors w.base_mem).choose
 left := (w.exists_isolated_colors w.base_mem).choose_spec.1
 right := (w.exists_isolated_colors w.base_mem).choose_spec.2
 nand a b := (w.exists_isolated_colors (w.nand_closed (w.directions_mem a) (w.directions_mem b))).choose
 nandL a b:=by rw [(w.exists_isolated_colors (w.nand_closed (w.directions_mem a) (w.directions_mem b))).choose_spec.1,orient_nand]; unfold sourceDirections; simp
 nandR a b:=by rw [(w.exists_isolated_colors (w.nand_closed (w.directions_mem a) (w.directions_mem b))).choose_spec.2,orient_nand]; unfold targetDirections; simp

lemma thin : BasedTangle.BasedEquiv.Thin w.basedComplex := fun _ _ h => w.unique _ _
    (congrArg (colour _) h.1) (congrArg (colour _) h.2)

lemma degree_baseState : Diagram.homologicalDegree T w.basedComplex.baseState.val = 0 :=
   w.base_degree _ ((colour _).eq_symm_apply.mp w.basedComplex.left.symm.symm)
    ((colour _).eq_symm_apply.mp w.basedComplex.right)

end OrientedResolutionData

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open BasedTangle Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

open Position

def CupDirections (i : Position n) (x : Orientations n) (y : Orientations (n+2)) :=
  y (bot i) = !y (top i) ∧ y∘ skipPair i = x

lemma cup_nand {i : Position n} {a b c d v w}
  (u : CupDirections i a d) (x : CupDirections i b v) (y : CupDirections i c w) :
   CupDirections i (pointwiseNand a b c) (pointwiseNand d v w) :=
 ⟨by simp only [pointwiseNand, x.1, u.1, y.1, flip_rel], by rw [← x.2, ←u.2, ← y.2];rfl⟩

lemma edge_opp (i : Position n) : checkerboard (bot i) = !checkerboard (top i) := by
  by_cases h : i.val % 2 = 0
  · simp [checkerboard, top, bot, h, show (i.val + 1)%2 ≠ 0 by omega]
  · simp [checkerboard, top, bot, h, show (i.val + 1)%2 = 0 by omega]

@[simp] lemma orient_apply (x : Orientations n) (k : Fin n) :
    orient n x k = checkerboardColor (checkerboard k) (x k) := rfl

lemma checkerboardColor_eq_iff (x y b : Bool) :
    checkerboardColor b y = checkerboardColor (!b) x ↔ x = !y := by
 cases b<;>cases x<;>cases y<;>decide

lemma cupDirections_iff (i : Position n) (x : Orientations n) (y) :
    CupDirections i x y ↔ 0 < cupMatrix i (orient n x) (orient _ y) := by
  simp only [cupMatrix_apply, exists_extension_iff]
  simp only [orient_apply, edge_opp, checkerboardColor_eq_iff, show orient _ y ∘skipPair i =
      orient _ (y ∘skipPair i) from
   by ext; simp]
  simp [CupDirections];split<;>grind

lemma resolutionData {A B : OrientedBoundary} {T : Diagram.Resolution A.n B.n}
    (h : MultiplicityFree (counts T))
    {f : Orientations A.n→Orientations B.n→Prop}
    (α : f A.directions B.directions)
    (nd : ∀ {a b c d}, f a c → f b d→f (pointwiseNand A.directions a b)
        (pointwiseNand B.directions c d))
    (cover : ∀x y, f x y ↔ 0 < counts T (orient _ x) (orient _ y)) :
    OrientedResolutionData A B f (ChainComplex.unshifted T) where
 base_mem := α
 nand_closed := nd
 hasMatching := by
   let u :
       BasedResolution ⟨boundary A.n, Boundary.sourceColors (positiveColoring T)⟩ ⟨boundary B.n,
           Boundary.targetColors (positiveColoring T)⟩ :=
    ⟨T, positiveColoring T, rfl, rfl⟩
   exact u.basedComplex.hasMatching
 directions_mem := by
   rintro ⟨⟨_, x⟩, _⟩
   rw [cover]
   change 0 < counts T (orient _ (orient _ (Diagram.sourceColors x)))
     (orient _ (orient _ (Diagram.targetColors x)))
   rw [orient_involutive, orient_involutive]
   exact counts_pos_of_state x
 exists_isolated := by
    intro x y q
    obtain ⟨⟨w, l, r⟩⟩ := counts_pos_iff.mp ((cover ..).mp q)
    refine ⟨⟨⟨(), w⟩, Contraction.zero _⟩, ?_, ?_⟩
    · change orient _ (Diagram.sourceColors w) = _
      rw [l, orient_involutive]
    change orient _ (Diagram.targetColors w) = _
    rw [r, orient_involutive]
 unique := by
   rintro ⟨⟨⟨⟩, x⟩, _⟩ ⟨⟨⟨⟩, y⟩, _⟩ l r
   obtain ⟨_, ⟨w⟩⟩ := exists_throughMatching h
   have v := (sameEnds_iff x y).mpr
    ⟨(colour _).injective l, (colour _).injective r⟩
   cases w.unique v.1
   rfl
 base_degree := fun _ _ _ => rfl

lemma cupData (i : Position n) (x y) (h : CupDirections i x y) :
   OrientedResolutionData ⟨n, x⟩ ⟨n+2, y⟩ (CupDirections i) (Cup i) :=
   resolutionData (counts_cup i ▸ multiplicityFree_cup i) h (cup_nand h) (by rw [counts_cup]; exact cupDirections_iff i)

lemma capData (i : Position n) (x y) (h : CupDirections i x y) :
   OrientedResolutionData ⟨n+2, y⟩ ⟨n, x⟩ (fun a b => CupDirections i b a) (Cap i) :=
   resolutionData (counts_cap i ▸ multiplicityFree_cap i) h (cup_nand h) (by rw [counts_cap]; exact fun _ _ => cupDirections_iff i _ _)

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open BasedTangle Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

open Position Permutation
namespace CrossingStates
variable {n : ℕ}

def Parallel (i : Position n) (x : Orientations (n+2)) := x (top i) = x (bot i)

def isolatedResolution (i : Position n) (e : Bool) (x : Orientations (n+2)) :=
   if Parallel i x then e else !e

def crossingShift (i : Position n) (e : Bool) (x : Orientations (n+2)) : ℤ :=
  if isolatedResolution i e x then 1 else 0

def TurnbackDirections (i : Position n) (x y : Orientations (n+2)) :=
   x (bot i) = !x (top i) ∧ y (bot i) = !y (top i) ∧ x∘skipPair i = y∘skipPair i

def ResolutionDirections (i : Position n) (e b : Bool) (x y : Orientations (n+2)) :=
   if e = b then x = y else TurnbackDirections i x y

variable (i : Position n) (e b : Bool) (x y : Orientations (n+2))

lemma directions_iff_count_pos :
   ResolutionDirections i e b x y ↔ 0 < counts (crossingResolution i e b) (orient _ x)
     (orient _ y) := by
 rw [counts_crossingResolution, ResolutionDirections]
 split
 · simp [Matrix.one_apply];split<;> grind
 rw [turnbackMatrix_pos_iff]
 simp [edge_opp, checkerboardColor_eq_iff, show ∀ v, orient (n+2) v ∘skipPair i = orient _ (v∘skipPair i) from by intros;ext; simp, TurnbackDirections]

lemma cross_iff :
    ResolutionDirections i e b x y ∧ ¬ResolutionDirections i e (!b) x y ↔ y = x∘swap i ∧ b =
      isolatedResolution i e x := by
  have t :
      y = x∘swap i ↔ y (top i) = x (bot i) ∧ y (bot i) = x (top i) ∧ x ∘ skipPair i =
        y∘skipPair i :=
    ⟨by rintro rfl; simp; ext; simp,fun h=>by ext k; obtain rfl|rfl|⟨k,rfl⟩:=cover i k; simp [h.1]; simp [h.2.1]; simp;exact congrFun h.2.2.symm k⟩
  rw [t]
  have : x = y ↔ x (top i) = y (top i) ∧ x (bot i) = y (bot i) ∧ x ∘ skipPair i = y∘skipPair i :=
   ⟨by intro eq; rw [eq];simp, fun h=> by ext k;obtain rfl|rfl|⟨k,rfl⟩:=cover i k; exacts [h.1,h.2.1,congrFun h.2.2 k]⟩
  simp only [ResolutionDirections, Parallel, TurnbackDirections, isolatedResolution]
  simp only [this]
  have := Bool.eq_false_or_eq_true (x (top i));have := Bool.eq_false_or_eq_true (y (top i));grind [cases Bool]

variable (k : ℤ)

lemma resolution_directions (z : BasedTangle.State (shiftedCrossing i e k)) :
    ResolutionDirections i e z.fst (sourceDirections z) (targetDirections z) := by
  erw [directions_iff_count_pos]; change 0 < counts _ (orient _ (orient _ (Diagram.sourceColors z.snd))) (orient _ (orient _ (Diagram.targetColors z.snd)))
  rw [orient_involutive, orient_involutive];exact counts_pos_of_state _

lemma exists_state (h : ResolutionDirections i e b x y) :
    ∃ z : BasedTangle.State (shiftedCrossing i e k), z.fst = b ∧ sourceDirections z = x ∧
      targetDirections z = y := by
   obtain ⟨⟨s, q, r⟩⟩ := counts_pos_iff.mp ((directions_iff_count_pos ..).mp h)
   refine ⟨⟨b, s⟩, rfl, ?_, ?_⟩
   · change orient _ (Diagram.sourceColors s) = _;rw[q, orient_involutive]
   change orient _ (Diagram.targetColors s) = _;rw[r, orient_involutive]

open Contraction

abbrev EqualDirections (v w : BasedTangle.State (shiftedCrossing i e k)) :=
  sourceDirections v = sourceDirections w ∧ targetDirections v = targetDirections w

lemma state_ext {v w : BasedTangle.State (shiftedCrossing i e k)} (s : v.fst = w.fst)
    (o : EqualDirections i e k v w) :
    v = w := by
  obtain ⟨b, r⟩ := v
  obtain ⟨c, g⟩ := w
  cases show b = c from s
  obtain ⟨_, ⟨l⟩⟩ := exists_throughMatching (x := crossingResolution i e b)
    (by erw [counts_crossingResolution];split; exacts [multiplicityFree_identity _, multiplicityFree_turnback _])
  have u := (sameEnds_iff r g).mpr ⟨(colour _).injective o.1, (colour _).injective o.2⟩
  cases l.unique u.1
  rfl

lemma differential_iff (v w : BasedTangle.State (shiftedCrossing i e k)) :
    (shiftedCrossing i e k).d w v ≠ 0 ↔
   v.fst = false ∧ w.fst = true ∧ EqualDirections i e k v w :=
 (differential_ne_zero_iff ..).trans (and_congr_right fun _ => and_congr_right fun _ =>
    by rw [sameEnds_iff]; unfold EqualDirections targetDirections sourceDirections leftColors rightColors; simp)

lemma isolated_iff (v : BasedTangle.State (shiftedCrossing i e k)) :
   Isolated (shiftedCrossing i e k).d v ↔ ¬ResolutionDirections i e (!v.fst) (sourceDirections v)
     (targetDirections v) := by
 constructor
 · intro l r
   obtain ⟨z, q, a, b⟩ := exists_state _ _ _ _ _ k r
   cases g : v.fst
   · rw [g] at q; exact (differential_iff ..).mpr ⟨g, q, a.symm, b.symm⟩ (l.1 z)
   rw [g] at q; exact (differential_iff ..).mpr ⟨q, g, a, b⟩ (l.2 z)
 intro l
 constructor
 · intro w; by_contra r
   obtain ⟨s, t, a, b⟩ := (differential_iff i e k v w).mp r
   specialize l (by rw [a, b, s, show (!false) = w.fst from t.symm]; exact resolution_directions ..)
   contradiction
 intro w; by_contra r
 obtain ⟨s, t, a, b⟩ := (differential_iff i e k w v).mp r
 specialize l (by rw [←a, ←b, t, show (!true) = w.fst from s.symm]; exact resolution_directions ..)
 contradiction

lemma matched : (shiftedCrossing i e k).HasMatching :=
 ⟨fun v => v.fst = false, by
   intro v g m
   have h := not_not.mp (mt (isolated_iff i e k v).mpr m)
   obtain ⟨z, r, p⟩ := exists_state _ _ _ _ _ k h
   rw [g] at r
   refine ⟨z, ⟨by simp [r], (differential_iff ..).mpr ⟨g, r, p.1.symm, p.2.symm⟩⟩, fun w u => ?_⟩
   obtain ⟨_, s, a, b⟩ := (differential_iff i e k v w).mp u.2
   exact CrossingStates.state_ext i e k (s.trans r.symm) ⟨a.symm.trans p.1.symm,
       b.symm.trans p.2.symm⟩, by
   intro v g m
   replace g : (v.1 : Bool) = true := Bool.eq_true_of_not_eq_false g
   have h := not_not.mp (mt (isolated_iff i e k v).mpr m)
   obtain ⟨z, r, p⟩ := exists_state _ _ _ _ _ k h
   rw [g] at r
   refine ⟨z, ⟨r, (differential_iff ..).mpr ⟨r, g, p⟩⟩, fun w u => ?_⟩
   obtain ⟨s, _, a, b⟩ := (differential_iff i e k w v).mp u.2
   exact CrossingStates.state_ext i e k (s.trans r.symm) ⟨a.trans p.1.symm, b.trans p.2.symm⟩⟩

lemma isolated_directions (v : IsolatedState (shiftedCrossing i e k)) :
   targetDirections v.val = sourceDirections v.val ∘ swap i ∧ v.val.fst = isolatedResolution i e
     (sourceDirections v.val) :=
  (cross_iff ..).mp ⟨resolution_directions .., (isolated_iff ..).mp v.prop⟩

lemma crossing (x y : Orientations (n+2)) (α : y = x∘swap i) :
  OrientedResolutionData ⟨_, x⟩ ⟨_, y⟩ (fun p q => q = p∘swap i) (shiftedCrossing i e
      (crossingShift i e x)) where
  base_mem := α
  nand_closed:=by rintro a b c d rfl rfl; simp [α]; exact rfl
  hasMatching := matched ..
  directions_mem v := (isolated_directions i e _ v).1
  exists_isolated {a b} h := by
    obtain ⟨u, v⟩ := (cross_iff i e (isolatedResolution i e a) a b).mpr ⟨h, rfl⟩
    obtain ⟨s, q, p⟩ := exists_state _ _ _ _ _ (crossingShift i e x) u
    exact ⟨⟨s, (isolated_iff ..).mpr (by rw [p.1, p.2, q]; exact v)⟩, p⟩
  unique v w h q := Subtype.ext (CrossingStates.state_ext i e _ ((isolated_directions _ _ _ v).2.trans (by rw [h, (isolated_directions _ _ _ w).2])) ⟨h, q⟩)
  base_degree v h _ := by
    change homologicalShift (crossingShift i e x) v.val.1 = 0
    have t : v.val.1 = isolatedResolution i e x :=
      (isolated_directions i e _ v).2.trans (congrArg _ h)
    simp [t, crossingShift]

end CrossingStates

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open BasedTangle Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

open Complexes.ChainComplex

inductive Step : OrientedBoundary → OrientedBoundary → Type
| cup {n:ℕ} (i:Position n) (x : _) (y : _) (h:CupDirections i x y) : Step ⟨_,x⟩ ⟨_,y⟩
| cap {n:ℕ} (i:Position n) (x : _) (y : _) (h:CupDirections i x y) : Step ⟨_,y⟩ ⟨_,x⟩
| cross {n:ℕ} (i:Position n) (e:Bool) (x : _) (y : _) (h:y=x∘Permutation.swap i) : Step ⟨_,x⟩ ⟨_,y⟩

namespace Step
variable {A B : OrientedBoundary}

def color : Step A B → Orientations A.n→Orientations B.n→Prop
 | .cup i ..=>CupDirections i
 | .cap i ..=> fun a b=>CupDirections i b a
 | .cross i ..=>fun a b=>b=a∘Permutation.swap i

def complex : Step A B → DiagramComplex A.n B.n
 | .cup i ..=>Cup i
 | .cap i ..=>Cap i
 | .cross i e x ..=>shiftedCrossing i e (CrossingStates.crossingShift i e x)

lemma orientationData (s : Step A B) : OrientedResolutionData A B s.color s.complex := by
  cases s
  exacts [cupData _ _ _ ‹_›, capData _ _ _ ‹_›, CrossingStates.crossing _ _ _ _ ‹_›]

def CompatiblePermutations : Step A B → Permutation A.n→Permutation B.n→Prop
 | .cup i ..=>fun p d=>∃k, Permutation.ExtendsAcrossPair i k p d
 | .cap i ..=>fun d p=>∃k, Permutation.ExtendsAcrossPair i k p d
 | .cross i e ..=>fun p d=> d=p.swapAt i ∧ p.increasing i=e

abbrev basedComplex (s : Step A B) := s.orientationData.basedComplex

end Step

inductive Word : OrientedBoundary → OrientedBoundary → Type
| nil (A:OrientedBoundary) : Word A A
| cons {A B C:OrientedBoundary} : Step A B → Word B C → Word A C

namespace Word
variable {A B C D : OrientedBoundary}

def cat {A B C} : Word A B → Word B C → Word A C
 | .nil _, x=>x
 | .cons f x,y=>.cons f (cat x y)

def CompatiblePermutations {A B} : Word A B → Permutation A.n→Permutation B.n→Prop
 | .nil _ => Eq
 | .cons f x => fun d p => ∃ r, f.CompatiblePermutations d r ∧ x.CompatiblePermutations r p

def basedComplex {A B} : Word A B → BasedComplex A.basedBoundary B.basedBoundary
 | .nil _ => unit _
 | .cons f x=> f.basedComplex ⋆ x.basedComplex

@[simp] lemma cat_nil (x : Word A B) : cat x (nil B) = x := by
 induction x <;>simp [cat, *]

lemma cat_assoc (x : Word A B) (y : Word B C) (z : Word C D) :
   (x.cat y).cat z=x.cat (y.cat z) := by induction x<;>simp [cat, *]

-- h normalization on α.
abbrev BaseDegreeZero {I J : BasedBoundary} (A : BasedComplex I J) :=
  Diagram.homologicalDegree _ A.baseState.val = 0

variable {I J K : BasedBoundary}

lemma baseDegreeZero_comp {m : BasedComplex I J} {n : BasedComplex J K} (h : BaseDegreeZero m)
    (r : BaseDegreeZero n) :
    BaseDegreeZero (m⋆n) := show Diagram.homologicalDegree _ m.baseState.val+Diagram.homologicalDegree _ n.baseState.val=0 from by rw [h,r,add_zero]

lemma baseDegreeZero (x : Word A B) : BaseDegreeZero x.basedComplex := by
  induction x
  · rfl
  rename_i f y t
  exact baseDegreeZero_comp f.orientationData.degree_baseState t

end Word

end

end OAI.Geometry.Skein.Lee.Diagram
