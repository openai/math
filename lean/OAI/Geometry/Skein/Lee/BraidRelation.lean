import OAI.Geometry.Skein.Lee.CrossingCancellation

/-!
Resolution slides, triangular equivalences and cancellation give the braid relation on crossing
complexes.
-/

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

open Complexes.ChainComplex Complexes.ChainComplex.Vertex ShiftEquivalent

namespace CrossingSlide

abbrev summand (i : Position n) (e b : Bool) : DiagramComplex (n+2) (n+2) :=
   Vertex.term (T := crossing i e) b

def splitting (i : Position n) (e : Bool) :
   TriangularSplitting (summand i e false) (summand i e true) (crossing i e) :=
   divide (fun a=>by cases a
                     · exact Or.inl rfl
                     exact Or.inr rfl)
      (show (0 : ℤ) < 1 by decide)

abbrev saddle (i : Position n) (e : Bool) :
   Matrices (summand i e false) (summand i e true) := (splitting i e).bridge

abbrev extension (i : Position n) (e : Bool) :
   Extension (crossing i e) (saddle i e) := (splitting i e).extension

lemma essential_saddle (i : Position n) (e : Bool) : NonNullHomotopic _ _ 1 0 (saddle i e) :=
    NonNullHomotopic.pivot (by
      change (crossing i e).d ⟨true, positiveColoring _⟩ ⟨false, positiveColoring _⟩ ≠ 0
      exact (differential_ne_zero_iff ..).mpr ⟨rfl, rfl, rfl, rfl⟩)
      (s := ⟨(), positiveColoring _⟩) (t := ⟨(), positiveColoring _⟩) (Contraction.zero _) (Contraction.zero _)

lemma simple (i : Position n) (e : Bool) :
    UniqueUpToScalar (summand i e false) (summand i e true) 1 0 := by
  have : Nonempty (CircleCoordinates (identityResolution _) (Diagram.turnback i) 1) :=
     ⟨⟨_, orbitCoordinates (identityResolution (n+2)) (Diagram.turnback i), SaddleColoring.minimalDegree_eq_one i (orbitCoordinates ..)⟩⟩
  obtain ⟨v⟩ := this
  refine UniqueUpToScalar.singleTerm (singleTerm _) (singleTerm _) rfl ?_
  cases e
  exacts [v, v.reverse]

abbrev saddleLeft {m} (i : Position n) (e : Bool) (U : DiagramComplex (n+2) m) :=
  tensorMap 0 (saddle i e) (1 : Matrices U U)

abbrev saddleRight {m} (U : DiagramComplex m (n+2)) (i : Position n) (e : Bool) :=
  tensorMap 1 (1 : Matrices U U) (saddle i e)

def appendExtension {m} (i : Position n) (e : Bool) (U : DiagramComplex (n+2) m) :
    Extension (crossing i e◇U) (saddleLeft i e U) := (Tangle.attach U).mapExtension (extension i e)

def prependExtension {m} (U : DiagramComplex m (n+2)) (i : Position n) (e : Bool) :
    Extension (U◇crossing i e) (saddleRight U i e) := (Prepend.attach U).mapExtension
      (extension i e)

/-- Retained crossing on **domain**. -/
structure CompatibleResolutions {m} (i : Position n) (e : Bool) (j : Position m)
    (U V : DiagramComplex (n+2) (m+2)) :
    Prop where
 resolution_equiv (b) : ShiftEquivalent (summand i e b◇U) (V◇summand j e b) 0 0
 essential_left : NonNullHomotopic _ _ 1 0 (saddleLeft i e U)
 essential_right : NonNullHomotopic _ _ 1 0 (saddleRight V j e)
 simple' : UniqueUpToScalar (summand i e false◇U) (summand i e true◇U) 1 0

variable {m : ℕ} {i : Position n} {e : Bool} {j : Position m} {U V : DiagramComplex (n+2) (m+2)}

lemma compatibleResolutions_of (a : TensorInvertible U) (b : TensorInvertible V)
   (t : ∀ c, ShiftEquivalent (summand i e c◇U) (V◇summand j e c) 0 0) :
     CompatibleResolutions i e j U V :=
    ⟨t, a.essential_append (extension i e).map_mem (essential_saddle _ _),
        b.essential_prepend (extension j e).map_mem (essential_saddle _ _),
        a.simple_append (simple _ _)⟩

lemma exists_triangular_equiv (g : CompatibleResolutions i e j U V) :
   ∃z : HomotopyEquiv (crossing i e◇U) (V◇crossing j e) 0 0,
    Extension.Upper (appendExtension i e U) (prependExtension V j e) z.forward :=
   Extension.exists_upper_equiv (appendExtension i e U) (prependExtension V j e) g.essential_left
     g.essential_right g.simple'
      (Classical.choice (g.resolution_equiv _).symm)
      (Classical.choice (g.resolution_equiv _).symm)

lemma slide_equiv (g : CompatibleResolutions i e j U V) :
   ShiftEquivalent (crossing i e◇U) (V◇crossing j e) 0 0 := symm (let ⟨v, _⟩ := exists_triangular_equiv g; ⟨v⟩)

def turnback (i : Position n) := Cap i◇Cup i

lemma summand_equivalent (i : Position n) (e b : Bool) :
    ShiftEquivalent (summand i e b) (if e = b then identityComplex
        (boundary _) else CrossingSlide.turnback i) (homologicalShift 0 b) (quantumShift 0 b) := by
  split <;> rename_i z
  · have t : crossingResolution i e b = identityResolution _ := ite_eq_left z
    change ShiftEquivalent (shifted (crossingResolution i e b) (homologicalShift 0 b)
        (quantumShift 0 b)) (unshifted (identityResolution _)) _ _
    rw [t]
    exact ⟨(SingleTerm.shiftedTerm ..).homotopyEquiv⟩
  have t : crossingResolution i e b = Diagram.turnback i := ite_eq_right z
  change ShiftEquivalent (shifted (crossingResolution i e b) _ _) (Cap i◇Cup i) _ _
  rw [t]
  exact (show ShiftEquivalent _ _ _ _ from ⟨(SingleTerm.shiftedTerm ..).homotopyEquiv⟩).stop
    (symm (show ShiftEquivalent _ _ 0 0 from ⟨(SingleTerm.tensor _ _ _ _ _ _ _).homotopyEquiv⟩))

lemma resolution_slide (i : Position n) (e : Bool) {U : DiagramComplex (n+2) (n+2)} {j : Position n}
    (w : ShiftEquivalent (CrossingSlide.turnback i◇U) (U◇CrossingSlide.turnback j) 0 0) (b : Bool) :
   ShiftEquivalent (summand i e b◇U) (U◇summand j e b) 0 0 := by
  have v : ShiftEquivalent
      ((if e = b then identityComplex (boundary _) else CrossingSlide.turnback i)◇U)
      (U◇(if e = b then identityComplex (boundary _) else CrossingSlide.turnback j)) 0 0 :=
      by split;exact (ShiftEquivalent.left_unit U).go (right_unit U).symm; exact w
  exact ((((summand_equivalent i e b).append U).stop v).comp
      ((summand_equivalent j e b).prepend U).inverse).cast
    (neg_add_cancel _) (neg_add_cancel _)

end CrossingSlide

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

namespace Multiplicity
open Complexes.ChainComplex

variable {A B : Type}
section
variable {V : Type} [Fintype V]

private lemma eq_undotted (a : Colors V) (i : degree a ≤ 1 - (Fintype.card V : ℤ)) :
    a = undotted _ := by
  ext j
  by_contra c
  unfold degree at i
  have k := degree_undotted (A := V)
  unfold degree at k
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at i k
  have l := Finset.sum_le_sum (s := Finset.univ.erase j)
       (f := fun j => dotDegree (undotted V j)) (g := fun j => dotDegree (a j))
      (fun j _ => by change -1 ≤ _; cases a j <;> decide)
  change -1+_ = _ at k
  have : dotDegree (a j)=1:=by cases t:a j; exact False.elim (c t);rfl
  rw [this] at i;linarith

end

variable [Fintype A] {M N : Matching A B} {π ρ : A≃B}
 {V : Type} [Fintype V]

lemma card_le (w : ThroughMatching M π) (k : ThroughMatching N ρ)
   (p : (M.pairSystem N).Coordinates V) :
   Fintype.card V ≤ Fintype.card A := by
  have l : Function.Injective (fun (c : V→Bool) => (p.equiv Bool c).source.L) :=
   fun x y h => (p.equiv _).injective (CompatiblePair.ext_of_eq (w.unique h)
    (k.unique (((p.equiv _ x).left_eq.symm.trans h).trans (p.equiv _ y).left_eq)))
  have v := Fintype.card_le_of_injective _ l
  change Fintype.card (V→Bool) ≤ Fintype.card (A→Bool) at v
  simp only [Fintype.card_fun, Fintype.card_bool] at v
  exact (pow_right_strictMono₀ (by decide)).le_iff_le.mp v

lemma filtration_le_minimum (w : ThroughMatching M π) (v : ThroughMatching N ρ)
    (p : (M.pairSystem N).Coordinates V) :
  Matching.filteredMaps M N 1 ≤ Matching.filteredMaps M N (minimalDegree A V) := by
  intro f i
  erw [mem_filteredMaps_iff, ColoringSystem.knownFiltration p, p.filtration_eq_pullback] at i ⊢
  refine ⟨i.1, filtration_iff.mpr fun x d => filtration_iff.mp i.2 x ?_⟩
  contrapose! d
  rw [eq_undotted x (le_trans d ?_)]
  · rw [degree_undotted, minimalDegree];omega
  have := card_le w v p
  omega

lemma simple_slot [Finite B] (w : ThroughMatching M π) (v : ThroughMatching N ρ) :
   UniqueUpToScalar (unshifted M) (unshifted N) 0 1 := by
  let a := SingleTerm.shiftedTerm M 0 0; let b := SingleTerm.shiftedTerm N 0 0; let t := Matching.orbitCoordinates M N
  intro f g u h r
  obtain ⟨c, x⟩ :=
    proportional_minimalMap t (f := a.restrictMatrix b f) (filtration_le_minimum w v t
        ((a.mem_hom_iff b rfl (by decide) _).mp u))
  obtain ⟨d, y⟩ :=
    proportional_minimalMap t (f := a.restrictMatrix b g) (filtration_le_minimum w v t
        ((a.mem_hom_iff b rfl (by decide) _).mp h))
  have nz : c ≠ 0 := by
     intro e
     rw [e, zero_smul] at x
     exact r ((a.concentrated.homotopic_iff b.concentrated).mpr (a.injective_restrict b x))
  refine ⟨d/c, (a.concentrated.homotopic_iff b.concentrated).mpr (a.injective_restrict b ?_)⟩
  erw [a.restrict_smul, x, y, smul_smul, div_mul_cancel₀ _ nz]

end Multiplicity
namespace ShiftEquivalent.ReducesToMatching
open Complexes.ChainComplex

lemma simple_slot {m} {p q h k} {M N : DiagramComplex m n} {x y}
  (a : ReducesToMatching M h k x) (b : ReducesToMatching N p q y)
  (u : MultiplicityFree x) (w : MultiplicityFree y)
  (t : p = h+1) (r : q = k-1) :
    UniqueUpToScalar M N 1 0 := by
  obtain ⟨V, v, rfl⟩ := a.exists_resolution
  obtain ⟨W, g, rfl⟩ := b.exists_resolution
  obtain ⟨π, ⟨I⟩⟩ := exists_throughMatching u
  obtain ⟨ρ, ⟨J⟩⟩ := exists_throughMatching w
  exact UniqueUpToScalar.pre (Classical.choice v) (UniqueUpToScalar.post
      (Classical.choice g.inverse) (by
    rw [show -p+(1+h)=0 by omega,show -q+(0+k)=1 by omega];exact Multiplicity.simple_slot I J))

end ShiftEquivalent.ReducesToMatching

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

open ShiftEquivalent Complexes.ChainComplex
open BasedTangle (glueStates isolated_comp_iff firstState secondState)
open BasedTangle (first_glueStates second_glueStates)

namespace CrossingSlide
variable (i : Position n) (e : Bool) {m : ℕ}

private lemma essential_saddleLeft (x : Diagram.Resolution (n+2) m) :
    NonNullHomotopic _ _ 1 0 (saddleLeft i e (unshifted x)) := by
  let u (b : Bool) : BasedTangle.State (summand i e b) := ⟨(), positiveColoring _⟩
  let v : BasedTangle.State (unshifted x) := ⟨(), positiveColoring _⟩
  apply NonNullHomotopic.pivot
   (s := glueStates (u _) v (PositiveEdge.middle_eq (positiveEnds_color _) (positiveEnds_color _)))
   (t := glueStates (u _) v (PositiveEdge.middle_eq (positiveEnds_color _) (positiveEnds_color _)))
    _ (isolated_comp_iff.mpr ⟨Contraction.zero _, Contraction.zero _⟩) (isolated_comp_iff.mpr ⟨Contraction.zero _, Contraction.zero _⟩)
  unfold saddleLeft
  rw [tensorMap_at]
  apply mul_ne_zero (left_ne_zero_of_mul_eq_one (χ_flat _))
  change saddle _ _ (firstState _) (firstState _)*((1 : Matrices (unshifted x) (unshifted x))
      (secondState _) (secondState _)) ≠ 0
  rw [first_glueStates, first_glueStates, second_glueStates, second_glueStates, Matrix.one_apply_eq,
      mul_one]
  exact (differential_ne_zero_iff i e 0 ⟨true, positiveColoring _⟩ ⟨false, positiveColoring _⟩).mpr
    ⟨rfl, rfl, rfl, rfl⟩

private lemma essential_saddleRight (x : Diagram.Resolution m (n+2)) :
    NonNullHomotopic _ _ 1 0 (saddleRight (unshifted x) i e) := by
  let u (b : Bool) : BasedTangle.State (summand i e b) := ⟨(), positiveColoring _⟩
  let v : BasedTangle.State (unshifted x) := ⟨(), positiveColoring _⟩
  apply NonNullHomotopic.pivot
   (s := glueStates v (u _) (PositiveEdge.middle_eq (positiveEnds_color _) (positiveEnds_color _)))
   (t := glueStates v (u _) (PositiveEdge.middle_eq (positiveEnds_color _) (positiveEnds_color _)))
    _ (isolated_comp_iff.mpr ⟨Contraction.zero _, Contraction.zero _⟩) (isolated_comp_iff.mpr ⟨Contraction.zero _, Contraction.zero _⟩)
  unfold saddleRight
  rw [tensorMap_at]
  apply mul_ne_zero (left_ne_zero_of_mul_eq_one (χ_flat _))
  change ((1 : Matrices (unshifted x) (unshifted x)) (firstState _) (firstState _))* saddle _ _
    (secondState _) (secondState _) ≠ 0
  rw [first_glueStates, first_glueStates, second_glueStates, second_glueStates, Matrix.one_apply_eq,
      one_mul]
  exact (differential_ne_zero_iff i e 0 ⟨true, positiveColoring _⟩ ⟨false, positiveColoring _⟩).mpr
    ⟨rfl, rfl, rfl, rfl⟩

lemma resolution (j : Position m) (u : Diagram.Resolution (n+2) (m+2))
    (f : MultiplicityFree (counts u))
    (h : turnbackMatrix i * counts u = counts u*turnbackMatrix j)
    (p : MultiplicityFree (turnbackMatrix i * counts u)) :
   CompatibleResolutions i e j (unshifted u) (unshifted u) := by
  have a b :=
    (ReducesToMatching.single (crossingResolution i e b) (homologicalShift 0 b)
        (quantumShift 0 b)).pair (ReducesToMatching.unshifted u)
  have c b :=
    (ReducesToMatching.unshifted u).pair (ReducesToMatching.single (crossingResolution j e b)
        (homologicalShift 0 b) (quantumShift 0 b))
  have v (b) : MultiplicityFree (counts (crossingResolution i e b) * counts u) := by
    rw [counts_crossingResolution];split
    · simpa
    exact p
  refine ⟨fun b => ?_, essential_saddleLeft i e u, essential_saddleRight j e u,
    ReducesToMatching.simple_slot (a false) (a true) (v _) (v _) (by decide) (by decide)⟩
  specialize c b
  rw [show counts u * counts (crossingResolution j e b) = counts (crossingResolution i e b)*counts
      u by
    rw [counts_crossingResolution, counts_crossingResolution];split
    · simp
    exact h.symm] at c
  exact ((a b).join c (v b)).cast (by ring) (by ring)

open Position

lemma cup {j k l} {i : Position (n+2)} (p : Apart i j k l) (e : Bool) :
   CompatibleResolutions k e i (Cup j) (Cup j) :=
   resolution k e i _ (by rw [counts_cup];exact multiplicityFree_cup _)
    (by rw [counts_cup];exact (cup_turnback_commute p).symm)
    (by rw [counts_cup, ←cup_turnback_commute p];exact multiplicityFree_remote p)

lemma cap {j k l} {i : Position (n+2)} (p : Apart i j k l) (e : Bool) :
   CompatibleResolutions i e k (Cap j) (Cap j) :=
   resolution i e k _ (by rw [counts_cap];exact multiplicityFree_cap _)
     (by rw [counts_cap];exact cap_turnback_commute p)
     (by rw [counts_cap,cap_turnback_commute p];intro a b;rw [cap_mul];split
         exacts [multiplicityFree_turnback _ _ _, Nat.zero_le _])

lemma distant_crossing {j k l} {i : Position (n+2)} (p : Apart i j k l) (e d : Bool) :
   CompatibleResolutions i e i (crossing j d) (crossing j d) := by
  apply compatibleResolutions_of (TensorInvertible.crossing ..) (TensorInvertible.crossing ..)
  apply resolution_slide

  have f := slide_equiv (cup (apart_symm p) d)
  have g := slide_equiv (cap (apart_symm p) d)
  exact (assoc (Cap i) ..).go <| (f.symm.prepend _).go <|
    (assoc ..).symm.go <| (g.symm.append _).go (assoc ..)

lemma braid_relation {i j : Position n} (p : Near i j) (e d : Bool) :
   CompatibleResolutions i e j (crossing j d◇crossing i d) (crossing j d◇crossing i d) := by
  have t := (TensorInvertible.crossing j d).comp (TensorInvertible.crossing i d)
  apply compatibleResolutions_of t t
  apply resolution_slide
  exact (assoc (Cap i) ..).go
    ((cup_braid_slide p d|>.prepend _).comp
     ((((assoc ..).symm).go ((cap_braid_slide p.symm d).append _)).inverse) |>.cast
      (neg_add_cancel _) (neg_add_cancel _))

end CrossingSlide

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}
open Complexes.ChainComplex

open CrossingSlide

namespace Vanishing
variable {a b : ℤ} {I J K : Boundary}

abbrev AllNullHomotopic (M N : TangleComplex I J) (a b : ℤ) :=
   ∀ ⦃f : Matrices M N⦄, f ∈ Hom M N a b → Homotopic M N a b f 0

lemma resolution_vanishing {i : Position n} {e : Bool} (h : a ≠ 1) :
    AllNullHomotopic (summand i e false) (summand i e true) a b := by
  intro f r
  suffices f = 0 from this ▸ Homotopic.refl _
  ext j k
  by_contra t
  have l := (hom_support r t).1
  change 1 = a+0 at l
  rw [add_zero] at l
  exact h l.symm

variable {M N Q P : TangleComplex I J}

lemma vanishing_of_equiv
 (h : AllNullHomotopic M N a b)
 (j : ShiftEquivalent P M 0 0)
 (k : ShiftEquivalent Q N 0 0) :
 AllNullHomotopic P Q a b := by
  obtain ⟨j⟩ := j; obtain ⟨k⟩ := k.symm
  intro f r
  apply j.cancel_precomp r (Submodule.zero_mem _)
  apply k.cancel_postcomp (mul_mem_hom r j.forward_mem)
    (mul_mem_hom (Submodule.zero_mem _) j.forward_mem)
  simp only [zero_add, add_zero, Matrix.zero_mul, Matrix.mul_zero]
  apply h
  simpa using mul_mem_hom k.forward_mem (mul_mem_hom r j.forward_mem)

lemma vanishing_append {U : TangleComplex J K}
    (g : TensorInvertible U) (t : AllNullHomotopic M N a b) :
    AllNullHomotopic (M◇U) (N◇U) a b := by
  obtain ⟨V, h, l⟩ := g
  have s := vanishing_of_equiv t
    ((ShiftEquivalent.assoc ..).go ((h.prepend M).go (ShiftEquivalent.right_unit _)))
    ((ShiftEquivalent.assoc ..).go ((h.prepend N).go (ShiftEquivalent.right_unit _)))
  intro f r
  apply Tangle.reflects_homotopy (Classical.choice l.symm) r (Submodule.zero_mem _)
  rw [show appendHom V (0 : Matrices (M◇U) (N◇U)) = 0 from
   map_zero ((Tangle.attach V).map (M◇U) (N◇U) a)]
  exact s (Tangle.attaches _ r)

lemma vanishing_prepend {U : TangleComplex K I}
    (g : TensorInvertible U) (t : AllNullHomotopic M N a b) :
    AllNullHomotopic (U◇M) (U◇N) a b := by
  obtain ⟨V, h, l⟩ := g
  have s := vanishing_of_equiv t
    ((ShiftEquivalent.assoc ..).symm.go ((l.append M).go (ShiftEquivalent.left_unit _)))
    ((ShiftEquivalent.assoc ..).symm.go ((l.append N).go (ShiftEquivalent.left_unit _)))
  intro f r
  apply Prepend.reflects_homotopy (Classical.choice h.symm) r (Submodule.zero_mem _)
  rw [show Prepend.prepend a V (0 : Matrices (U◇M) (U◇N)) = 0 from map_zero
      ((Prepend.attach V).map _ _ _)]
  exact s (Prepend.attaches _ r)

lemma simple_prepend {U : TangleComplex K I}
    (g : TensorInvertible U) (t : UniqueUpToScalar M N a b) :
    UniqueUpToScalar (U◇M) (U◇N) a b := by
  obtain ⟨V, h, l⟩ := g
  exact Prepend.reflectsSimple (Classical.choice h.symm)
    (transfer_simplicity t
      ((ShiftEquivalent.assoc ..).symm.go ((l.append M).go (ShiftEquivalent.left_unit _)))
      ((ShiftEquivalent.assoc ..).symm.go ((l.append N).go (ShiftEquivalent.left_unit _))))

variable {c d : ℤ} {T U : TangleComplex I J} {f : M.Matrices N} {g : P.Matrices Q}

lemma exists_triangular_equiv (w : Extension T f) (p : Extension U g)
    (u : M.NonNullHomotopic N 1 0 f) (v : P.NonNullHomotopic Q 1 0 g)
    (s : M.UniqueUpToScalar N 1 0)
    (z : ∀ {a}, a ≠ 1→∀ b, AllNullHomotopic M N a b)
    (m : HomotopyEquiv M P c (-3*c)) (r : HomotopyEquiv N Q d (-3*d)) :
    ∃ y : HomotopyEquiv T U c (-3*c), Extension.Upper w p y.forward := by
  have h : d = c := by
    by_contra e
    exact (v.pre m p.map_mem|>.post r.symm (mul_mem_hom p.map_mem m.forward_mem))
      (z (by omega) _ (mul_mem_hom r.symm.forward_mem (mul_mem_hom p.map_mem m.forward_mem)))
  subst d
  have l : M.UniqueUpToScalar Q (c+1) (-3*c+0) :=
    UniqueUpToScalar.post r.symm (by simpa using s)
  obtain ⟨a, e⟩ := l (mul_mem_hom r.forward_mem w.map_mem) (f := r.forward*f) (g := g*m.forward)
      (by simpa [add_comm 1 c] using mul_mem_hom p.map_mem m.forward_mem) (u.post r w.map_mem)
  have y : a ≠ 0 := fun x => v.pre m p.map_mem (by subst a; simpa [add_comm 1 c] using e.symm)
  obtain ⟨_, q, t⟩ := Extension.exists_extension_equiv w p m (r.rescale (χ c*a) (mul_ne_zero
     (left_ne_zero_of_mul (ne_zero_of_eq_one (χ_flat _))) y)) (by
      simpa [HomotopyEquiv.rescale, Matrix.smul_mul, smul_smul, ←mul_assoc] using e)
  exact ⟨q, by simp [Extension.Upper, t, Matrix.mul_assoc, GradedSum.Biproduct.pj]⟩

end Vanishing

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}
open Complexes.ChainComplex
open BasedTangle (firstState secondState)

namespace FilteredSlide
open CrossingSlide
variable {I J : Boundary}

private lemma entry_eq_zero {M N Q P T V : TangleComplex I J} {f : M.Matrices N} {g : P.Matrices Q}
    (F : Extension T f) (G : Extension V g)
    {a : Matrices T V} (h : F.Upper G a)
    (j : BasedTangle.State V) (k : BasedTangle.State T)
    (r : ∀x, F.p x k = 0) (d : ∀x, G.j j x = 0) :
      a j k = 0 := by
  let A := G.i*G.p*a
  have L: A*F.j=0 := by simp [A,Matrix.mul_assoc,show G.p*(a*F.j)=0 from (Matrix.mul_assoc ..).symm.trans h]
  have R : a = A + G.j * (G.q * a) := by
    rw [← Matrix.mul_assoc]; dsimp [A]
    rw [←Matrix.add_mul, G.total, Matrix.one_mul]
  have S : A = A*F.i*F.p := by
    calc
     _ = A*(F.i*F.p+F.j*F.q):=by rw [F.total,Matrix.mul_one]
     _ = _ := by rw [Matrix.mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc,L]; simp
  rw [R, S, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply (M := G.j)]
  simp [r, d]

variable (i : Position n) (e : Bool)
variable (U : TangleComplex I (boundary (n+2))) (V : TangleComplex (boundary (n+2)) J)

abbrev insertTangle (P : DiagramComplex (n+2) (n+2)) : TangleComplex I J := U◇P◇V

abbrev middleState {P : DiagramComplex (n+2) (n+2)} (p : BasedTangle.State (insertTangle U V P)) :
    BasedTangle.State P :=
    firstState (secondState p)

def extension :=
  (Prepend.attach U).mapExtension ((Tangle.attach V).mapExtension (CrossingSlide.extension i e))

open Complexes.GradedSum Complexes.WeightedEmbedding

lemma projection_eq_zero (k : BasedTangle.State (insertTangle U V (crossing i e)))
    (t : (middleState U V k).1 = (true : Bool)) :
   ∀ x, (FilteredSlide.extension i e U V).p x k = 0 := by
  intro x
  change tensorMap _ _ (tensorMap _ (splitting i e).L.proj _) x k = 0
  erw [tensorMap_at, tensorMap_at]
  rw [show (splitting i e).L.proj _ _ = 0 from ?_];simp
  change (splitting i e).L.lift _ _ = 0
  unfold Summand.lift
  rw [matrix_comp, ite_eq_right]
  intro p
  have u := congrArg Sigma.fst p
  change false = (middleState U V k).1 at u
  simp [t] at u

lemma inclusion_eq_zero (k : BasedTangle.State (insertTangle U V (crossing i e)))
    (t : (middleState U V k).1 = (false : Bool)) :
   ∀ x, (FilteredSlide.extension i e U V).j k x = 0 := by
  intro x
  change tensorMap _ _ (tensorMap _ (splitting i e).R.lift _) k x = 0
  erw [tensorMap_at, tensorMap_at]
  rw [show (splitting i e).R.lift _ _ = 0 from ?_];simp
  rw [Summand.lift, matrix_comp, ite_eq_right]
  intro p
  have u := congrArg Sigma.fst p
  change true = (middleState U V k).1 at u
  simp [t] at u

open Contraction

lemma corner {r : ℕ} {i : Position n} {j : Position r}
  {e U V U' V'} {c d}
  (o : TensorInvertible U) (v : TensorInvertible V)
  (o' : TensorInvertible U') (v' : TensorInvertible V')

  (m : HomotopyEquiv (insertTangle U V (summand i e false)) (insertTangle U' V' (summand j e false)) c (-3*c))
  (p : HomotopyEquiv (insertTangle (I := I) (J := J) U V (summand i e true)) (insertTangle U' V' (summand j e true)) d (-3*d)) :
    ∃ z : HomotopyEquiv (insertTangle U V (crossing i e)) (insertTangle U' V' (crossing j e)) c (-3*c),
      RespectsOrder (P := Bool) (fun i => (middleState U V i).1) (fun j => (middleState U' V' j).1) z.forward := by
   obtain ⟨z, t⟩ :=
     Vanishing.exists_triangular_equiv (FilteredSlide.extension i e U V)
       (FilteredSlide.extension j e U' V')
      (o.essential_prepend ((Tangle.attach V).map_mem_hom (CrossingSlide.extension i e).map_mem)
       (v.essential_append (CrossingSlide.extension i e).map_mem (essential_saddle i e)))
      (o'.essential_prepend ((Tangle.attach V').map_mem_hom (CrossingSlide.extension j e).map_mem)
       (v'.essential_append (CrossingSlide.extension j e).map_mem (essential_saddle j e)))
      (Vanishing.simple_prepend o (v.simple_append (CrossingSlide.simple i e)))
      (fun h _ => Vanishing.vanishing_prepend o (Vanishing.vanishing_append v (Vanishing.resolution_vanishing h))) m p
   use z
   intro x y h
   dsimp
   let c : Bool := (middleState U V x).1
   let d : Bool := (middleState U' V' y).1
   change c ≤ d
   cases a : c<;>cases b : d<;>try decide
   exact (h (entry_eq_zero _ _ t _ _ (projection_eq_zero _ _ _ _ _ a)
         (inclusion_eq_zero _ _ _ _ _ b))).elim

end FilteredSlide

end

end OAI.Geometry.Skein.Lee.Diagram
