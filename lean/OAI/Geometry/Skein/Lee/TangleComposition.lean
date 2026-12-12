import OAI.Geometry.Skein.Lee.SimpleMaps

/-!
Gluing colored resolutions has a natural associator and unitors. Composition with an invertible
tangle reflects simplicity of the space of maps.
-/

namespace OAI.Geometry.Skein.Lee

open Function Equiv Fintype Classical
open Complexes Complexes.Matching
open scoped BigOperators Matrix
noncomputable section
namespace Tangle

structure Boundary where
  incoming : Type
  outgoing : Type
  [finiteIncoming : Fintype incoming]
  [finiteOutgoing : Fintype outgoing]
attribute [instance] Boundary.finiteIncoming Boundary.finiteOutgoing
namespace Boundary
variable (A B C : Boundary)

abbrev Points := A.incoming ⊕ A.outgoing

abbrev Resolution := Matching (A.incoming ⊕ B.outgoing) (B.incoming ⊕ A.outgoing)

abbrev ChainGroups := Complexes.GradedSum (A.incoming ⊕ B.outgoing) (B.incoming ⊕ A.outgoing)

abbrev TangleComplex := Complexes.ChainComplex (A.incoming ⊕ B.outgoing) (B.incoming ⊕ A.outgoing)

open Sum

def inputEquiv :
    (A.incoming ⊕ B.outgoing) ⊕ (B.incoming ⊕ C.outgoing) ≃ (A.incoming ⊕ C.outgoing) ⊕ B.Points :=
  let f : _ ⊕ _ → (A.incoming ⊕ C.outgoing) ⊕ B.Points :=
    Sum.elim (Sum.elim (inl ∘ inl) (inr ∘ inr)) (Sum.elim (inr ∘ inl) (inl ∘ inr))
  let g : _ ⊕ _ → (A.incoming ⊕ B.outgoing) ⊕ (B.incoming ⊕ C.outgoing) :=
    Sum.elim (Sum.elim (inl ∘ inl) (inr ∘ inr)) (Sum.elim (inr ∘ inl) (inl ∘ inr))
  ⟨f,g, by rintro ((t|t)|(t|t)) <;>rfl, by rintro ((t|t)|(t|t))<;>rfl⟩

def outputEquiv :
    (B.incoming ⊕ A.outgoing) ⊕ (C.incoming ⊕ B.outgoing) ≃ (C.incoming ⊕ A.outgoing) ⊕ B.Points :=
  let f : _ ⊕ _ → (C.incoming ⊕ A.outgoing) ⊕ B.Points :=
    Sum.elim (Sum.elim (inr ∘ inl) (inl ∘ inr)) (Sum.elim (inl ∘ inl) (inr ∘ inr))
  let g : _ ⊕ _ → (B.incoming ⊕ A.outgoing) ⊕ (C.incoming ⊕ B.outgoing) :=
    Sum.elim (Sum.elim (inr ∘ inl) (inl ∘ inr)) (Sum.elim (inl ∘ inl) (inr ∘ inr))
  ⟨f,g,by rintro ((t|t)|(t|t))<;>rfl,by rintro ((t|t)|(t|t))<;>rfl⟩

def gluing :
    TensorOperation (A.incoming ⊕ B.outgoing) (B.incoming⊕ A.outgoing) (B.incoming ⊕ C.outgoing)
      (C.incoming ⊕ B.outgoing) (A.incoming⊕ C.outgoing) (C.incoming ⊕ A.outgoing) :=
  TensorOperation.postcompose
 (TensorOperation.disjointUnion ..) ((MatchingOperation.rename (inputEquiv A B C)
       (outputEquiv A B C)).comp (MatchingOperation.trace _ _ _))

variable {A B C} {x : Resolution A B} {y : Resolution B C}

protected abbrev compose (x : Resolution A B) (y : Resolution B C) : Resolution A C :=
  (gluing A B C).obj x y

-- Supports for pasting.
abbrev sourceColors {U} (f : Matching.Coloring x U) : A.Points → U := Sum.elim (f.L∘inl) (f.R∘inr)

abbrev targetColors {U} (f : Matching.Coloring x U) : B.Points → U := Sum.elim (f.R∘inl) (f.L∘inr)

abbrev PairedColorings (x : Resolution A B) (y : Resolution B C) (U : Type) :=
  Coloring x U× Coloring y U

private abbrev disjointUnion (x : Resolution A B) (y : Resolution B C) :=
  (x.union y).rename (inputEquiv A B C) (outputEquiv A B C)

private def disjointEquiv (U) : PairedColorings x y U ≃ Coloring (disjointUnion x y) U :=
  (Matching.unionEquiv ..).trans (((x.union y).renameEquiv ..).colorEquiv U)

def components {U} (u : Matching.Coloring (Boundary.compose x y) U) : PairedColorings x y U :=
  disjointEquiv U |>.symm ((disjointUnion x y).untraceColoring u)

lemma canTrace_iff {U} (u : PairedColorings x y U) :
    (disjointUnion x y).CanTrace (disjointEquiv _ u) ↔ targetColors u.1 = sourceColors u.2 := by
  constructor
  · intro k;ext t; cases t with
    | inl a => exact (congrFun (show _=_ from k) (show B.Points from inl a)).symm
    | inr b => exact congrFun (show _=_ from k) (show B.Points from inr b)
  intro k; apply funext; rintro (a|b); exacts [(congrFun k (inl a)).symm,congrFun k (inr b)]

lemma compatible {U} (u : Matching.Coloring (Boundary.compose x y) U) :
    targetColors (components u).1 = sourceColors (components u).2 :=
  canTrace_iff _ |>.mp (show (disjointUnion x y).CanTrace (disjointEquiv _
        (components u)) by unfold components; rw [apply_symm_apply]; apply canTrace_untrace)

def composableColorings (U) :
    (Coloring (Boundary.compose x y) U) ≃ {v : PairedColorings x y U//targetColors v.1 =
        sourceColors v.2} where
 toFun t := ⟨components t, compatible t⟩
 invFun t := (disjointUnion x y).traceColoring _ ((canTrace_iff t.val).mpr t.prop)
 left_inv t:= by dsimp only; apply (disjointUnion x y).injective_untrace; rw [untrace_trace]; exact (disjointEquiv U).apply_symm_apply _
 right_inv t := Subtype.ext ((congrArg (disjointEquiv U (x := x) (y := y)).symm ((disjointUnion x y).untrace_trace _ ((canTrace_iff t.val).mpr t.prop))).trans ((disjointEquiv U).symm_apply_apply _))

lemma colors_components {U} (u : Matching.Coloring (Boundary.compose x y) U) :
    sourceColors u = sourceColors (components u).1 ∧ targetColors u = targetColors
      (components u).2 := by

  have i := (disjointEquiv U (x := x) (y := y)).apply_symm_apply ((disjointUnion x y).untraceColoring u); change disjointEquiv U (components u) = (disjointUnion x y).untraceColoring u at i
  apply And.intro (funext ?_) (funext ?_)
  · rintro (a|b); exacts [(congrFun (congrArg (fun t=> (show Coloring (disjointUnion x y) U from t).L) i) (inl (inl a))).symm,
      (congrFun (congrArg (fun t => (show Coloring (disjointUnion x y) U from t).R) i) (inl (inr b))).symm]
  rintro (a|b); exacts [(congrFun (congrArg (fun t=> (show Coloring (disjointUnion x y) U from t).R) i) (inl (inl a))).symm,
      (congrFun (congrArg (fun t => (show Coloring (disjointUnion x y) U from t).L) i) (inl (inr b))).symm]

end Boundary
end Tangle
end

end OAI.Geometry.Skein.Lee

namespace OAI.Geometry.Skein.Lee.Tangle

open Function Equiv Fintype Classical Complexes Complexes.Matching Boundary
open scoped BigOperators Matrix
noncomputable section

scoped infixr:65 " ◆ " => Boundary.compose
variable {A B C D : Boundary} {U V : Type} {x : Resolution A B} {y : Resolution B C}
  {z : Resolution C D}
open Sum
-- Point colours f for any link from path.
lemma sameEnds_iff {y : Resolution A B} (u : Coloring x U) (v : Coloring y U) :
    SameEnds u v ↔ sourceColors u = sourceColors v ∧ targetColors u = targetColors v := by
  constructor
  · rintro ⟨l, r⟩; unfold sourceColors targetColors; rw [l, r];trivial
  rintro ⟨l,r⟩; exact ⟨funext <| by rintro (a|a); exacts [congrFun l (inl a),congrFun r (inr a)],funext <| by rintro (b|b); exacts [congrFun r (inl b),congrFun l (inr b)]⟩

lemma components_recolor (g : Coloring (x◆y) U) (k : U→ V) :
   components (g.recolor k) = ((components g).1.recolor k, (components g).2.recolor k) := by

  ext x <;> first| rfl | cases x <;> rfl

lemma state_ext {u v : Coloring (x◆y) U} (g : components u = components v) : u = v :=
  (composableColorings U).injective (Subtype.ext g)

def glueColorings (a : Coloring x U) (b : Coloring y U) (v : targetColors a = sourceColors b) :=
  (composableColorings U).symm ⟨(a, b), v⟩

@[simp] lemma components_glue (a : Coloring x U) (b : Coloring y U)
    (v : targetColors a = sourceColors b) :
    components (glueColorings a b v) = (a, b) :=
  congrArg Subtype.val ((composableColorings U).apply_symm_apply _)

private def associateColoring (f : Coloring ((x◆y)◆z) U) : Coloring (x◆y◆z) U := by
  let a := (components f).1; let b := (components f).2
  have i : targetColors (components a).2 = sourceColors b :=
    ((Boundary.colors_components a).2).symm.trans (compatible f)
  let c := glueColorings (components a).2 b i
  refine glueColorings (components a).1 c (Eq.trans (compatible a) ?_)
  simpa only [c, components_glue] using (colors_components c).1.symm

private def unassociateColoring (f : Coloring (x◆(y◆z)) U) : Coloring ((x◆y)◆z) U := by
  let a := (components f).1; let b := (components f).2
  have i : targetColors a = sourceColors (components b).1 :=
    (compatible f).trans (Boundary.colors_components b).1
  let c := glueColorings a (components b).1 i
  refine glueColorings c (components b).2 (Eq.trans (colors_components c).2 ?_); unfold c; rw [components_glue]; exact compatible b

abbrev splitLeft (t : Coloring ((x◆y)◆z) U) : Coloring x U × (Coloring y U×Coloring z U) :=
   ((components (components t).1).1, (components (components t).1).2, (components t).2)

abbrev splitRight (t : Coloring (x◆y◆z) U) : Coloring x U × (Coloring y U×Coloring z U) :=
  ((components t).1, components (components t).2)

private lemma split_associate (t : Coloring ((x◆y)◆z) U) :
    splitRight (associateColoring t) = splitLeft t := by
  simp [associateColoring, splitRight, splitLeft]

private lemma split_unassociate (t : Coloring (x◆y◆z) U) :
    splitLeft (unassociateColoring t) = splitRight t := by
  simp [unassociateColoring, splitRight, splitLeft]

private lemma left_inverse :
    Injective (splitLeft (x := x) (y := y) (z := z) (U := U)) := fun _ _ h =>
    state_ext (Prod.ext (state_ext (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1))
        (Prod.mk.inj (Prod.mk.inj h).2).2)

private lemma right_inverse :
    Injective (splitRight (x := x) (y := y) (z := z) (U := U)) := fun _ _ h =>
    state_ext (Prod.ext (Prod.mk.inj h).1 (state_ext ((Prod.mk.inj h).2)))

def resolutionAssoc : ColoringEquiv ((x◆y)◆z) (x◆y◆z) := {
 key :=
      { equiv := fun _ => ⟨associateColoring, unassociateColoring, fun x => left_inverse ((split_unassociate _).trans (split_associate x)), fun x => right_inverse ((split_associate _).trans (split_unassociate x))⟩
        natural := fun f x => by
          change associateColoring (x.recolor f) = (associateColoring x).recolor f; apply right_inverse; rw [split_associate (x.recolor f)]
          have e := (split_associate x).symm; simp only [splitRight, splitLeft, components_recolor] at *
          repeat' erw [components_recolor]
          exact congrArg₂ Prod.mk (congrArg (Coloring.recolor f) (Prod.mk.inj e).1) (Prod.ext (congrArg (Coloring.recolor f) (congrArg Prod.fst (Prod.mk.inj e).2)) (congrArg (Coloring.recolor f) (congrArg Prod.snd (Prod.mk.inj e).2))) }
 align := fun t => by
   change SameEnds t (associateColoring t)
   rw [sameEnds_iff, (colors_components t).1, (colors_components (components t).1).1,
       (colors_components (associateColoring t)).1, (colors_components t).2,
       (colors_components (associateColoring t)).2,
       (colors_components (components (associateColoring t)).2).2]
   simp [associateColoring] }

lemma resolutionAssoc_apply (U) (t : Coloring ((x◆ y)◆ z) U) :
    splitRight (resolutionAssoc.val t) = splitLeft t :=
  split_associate _

end

end OAI.Geometry.Skein.Lee.Tangle

namespace OAI.Geometry.Skein.Lee.Tangle

open Function Equiv Fintype Classical Complexes Complexes.Matching Boundary Complexes.GradedSum
  Complexes.ChainComplex Complexes.WeightedEmbedding
open scoped BigOperators Matrix
noncomputable section
variable {A B C D : Boundary} (M X : TangleComplex A B) (N Y : TangleComplex B C)
  (K G : TangleComplex C D)

abbrev compose (x : TangleComplex A B) (y : TangleComplex B C) :=
  TensorOperation.tensorComplex (Boundary.gluing A B C) x y

scoped infixr:65 " ◇ " => Tangle.compose
variable {M X N Y K G}

abbrev components (v : (M◇ N).gradedSum.State) : M.gradedSum.State × N.gradedSum.State :=
  TensorOperation.components (Boundary.gluing A B C) (M := M.gradedSum) (X := N.gradedSum) v

def tripleL (v : ((M◇ N)◇ K).gradedSum.State) : M.gradedSum.State × N.gradedSum.State × K.gradedSum.State := let p := Tangle.components v; let t := Tangle.components p.1; (t.1, t.2, p.2)

def tripleR (v : (M◇ N◇ K).gradedSum.State) : M.gradedSum.State × N.gradedSum.State × K.gradedSum.State := let p := Tangle.components v; let t := Tangle.components p.2; (p.1, t)

def gradedAssoc (M : TangleComplex A B) (N : TangleComplex B C) (K : TangleComplex C D) :
    GradedEquiv ((M◇ N)◇ K).gradedSum (M◇ N◇ K).gradedSum 0 0 where
 vertexEquiv := Equiv.prodAssoc M.gradedSum.Vertex N.gradedSum.Vertex K.gradedSum.Vertex
 localEquiv i := resolutionAssoc (x := M.gradedSum.resolution i.1.1) (y := N.gradedSum.resolution i.1.2) (z := K.gradedSum.resolution i.2)
 degree i := by change _+(_+ _) = (_+_)+_+0; rw [add_zero]; exact (add_assoc ..).symm
 quantumDegree i := by change _+(_+ _) = (_+_)+_+0; rw [add_zero]; exact (add_assoc ..).symm

theorem gradedAssoc_apply (b : ((M◇ N)◇ K).gradedSum.State) :
    tripleR ((gradedAssoc M N K).stateEquiv b) = tripleL b := by
  rcases b with ⟨⟨⟨a, b⟩, c⟩, t⟩
  let x := M.gradedSum.resolution a; let y := N.gradedSum.resolution b; let z := K.gradedSum.resolution c
  have i := resolutionAssoc_apply (x := x) (y := y) (z := z) Bool t
  exact congrArg (fun s : Matching.State x × Matching.State y ×
      Matching.State z => ((⟨a, s.1⟩ : M.gradedSum.State), (⟨b, s.2.1⟩ : N.gradedSum.State),
        (⟨c, s.2.2⟩ : K.gradedSum.State))) i

-- Horizontal juxtaposition on sample coefficients.
abbrev tensorMap (h : ℤ) (f : M.Matrices X) (g : N.Matrices Y) : (M◇N).Matrices (X◇Y) :=
  TensorOperation.gradedTensorMap (Boundary.gluing A B C) h f g

abbrev homologicalDegree (M : TangleComplex A B) (x : M.gradedSum.State) := M.gradedSum.h x.fst

lemma degree_tensor (x : (M◇ N).gradedSum.State) :
    homologicalDegree (M◇ N) x = homologicalDegree M (Tangle.components x).1+homologicalDegree N
      (Tangle.components x).2 := rfl

lemma tensorMap_at (h) (f : M.Matrices X) (g : N.Matrices Y) (x y) :
    tensorMap h f g x y = χ (h*homologicalDegree M (Tangle.components y).1) *
      (f (Tangle.components x).1 (Tangle.components y).1*g (Tangle.components x).2
        (Tangle.components y).2) := rfl

lemma tensorMap_assoc (f : M.Matrices X) (g : N.Matrices Y) (w : K.Matrices G) (h k : ℤ) (x y) :
    tensorMap (h+k) f (tensorMap k g w) ((gradedAssoc X Y G).stateEquiv x)
      ((gradedAssoc M N K).stateEquiv y) = tensorMap k (tensorMap h f g) w x y := by
  let t := tripleL y; let s := tripleL x
  simp_rw [tensorMap_at, degree_tensor]
  have I := gradedAssoc_apply y; have x₀ := gradedAssoc_apply x
  set c := (gradedAssoc X Y G).stateEquiv x; set d := (gradedAssoc M N K).stateEquiv y
  change χ _*(f (tripleR c).1 (tripleR d).1*(χ (k*homologicalDegree N (tripleR d).2.1)*(g
          (tripleR c).2.1 (tripleR d).2.1*w (tripleR c).2.2 (tripleR d).2.2))) = _
  rw [show homologicalDegree M (Tangle.components d).1 = homologicalDegree M (tripleR d).1 from rfl,
      show tripleR c = s from x₀, show tripleR d = t from I]
  change _ = χ (k*(homologicalDegree M t.1+homologicalDegree N t.2.1))*(χ (h*homologicalDegree M t.1)*(f s.1 t.1 * g s.2.1 t.2.1)*w s.2.2 t.2.2); simp only [χ_add, add_mul, mul_add]; ring

-- Strictly dg, no mixed-frames.
private theorem differential_comp (M : TangleComplex A B) (N : TangleComplex B C) :
    (M◇ N).d = tensorMap 0 M.d (1 : N.Matrices N)+ tensorMap 1 (1 : M.Matrices M) N.d := rfl

private lemma identity_comp_apply :
    (1 : Matrices (M◇ N) (M◇N)) = tensorMap 0 (1 : M.Matrices M) (1 : N.Matrices N) :=
  (TensorOperation.tensor_id ..).symm

private lemma tensorMap_add (f f' : M.Matrices X) (g : N.Matrices Y) (h) :
    tensorMap h (f+f') g = tensorMap h f g+tensorMap h f' g :=
  map_add ((TensorOperation.mapPair (Boundary.gluing A B C) h _ _ _ _).flip g) f f'

private lemma tensorMap_add' (f : M.Matrices X) (g g' : N.Matrices Y) (h) :
    tensorMap h f (g+g') = tensorMap h f g+tensorMap h f g' :=
  map_add ((TensorOperation.mapPair (Boundary.gluing A B C) h _ _ _ _ f)) g g'

private lemma assoc_commutes (i j) :
    (M◇N◇K).d ((gradedAssoc M N K).stateEquiv i) ((gradedAssoc M N K).stateEquiv j) =
      ((M◇N)◇K).d i j := by
  rw [differential_comp (M◇N) K, differential_comp M N, differential_comp M (N◇K),
      differential_comp N K, tensorMap_add, tensorMap_add', identity_comp_apply (M := M),
      identity_comp_apply (M := N)]
  have a := tensorMap_assoc M.d (1 : N.Matrices N) (1 : K.Matrices K) 0 0 i j; have b := tensorMap_assoc (1 : M.Matrices M) N.d (1 : K.Matrices K) 1 0 i j; have c := tensorMap_assoc (1 : M.Matrices M) (1 : N.Matrices N) K.d 0 1 i j; simp only [Matrix.add_apply]; rw [add_zero] at a b;rw [zero_add] at c; rw [a, b, c];ring

def associator (M : TangleComplex A B) (N : TangleComplex B C) (K : TangleComplex C D) :=
  (gradedAssoc M N K).homotopyEquiv (U := (M◇ N)◇K) (V := M◇N◇K)
    ((gradedAssoc M N K).forward_mem_hom fun i
      j => by change _*1 = χ 0*(1*_); rw [assoc_commutes]; simp)

lemma associator_natural (f : M.Matrices X) (g : N.Matrices Y) (w : K.Matrices G) (h k) :
    (associator X Y G).forward * tensorMap k (tensorMap h f g) w = tensorMap (h+k) f
      (tensorMap k g w) * (associator M N K).forward := by
  ext x y; obtain ⟨x, rfl⟩ := (gradedAssoc X Y G).stateEquiv.surjective x
  let v := tensorMap k (tensorMap h f g) w; let z := tensorMap (h+k) f (tensorMap k g w)
  change ((gradedAssoc X Y G).forwardMap*v) _ _ = (z*(gradedAssoc M N K).forwardMap) _ _

  refine (WeightedEmbedding.matrix_mul v _ _ _ _).trans ?_
  rw [GradedEquiv.forwardMap, WeightedEmbedding.mul_matrix]
  change 1*v x y = _*1
  rw [one_mul, mul_one]; exact (tensorMap_assoc ..).symm

end

end OAI.Geometry.Skein.Lee.Tangle

namespace OAI.Geometry.Skein.Lee.Tangle

open Function Equiv Fintype Classical Complexes Complexes.Matching Boundary Complexes.GradedSum
  Complexes.ChainComplex Complexes.WeightedEmbedding
open scoped BigOperators Matrix
noncomputable section
variable {A B C : Boundary}

def trivialResolution (A : Boundary) : Resolution A A :=
  throughWithLoops (Equiv.refl A.Points) (V := Empty)

abbrev identityComplex (A : Boundary) : TangleComplex A A := unshifted (trivialResolution A)

variable {x : Resolution A B}

lemma identity_coloring_colors {U} (f : Coloring (trivialResolution A) U) :
    Boundary.sourceColors f = Boundary.targetColors f := by
  ext i; rcases i with i|i; exacts [f.agrees (.inl (.inl i)),(f.agrees (.inl (.inr i))).symm]

lemma coloring_ext {U} {f g : Coloring (trivialResolution A) U} (u : Boundary.sourceColors f =
      Boundary.sourceColors g) :
    f = g := by
  have h :=
    (sameEnds_iff f g).mpr ⟨u, (identity_coloring_colors f).symm.trans
        (u.trans (identity_coloring_colors g))⟩
  exact Coloring.ext_of_eq (congrFun h.1) (congrFun h.2) fun x => nomatch (show Empty from x)

open Sum

def identityColoring {U} (A:Boundary) (f:A.Points→U) : Coloring (trivialResolution A) U := { L:= f, R:=f,inside:=(fun s=>nomatch (show Empty from s)), agrees i := by rcases i with i|i; rfl; exact (show Empty from i).elim }

lemma source_identityColoring {U} (f:A.Points→U) : Boundary.sourceColors (identityColoring A f)= f := funext <| by rintro (a|a)<;>rfl

def resolutionRightUnitor : ColoringEquiv (trivialResolution A ◆ x) x := {
 key := {
   equiv := fun U => Equiv.ofBijective (fun s : Coloring (trivialResolution A ◆ x)
       U => (Boundary.components s).2) ⟨fun a b t => state_ext
       (Prod.ext (coloring_ext (((identity_coloring_colors _).trans (compatible a)).trans
           ((congrArg Boundary.sourceColors t).trans ((compatible b).symm.trans
           (identity_coloring_colors _).symm)))) t), fun x =>
     ⟨_, congrArg Prod.snd (components_glue (identityColoring _ (Boundary.sourceColors x)) x ((identity_coloring_colors _).symm.trans (source_identityColoring _)))⟩ ⟩
   natural := fun t x => congrArg Prod.snd (components_recolor x t) }
 align := fun f => (sameEnds_iff _ _).mpr ⟨((colors_components f).1.trans (identity_coloring_colors _)).trans (compatible f), (colors_components f).2⟩ }

def resolutionLeftUnitor : ColoringEquiv (x ◆ trivialResolution B) x := {
 key := {
   equiv := fun U => Equiv.ofBijective (fun s : Coloring (x◆ trivialResolution B)
       U => (Boundary.components s).1) ⟨fun a b t => state_ext
       (Prod.ext t (coloring_ext ((compatible a).symm.trans
           ((congrArg Boundary.targetColors t).trans (compatible b))))),
       fun x => ⟨_, congrArg Prod.fst (components_glue x (identityColoring _
           (Boundary.targetColors x)) (source_identityColoring _).symm)⟩ ⟩
   natural := fun t x => congrArg Prod.fst (components_recolor x t) }
 align := fun f => (sameEnds_iff _ _).mpr ⟨(colors_components f).1, ((colors_components f).2.trans (identity_coloring_colors _).symm).trans (compatible f).symm⟩ }

variable {M N : TangleComplex A B}

def gradedLeftUnitor : GradedEquiv (identityComplex A◇ M).gradedSum M.gradedSum 0 0 where
 vertexEquiv := Equiv.punitProd M.gradedSum.Vertex
 localEquiv i := resolutionRightUnitor
 degree i:= by change M.gradedSum.h i.2=0+_+0; simp
 quantumDegree i:= by change M.gradedSum.q i.2=0+_+0; simp

def gradedRightUnitor : GradedEquiv (M◇ identityComplex B).gradedSum M.gradedSum 0 0 where
 vertexEquiv := Equiv.prodPUnit M.gradedSum.Vertex
 localEquiv i := resolutionLeftUnitor
 degree i:= by change M.gradedSum.h i.1=_+0+0; simp
 quantumDegree i:= by change M.gradedSum.q i.1=_+0+0; simp

abbrev sourceColors (t : M.gradedSum.State) := Boundary.sourceColors t.snd

abbrev targetColors (t : M.gradedSum.State) := Boundary.targetColors t.snd

section
variable {K : TangleComplex B C}

lemma middle_colors_eq (t : (M◇K).gradedSum.State) :
    Tangle.targetColors (Tangle.components t).1 = Tangle.sourceColors (Tangle.components t).2 :=
  compatible t.snd

end

lemma identity_state_eq_iff {s t : (identityComplex A).gradedSum.State} :
    s = t ↔ Tangle.sourceColors s = Tangle.sourceColors t := by
  refine ⟨(fun e => congrArg Tangle.sourceColors e), ?_⟩
  obtain ⟨⟨⟩, i⟩ := s; obtain ⟨⟨⟩, j⟩ := t; exact fun h => congrArg (fun z : (trivialResolution A).State => (⟨(), z⟩ : (identityComplex A).gradedSum.State)) (coloring_ext h)

lemma identity_state_colors (i : (identityComplex A).gradedSum.State) :
    Tangle.sourceColors i = Tangle.targetColors i :=
  identity_coloring_colors i.snd

lemma ends_eq {f : M.Matrices N} {q} (u : GradedSum.Filtered M.gradedSum N.gradedSum q f) {i j}
    (e : f i j ≠ 0) :
    Tangle.sourceColors i = Tangle.sourceColors j ∧ Tangle.targetColors i = Tangle.targetColors j :=
  (sameEnds_iff _ _).mp ((by
    by_contra k; exact e ((Matching.mem_filteredMaps_iff.mp (u i.1 j.1)).1 j.2 i.2 k) : Matching.SameEnds j.snd i.snd).symm)

lemma leftUnitor_apply (i : (identityComplex A◇M).gradedSum.State) :
    gradedLeftUnitor.stateEquiv i = (Tangle.components i).2 := rfl

lemma rightUnitor_apply (i : (M◇ identityComplex B).gradedSum.State) :
    gradedRightUnitor.stateEquiv i = (Tangle.components i).1 := rfl

lemma leftUnitor_entry (h) {k f} (u : GradedSum.Filtered M.gradedSum N.gradedSum k f) (x y) :
    tensorMap h (1 : (identityComplex A).Matrices _) f x y = f (gradedLeftUnitor.stateEquiv x)
      (gradedLeftUnitor.stateEquiv y) := by
  rw [tensorMap_at, leftUnitor_apply, leftUnitor_apply]; simp only [show homologicalDegree (identityComplex A) (Tangle.components y).1 = 0 from rfl, mul_zero, χ_zero, one_mul, Matrix.one_apply]
  by_cases i : f (Tangle.components x).2 (Tangle.components y).2 = 0; · rw [i, mul_zero]
  suffices g:(Tangle.components x).1=(Tangle.components y).1 by rw [ite_eq_left g,one_mul]
  apply identity_state_eq_iff.mpr; rw [identity_state_colors, identity_state_colors (Tangle.components y).1, Tangle.middle_colors_eq, Tangle.middle_colors_eq, (ends_eq u i).1]

lemma rightUnitor_entry {k f} (u : GradedSum.Filtered M.gradedSum N.gradedSum k f) (x y) :
    tensorMap 0 f (1 : (identityComplex B).Matrices _) x y = f (gradedRightUnitor.stateEquiv x)
      (gradedRightUnitor.stateEquiv y) := by
  rw [tensorMap_at, rightUnitor_apply, rightUnitor_apply]; simp only [zero_mul, χ_zero, one_mul, Matrix.one_apply]; by_cases i : f (Tangle.components x).1 (Tangle.components y).1 = 0; · rw [i, zero_mul]
  suffices g:(Tangle.components x).2=(Tangle.components y).2 by rw [ite_eq_left g,mul_one]
  apply identity_state_eq_iff.mpr; rw [← middle_colors_eq, ← middle_colors_eq, (ends_eq u i).2]

def leftUnitor (M : TangleComplex A B) : HomotopyEquiv (identityComplex A◇M) M 0 0 := by
  refine gradedLeftUnitor.homotopyEquiv (gradedLeftUnitor.forward_mem_hom ?_)
  intro i j
  change _*1 = χ 0*(1*_)
  have d :
      (identityComplex A◇M).d = tensorMap 1 (1 : (identityComplex A).Matrices (identityComplex A))
        M.d := by
    change (Boundary.gluing A A B).gradedTensorMap 0 (0 : (identityComplex A).Matrices (identityComplex A)) (1 : M.Matrices M) + (Boundary.gluing A A B).gradedTensorMap 1 _ _ = _; rw [TensorOperation.tensor_zero_left]; exact zero_add _
  rw [d]; simpa only [χ_zero, mul_one, one_mul] using (leftUnitor_entry 1 (M := M) (N := M) (GradedSum.mem_filteredMaps_iff.mp M.d_filtered).filtered i j).symm

def rightUnitor (M : TangleComplex A B) : HomotopyEquiv (M◇identityComplex B) M 0 0 := by
  refine gradedRightUnitor.homotopyEquiv (gradedRightUnitor.forward_mem_hom ?_)
  intro i j; change _*1 = χ 0*(1*_)
  have d :
      (M◇identityComplex B).d = tensorMap 0 M.d (1 : (identityComplex B).Matrices
          (identityComplex B)) := by
    change (Boundary.gluing A B B).gradedTensorMap 0 M.d _ + (Boundary.gluing A B B).gradedTensorMap 1 (1 : M.Matrices M) (0 : (identityComplex B).Matrices (identityComplex B)) = _; rw [TensorOperation.tensor_zero_right]; exact add_zero _
  rw [d]; simpa only [χ_zero, mul_one, one_mul] using (rightUnitor_entry (M := M) (N := M) (GradedSum.mem_filteredMaps_iff.mp M.d_filtered).filtered i j).symm

end

end OAI.Geometry.Skein.Lee.Tangle

/-!
## Appending a braid as a simplicity test

Faithfulness for right composition by a `TangleComplex` that can be canceled from the right.
-/

namespace OAI.Geometry.Skein.Lee

noncomputable section
section

namespace Complexes.ChainComplex
open scoped Matrix Classical

/-- Transport equality along two sides of a commutative square with the other sides
equivalences. Horizontal maps go right, vertical go down. -/
lemma shiftSquare {A B : Type} [Fintype A][Finite B]
    {M N K T : ChainComplex A B} (m : HomotopyEquiv M K 0 0) (n : HomotopyEquiv N T 0 0)
    {h q} {f g : M.Matrices N} {x y : K.Matrices T}
    (a : n.forward*f = x*m.forward) (b : n.forward*g = y*m.forward)
    (u : x ∈ K.Hom T h q) (v : y ∈ K.Hom T h q)
    (t : M.Homotopic N h q f g) : K.Homotopic T h q x y := by
  apply m.cancel_precomp u v
  have e := t.postcomp n.forward_mem
  rwa [add_comm, add_comm q, ← a, ← b]

end Complexes.ChainComplex
namespace Tangle

open Complexes Complexes.Matching Boundary Complexes.GradedSum Complexes.ChainComplex
  Complexes.WeightedEmbedding
open scoped Matrix Classical

variable {A B C : Boundary} {M N : TangleComplex A B}
variable {U : TangleComplex B C} {V : TangleComplex C B}
variable {f g : M.Matrices N} {h q : ℤ}

abbrev attach (U : TangleComplex B C) := (Boundary.gluing A B C).right U

abbrev appendHom (U : TangleComplex B C) (f : M.Matrices N) := tensorMap 0 f (1 : Matrices U U)

lemma attaches (U : TangleComplex B C) (u : f ∈ M.Hom N h q) :
    appendHom U f ∈ Hom (M◇U) (N◇U) h q := (attach U).map_mem_hom u

lemma rightUnitor_natural {f} (u : f ∈ M.Hom N h q) :
    (rightUnitor N).forward * appendHom (identityComplex B) f = f * (rightUnitor M).forward := by
  ext x y
  obtain ⟨i, rfl⟩ := (gradedRightUnitor (M := N)).stateEquiv.surjective x
  change ((gradedRightUnitor (M := N)).forwardMap * appendHom (identityComplex B) f) _ _ =
    (f * (gradedRightUnitor (M := M)).forwardMap) _ _
  rw [GradedEquiv.forwardMap, GradedEquiv.forwardMap]
  erw [matrix_mul (appendHom (identityComplex B) f) _ _ _ i, mul_matrix]
  change 1 * tensorMap _ _ _ i y = f _ _ * 1
  rw [one_mul, mul_one]
  exact rightUnitor_entry (GradedSum.mem_filteredMaps_iff.mp ((mem_hom_iff ..).mp u).1).filtered i y

lemma assoc_append (U : TangleComplex B C) (V : TangleComplex C B) (f : M.Matrices N) :
    (associator N U V).forward * appendHom V (appendHom U f)
     = appendHom (U◇V) f * (associator M U V).forward := by
  have H := associator_natural f (1 : U.Matrices U) (1 : V.Matrices V) 0 0
  have a : tensorMap 0 (1 : U.Matrices U) (1 : V.Matrices V) = 1 := TensorOperation.tensor_id ..
  rw [add_zero, a] at H
  exact H

abbrev appendHomotopyEquiv (M : TangleComplex A B) {U W : TangleComplex B C}
    (e : HomotopyEquiv U W 0 0) :
    HomotopyEquiv (M◇U) (M◇W) 0 0 :=
  ((Boundary.gluing A B C).left M).toHomotopyEquiv e

lemma useHomotopyEquiv {W : TangleComplex B C} (e : HomotopyEquiv U W 0 0) (u : f ∈ M.Hom N h q) :
    (appendHomotopyEquiv N e).forward * appendHom U f =
      appendHom W f * (appendHomotopyEquiv M e).forward := by
  change (Boundary.gluing A B C).gradedTensorMap 0 (1 : N.Matrices N) e.forward *
    (Boundary.gluing A B C).gradedTensorMap 0 f (1 : U.Matrices U)
    = (Boundary.gluing A B C).gradedTensorMap 0 f (1 : W.Matrices W) * (Boundary.gluing A B C).gradedTensorMap 0 (1 : M.Matrices M) e.forward
  rw [(Boundary.gluing A B C).interchange ((mem_hom_iff ..).mp u).1 one_filtered one_filtered
      ((mem_hom_iff ..).mp e.forward_mem).1,
    (Boundary.gluing A B C).interchange one_filtered ((mem_hom_iff ..).mp e.forward_mem).1 ((mem_hom_iff ..).mp u).1 one_filtered]
  simp

lemma reflects_homotopy (iso : HomotopyEquiv (U◇V) (identityComplex B) 0 0)
    (u : f ∈ M.Hom N h q) (v : g ∈ M.Hom N h q)
    (t : Homotopic (M◇U) (N◇U) h q (appendHom U f) (appendHom U g)) :
    Homotopic M N h q f g := by
  have k : Homotopic ((M◇U)◇V) ((N◇U)◇V) h q (appendHom V (appendHom U f))
      (appendHom V (appendHom U g)) := (attach V).map_mul t
  have l :=
    shiftSquare (associator M U V) (associator N U V) (assoc_append U V f) (assoc_append U V g)
    (attaches _ u) (attaches _ v) k
  have p :=
    shiftSquare (appendHomotopyEquiv M iso) (appendHomotopyEquiv N iso) (useHomotopyEquiv iso u)
      (useHomotopyEquiv iso v)
    (attaches _ u) (attaches _ v) l
  exact shiftSquare (rightUnitor M) (rightUnitor N) (rightUnitor_natural u)
    (rightUnitor_natural v) u v p

theorem reflectsSimple (iso : HomotopyEquiv (U◇V) (identityComplex B) 0 0)
    (i : UniqueUpToScalar (M◇U) (N◇U) h q)
    : UniqueUpToScalar M N h q :=
  UniqueUpToScalar.faithful (attach U) (M := M) (N := N) (fun _ _ a b => reflects_homotopy iso a b)
    i

end Tangle
end

namespace Complexes.MatchingOperation
open scoped Matrix Classical
open GradedSum ChainComplex Matching

variable {A B C D : Type} [Fintype A][Finite B][Fintype C][Finite D]
variable (a : A ≃ C) (b : B ≃ D)

private abbrev renameColorings (x : Matching A B) :
    x.State ≃ ((MatchingOperation.rename a b).obj x).State := (x.renameEquiv a b).colorEquiv Bool

private abbrev renameStates (M : GradedSum A B) :
    M.State ≃ ((MatchingOperation.rename a b).mapGradedSum M).State :=
  Equiv.sigmaCongrRight (fun i => renameColorings a b (M.resolution i))

lemma reflectsSimple {M N : ChainComplex A B} {h q}
    (v : UniqueUpToScalar ((MatchingOperation.rename a b).mapComplex M)
        ((MatchingOperation.rename a b).mapComplex N) h q) :
    UniqueUpToScalar M N h q := by
  apply UniqueUpToScalar.faithful (MatchingOperation.rename a b |>.toComplexFunctor) _ v
  let i := renameStates a b M.gradedSum
  let j := renameStates a b N.gradedSum
  let m := (MatchingOperation.rename a b).mapComplex M; let n := (MatchingOperation.rename a b).mapComplex N
  let back : Matrices m n → Matrices M N := fun z => Matrix.of fun b a => z (j b) (i a)
  let forth : Matrices M N → Matrices m n := (MatchingOperation.rename a b).mapMatrix _ _
  have out (z) : forth (back z) = z := by
    ext x y
    exact congrArg₂ z (j.apply_symm_apply x) (i.apply_symm_apply y)
  have inj : Function.Injective forth := by
    refine Function.LeftInverse.injective (g := back) fun z => ?_
    ext x y
    exact congrArg₂ z (j.symm_apply_apply x) (i.symm_apply_apply y)
  rintro f g _ _ ⟨z, k, w⟩
  have u : back z ∈ M.filteredMaps N (h-1) q := by
    refine GradedSum.mem_filteredMaps_iff.mpr ⟨fun x y d => ?_, fun x y => ?_⟩
    · ext
      exact congrFun (congrFun ((GradedSum.mem_filteredMaps_iff.mp k).1 _ _ d) _) _
    exact (BoundaryReindex.pullback_filtered ((M.gradedSum.resolution y).renameEquiv a b)
        ((N.gradedSum.resolution x).renameEquiv a b)
      ((GradedSum.mem_filteredMaps_iff.mp k).2 x y))
  refine ⟨_, u, inj ?_⟩
  have g := (MatchingOperation.rename a b).map_differential u
  exact (map_sub ((MatchingOperation.rename a b).mapMatrix _ _) _ _).trans
    (w.trans ((congrArg (homDifferential m n (h-1)) (out z).symm).trans g.symm))

end Complexes.MatchingOperation

end

end OAI.Geometry.Skein.Lee
