module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Mat
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Applying a functor to depth matrices

Entrywise mapping; compatibility with composition for continuous
additive functors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Depth.Mat

variable {C D : Type*} [Category* C] [Category* D]
  (P : C ⥤ D)
  {X Y Z W : DSeq C}

/-- Apply a functor entrywise. -/
def map (F : Mat X Y) : Mat (X.map P.obj) (Y.map P.obj) :=
  of fun i j => P.map (F i j)

@[simp] lemma map_apply (F : Mat X Y) (i j) : F.map P i j = P.map (F i j) := rfl

lemma map_identity (F : Mat X Y) : F.map (𝟭 C) = F := rfl

lemma map_map {E : Type*} [Category* E] (Q : D ⥤ E) (F : Mat X Y) :
    (F.map P).map Q = F.map (P ⋙ Q) := rfl

lemma map_injective [P.Faithful] : Function.Injective (map P : Mat X Y → _) :=
  fun _ _ h => ext fun i j => P.map_injective
    (congrArg (fun M : Mat (X.map P.obj) (Y.map P.obj) => M i j) h)

variable [Preadditive C] [Preadditive D] [P.Additive]

@[simp] lemma map_zero : (0 : Mat X Y).map P = 0 := by ext; simp

@[simp] lemma map_add (F G : Mat X Y) : (F + G).map P = F.map P + G.map P := by ext; simp

@[simp] lemma map_neg (F : Mat X Y) : (-F).map P = -(F.map P) := by ext; simp

@[simp] lemma map_sub (F G : Mat X Y) : (F - G).map P = F.map P - G.map P := by ext; simp

/-- Mapping by an additive functor, as an additive homomorphism. -/
abbrev mapAddHom : Mat X Y →+ Mat (X.map P.obj) (Y.map P.obj) where
  toFun := map P
  map_zero' := map_zero P
  map_add' := map_add P

@[simp] lemma map_sum {I : Type*} (s : Finset I) (F : I → Mat X Y) :
    (∑ i ∈ s, F i).map P = ∑ i ∈ s, (F i).map P :=
  _root_.map_sum (mapAddHom P) _ _

omit [P.Additive] in
@[simp] lemma map_smul {R : Type*} [Semiring R] [Linear R C] [Linear R D] [P.Linear R]
    (r : R) (F : Mat X Y) : (r • F).map P = r • (F.map P) := by ext; simp

lemma map_diag {S : Shape} {x y : S.ι → C} (f : ∀ i, x i ⟶ y i) :
    (diag f).map P = diag (fun i => P.map (f i)) := by
  ext i j
  by_cases h : i = j
  · subst j; simp
  · simp [h]

@[simp] lemma map_id : (id X).map P = id (X.map P.obj) := by
  simp [id, map_diag]

variable [∀ A B : C, TopologicalSpace (A ⟶ B)]
  [∀ A B : D, TopologicalSpace (A ⟶ B)]
  (hc : ∀ A B, Continuous (P.map (X := A) (Y := B)))
include hc

omit [Preadditive C] [Preadditive D] [P.Additive] in
lemma continuous_map : Continuous (map P : Mat X Y → _) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_iff.mpr fun i j =>
    (hc _ _).continuousAt.tendsto.comp ((tendsto_iff (X := X) (Y := Y)).mp Filter.tendsto_id i j)

lemma map_tsum {I : Type*} [IsTopCat D] {F : I → Mat X Y} (h : Summable F) :
    (∑' i, F i).map P = ∑' i, (F i).map P :=
  (h.hasSum.map (mapAddHom P) (continuous_map P hc)).tsum_eq.symm

variable {F : Mat X Y} {G : Mat Y Z} {K : Mat X Z}

lemma HasComp.map (h : F.HasComp G K) :
    (F.map P).HasComp (G.map P) (K.map P) := by
  intro i j
  simp only [map_apply, ← P.map_comp]
  exact (h i j).map P.mapAddHom (hc _ _)

lemma Pair.map (h : F.Pair G) : (F.map P).Pair (G.map P) :=
  (h.hasComp.map P hc).pair

lemma map_comp [IsTopCat D] (h : F.Pair G) : (F.comp G).map P = (F.map P).comp (G.map P) :=
  (h.hasComp.map P hc).eq.symm

lemma Triple.map {H : Mat Z W} (h : F.Triple G H) :
    (F.map P).Triple (G.map P) (H.map P) := by
  intro i j
  simp only [map_apply, ← P.map_comp]
  exact ((h i j).hasSum.map P.mapAddHom (hc _ _)).summable

end BSD.Depth.Mat

end OAI.NumberTheory.BirchSwinnertonDyer
