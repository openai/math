module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.KnotWaist

/-!
# Inserting a wire retract in a knot

Like `waist` there is `belt` for the left unitor. We also use the overlap
of the two to handle inserting a wire via arrows on one side; in particular,
retracting through a wide bead. Prefer these formulas to strict unit rewrites
when the knots are pushed by a base change.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot
open CategoryTheory Proj

variable {R : Type*} [Ring R] {R' : Type*} [Ring R'] (φ : R →+* R')

def belt (U X : Raw R) : Knot U X X where
  hom := Raw.hom (Matrix.of fun i j => X.proj i j.2) (Matrix.mul_one _)
    (Matrix.ext (fun i j => congrArg (· i j.2) X.proj_idem))
  inv := Raw.hom (Matrix.of fun i j => X.proj i.2 j)
    (Matrix.ext (fun i j => congrArg (· i.2 j) X.proj_idem)) (Matrix.one_mul _)

variable {X Y U : Raw R}

theorem belt_hom_matrix (i j) :
    (belt U X).hom.matrix i j = X.proj i j.2 := rfl

theorem belt_inv_matrix (i j) :
    (belt U X).inv.matrix i j = X.proj i.2 j := rfl

theorem over_belt {S : Subring R} (h : X.over S) : (belt U X).Over S :=
  ⟨fun _ _ => h .., fun _ _ => h ..⟩

theorem push_belt :
    (belt U X).push φ = belt ((Raw.baseChange φ).obj U) ((Raw.baseChange φ).obj X) := rfl

namespace Simple

variable (h : Simple U)
include h

theorem tightBelt (X : Raw R) : (belt U X).Tight where
  inv_hom := Hom.ext_matrix <| Matrix.ext fun i j => by
    let := h.unique.some
    change ∑ k : U.shape × X.shape, X.proj i k.2 * X.proj k.2 j = X.proj i j
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    exact congrArg (· i j) X.proj_idem
  hom_inv := Hom.ext_matrix <| Matrix.ext fun i j => by
    change (X.proj * X.proj) i.2 j.2 = U.proj i.1 j.1 * X.proj i.2 j.2
    rw [h.one,one_mul,X.proj_idem]

def labelBelt (X : Raw R) : (belt U X).Label where
  tight := h.tightBelt X
  e := letI := h.unique.some; (Equiv.prodComm ..).trans (Equiv.prodUnique X.shape U.shape)
  hom _ _ := rfl
  inv _ _ := rfl

@[reassoc]
theorem hom_belt_naturality (f : X ⟶ Y) :
    (belt U X).hom ≫ f = grid (𝟙 U) f ≫ (belt U Y).hom := by
  apply Hom.ext_matrix
  refine Matrix.ext fun i j => ?_
  let := h.unique.some
  change (f.matrix * X.proj) i j.2 = ∑ k : U.shape × Y.shape,
    Y.proj i k.2 * (U.proj k.1 j.1 * f.matrix k.2 j.2)
  rw [Fintype.sum_prod_type, Hom.right_matrix]
  simp only [Fintype.sum_unique, h.one, one_mul]
  exact congrArg (· i j.2) f.left_matrix.symm

@[reassoc]
theorem inv_belt_naturality (f : X ⟶ Y) :
    f ≫ (belt U Y).inv = (belt U X).inv ≫ grid (𝟙 U) f := by
  apply Hom.ext_matrix
  refine Matrix.ext fun i j => ?_
  let := h.unique.some
  change (Y.proj * f.matrix) i.2 j = ∑ k : U.shape × X.shape,
    U.proj i.1 k.1 * f.matrix i.2 k.2 * X.proj k.2 j
  rw [Fintype.sum_prod_type, Hom.left_matrix]
  simp only [Fintype.sum_unique, h.one, one_mul]
  exact congrArg (· i.2 j) f.right_matrix.symm

theorem belt_map (f : X ⟶ Y) :
    (belt U X).map (belt U Y) (𝟙 U) f = f := by
  rw [map, ← h.hom_belt_naturality, (h.tightBelt X).inv_hom_assoc]

end Simple

lemma Simple.same (h : Simple U) : belt U U = waist U U :=
  (h.tightBelt U).ext (h.tight U) <|
    Hom.ext_matrix <| Matrix.ext fun i j =>
      (h.one i j.2).trans (h.one i j.1).symm

variable {Z : Raw R} (K : Knot X Y Z)

/-- Insert a scalar into the left leg. -/
def plug (i : U ⟶ X) : Y ⟶ Z :=
  (belt U Y).map K i (𝟙 Y)

lemma push_plug (i : U ⟶ X) :
    (Raw.baseChange φ).map (K.plug i) =
      (K.push φ).plug ((Raw.baseChange φ).map i) := by
  rw [plug,push_map,CategoryTheory.Functor.map_id,push_belt]
  rfl

/-- Extract a scalar from the left leg. -/
def drain (r : X ⟶ U) : Z ⟶ Y :=
  K.map (belt U Y) r (𝟙 Y)

lemma push_drain (r : X ⟶ U) :
    (Raw.baseChange φ).map (K.drain r) =
      (K.push φ).drain ((Raw.baseChange φ).map r) := by
  rw [drain,push_map,CategoryTheory.Functor.map_id,push_belt]
  rfl

variable {K} {S T D : Subring R}

lemma Over.plug (h : K.Over D) (hy : Y.over D) {i : U ⟶ X} (hi : i.over D) :
    (K.plug i).over D :=
  (over_belt hy).map h hi hy.id

lemma Over.drain (h : K.Over D) (hy : Y.over D) {r : X ⟶ U} (hr : r.over D) :
    (K.drain r).over D :=
  h.map (over_belt hy) hr hy.id

variable (h : Simple U) (c : Cross S T D)
include h c

namespace Tight

lemma plug_drain (b : K.Tight) (hy : Y.over T)
    {i : U ⟶ X} {r : X ⟶ U} (hi : i.over S) (e : i ≫ r = 𝟙 _) :
    K.plug i ≫ K.drain r = 𝟙 _ := by
  rw [plug,drain,b.map_comp' _ _ c hy hi hy.id,e,Category.id_comp,
    (h.tightBelt Y).map_id]
end Tight

variable (hx : X.over S) (hy : Y.over T)

include hy in
lemma Simple.col_plug {i : U ⟶ X} (hi : i.over S) {a : U ⟶ Y} (ha : a.over T) :
    a ≫ K.plug i = i ≫ (waist X U).map K (𝟙 _) a := by
  nth_rw 1 [← h.belt_map a]
  nth_rw 2 [← h.waist_map i]
  rw [plug,
    (h.tightBelt _).map_comp _ _ c (h.over S) (h.over S).id hy.id,
    (h.tight _).map_comp' _ _ c (h.over T) hi ha,
    h.same,Category.id_comp,Category.comp_id,Category.comp_id,Category.id_comp]

include hx hy in
lemma Tight.col_drain (b : K.Tight) {r : X ⟶ U} (hr : r.over S)
    {a : U ⟶ Y} (ha : a.over T) :
    (waist X U).map K (𝟙 _) a ≫ K.drain r = r ≫ a := by
  nth_rw 2 [← h.belt_map a]
  nth_rw 2 [← h.waist_map r]
  rw [drain,b.map_comp _ _ c hx hx.id hy.id,h.same,
    (h.tight U).map_comp _ _ c (h.over S) hr ha,
    Category.id_comp,Category.comp_id,Category.comp_id,Category.id_comp]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot
