module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum

/-!
Formal faces and biproducts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw


open _root_.CategoryTheory CategoryTheory Limits Stars SharedCat

namespace Fold

variable {n m : Node} {live : Set ℝ}
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
variable {F : C ⥤ D} [F.Additive]

variable {X Y Z : n.Site live ⥤ C}
  (A : Fold F X) (B : Fold F Y) (E : Fold F Z)

def mapAdd {T : m.Site live ⥤ C} (B : Fold F T) (h : n ≤ m) :
    (X ⟶ (narrow h).obj T) →+ (A.faces ⟶ B.faces) where
  toFun := A.map B h
  map_zero' := A.map_zero _ _
  map_add' := A.map_add _ _

/-- Special case of `map` (no node change), for rewriting. -/
abbrev go (f : X ⟶ Y) : A.faces ⟶ B.faces := A.map B le_rfl f

omit [Preadditive C] [F.Additive] in
@[reassoc] lemma go_proj (f : X ⟶ Y) (s a) (h : s ⊆ a.val.face) :
    (A.go B f).app s ≫ B.proj a h = A.proj a h ≫ F.map (f.app a) :=
  A.map_proj B le_rfl f s a h

omit [Preadditive C] [F.Additive] in
lemma go_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    A.go E (f ≫ g) = A.go B f ≫ B.go E g :=
  A.map_comp B E le_rfl le_rfl f g

omit [Preadditive C] [F.Additive] in
lemma go_id : A.go A (𝟙 X) = 𝟙 _ := A.map_id

lemma go_zero : A.go B 0 = 0 := A.map_zero _ _

lemma go_add (f g : X ⟶ Y) : A.go B (f+g) = A.go B f + A.go B g := A.map_add ..

lemma go_neg (f : X ⟶ Y) : A.go B (-f) = - A.go B f :=
  map_neg (A.mapAdd B le_rfl) f

variable {I : Type*}

lemma go_sum (s : Finset I) (f : I → (X ⟶ Y)) :
    A.go B (∑ i ∈ s, f i) = ∑ i ∈ s, A.go B (f i) :=
  map_sum (A.mapAdd B le_rfl) f s

section

variable {W : I → n.Site live ⥤ C} (T : ∀ i, Fold F (W i)) (p : Parts W X)

def parts : Parts (fun i => (T i).faces) A.faces where
  ι i := (T i).go A (p.ι i)
  π i := A.go (T i) (p.π i)
  ι_π i := by rw [← go_comp, p.ι_π, go_id]
  ι_π_ne h := by rw [← go_comp, p.ι_π_ne h, go_zero]
  sum_id := ⟨p.support, by simp only [← go_comp, ← go_sum, p.total_support, go_id]⟩

lemma go_lift (f : ∀ i, Y ⟶ W i) :
    B.go A (p.lift f) = (A.parts T p).lift (fun i => B.go (T i) (f i)) := by
  refine (A.parts T p).π_ext fun i => ?_
  rw [Parts.lift_π]
  change _ ≫ A.go (T i) (p.π i) = _
  rw [← go_comp, p.lift_π]

lemma go_desc (f : ∀ i, W i ⟶ Y) :
    A.go B (p.desc f) = (A.parts T p).desc (fun i => (T i).go B (f i)) := by
  refine (A.parts T p).ι_ext fun i => ?_
  rw [Parts.ι_desc]
  change (T i).go A (p.ι i) ≫ _ = _
  rw [← go_comp, p.ι_desc]

end

variable (p : BinSum X Y) (T : Fold F p.pt)

abbrev binary : BinSum A.faces B.faces where
  pt := T.faces
  fst := T.go A p.fst
  snd := T.go B p.snd
  inl := A.go T p.inl
  inr := B.go T p.inr
  inl_fst := by rw [← go_comp, p.inl_fst, go_id]
  inl_snd := by rw [← go_comp, p.inl_snd, go_zero]
  inr_fst := by rw [← go_comp, p.inr_fst, go_zero]
  inr_snd := by rw [← go_comp, p.inr_snd, go_id]
  total := by
    change T.go A p.fst ≫ A.go T p.inl + T.go B p.snd ≫ B.go T p.inr = _
    rw [← go_comp, ← go_comp, ← go_add, p.total, go_id]

lemma go_binaryLift (f : Z ⟶ X) (g : Z ⟶ Y) :
    E.go T (p.lift f g) = (A.binary B p T).lift (E.go A f) (E.go B g) := by
  rw [BinSum.lift, go_add, go_comp _ A, go_comp _ B]; rfl

lemma go_binaryDesc (f : X ⟶ Z) (g : Y ⟶ Z) :
    T.go E (p.desc f g) = (A.binary B p T).desc (A.go E f) (B.go E g) := by
  rw [BinSum.desc, go_add, go_comp _ A, go_comp _ B]; rfl

end Fold

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
