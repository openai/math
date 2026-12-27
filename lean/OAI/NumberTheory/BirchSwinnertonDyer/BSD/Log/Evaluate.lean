module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver

/-! Canonical evaluation of raw matrices over endomorphisms. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.Log

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
  [IsIdempotentComplete C]

namespace Raw

@[instance_reducible]
def evaluate (X : C) : Raw (End X) ⥤ C :=
  realize (RingHom.id _)

variable {X : C} {A B : Raw (End X)}

abbrev evaluateFrame (A : Raw (End X)) := frame (RingHom.id _) A

instance : (evaluate X).Additive := inferInstanceAs (realize _).Additive
instance : (evaluate X).Faithful := Frame.faithful _ (fun _ _ h => h)
instance : (evaluate X).Full := Frame.full _ ⟨fun _ _ h => h, fun x => ⟨x,rfl⟩⟩

@[reassoc] theorem evaluate_entry (f : A ⟶ B) (i j) :
    (evaluateFrame A).incl i ≫ (evaluate X).map f ≫ (evaluateFrame B).proj j = f.matrix j i :=
  Frame.incl_map_proj ..

end Raw

namespace RawOver
variable {X : C} (S : Subring (End X))

@[instance_reducible]
def evaluate : RawOver S ⥤ C := forget S ⋙ Raw.evaluate X

instance : (evaluate S).Additive := by unfold evaluate; infer_instance
instance : (evaluate S).Faithful := by unfold evaluate; infer_instance

variable {S} {A B : RawOver S}

abbrev evaluateFrame (A : RawOver S) := Raw.evaluateFrame A.raw

@[reassoc] theorem evaluate_entry (f : A ⟶ B) (i j) :
    (evaluateFrame A).incl i ≫ (evaluate S).map f ≫ (evaluateFrame B).proj j = f.raw.matrix j i :=
  Raw.evaluate_entry ..

theorem mem_range_evaluate_iff (f : (evaluate S).obj A ⟶ (evaluate S).obj B) :
    f ∈ Set.range ((evaluate S).map (X := A) (Y := B)) ↔
      ∀ i j, ((evaluateFrame A).incl i ≫ f ≫ (evaluateFrame B).proj j : End X) ∈ S := by
  constructor
  · rintro ⟨g,rfl⟩ i j
    rw [evaluate_entry]; exact g.raw_over _ _
  · intro h
    obtain ⟨g,e⟩ := (Raw.evaluate X).map_surjective (X := A.raw) (Y := B.raw) f
    exact ⟨liftHom g (fun j i => by rw [← Raw.evaluate_entry, e]; exact h i j),e⟩

/-- Inverse closure for matrices in corners. -/
def InverseClosed {R : Type*} [Ring R] (S : Subring R) : Prop :=
  ∀ {m n : Type} [Fintype m] [Fintype n] (f : Matrix m n R) (g : Matrix n m R),
    f*g*f = f → g*f*g = g →
    (∀ i j, f i j ∈ S) → (∀ i j, (f*g) i j ∈ S) → (∀ i j, (g*f) i j ∈ S) →
    ∀ i j, g i j ∈ S

theorem reflects_forget {R : Type*} [Ring R] {S : Subring R} (h : InverseClosed S) :
    (forget S).ReflectsIsomorphisms where
  reflects {A B} f hf := by
    let : IsIso f.raw := hf
    let g := inv f.raw
    have e : f.raw ≫ g = 𝟙 _ := IsIso.hom_inv_id _
    have e' : g ≫ f.raw = 𝟙 _ := IsIso.inv_hom_id _
    have l : g.matrix * f.raw.matrix = A.raw.proj := congrArg Proj.Hom.matrix e
    have r : f.raw.matrix * g.matrix = B.raw.proj := congrArg Proj.Hom.matrix e'
    exact ⟨liftHom g (h _ _ (by rw [r]; simp) (by rw [l]; simp) f.raw_over
      (by rw [r]; exact B.raw_over) (by rw [l]; exact A.raw_over)),
      Proj.Hom.raw_ext e, Proj.Hom.raw_ext e'⟩

theorem reflects_evaluate (h : InverseClosed S) : (evaluate S).ReflectsIsomorphisms := by
  have := reflects_forget h
  unfold evaluate
  infer_instance

end RawOver
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
