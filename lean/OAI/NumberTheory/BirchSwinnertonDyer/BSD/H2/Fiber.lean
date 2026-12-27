module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Rig

/-!
# Grade fibers in an array rig
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory Limits

namespace BSD.H2

def gradeSetoid (G : Rig) : Setoid G := ⟨Gd, G.equiv'⟩

/-- Grades form a monoid under tensor product. -/
def Grade (G : Rig) : Type := Quotient (gradeSetoid G)

variable {G : Rig} {A B : G}

def deg (A : G) : Grade G := Quotient.mk (gradeSetoid G) A

lemma deg_surjective : Function.Surjective (deg (G := G)) := Quotient.mk_surjective

lemma deg_eq : deg A = deg B ↔ Gd A B := Quotient.eq

lemma deg_iso (e : A ≅ B) : deg A = deg B := deg_eq.mpr (gd_iso e)

instance : One (Grade G) := ⟨deg (𝟙_ G.Ob)⟩

instance : Mul (Grade G) where
  mul g g' := Quotient.liftOn₂ g g' (fun A B => deg (A ⊗ B)) (fun _ _ _ _ h k => deg_eq.mpr (Gd.tensor h k))

@[simp] lemma deg_unit (G : Rig) : deg (𝟙_ G.Ob) = 1 := rfl

@[simp] lemma deg_tensor (A B : G) : deg (A ⊗ B) = deg A * deg B := rfl

instance : CommMonoid (Grade G) where
  one_mul g := by
    obtain ⟨A, rfl⟩ := deg_surjective g
    exact deg_iso (λ_ A)
  mul_one g := by
    obtain ⟨A, rfl⟩ := deg_surjective g
    exact deg_iso (ρ_ A)
  mul_assoc g h i := by
    obtain ⟨A, rfl⟩ := deg_surjective g
    obtain ⟨B, rfl⟩ := deg_surjective h
    obtain ⟨C, rfl⟩ := deg_surjective i
    exact deg_iso (α_ A B C)
  mul_comm g h := by
    obtain ⟨A, rfl⟩ := deg_surjective g
    obtain ⟨B, rfl⟩ := deg_surjective h
    exact deg_iso (β_ A B)

def hasGrade (g : Grade G) : ObjectProperty G :=
  fun A => deg A = g

/-- Array category of a single grade. -/
abbrev Fiber (g : Grade G) := (hasGrade g).FullSubcategory

namespace Fiber

abbrev ι (g : Grade G) : Fiber g ⥤ G := (hasGrade g).ι

variable {g : Grade G}

lemma deg_obj (X : Fiber g) : deg X.obj = g := X.property

lemma gd (X Y : Fiber g) : Gd X.obj Y.obj := deg_eq.mp ((deg_obj X).trans (deg_obj Y).symm)

abbrev of (A : G) : Fiber (deg A) := ⟨A, rfl⟩

instance (g : Grade G) : Nonempty (Fiber g) := by
  obtain ⟨A, rfl⟩ := deg_surjective g
  exact ⟨of A⟩

def liftFrame {X Y Z : Fiber g} (s : SumFrame X.obj Y.obj Z.obj) : SumFrame X Y Z where
  fst := ⟨s.fst⟩
  snd := ⟨s.snd⟩
  inl := ⟨s.inl⟩
  inr := ⟨s.inr⟩
  inl_fst := (ι _).map_injective s.inl_fst
  inl_snd := (ι _).map_injective s.inl_snd
  inr_fst := (ι _).map_injective s.inr_fst
  inr_snd := (ι _).map_injective s.inr_snd
  total := (ι _).map_injective s.total

lemma liftFrame_image {X Y Z : Fiber g} (s : SumFrame X.obj Y.obj Z.obj) :
    (liftFrame (X := X) (Y := Y) (Z := Z) s).image (ι _) = s := rfl

lemma frame (X Y : Fiber g) : ∃ Z, Nonempty (SumFrame X Y Z) := by
  obtain ⟨A, ⟨s⟩⟩ := (gd X Y).sum
  exact ⟨⟨A, (deg_eq.mpr s.gd₁.symm).trans (deg_obj X)⟩, ⟨liftFrame s⟩⟩

instance (g : Grade G) : HasBinaryBiproducts (Fiber g) := by
  constructor
  intro X Y
  obtain ⟨_, ⟨s⟩⟩ := frame X Y
  exact s.bin.hasBinaryBiproduct

end Fiber
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
