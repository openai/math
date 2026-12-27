module

public import Mathlib.CategoryTheory.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesUniversal

/-!
# Universal square test

Vanishing induced on the first two cohomologies of a square after every additive evaluation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open CategoryTheory Limits SharedCat


universe v

variable {C : Type*} [Category.{v} C] [Preadditive C]
  {s t : Square C}

structure Test (f : s ⟶ t) : Prop where
  kill (F : C ⥤ AddCommGrpCat.{v}) [F.Additive]
    (x : F.obj s.X₁) : F.map s.f₁₂ x = 0 → F.map s.f₁₃ x = 0 → F.map f.τ₁ x = 0
  lift (F : C ⥤ AddCommGrpCat.{v}) [F.Additive]
    (x : F.obj s.X₂) (y : F.obj s.X₃) :
    F.map s.f₂₄ x = F.map s.f₃₄ y →
    ∃ z, F.map t.f₁₂ z = F.map f.τ₂ x ∧ F.map t.f₁₃ z = F.map f.τ₃ y

namespace Test

variable {f : s ⟶ t}
  {D : Type*} [Category.{v} D] [Preadditive D]

lemma map (h : Test f) (F : C ⥤ D) [F.Additive] :
    Test (F.mapSquare.map f) where
  kill G _ := h.kill (F ⋙ G)
  lift G _ := h.lift (F ⋙ G)

lemma pre (h : Test f) {u : Square C} (g : u ⟶ s) :
    Test (g ≫ f) where
  kill F _ x p q := by
    simp
    apply h.kill
    · rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← g.comm₁₂, F.map_comp,
        ConcreteCategory.comp_apply]; simp [p]
    · rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← g.comm₁₃, F.map_comp,
        ConcreteCategory.comp_apply]; simp [q]
  lift F _ x y w := by
    simp
    apply h.lift
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← F.map_comp, ← F.map_comp, ← g.comm₂₄, ← g.comm₃₄]
    simp only [F.map_comp,ConcreteCategory.comp_apply,w]

lemma post (h : Test f) {u : Square C} (g : t ⟶ u) :
    Test (f ≫ g) where
  kill F _ x p q := by simp [h.kill F x p q]
  lift F _ x y w := by
    obtain ⟨z,i,j⟩ := h.lift F x y w
    refine ⟨F.map g.τ₁ z, ?_, ?_⟩
    · rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← g.comm₁₂]
      rw [F.map_comp,ConcreteCategory.comp_apply,i]; simp
    · rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← g.comm₁₃]
      rw [F.map_comp,ConcreteCategory.comp_apply,j]; simp

lemma factor (h : Test f) {X Y : C} (d : X ⟶ Y) (x : X ⟶ s.X₁)
    (p : ∃ i, d ≫ i = x ≫ s.f₁₂) (q : ∃ j, d ≫ j = x ≫ s.f₁₃) :
    ∃ b, d ≫ b = x ≫ f.τ₁ := by
  rw [← Probe.zero_iff, ← Probe.map_π]
  exact h.kill _ _ (by rw [Probe.map_π, Probe.zero_iff]; exact p)
    (by rw [Probe.map_π, Probe.zero_iff]; exact q)

lemma cover (h : Test f) {X Y : C} (d : X ⟶ Y) (x : X ⟶ s.X₂) (y : X ⟶ s.X₃)
    (p : ∃ u, d ≫ u = x ≫ s.f₂₄ - y ≫ s.f₃₄) :
    ∃ z i j, d ≫ i = x ≫ f.τ₂ - z ≫ t.f₁₂ ∧ d ≫ j = y ≫ f.τ₃ - z ≫ t.f₁₃ := by
  obtain ⟨z,l,m⟩ := h.lift _ (Probe.π d x) (Probe.π d y)
    (by rw [Probe.map_π,Probe.map_π, ← sub_eq_zero, ← map_sub, Probe.zero_iff]; exact p)
  obtain ⟨z,rfl⟩ := Probe.surjective d z
  rw [Probe.map_π,Probe.map_π] at l m
  refine ⟨z,?_⟩
  simp [exists_and_left, ← Probe.zero_iff,l,m]

set_option backward.isDefEq.respectTransparency false in
lemma reflect [HasBinaryBiproducts C]
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive]
    (h : Test (F.mapSquare.map f)) :
    Test f where
  kill G _ x p q := by
    let d := biprod.lift s.f₁₂ s.f₁₃
    obtain ⟨b,hb⟩ := h.factor (F.map d) (𝟙 _)
      ⟨F.map biprod.fst, by rw [← F.map_comp, biprod.lift_fst, Category.id_comp]; rfl⟩
      ⟨F.map biprod.snd, by rw [← F.map_comp, biprod.lift_snd, Category.id_comp]; rfl⟩
    obtain ⟨b,rfl⟩ := F.map_surjective b
    rw [Category.id_comp] at hb
    have e : f.τ₁ = d ≫ b := F.map_injective (by rw [F.map_comp,hb]; rfl)
    rw [e, G.map_comp, ConcreteCategory.comp_apply]
    simp [d,biprod.lift_eq,p,q]
  lift G _ x y w := by
    let d : s.X₂ ⊞ s.X₃ ⟶ s.X₄ := biprod.fst ≫ s.f₂₄ - biprod.snd ≫ s.f₃₄
    obtain ⟨z,i,j,l,m⟩ := h.cover (F.map d) (F.map biprod.fst) (F.map biprod.snd)
      ⟨𝟙 _, by rw [Category.comp_id]; unfold d; rw [F.map_sub,F.map_comp,F.map_comp]; rfl⟩
    obtain ⟨z,rfl⟩ := F.map_surjective z
    obtain ⟨i,rfl⟩ := F.map_surjective i
    obtain ⟨j,rfl⟩ := F.map_surjective j
    have l' : d ≫ i = biprod.fst ≫ f.τ₂ - z ≫ t.f₁₂ :=
      F.map_injective (by rw [F.map_comp,l,F.map_sub,F.map_comp,F.map_comp]; rfl)
    have m' : d ≫ j = biprod.snd ≫ f.τ₃ - z ≫ t.f₁₃ :=
      F.map_injective (by rw [F.map_comp,m,F.map_sub,F.map_comp,F.map_comp]; rfl)
    let a : G.obj (s.X₂ ⊞ s.X₃) := G.map biprod.inl x + G.map biprod.inr y
    have lft : G.map biprod.fst a = x := by
      unfold a; rw [map_add, ← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
        ← G.map_comp, ← G.map_comp]; simp
    have rgt : G.map biprod.snd a = y := by
      unfold a; rw [map_add, ← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
        ← G.map_comp, ← G.map_comp]; simp
    have : G.map d a = 0 := by simp [d,lft,rgt,w]
    refine ⟨G.map z a, ?_, ?_⟩
    · symm
      rw [← sub_eq_zero]; symm
      simpa [this,lft] using congrArg (fun u => G.map u a) l'
    · symm
      rw [← sub_eq_zero]; symm
      simpa [this,rgt] using congrArg (fun u => G.map u a) m'

end Test

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer
