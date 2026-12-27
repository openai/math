module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press.Engine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.GaussDefs
public import Mathlib.CategoryTheory.Monoidal.Preadditive

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Press
open CategoryTheory SharedCat Gauss MonoidalCategory
open scoped Classical

/-!
# From a tensor functional to the pressure array-value abstraction
-/

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]
variable [MonoidalCategory C] [MonoidalPreadditive C]

namespace Adapter

open MonoidalPreadditive Function

variable {I J : Type}
variable {F G H : C}

theorem left (q : ℚ) (f : G ⟶ G) (g : H ⟶ H) :
    (q • f) ⊗ₘ g = q • (f ⊗ₘ g) :=
  map_rat_smul (AddMonoidHom.mk' (fun x : G ⟶ G => x ⊗ₘ g) (by intros; exact add_tensor ..)) q f

theorem right (q : ℚ) (f : G ⟶ G) (g : H ⟶ H) :
    f ⊗ₘ (q • g) = q • (f ⊗ₘ g) :=
  map_rat_smul (AddMonoidHom.mk' (fun x : H ⟶ H => f ⊗ₘ x) (tensor_add f)) q g

abbrev Tensor (F G : C) (I : Type) :=
  MultilinearMap ℚ (fun _ : I => (F ⟶ F)) (G ⟶ G)

def join (s : Tensor F G I) (t : Tensor F H J) : Tensor F (G ⊗ H) (I ⊕ J) := by
  have l (m : I ⊕ J → (F ⟶ F)) i x :
      update m (.inl i) x ∘ Sum.inr = m ∘ Sum.inr :=
    update_comp_eq_of_notMem_range _ _ (by rintro ⟨_, e⟩; cases e)
  have r (m : I ⊕ J → (F ⟶ F)) i x :
      update m (.inr i) x ∘ Sum.inl = m ∘ Sum.inl :=
    update_comp_eq_of_notMem_range _ _ (by rintro ⟨_, e⟩; cases e)
  refine MultilinearMap.mk'
    (fun a => s (a ∘ Sum.inl) ⊗ₘ t (a ∘ Sum.inr)) ?_ ?_
  all_goals
    rintro m (i|j) x y <;>
      simp only [
        update_comp_eq_of_injective _ Sum.inl_injective,
        update_comp_eq_of_injective _ Sum.inr_injective,
        l, r, MultilinearMap.map_update_add,
        MultilinearMap.map_update_smul, add_tensor, tensor_add, left, right]

theorem join_apply (s : Tensor F G I) (t : Tensor F H J) (a) :
    join s t a = s (a ∘ Sum.inl) ⊗ₘ t (a ∘ Sum.inr) := rfl

variable {d L : Type} [Fintype d] [Fintype L]
variable (ω : ArrayFun d C) (pos : L → Point d)

omit [MonoidalPreadditive C] in section

theorem len_mul (G H : C) :
    ω.size (𝟙 (G ⊗ H)) = ω.size (𝟙 G) * ω.size (𝟙 H) := by
  let P : Format (Point d) Unit := Format.leg 0 Unit
  simpa [ω.const] using ω.mul P P (fun _ => 𝟙 G) (fun _ => 𝟙 H)

theorem val_aux (P : Format (Point d) I) (X : I → (G ⟶ G)) (H : C) :
    ω.val P (fun i => X i ⊗ₘ 𝟙 H) = ω.val P X * ω.size (𝟙 H) := by
  let Q : Format (Point d) Unit := Format.leg 0 Unit
  rw [← ω.const Q, ← ω.mul]
  apply ω.reindex_of_eq (Equiv.prodPUnit _).symm _ (by intros; rfl)
  intro x i j
  rw [Format.prod_agrees]
  exact ⟨fun h => ⟨h, Q.refl x ()⟩, And.left⟩

theorem mul (A B : Grid L) (X : A.ix → (G ⟶ G)) (Y : B.ix → (H ⟶ H)) :
    ω.val ((A.pair B).fmt pos) (fun x => X (Grid.fst x) ⊗ₘ Y (Grid.snd x)) =
      ω.val (A.fmt pos) X * ω.val (B.fmt pos) Y := by
  rw [← ω.mul]
  exact ω.reindex_of_eq (Grid.zip A B) Grid.zip_agrees (by intros; rfl)

end

theorem external (h : 0 < ω.size (𝟙 G)) (A B : Grid L) (X : A.ix → (G ⟶ G)) (Y : B.ix → ℚ) :
    ω.val ((A.pair B).fmt pos) (fun x => Y (Grid.snd x) • X (Grid.fst x)) =
      ω.val (A.fmt pos) X * ω.p (B.fmt pos) Y := by
  apply mul_right_cancel₀ h.ne'
  rw [← val_aux, mul_assoc, ← ω.scalar, ← mul]
  simp only [left, right]

structure Source (F : C) (I : Type) where
  G : C
  t : Tensor F G I
  comp (a b) : t (fun i => a i ≫ b i) = t a ≫ t b
  one : t (fun _ => 𝟙 F) = 𝟙 G
  pos : 0 < ω.size (𝟙 G)

def unit (h : 0 < ω.size (𝟙 F)) : Source ω F Unit where
  G := F
  t := MultilinearMap.mk' (fun x => x ()) (by rintro _ ⟨⟩; simp) (by rintro _ ⟨⟩; simp)
  comp _ _ := rfl
  one := rfl
  pos := h

def combine (ω : ArrayFun d C) (s : Source ω F I) (t : Source ω F J) :
    Source ω F (I ⊕ J) where
  G := s.G ⊗ t.G
  t := join s.t t.t
  comp a b := by
    simp only [join_apply, tensorHom_comp_tensorHom, ← s.comp, ← t.comp]
    rfl
  one := by simp [join_apply, comp_def, s.one, t.one]
  pos := (len_mul ω _ _).symm ▸ mul_pos s.pos t.pos

omit [MonoidalPreadditive C] in section

theorem push (A B : Grid L) (f : ∀ l, A l → B l) (X : A.ix → (G ⟶ G)) :
    ω.val (B.fmt pos) (fun y => ∑ x, if Grid.map f x = y then X x else 0) ≤
      ω.val (A.fmt pos) X := by
  apply ω.restrict
  have h : ((B.fmt pos).prod (A.fmt pos)).Sep
      (fun p => if Grid.map f p.2 = p.1 then 1 else 0) :=
    Format.Sep.eq_test (G := B.fmt pos) _ _ (fun h => Grid.map_morph f h.2) (fun h => h.1)
  simpa using Gets.of_sep X h

theorem scale (A : Grid L) (l) (w : A l → ℚ) (X : A.ix → (G ⟶ G)) :
    ω.val (A.fmt pos) (fun x => w (x l) • X x) ≤ ω.val (A.fmt pos) X := by
  apply ω.restrict
  have h : ((A.fmt pos).prod (A.fmt pos)).Sep
      (fun p => w (p.1 l) * if p.1 = p.2 then 1 else 0) :=
    .mul (.mono (x := pos l) (fun h => congrArg w (Format.pi_agrees.mp h.1 _ rfl)))
      (Format.Sep.eq_test (G := A.fmt pos) _ _ (fun h => h.1) (fun h => h.2))
  simpa using Gets.of_sep X h

theorem post (A : Grid L) (l) (he : pos l = 0) (w : A l → (G ⟶ G)) (X : A.ix → (G ⟶ G)) :
    ω.val (A.fmt pos) (fun x => X x ≫ w (x l)) ≤ ω.val (A.fmt pos) X := by
  apply ω.restrict
  simpa using (Gets.morph_arrow (F := A.fmt pos) (G := A.fmt pos) X id (fun h => h)
    (fun _ => 𝟙 _) (fun x => w (x l)) (fun _ => rfl)
    (fun h => congrArg w (Format.pi_agrees.mp h _ he)))

theorem pre (A : Grid L) (l) (he : pos l = e) (w : A l → (G ⟶ G)) (X : A.ix → (G ⟶ G)) :
    ω.val (A.fmt pos) (fun x => w (x l) ≫ X x) ≤ ω.val (A.fmt pos) X := by
  apply ω.restrict
  simpa using (Gets.morph_arrow (F := A.fmt pos) (G := A.fmt pos) X id (fun h => h)
    (fun x => w (x l)) (fun _ => 𝟙 _)
    (fun h => congrArg w (Format.pi_agrees.mp h _ he)) (fun _ => rfl))

end

def K : ℝ := (ω.add (Finset.univ.image pos)).choose

def power (s : Source ω F I) : Power (End F) pos ω.p (K ω pos) I where
  G := End s.G
  π := s.t
  π_mul a b := s.comp b a
  π_one := s.one
  val A X := ω.val (A.fmt pos) X / ω.size (𝟙 s.G)
  zero A := by erw [ω.zero, zero_div]
  nonneg A X := div_nonneg (ω.nonneg _ _) s.pos.le
  add A X Y := by
    rw [max_div_div_right s.pos.le, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ s.pos.le
    exact (ω.add _).choose_spec.2 _ (Format.pi_on (by simp)) X Y
  pull A B f X := div_le_div_of_nonneg_right (ω.morph_le X _ (Grid.map_morph f)) s.pos.le
  push A B f X := div_le_div_of_nonneg_right (push ω pos A B f X) s.pos.le
  left A l he w X := div_le_div_of_nonneg_right (post ω pos A l he w X) s.pos.le
  right A l he w X := div_le_div_of_nonneg_right (pre ω pos A l he w X) s.pos.le
  smul A l w X := div_le_div_of_nonneg_right (scale ω pos A l w X) s.pos.le
  scalar A Y := by
    apply (div_eq_iff s.pos.ne').mpr
    exact ω.scalar _ _ _
  external A B X Y := by
    rw [div_mul_eq_mul_div]
    exact congrArg (· / _) (external ω pos s.pos A B X Y)

/-- Genuine tensor powers, any parenthesization. -/
inductive Genuine (h : 0 < ω.size (𝟙 F)) : ∀ {I : Type}, Source ω F I → Prop where
| unit : Genuine h (unit ω h)
| combine {I J : Type} {s : Source ω F I} {t : Source ω F J} :
  Genuine h s → Genuine h t → Genuine h (combine ω s t)

def engine (h : 0 < ω.size (𝟙 F)) : Engine (End F) pos where
  p := ω.p
  geom := ω.climate
  K := K ω pos
  one_le := (ω.add _).choose_spec.1
  ok v := ∃ s, Genuine ω h s ∧ power ω pos s = v
  unit := ⟨_,_,.unit,rfl⟩
  concat := by
    rintro I J _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
    refine ⟨_, ⟨_,.combine hs ht,rfl⟩, ?_⟩
    intro A B X Y
    exact (congrArg₂ (· / ·)
      (mul ω pos A B (fun a => s.t (X a)) (fun b => t.t (Y b)))
      (len_mul ω s.G t.G)).trans (div_mul_div_comm ..).symm

end Adapter

public def ready {d : Type} [Fintype d] (ω : ArrayFun d C) {F : C}
    (h : 0 < ω.size (𝟙 F)) : Ready d (End F) :=
  ⟨fun pos => Adapter.engine ω pos h⟩

end Press
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
