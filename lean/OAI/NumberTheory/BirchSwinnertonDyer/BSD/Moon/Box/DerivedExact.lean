module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ExactDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ConeLES

/-!
# Existence of weak triangles and one-sided tests of exactness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory CategoryTheory.Limits

variable {X : Land} {A B C : Box X} {i j k : ℤ} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A}

/--
Any homogeneous arrow occurs in a periodic LES, with degrees of the
other two arrows prescribed subject to the total-degree constraint.
-/
theorem Deg.exists_les (df : Deg i f) (j k : ℤ) (e : i+j+k = 1) :
    ∃ (C : Box X) (g : B ⟶ C) (h : C ⟶ A), Deg j g ∧ Deg k h ∧ LES f g h := by
  exact RawCone.exists_les df j k e

theorem Deg.triangle (df : Deg 0 f) :
    ∃ (C : Box X) (g : B ⟶ C) (h : C ⟶ A), Triangle f g h := by
  obtain ⟨C,g,h,dg,dh,s⟩ := df.exists_les 0 1 rfl
  exact ⟨C,g,h,s,df,dg,dh⟩

theorem Deg.triangle_middle (dg : Deg 0 g) :
    ∃ (A : Box X) (f : A ⟶ B) (h : C ⟶ A), Triangle f g h := by
  obtain ⟨A,h,f,dh,df,s⟩ := dg.exists_les 1 0 rfl
  exact ⟨A,f,h,s.rotate.rotate,df,dg,dh⟩

theorem Deg.triangle_right (dh : Deg 1 h) :
    ∃ (B : Box X) (f : A ⟶ B) (g : B ⟶ C), Triangle f g h := by
  obtain ⟨B,f,g,df,dg,s⟩ := dh.exists_les 0 0 rfl
  exact ⟨B,f,g,s.rotate,df,dg,dh⟩

/-- With `g` homogeneous, testing by mapping in suffices. -/
theorem Exact.of_post (dg : Deg j g)
    (p : ∀ T, Function.Exact (Box.post (A:=T) f) (Box.post g)) : Exact f g := by
  refine ⟨p, pre_exact_iff.mpr ?_⟩
  obtain ⟨_,_,f',_,_,s⟩ := dg.exists_les (1-j) 0 (by omega)
  obtain ⟨z,l⟩ := post_exact_iff.mp p
  obtain ⟨u,hu⟩ := l f' s.left.zero
  refine ⟨z, ?_⟩
  intro T t h
  exact s.left.desc t (by rw [← hu, Category.assoc, h, comp_zero])

/-- With `f` homogeneous, testing by mapping out suffices. -/
theorem Exact.of_pre (df : Deg i f)
    (p : ∀ T, Function.Exact (Box.pre (C:=T) g) (Box.pre f)) : Exact f g := by
  refine ⟨post_exact_iff.mpr ?_, p⟩
  obtain ⟨_,g',_,_,_,s⟩ := df.exists_les 0 (1-i) (by omega)
  obtain ⟨z,l⟩ := pre_exact_iff.mp p
  obtain ⟨u,hu⟩ := l g' s.middle.zero
  refine ⟨z, ?_⟩
  intro T t h
  exact s.middle.lift t (by rw [← hu, ← Category.assoc, h, zero_comp])

theorem Exact.of_lift (dg : Deg j g) (z : f ≫ g = 0)
    (l : ∀ {T} (t : T ⟶ B), t ≫ g = 0 → ∃ s, s ≫ f = t) : Exact f g :=
  Exact.of_post dg (post_exact_iff.mpr ⟨z,@l⟩)

theorem Exact.of_desc (df : Deg i f) (z : f ≫ g = 0)
    (l : ∀ {T} (t : B ⟶ T), f ≫ t = 0 → ∃ s, g ≫ s = t) : Exact f g :=
  Exact.of_pre df (pre_exact_iff.mpr ⟨z,@l⟩)

theorem Exact.of_lift_deg (df : Deg i f) (dg : Deg j g) (z : f ≫ g = 0)
    (l : ∀ {T} {t : T ⟶ B} {k}, Deg k t → t ≫ g = 0 → ∃ s, s ≫ f = t) :
    Exact f g :=
  Exact.of_post dg fun T => DG.exact_of_deg (f:=df.post T) (g:=dg.post T) (by simp [z])
    (fun _ _ dt => l dt)

theorem Exact.of_desc_deg (df : Deg i f) (dg : Deg j g) (z : f ≫ g = 0)
    (l : ∀ {T} {t : B ⟶ T} {k}, Deg k t → f ≫ t = 0 → ∃ s, g ≫ s = t) :
    Exact f g :=
  Exact.of_pre df fun T => DG.exact_of_deg (f:=dg.pre T) (g:=df.pre T)
    (by intro; rw [Deg.pre_apply, Deg.pre_apply, ← Category.assoc, z, zero_comp])
    (fun _ _ dt => l dt)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
