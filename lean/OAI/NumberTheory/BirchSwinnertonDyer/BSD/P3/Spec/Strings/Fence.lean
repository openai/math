module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Fence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Score.Derived

/-!
# Unfencing via fibers of products
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent Score Impact Replay

open _root_.HomologicalComplex HomologicalComplex Common Fence
open _root_.CochainComplex CochainComplex mappingFiber
attribute [local instance] Abelian.hasFiniteBiproducts

variable {R : Type} [CommRing R]

abbrev project (k : ℕ → Fence) (X : Sys R) (n : ℕ) :
    (box R k).obj X ⟶ X.obj (k n) :=
  piComplex.π _ _

abbrev pack (k : ℕ → Fence) (X : Sys R) (i : ℤ)
    {T : ModCat R} (x : ∀ n, T ⟶ (X.obj (k n)).X i) :
    T ⟶ ((box R k).obj X).X i :=
  ModuleCat.ofHom (LinearMap.pi (fun n => (x n).hom))

lemma packed (k : ℕ → Fence) (X : Sys R) (i : ℤ)
    {T : ModCat R} {u : T ⟶ ((box R k).obj X).X i} {x : ∀ n, T ⟶ (X.obj (k n)).X i}
    (h : ∀ n, u ≫ (project k X n).f i = x n) : u = pack k X i x :=
  ModuleCat.hom_ext (LinearMap.ext fun t => funext fun n => ConcreteCategory.congr_hom (h n) t)

variable (X : Sys R)

abbrev roll : Roll X (mappingFiber ((diff R).app X)) where
  v n := π _ ≫ project V X n
  e n i j h := snd _ i j h ≫ (project E X n).f j
  diff n i j h := by
    rw [← Category.assoc, d_snd _ i (i+1) j rfl h]
    rfl
  split i j h _ x y := by
    refine ⟨liftX _ i j h (pack V X i x) (pack E X j y), fun n => ⟨?_,?_⟩, fun z hz => ?_⟩
    · rw [comp_f, π_f, liftX_fst_assoc]; rfl
    · rw [liftX_snd_assoc]; rfl
    · refine mappingFiber.hom_ext _ j h ?_ ?_
      · rw [liftX_fst]
        exact packed V X i fun n => (hz n).1
      · rw [liftX_snd]
        exact packed E X j fun n => (hz n).2

variable {X}

lemma roll_natural {Y : Sys R} (f : X ⟶ Y) :
    (roll X).Natural (roll Y) f ((fold R).map f) := by
  constructor
  · intro n
    exact map_π_assoc _ _ _ _ ((diff R).naturality f) (project V Y n)
  · intro n i j h
    exact map_f_snd_assoc _ _ _ _ ((diff R).naturality f) i j h ((project E Y n).f j)

variable {J : Type 1} [LargeCategory J]

def rolled (X : Bi (J × Fence) (ModCat R)) : Unfence X ((unfence J R).obj X) where
  roll _ _ := roll _
  step _ {_ _} _ := roll_natural _
  diff _ _ _ := roll_natural _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings
