module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Jet

/-!
# Finite jet action in a chart

Truncate a series to its first few coefficients. Postcomposition by a
series acts on these truncations via the jet functor. Using disk coordinates,
we obtain finite-jet functors on entire series.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ
open CategoryTheory Vol Jensen

variable {S : Probe} {X Y Z : Ban ℂ S}

/-- Postcomposition on jets, in terms of truncation. -/
lemma jCut_comp (n : ℕ) (f : Series X Y) (g : Series Y Z) :
    jCut n (f ≫ g) = jCut n f ≫ (jet n).map g := by
  apply Ban.pi_ext; intro i
  have e : ∀ v : Formal (Ban ℂ S), ∀ (h : Formal.of X ⟶ v) (j : Fin n),
      toe h j ⟨0, Fin.pos i⟩ = h j := by simp [toe, Fin.le_def]
  rw [jCut_π, ← e _ (f ≫ g) i, toe_comp, Category.assoc, jet_π]
  simp only [e, Preadditive.comp_sum, jCut_π_assoc]

/-- Universal polynomial form. -/
lemma jet_eq (n : ℕ) (f : Series X Y) :
    (jet n).map f = jCut n (basePoly n X ≫ f) := by
  rw [jCut_comp, jCut_basePoly, Category.id_comp]

variable [S.Saturated] {A B C : Entire (Ban ℂ S)}

/-- Action on jets in the coordinates of `P`. -/
def jAt (P : Idx) (n : ℕ) (f : A ⟶ B) : JetObj n A.base ⟶ JetObj n B.base :=
  (jet n).map (expansion P f)

lemma jAt_id (P : Idx) (n : ℕ) (A : Entire (Ban ℂ S)) :
    jAt P n (𝟙 A) = 𝟙 _ := by
  rw [jAt, expansion_id]; exact (jet _).map_id _

lemma jAt_comp (P : Idx) (n : ℕ) (f : A ⟶ B) (g : B ⟶ C) :
    jAt P n (f ≫ g) = jAt P n f ≫ jAt P n g := by
  rw [jAt, expansion_comp, Functor.map_comp]; rfl

lemma jAt_add (P : Idx) (n : ℕ) (f g : A ⟶ B) :
    jAt P n (f + g) = jAt P n f + jAt P n g := by
  rw [jAt, expansion_add, Functor.map_add]; rfl

lemma jAt_const (P : Idx) (n : ℕ) {f : X ⟶ Y} (hf : Tame f) :
    jAt P n (Entire.const hf) = Ban.mapPi (fun _ => f) := by
  rw [jAt, expansion_const, jet_const]

lemma jAt_eq (P : Idx) (n : ℕ) (f : A ⟶ B) :
    jAt P n f = jCut n (basePoly n A.base ≫ expansion P f) :=
  jet_eq ..

/-- A finite-jet change of coordinates with common center respects
every order of vanishing, so acts naturally. For changes of center
there will instead be a truncation error. -/
@[reassoc]
lemma jAt_concentric {P Q : Idx} (hc : P.disk.c = Q.disk.c) (n : ℕ) (f : A ⟶ B) :
    jAt P n f ≫ jump P Q n n B.base = jump P Q n n A.base ≫ jAt Q n f := by
  rw [jAt_eq, ← jCut_recenter_concentric hc,
    recenter_comp _ _ (entire_basePoly _ _) (entire_expansion _ _),
    recenter_expansion, jCut_comp]
  rfl

@[reassoc] lemma ι_jAt_π (P : Idx) (f : A ⟶ B) {n : ℕ} (j i : Fin n) :
    Ban.ι _ j ≫ jAt P n f ≫ Ban.π _ i = toe (expansion P f) i j :=
  ι_jet_π _ _ _

@[reassoc] lemma ι_zero_jAt (P : Idx) (n : ℕ) (f : A ⟶ B) :
    Ban.ι _ 0 ≫ jAt P (n+1) f = jCut (n+1) (expansion P f) := by
  apply Ban.pi_ext; intro i
  simp [ι_jAt_π, toe]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ
