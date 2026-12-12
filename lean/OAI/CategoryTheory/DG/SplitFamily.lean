import OAI.CategoryTheory.DG.ActiveFactorization
import OAI.CategoryTheory.DG.SubsetProbe
import OAI.CategoryTheory.DG.SupportedMap

/-!
Families of generalized elements indexed by arrows respect active composition, splitting and units.
-/

/-! Fix a `SplitDiagram` X on J valued in a symmetric monoidal C. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option genInjectivity false

open _root_.CategoryTheory MonoidalCategory

universe u v u' v' w

variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Thread out of a. Generalized element for each arrow. -/
structure SplitFamily (X : SplitDiagram J C) (F : LaxLabels.{w} C) (a : J) where
  get {x : J} (f : a ⟶ x) : F.obj (X.obj x)
  natural {x y : J} (f : a ⟶ x) {i : x ⟶ y} (k : Active i) :
    F.map (X.map k) (get f) = get (f ≫ i)
  cut {x y z : J} (f : a ⟶ x) {i : x ⟶ y} {j : x ⟶ z} (k : Complementary i j) :
    F.map (X.fork k) (get f) = F.pair (get (f ≫ i)) (get (f ≫ j))

  unit {x : J} (f : a ⟶ x) (k : IsEmpty (Slot x)) :
    F.map (X.unit k).hom (get f) = F.unit

namespace SplitFamily

set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Finite I] (P : SubsetProbe I J)
variable (X : SplitDiagram J C) (F : LaxLabels.{w} C) (b : F.Input (P.subsetDiagram X))

/-- Normal form. -/
private lemma subsetProbe_forms {s : Set I} {x : J} (f : P.obj s ⟶ x) :
    ∃ t, ∃ h : t ⊆ s, ∃ r : P.obj t ⟶ x, Active r ∧ P.proj h ≫ r = f := by
  obtain ⟨y, i, r, hi, k, e⟩ := HasProjections.factor f
  revert r
  refine P.projInduction
    (motive := fun {y} i _ => ∀ r : y ⟶ x, Active r → i ≫ r = f → _)
    (fun h r k e => ⟨_, h, r, k, e⟩) i hi

private lemma unique_value {x : J} (f : P.root ⟶ x) :
    ∃ v, ∀ (s : Set I) (r : P.obj s ⟶ x) (k : Active r),
      P.proj (Set.subset_univ s) ≫ r = f →
      v = F.map (X.map k) (b.get s) := by
  obtain ⟨s, h, i, k, rfl⟩ := subsetProbe_forms P f
  refine ⟨F.map (X.map k) (b.get s), ?_⟩
  intro t j l e
  have g := congrArg live e
  rw [l.live_comp, k.live_comp] at g
  cases P.proj_unique _ _ g

  have a : j = i := by
    have := HasProjections.proj_epi (P.good h)
    exact (cancel_epi (P.proj h)).mp e
  subst j
  rfl

private def readValue {x : J} (f : P.root ⟶ x) :=
  (unique_value P X F b f).choose

private lemma readValue_eq {x : J} (f : P.root ⟶ x)
    {s : Set I} {r : P.obj s ⟶ x} (k : Active r)
    (e : P.proj (Set.subset_univ s) ≫ r = f) :
    readValue P X F b f = F.map (X.map k) (b.get s) :=
  (unique_value P X F b f).choose_spec s r k e

def ofSubsetProbe : SplitFamily X F P.root where
  get := readValue P X F b
  natural f _ k := by
    obtain ⟨s, h, i, w, rfl⟩ := subsetProbe_forms P f
    rw [readValue_eq P X F b _ w rfl,
        Category.assoc, readValue_eq P X F b _ (w.comp k) rfl,
        X.map_comp, LaxLabels.map_comp]
  cut {x y z} f {i j} k := by
    obtain ⟨s, h, w, hw, rfl⟩ := subsetProbe_forms P f
    rw [readValue_eq P X F b _ hw rfl, ← LaxLabels.map_comp, X.fork_pre]
    obtain ⟨t, a, r, hr, e⟩ := subsetProbe_forms P (w ≫ i)
    obtain ⟨u, c, g, hg, d⟩ := subsetProbe_forms P (w ≫ j)

    have c₀ : DisjointUnion s t u := by
      refine (P.cuts_iff a c).mp ⟨P.good _, P.good _, ?_⟩
      rw [← hg.live_comp, ← hr.live_comp, d, e]
      exact k.pre hw
    rw [X.fork_congr _ ((P.cuts c₀).complementary.post hr hg) e.symm d.symm,
      X.fork_post (P.cuts c₀).complementary, X.fork_cut (P.cuts c₀), ← P.apart X c₀, LaxLabels.map_comp, b.decompose, F.map_tensor]
    rw [Category.assoc, Category.assoc, ←e, ←d, P.proj_comp_assoc, P.proj_comp_assoc,
      readValue_eq P X F b _ hr rfl, readValue_eq P X F b _ hg rfl]
  unit {x} f k := by
    obtain ⟨s, h, i, w, rfl⟩ := subsetProbe_forms P f
    have v := w.isEmpty k
    have es : s = ∅ := Set.eq_empty_of_forall_notMem
      (fun _ h => v.false (P.slot s ⟨_, h⟩))
    subst s
    rw [readValue_eq P X F b _ w rfl, ← LaxLabels.map_comp, X.unit_natural w _ k]
    exact b.unit

lemma ofSubsetProbe_id :
    (ofSubsetProbe P X F b).get (𝟙 _) = b.get Set.univ := by
  have e : P.proj (Set.subset_univ Set.univ) ≫ 𝟙 _ = 𝟙 _ := by
    rw [Category.comp_id, P.proj_id]
  dsimp only [ofSubsetProbe]
  rw [readValue_eq P X F b _ (.id _) e, X.map_id, F.map_id]

lemma distinguish {x : J} {Z : C} {f g : X.obj x ⟶ Z}
    (h : ∀ (F : LaxLabels.{v'} C) (t : SplitFamily X F x),
      F.map f (t.get (𝟙 x)) = F.map g (t.get (𝟙 x))) :
    f = g := by
  induction x using SubsetProbe.induction with
  | step I P =>
    apply SubsetDiagram.ext_eval (R := P.subsetDiagram X) (s := Set.univ)
    intro F b
    have e := h F (ofSubsetProbe P X F b)
    rw [ofSubsetProbe_id] at e
    exact e

end SplitFamily

namespace LaxLabels

variable (F : LaxLabels.{w} C)
variable {A B D E : C}
variable (a : F.obj A) (b : F.obj B) (d : F.obj D) (e : F.obj E)

lemma tensor_left : F.map (λ_ _).inv a = F.pair F.unit a := by
  rw [← F.map_hom_inv (λ_ _) (F.pair F.unit a), F.left]

lemma tensor_right : F.map (ρ_ _).inv a = F.pair a F.unit := by
  rw [← F.map_hom_inv (ρ_ _) (F.pair a F.unit), F.right]

lemma tensor_reverse :
    F.map (α_ _ _ _).inv (F.pair a (F.pair b d)) = F.pair (F.pair a b) d := by
  rw [← F.assoc, F.map_hom_inv]

lemma tensor_l (g : B ⟶ D) :
    F.map (_ ◁ g) (F.pair a b) = F.pair a (F.map g b) := by
  rw [← id_tensorHom, map_tensor, map_id]

lemma tensor_r (g : A ⟶ D) :
    F.map (g ▷ _) (F.pair a b) = F.pair (F.map g a) b := by
  rw [← tensorHom_id, map_tensor, map_id]

lemma tensor_cross :
    F.map (tensorμ A B D E) (F.pair (F.pair a b) (F.pair d e)) =
      F.pair (F.pair a d) (F.pair b e) := by
  simp only [tensorμ, map_comp, assoc, tensor_reverse, tensor_r, tensor_l, flip]

end LaxLabels

lemma SplitDiagram.fork_cross (X : SplitDiagram J C)
    {a b c d w x y z r : J}
    {w₁ : w ⟶ a} {w₂ : w ⟶ b} {x₁ : x ⟶ c} {x₂ : x ⟶ d}
    {y₁ : y ⟶ a} {y₂ : y ⟶ c} {z₁ : z ⟶ b} {z₂ : z ⟶ d}
    {p : r ⟶ w} {q : r ⟶ x} {s : r ⟶ y} {t : r ⟶ z}
    (hp : Complementary p q) (hw : Complementary w₁ w₂) (hx : Complementary x₁ x₂)
    (hs : Complementary s t) (hy : Complementary y₁ y₂) (hz : Complementary z₁ z₂)
    (ea : p ≫ w₁ = s ≫ y₁) (eb : p ≫ w₂ = t ≫ z₁)
    (ec : q ≫ x₁ = s ≫ y₂) (ed : q ≫ x₂ = t ≫ z₂) :
    X.fork hp ≫ (X.fork hw ⊗ₘ X.fork hx) ≫ tensorμ _ _ _ _ =
      X.fork hs ≫ (X.fork hy ⊗ₘ X.fork hz) := by
  apply SplitFamily.distinguish X
  intro F T
  simp only [LaxLabels.map_comp, SplitFamily.cut, Category.id_comp,
    LaxLabels.map_tensor, LaxLabels.tensor_cross, ea, eb, ec, ed]

end

end OAI.CategoryTheory.DG
