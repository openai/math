import OAI.CategoryTheory.DG.CartesianModules
import OAI.CategoryTheory.DG.ProjectionPairs

/-!
Split maps with a prescribed object assignment can be lifted pointwise. Subset diagrams detect their
coherence laws.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory RepLift

universe v w t u r s

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {C : Type r} [Category.{w} C] [MonoidalCategory C]
  {D : Type s} [Category.{t} D] [MonoidalCategory D]

structure SplitData (X : J → C) where
  map {x y : J} {f : x ⟶ y} (hf : Active f) : X x ⟶ X y
  unit {x : J} (hx : IsEmpty (Slot x)) : X x ≅ 𝟙_ C
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    X x ⟶ X a ⊗ X b

variable {X Y Z : J → C}

namespace SplitData

lemma ext {S T : SplitData X}
    (map : ∀ ⦃x y : J⦄ {f : x ⟶ y} (hf : Active f), S.map hf = T.map hf)
    (unit : ∀ ⦃x : J⦄ (hx : IsEmpty (Slot x)), (S.unit hx).hom = (T.unit hx).hom)
    (split : ∀ ⦃x a b : J⦄ {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q), S.split c = T.split c) :
    S = T := by
  cases S; cases T; congr
  · funext; apply map
  · funext; exact Iso.ext (unit _)
  · funext; apply split

structure Coherent (S : SplitData X) (T : SplitData Y) (app : ∀ i, X i ⟶ Y i) : Prop where
  natural {x y : J} {f : x ⟶ y} (hf : Active f) :
    S.map hf ≫ app y = app x ≫ T.map hf
  unit {e : J} (he : IsEmpty (Slot e)) :
    app e ≫ (T.unit he).hom = (S.unit he).hom
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    app x ≫ T.split c = S.split c ≫ (app a ⊗ₘ app b)

attribute [reassoc] Coherent.natural Coherent.unit Coherent.split

variable {S : SplitData X} {T : SplitData Y} {U : SplitData Z} {a : ∀ i, X i ⟶ Y i}

lemma Coherent.blank (h : S.Coherent T a) {e : J} (he : IsEmpty (Slot e)) :
    IsIso (a e) :=
  IsIso.of_isIso_fac_right (h.unit he)

variable [SymmetricCategory C]

structure LawsAlong
    (S : SplitData X) (R : ∀ ⦃x y : C⦄, (x ⟶ y) → (x ⟶ y) → Prop) : Prop where
  map_id (x : J) : R (S.map (Active.id x)) (𝟙 _)
  map_comp {x y z : J} {f : x ⟶ y} {g : y ⟶ z} (hf : Active f) (hg : Active g) :
    R (S.map (hf.comp hg)) (S.map hf ≫ S.map hg)
  unit_natural {x y : J} {f : x ⟶ y} (hf : Active f)
      (hx : IsEmpty (Slot x)) (hy : IsEmpty (Slot y)) :
    R (S.map hf ≫ (S.unit hy).hom) (S.unit hx).hom
  natural {x y a b a' b' : J} {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
      {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ a'} {q' : y ⟶ b'}
      (cx : Cuts p q) (cy : Cuts p' q')
      (hf : Active f) (hl : Active l) (hr : Active r)
      (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r) :
    R (S.map hf ≫ S.split cy) (S.split cx ≫ (S.map hl ⊗ₘ S.map hr))
  flip {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    R (S.split c.flip) (S.split c ≫ (β_ _ _).hom)
  cons {x e : J} {p : x ⟶ e} {q : x ⟶ x}
      (c : Cuts p q) (eq : q = 𝟙 x) (he : IsEmpty (Slot e)) :
    R (S.split c ≫ (S.unit he).hom ▷ X x) (λ_ _).inv
  coassoc {x a b c ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
      {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
      {l : x ⟶ a} {h : x ⟶ c} (d : Cuts p q) (e : Cuts r s)
      (f : Cuts i h) (g : Cuts l j) (e₁ : i ≫ p = l)
      (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s = h) :
    R (S.split f ≫ S.split d ▷ X c ≫ (α_ _ _ _).hom)
      (S.split g ≫ X a ◁ S.split e)

abbrev Laws (S : SplitData X) : Prop := S.LawsAlong (fun _ _ f g => f = g)

def complete (S : SplitData X) (h : S.Laws) : SplitDiagram J C where
  obj := X
  map := S.map
  unit := S.unit
  split := S.split
  map_id := h.map_id
  map_comp := h.map_comp
  unit_natural := h.unit_natural
  natural := h.natural
  flip := h.flip
  cons := h.cons
  coassoc := h.coassoc

end SplitData

variable [SymmetricCategory C] [SymmetricCategory D]

namespace SplitDiagram

def splitData (X : SplitDiagram J C) : SplitData X.obj :=
  ⟨X.map, X.unit, X.split⟩

lemma laws (X : SplitDiagram J C) : X.splitData.Laws :=
  ⟨X.map_id, X.map_comp, X.unit_natural, X.natural, X.flip, X.cons, X.coassoc⟩

lemma Hom.coherent {X Y : SplitDiagram J C} (f : X ⟶ Y) : X.splitData.Coherent Y.splitData f.app :=
  ⟨f.natural, f.unit, f.split⟩

end SplitDiagram

namespace SplitData
open OplaxMonoidal

variable {S : SplitData X} {T : SplitData Y} {U : SplitData Z}
variable {a : ∀ i, X i ⟶ Y i} {b : ∀ i, Y i ⟶ Z i}

variable (P : C ⥤ D) [P.Braided]

def project (S : SplitData X) : SplitData (fun i => P.obj (X i)) where
  map hf := P.map (S.map hf)
  unit he := asIso (P.map (S.unit he).hom ≫ η P)
  split c := P.map (S.split c) ≫ δ P _ _

variable {P}

lemma along_of_project (h : (S.project P).Laws) :
    S.LawsAlong (fun _ _ f g => P.map f = P.map g) where
  map_id x := by rw [P.map_id]; exact h.map_id x
  map_comp hf hg := by rw [P.map_comp]; exact h.map_comp hf hg
  unit_natural hf hx hy := by
    rw [← cancel_mono (η P), P.map_comp_assoc]
    exact h.unit_natural hf hx hy
  natural cx cy hf hl hr el er := by
    have := h.natural cx cy hf hl hr el er
    dsimp only [project] at this
    rw [assoc, δ_natural, ← P.map_comp_assoc, ← P.map_comp_assoc] at this
    exact (cancel_mono _).1 this
  flip {_ i j _ _} c := by
    have := h.flip c
    dsimp only [project] at this
    rw [← cancel_mono (δ P (X j) (X i)), P.map_comp_assoc,
      P.map_braiding, assoc, assoc, Monoidal.μ_δ, comp_id, ← assoc]
    exact this
  cons c eq he := by
    have := h.cons c eq he
    dsimp only [project, asIso_hom] at this
    rw [left_unitality P, comp_whiskerRight, assoc, δ_natural_left_assoc,
      ← P.map_comp_assoc] at this
    exact (cancel_mono _).1 this
  coassoc d e f g p q r := by
    have := h.coassoc d e f g p q r
    dsimp only [project] at this
    rw [comp_whiskerRight, assoc, assoc,
      δ_natural_left_assoc, associativity, MonoidalCategory.whiskerLeft_comp,
      assoc, δ_natural_right_assoc] at this
    simp only [← P.map_comp_assoc] at this
    exact (cancel_mono _).1 this

open BraidedCategory

lemma laws_co (h : S.Coherent T a) (ha : ∀ i, Cocartesian P (a i))
    (L : S.Laws) (d : (T.project P).Laws) : T.Laws where
  map_id x := by
    apply (ha x).ext ((along_of_project d).map_id x)
    rw [← h.natural, L.map_id, id_comp, comp_id]
  map_comp hf hg := by
    apply (ha _).ext ((along_of_project d).map_comp hf hg)
    rw [← h.natural, ← h.natural_assoc, ← h.natural, L.map_comp, assoc]
  unit_natural hf hx hy := by
    apply (ha _).ext ((along_of_project d).unit_natural hf hx hy)
    rw [← h.natural_assoc, h.unit, h.unit, L.unit_natural hf hx hy]
  natural cx cy hf hl hr el er := by
    apply (ha _).ext ((along_of_project d).natural cx cy hf hl hr el er)
    rw [← h.natural_assoc, h.split, h.split_assoc, tensorHom_comp_tensorHom,
      ← h.natural, ← h.natural, ← tensorHom_comp_tensorHom,
      ← assoc, L.natural cx cy hf hl hr el er, assoc]
  flip c := by
    apply (ha _).ext ((along_of_project d).flip c)
    rw [h.split, h.split_assoc, braiding_naturality, L.flip, assoc]
  cons c eq he := by
    apply (ha _).ext ((along_of_project d).cons c eq he)
    rw [h.split_assoc, tensorHom_comp_whiskerRight, h.unit,
      leftUnitor_inv_naturality, ← L.cons c eq he, assoc, ← tensorHom_def]
  coassoc d₁ d₂ f g p q r := by
    apply (ha _).ext ((along_of_project d).coassoc d₁ d₂ f g p q r)
    rw [h.split_assoc, tensorHom_comp_whiskerRight_assoc, h.split,
      ← whiskerRight_comp_tensorHom_assoc, associator_naturality,
      h.split_assoc, tensorHom_comp_whiskerLeft, h.split,
      ← whiskerLeft_comp_tensorHom]
    simp only [← assoc]
    rw [← L.coassoc d₁ d₂ f g p q r, ← assoc]

/-- Pointwise cartesian, plus cartesian on tensors of two and three. -/
structure CartFamily (P : C ⥤ D) (a : ∀ i, X i ⟶ Y i) : Prop where
  one (x : J) : Cartesian P (a x)
  two (x y : J) : Cartesian P (a x ⊗ₘ a y)
  three (x y z : J) : Cartesian P (a x ⊗ₘ (a y ⊗ₘ a z))

lemma laws_cart (h : S.Coherent T a) (ha : CartFamily P a)
    (d : (S.project P).Laws) (L : T.Laws) : S.Laws where
  map_id x := by
    apply (ha.one x).ext ((along_of_project d).map_id x)
    rw [h.natural, L.map_id, comp_id, id_comp]
  map_comp hf hg := by
    apply (ha.one _).ext ((along_of_project d).map_comp hf hg)
    rw [h.natural, assoc, h.natural, h.natural_assoc, L.map_comp]
  unit_natural hf hx hy := by
    rw [← h.unit hy, h.natural_assoc, L.unit_natural hf hx hy, h.unit]
  natural cx cy hf hl hr el er := by
    apply (ha.two _ _).ext ((along_of_project d).natural cx cy hf hl hr el er)
    rw [assoc, ← h.split, h.natural_assoc,
      L.natural cx cy hf hl hr el er, h.split_assoc, assoc,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h.natural, h.natural]
  flip c := by
    apply (ha.two _ _).ext ((along_of_project d).flip c)
    rw [← h.split, L.flip, h.split_assoc, braiding_naturality, assoc]
  cons {x _ _ _} c eq he := by
    have k : Cartesian P (𝟙_ C ◁ a x) := by
      rw [← Iso.hom_inv_id_assoc (λ_ _) (𝟙_ C ◁ a x), ← leftUnitor_inv_naturality]
      exact (Cartesian.ofIso _).comp ((ha.one x).comp (Cartesian.ofIso _))
    apply k.ext ((along_of_project d).cons c eq he)
    rw [assoc, ← tensorHom_def, ← h.unit he, ← tensorHom_comp_whiskerRight,
      ← h.split_assoc, L.cons c eq he, leftUnitor_inv_naturality]
  coassoc d₁ d₂ f g p q r := by
    apply (ha.three _ _ _).ext ((along_of_project d).coassoc d₁ d₂ f g p q r)
    rw [assoc, assoc, ← associator_naturality,
      whiskerRight_comp_tensorHom_assoc, ← h.split,
      ← tensorHom_comp_whiskerRight_assoc, ← h.split_assoc,
      L.coassoc d₁ d₂ f g p q r, h.split_assoc,
      tensorHom_comp_whiskerLeft, h.split,
      assoc, whiskerLeft_comp_tensorHom]

lemma extendCo {V : SplitData (fun i => P.obj (Y i))}
    (L : S.Laws) (M : V.Laws)
    (h : (S.project P).Coherent V (fun i => P.map (a i)))
    (ha : ∀ i, Cocartesian P (a i)) :
    ∃ T : SplitData Y, T.Laws ∧ T.project P = V ∧ S.Coherent T a := by
  have map {x y : J} {f : x ⟶ y} (hf : Active f) :
      ∃ g, P.map g = V.map hf ∧ a x ≫ g = S.map hf ≫ a y :=
    (ha x _ _ (by rw [P.map_comp]; exact (h.natural hf).symm)).exists
  have split {x i j : J} {p : x ⟶ i} {q : x ⟶ j} (c : Cuts p q) :
      ∃ g, P.map g ≫ δ P _ _ = V.split c ∧ a x ≫ g = S.split c ≫ (a i ⊗ₘ a j) := by
    obtain ⟨g, hg, e⟩ := (ha x (S.split c ≫ (a i ⊗ₘ a j))
      (V.split c ≫ inv (δ P _ _)) (by
        rw [← cancel_mono (δ P (Y i) (Y j)), assoc, assoc, IsIso.inv_hom_id, comp_id,
          P.map_comp_assoc, ← δ_natural, ← assoc]
        exact h.split c)).exists
    exact ⟨g, by simp [hg], e⟩
  have unit {e : J} (he : IsEmpty (Slot e)) :
      ∃ g : Y e ≅ 𝟙_ C, P.map g.hom ≫ η P = (V.unit he).hom ∧
        a e ≫ g.hom = (S.unit he).hom := by
    have : IsIso (P.map (a e)) := h.blank he
    have := (ha e).isIso this
    refine ⟨(asIso (a e)).symm ≪≫ S.unit he, ?_, by simp⟩
    rw [← cancel_epi (P.map (a e)), ← P.map_comp_assoc]
    simpa [project] using (h.unit he).symm
  let T : SplitData Y := ⟨fun hf => (map hf).choose, fun he => (unit he).choose,
    fun c => (split c).choose⟩
  have e : T.project P = V :=
    SplitData.ext (by intros; exact (map _).choose_spec.1)
      (by intros; exact (unit _).choose_spec.1)
      (by intros; exact (split _).choose_spec.1)
  have c : S.Coherent T a :=
    ⟨fun hf => (map hf).choose_spec.2.symm, fun he => (unit he).choose_spec.2,
     fun c => (split c).choose_spec.2⟩
  exact ⟨T, laws_co c ha L (e.symm ▸ M), e, c⟩

lemma extendCart {V : SplitData (fun i => P.obj (X i))}
    (M : V.Laws) (L : T.Laws)
    (h : V.Coherent (T.project P) (fun i => P.map (a i)))
    (ha : CartFamily P a) :
    ∃ S : SplitData X, S.Laws ∧ S.project P = V ∧ S.Coherent T a := by
  have map {x y : J} {f : x ⟶ y} (hf : Active f) :
      ∃ g, P.map g = V.map hf ∧ g ≫ a y = a x ≫ T.map hf :=
    (ha.one y _ _ (by rw [P.map_comp]; exact h.natural hf)).exists
  have split {x i j : J} {p : x ⟶ i} {q : x ⟶ j} (c : Cuts p q) :
      ∃ g, P.map g ≫ δ P _ _ = V.split c ∧ g ≫ (a i ⊗ₘ a j) = a x ≫ T.split c := by
    obtain ⟨g, hg, e⟩ := (ha.two i j (a x ≫ T.split c)
      (V.split c ≫ inv (δ P _ _)) (by
        rw [← cancel_mono (δ P (Y i) (Y j)), assoc, ← δ_natural,
          assoc, IsIso.inv_hom_id_assoc, P.map_comp_assoc]
        exact (h.split c).symm)).exists
    exact ⟨g, by simp [hg], e⟩
  have unit {e : J} (he : IsEmpty (Slot e)) :
      ∃ g : X e ≅ 𝟙_ C, P.map g.hom ≫ η P = (V.unit he).hom ∧
        a e ≫ (T.unit he).hom = g.hom := by
    have := (ha.one e).isIso (h.blank he)
    refine ⟨asIso (a e) ≪≫ T.unit he, ?_, rfl⟩
    rw [Iso.trans_hom, P.map_comp_assoc]
    exact h.unit he
  let S : SplitData X := ⟨fun hf => (map hf).choose, fun he => (unit he).choose,
    fun c => (split c).choose⟩
  have e : S.project P = V :=
    SplitData.ext (by intros; exact (map _).choose_spec.1)
      (by intros; exact (unit _).choose_spec.1)
      (by intros; exact (split _).choose_spec.1)
  have c : S.Coherent T a :=
    ⟨fun hf => (map hf).choose_spec.2, fun he => (unit he).choose_spec.2,
     fun c => (split c).choose_spec.2.symm⟩
  exact ⟨S, laws_cart c ha (e.symm ▸ M) L, e, c⟩

lemma Coherent.via_co (h : S.Coherent T a) (ha : ∀ i, Cocartesian P (a i))
    (p : (T.project P).Coherent (U.project P) (fun i => P.map (b i)))
    (q : S.Coherent U (fun i => a i ≫ b i)) : T.Coherent U b where
  natural hf := by
    refine (ha _).ext ?_ ?_
    · rw [P.map_comp, P.map_comp]
      exact p.natural hf
    · rw [← h.natural_assoc, q.natural]; exact assoc _ _ _
  unit {e} he := by
    have := h.blank he
    rw [← cancel_epi (a e), ← assoc, q.unit, h.unit]
  split {_ x y _ _} c := by
    refine (ha _).ext ?_ ?_
    · rw [← cancel_mono (δ P (Z x) (Z y)), P.map_comp_assoc, P.map_comp_assoc,
        ← δ_natural, ← assoc (P.map (T.split c))]
      exact p.split c
    · rw [h.split_assoc, tensorHom_comp_tensorHom, ← assoc, q.split]

lemma Coherent.via_cart (h : T.Coherent U b) (hb : CartFamily P b)
    (p : (S.project P).Coherent (T.project P) (fun i => P.map (a i)))
    (q : S.Coherent U (fun i => a i ≫ b i)) : S.Coherent T a where
  natural hf := by
    refine (hb.one _).ext ?_ ?_
    · rw [P.map_comp, P.map_comp]
      exact p.natural hf
    · rw [assoc, assoc, h.natural, q.natural]; exact assoc _ _ _
  unit he := by
    rw [← h.unit, ← assoc, q.unit]
  split {_ x y _ _} c := by
    refine (hb.two _ _).ext ?_ ?_
    · rw [← cancel_mono (δ P (Y x) (Y y)), P.map_comp_assoc, P.map_comp_assoc,
        ← δ_natural, ← assoc (P.map (S.split c))]
      exact p.split c
    · rw [assoc, assoc, tensorHom_comp_tensorHom, ← h.split, ← assoc, q.split]

end SplitData

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open RepLift MonoidalCategory

variable {J : Type*} [Category* J] [HasProjections J]
    {C : Type*} [Category* C] [MonoidalCategory C]
    {D : Type*} [Category* D] [MonoidalCategory D]

variable {X : J → C}

namespace SplitData

structure LocalLaws (S : SplitData X) : Prop where
  map_id (x : J) : S.map (Active.id x) = 𝟙 _
  map_comp {x y z : J} {f : x ⟶ y} {g : y ⟶ z}
      (hf : Active f) (hg : Active g) :
    S.map (hf.comp hg) = S.map hf ≫ S.map hg
  unit_natural {x y : J} {f : x ⟶ y} (hf : Active f)
      (hx : IsEmpty (Slot x)) (hy : IsEmpty (Slot y)) :
    S.map hf ≫ (S.unit hy).hom = (S.unit hx).hom
  natural {x y a b a' b' : J} {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
      {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ a'} {q' : y ⟶ b'}
      (cx : Cuts p q) (cy : Cuts p' q')
      (hf : Active f) (hl : Active l) (hr : Active r)
      (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r) :
    S.map hf ≫ S.split cy = S.split cx ≫ (S.map hl ⊗ₘ S.map hr)
  blank {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      (hx : IsEmpty (Slot x)) (ha : IsEmpty (Slot a)) (hb : IsEmpty (Slot b)) :
    S.split c ≫ ((S.unit ha).hom ⊗ₘ (S.unit hb).hom) =
      (S.unit hx).hom ≫ (λ_ _).inv

variable {K : Type*} [Category* K] [HasProjections K] {F : K ⥤ J}

abbrev pull (S : SplitData X) (h : PreservesCuts F) :
    SplitData (fun k => X (F.obj k)) where
  map hf := S.map (h.active hf)
  unit he := S.unit (h.blank _ he)
  split c := S.split (h.cuts c)

/-- Restriction to the powerset. -/
abbrev restrictAt (S : SplitData X) (x : J) :=
  S.pull (SlotProjection.intoT x).toPreservesCuts

variable {S : SplitData X}

lemma LocalLaws.coherent (u : S.LocalLaws) {x y : ActiveCat J} (f : x ⟶ y)
    {G : K ⥤ SlotProjection x.underlying} {H : K ⥤ SlotProjection y.underlying}
    (g : PreservesCuts G) (h : PreservesCuts H)
    (r : ∀ k, SlotProjection.IsInverseImage f (G.obj k) (H.obj k)) :
    ((S.restrictAt x.underlying).pull g).Coherent
      ((S.restrictAt y.underlying).pull h) (fun k => S.map (r k).arrow.active) where
  natural {i j a} ha := by
    simp only [← u.map_comp]
    congr 1
    exact ((r i).natural (r j) (G.map a) (H.map a)).symm
  unit _ := u.unit_natural ..
  split {z a b p q} _ :=
    u.natural _ _ _ _ _
      ((r z).natural (r a) (G.map p) (H.map p))
      ((r z).natural (r b) (G.map q) (H.map q))

variable [SymmetricCategory C] [SymmetricCategory D]

lemma laws_pull (h : PreservesCuts F) (l : S.Laws) :
    (S.pull h).Laws :=
  (h.pullObj (S.complete l)).laws

private def constantUnit (J : Type*) [Category* J] [HasProjections J]
    (C : Type*) [Category* C] [MonoidalCategory C] [SymmetricCategory C] :
    SplitDiagram J C where
  obj _ := 𝟙_ C
  map _ := 𝟙 _
  unit _ := .refl _
  split _ := (λ_ _).inv
  map_id _ := rfl
  map_comp _ _ := by simp
  unit_natural _ _ _ := by simp
  natural _ _ _ _ _ _ _ := by simp
  flip _ := by simp; monoidal
  cons _ _ _ := by simp
  coassoc _ _ _ _ _ _ _ := by monoidal

open RepLift.SlotProjection

lemma LocalLaws.of_local (u : S.LocalLaws)
    (l : ∀ x, (S.restrictAt x).Laws) :
    S.Laws where
  map_id := u.map_id
  map_comp := u.map_comp
  unit_natural := u.unit_natural
  natural := u.natural
  flip {x a b p q} c := by
    let f : top x ⟶ (⟨⟨a, p, c.fst⟩⟩ : SlotProjection x) := ⟨p, c.fst, id_comp _⟩
    let g : top x ⟶ (⟨⟨b, q, c.snd⟩⟩ : SlotProjection x) := ⟨q, c.snd, id_comp _⟩
    exact (l x).flip (show Cuts f g from ⟨trivial, trivial, c.compl⟩)
  cons {x e p q} c eq he := by
    subst q
    let f : top x ⟶ (⟨⟨e, p, c.fst⟩⟩ : SlotProjection x) := ⟨p, c.fst, id_comp _⟩
    exact (l x).cons (show Cuts f (𝟙 _) from ⟨trivial, trivial, c.compl⟩) rfl he
  coassoc {x a b c ab bc i j p q r s la lc} d e f g ha hb hc := by
    let A : SlotProjection x := ⟨⟨a, la, g.fst⟩⟩
    let B : SlotProjection x := ⟨⟨b, i≫q, proj_comp f.fst d.snd⟩⟩
    let C' : SlotProjection x := ⟨⟨c, lc, f.snd⟩⟩
    let AB : SlotProjection x := ⟨⟨ab, i, f.fst⟩⟩
    let BC : SlotProjection x := ⟨⟨bc, j, g.snd⟩⟩
    exact (l x).coassoc
      (show Cuts (⟨p, d.fst, ha⟩ : AB ⟶ A) (⟨q, d.snd, rfl⟩ : AB ⟶ B)
        from ⟨trivial, trivial, d.compl⟩)
      (show Cuts (⟨r, e.fst, hb.symm⟩ : BC ⟶ B) (⟨s, e.snd, hc⟩ : BC ⟶ C')
        from ⟨trivial, trivial, e.compl⟩)
      (show Cuts (⟨i, f.fst, id_comp _⟩ : top x ⟶ AB) (⟨lc, f.snd, id_comp _⟩ : top x ⟶ C')
        from ⟨trivial, trivial, f.compl⟩)
      (show Cuts (⟨la, g.fst, id_comp _⟩ : top x ⟶ A) (⟨j, g.snd, id_comp _⟩ : top x ⟶ BC)
        from ⟨trivial, trivial, g.compl⟩)
      (uniq ..) (uniq ..) (uniq ..)

lemma LocalLaws.laws (u : S.LocalLaws)
    {R : Recursion (ActiveCat J)} (m : R.RespectsProjections)
    (π : C ⥤ D) [π.Braided]
    (tensor : ∀ {x y x' y' : C} {f : x ⟶ y} {g : x' ⟶ y'},
      Cartesian π f → Cartesian π g → Cartesian π (f ⊗ₘ g))
    (d : (S.project π).Laws)
    (cart : ∀ {x y} {f : x ⟶ y}, R.PullClosure f → Cartesian π (S.map f.active))
    (co : ∀ {x y} {f : x ⟶ y}, R.PushClosure f → Cocartesian π (S.map f.active)) :
    S.Laws := by
  have down (x) : ((S.restrictAt x).project π).Laws :=
    laws_pull (intoT x).toPreservesCuts d
  suffices ∀ x : ActiveCat J, (S.restrictAt x.underlying).Laws from u.of_local fun x => this ⟨x⟩
  intro x
  induction x using R.ind with
  | @base x h =>
      have hx := (m.base x).mp h
      have t :
          (S.restrictAt x.underlying).Coherent (constantUnit (SlotProjection x.underlying)
              C).splitData
          (fun p => (S.unit (p.blank hx)).hom) := by
        constructor
        · intro _ _ _ _
          exact (u.unit_natural _ _ _).trans (comp_id _).symm
        · intro _ _
          exact comp_id _
        · intro _ _ _ _ _ _
          exact (u.blank _ _ _ _).symm
      exact laws_cart t
        ⟨fun _ => Cartesian.ofIso _, fun _ _ => Cartesian.ofIso _, fun _ _ _ => Cartesian.ofIso _⟩
        (down _) (constantUnit _ _).laws
  | @c x h ih =>
      let e := equiv (R.pullStep h) (m.inert h)
      let G := SlotProjection.pullback e.symm
      have r (p) : IsInverseImage (R.pullStep h) p (G.obj p) := IsInverseImage.forth _ _ p
      have cp (p) : Cartesian π (S.map (r p).arrow.active) :=
        cart (m.projectsOnto_c h ⟨_, _, p.good, (G.obj p).good, (r p).sq⟩)
      exact laws_cart (u.coherent (R.pullStep h) (PreservesCuts.id _) (pullbackS e.symm) r)
        ⟨cp, fun p q => tensor (cp p) (cp q), fun p q s => tensor (cp p) (tensor (cp q) (cp s))⟩
        (down _) (laws_pull _ ih)
  | @e x h ih =>
      let G := SlotProjection.pullback (send (R.pushStep h))
      have r (p) : IsInverseImage (R.pushStep h) (G.obj p) p := IsInverseImage.back _ p
      have cp (p) : Cocartesian π (S.map (r p).arrow.active) :=
        co (m.projectsOnto_e h ⟨_, _, (G.obj p).good, p.good, (r p).sq⟩)
      exact laws_co (u.coherent (R.pushStep h) (pullbackS (send _)) (PreservesCuts.id _) r) cp
        (laws_pull _ ih) (down _)

end SplitData

open RepLift.SlotProjection

lemma SplitDiagram.localLaws [SymmetricCategory C] (A : SplitDiagram J C) :
    A.splitData.LocalLaws where
  map_id := A.map_id
  map_comp := A.map_comp
  unit_natural := A.unit_natural
  natural := A.natural
  blank {x a b p q} c hx ha hb := by
    obtain ⟨rfl, e⟩ := HasProjections.proj_unique (proj_id x) c.snd
      (Set.ext fun s => (hx.false s).elim)
    have eq : q = 𝟙 _ := by simpa using e.symm
    change A.split c ≫ ((A.unit ha).hom ⊗ₘ (A.unit hb).hom) = _
    rw [tensorHom_def, A.cons_assoc c eq ha,
      ← leftUnitor_inv_naturality]
    rfl

end

end OAI.CategoryTheory.DG
