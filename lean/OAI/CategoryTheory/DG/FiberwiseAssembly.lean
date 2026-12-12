import OAI.CategoryTheory.DG.SplitPrismAction

/-!
Fiberwise split diagrams with compatible transition maps assemble into a split diagram on the
Grothendieck construction.
-/

namespace OAI.CategoryTheory.DG.Grothendieck

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open MonoidalCategory

universe v u
variable {I : Type} [SmallCategory I] {B : I → Type}
  [∀ i, SmallCategory (B i)] [∀ i, HasProjections (B i)]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (s : IndexedCat B) [s.StrictTransport] {i j : I}

namespace Fold

abbrev cut {i : I} {x a b : B i} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q) :=
  (strictOnSlots_fiberInclusion s i).preservesSlots.cuts d

variable (F : ∀ i, SplitDiagram (B i) C)

abbrev val (x : Grothendieck s) := (F _).obj x.fiber

inductive Split : {x a b : Grothendieck s} → {p : x ⟶ a} → {q : x ⟶ b} → Cuts p q →
    (val s F x ⟶ val s F a ⊗ val s F b) → Prop
  | fiberInclusion {i : I} {x a b : B i} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
      {p' : (fiberInclusion s i).obj x ⟶ (fiberInclusion s i).obj a}
      {q' : (fiberInclusion s i).obj x ⟶ (fiberInclusion s i).obj b}
      (hp : p' = (fiberInclusion s i).map p) (hq : q' = (fiberInclusion s i).map q) :
      Split (p := p') (q := q') (by rw [hp, hq]; exact cut s d) ((F i).split d)

variable {s} {x a b : Grothendieck s} {p : x ⟶ a} {q : x ⟶ b}

lemma exists_split (c : Cuts p q) : ∃ f, Split s F c f := by
  rcases c with ⟨⟨p, hp⟩, ⟨q, hq⟩, e⟩
  rw [live_fiberInclusion, live_fiberInclusion] at e
  exact ⟨_, .fiberInclusion ⟨hp, hq, e⟩ rfl rfl⟩

def split (c : Cuts p q) := (exists_split F c).choose

variable (s)

lemma split_cut {x a b : B i} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q) :
    split F (cut s d) = (F i).split d := by
  have h : Split s F (cut s d) (split F (cut s d)) := (exists_split F _).choose_spec
  generalize split F (cut s d) = f at *
  rcases h with ⟨_, hp, hq⟩
  cases fiberInclusion_inj hp
  cases fiberInclusion_inj hq
  rfl

/-- For induction over cuts. -/
inductive Generated : {x a b : Grothendieck s} → {p : x ⟶ a} → {q : x ⟶ b} → Cuts p q → Prop
  | mk {i : I} {x a b : B i} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q) :
      Generated (cut s d)

variable {s} in
lemma generated (c : Cuts p q) : Generated s c := by
  rcases c with ⟨⟨p, hp⟩, ⟨q, hq⟩, e⟩
  rw [live_fiberInclusion, live_fiberInclusion] at e
  exact .mk ⟨hp, hq, e⟩

/-- Transition arrows. -/
abbrev Transition :=
  ∀ {i j} (g : i ⟶ j), F i ⟶ (strictTransport s g).preservesSlots.pullObj (F j)

variable {s F}
variable (t : Transition s F)

def send {y : Grothendieck s} {f : x ⟶ y} (hf : Active f) :
    val s F x ⟶ val s F y :=
  (t f.base).app x.fiber ≫ (F _).map ((active_iff _).mp hf)

abbrev homMk {x : B i} {y : B j} {g : i ⟶ j}
    (h : (s.act g).obj x ⟶ y) : (fiberInclusion s i).obj x ⟶ (fiberInclusion s j).obj y := ⟨g, h⟩

omit [∀ i, HasProjections (B i)] [s.StrictTransport] in
lemma fiber_square {x a : B i} {y b : B j}
    {g : i ⟶ j} (f : (s.act g).obj x ⟶ y) (l : (s.act g).obj a ⟶ b)
    {p : x ⟶ a} {q : y ⟶ b}
    (e : homMk f ≫ (fiberInclusion s j).map q = (fiberInclusion s i).map p ≫ homMk l) :
    f ≫ q = (s.act g).map p ≫ l := by
  have : homMk (f ≫ q) = homMk ((s.act g).map p ≫ l) := by
    rw [← factor _ (homMk (f ≫ q)), ← factor _ (homMk ((s.act g).map p ≫ l))]
    rw [← factor _ (homMk f), ← factor _ (homMk l)] at e
    change (lift s g x ≫ (fiberInclusion s j).map f) ≫ _ =
      _ ≫ lift s g a ≫ (fiberInclusion s j).map l at e
    erw [assoc, lift_nat_assoc, ← map_comp] at e
    exact e.trans (congrArg (lift s g x ≫ ·)
      ((fiberInclusion s j).map_comp ((s.act g).map p) l).symm)
  injection this with _ h

/-- Functoriality of the direct formula. -/
structure Law : Prop where
  id (x : Grothendieck s) : send t (Active.id x) = 𝟙 _
  comp {x y z : Grothendieck s} {f : x ⟶ y} {g : y ⟶ z} (hf : Active f) (hg : Active g) :
    send t (hf.comp hg) = send t hf ≫ send t hg

def glue (h : Law t) : SplitDiagram (Grothendieck s) C where
  obj := val s F
  map := send t
  map_id := h.id
  map_comp := h.comp
  unit {x} hx := (F _).unit hx
  unit_natural {x y f} hf hx hy := by
    rw [send, assoc, (F y.base).unit_natural _ ((strictTransport s f.base).preservesSlots.blank _
          hx) hy]
    exact (t f.base).unit hx
  split := split F
  natural {x y a b a' b' f l r p q p' q'} cx cy hf hl hr el er := by
    cases generated cx with | @mk i x a b p q cx =>
    cases generated cy with | @mk j y a' b' p' q' cy =>
    obtain ⟨g, f⟩ := f
    obtain ⟨gl, l⟩ := l
    obtain ⟨gr, r⟩ := r
    obtain rfl : g = gl := by simpa using congrArg Hom.base el
    obtain rfl : g = gr := by simpa using congrArg Hom.base er
    erw [split_cut s F cx, split_cut s F cy]
    unfold send
    erw [assoc, (F j).natural ((strictTransport s g).preservesSlots.cuts cx) cy
      _ ((active_iff _).mp hl) ((active_iff _).mp hr)
      (fiber_square f l el) (fiber_square f r er), ← assoc, ← tensorHom_comp_tensorHom]
    exact ((congrArg (· ≫ _) ((t g).split cx)).trans (assoc ..))
  flip c := by
    cases generated c with | @mk i _ _ _ _ _ d =>
    erw [split_cut s F d.flip, split_cut s F d]
    exact (F i).flip d
  cons c e a := by
    cases generated c with | @mk i _ _ _ _ _ d =>
    erw [split_cut s F d]
    exact (F i).cons d (fiberInclusion_inj (s := s) (e.trans ((fiberInclusion s i).map_id _).symm))
      a
  coassoc d e f g e₁ e₂ e₃ := by
    cases generated f with | @mk i _ _ _ _ _ f =>
    cases generated g with | mk g =>
    cases generated d with | mk d =>
    cases generated e with | mk e =>
    rw [← map_comp] at e₁ e₂ e₃
    rw [← map_comp] at e₂
    erw [split_cut s F d, split_cut s F e, split_cut s F f, split_cut s F g]
    exact (F i).coassoc d e f g (fiberInclusion_inj e₁) (fiberInclusion_inj e₂)
      (fiberInclusion_inj e₃)

abbrev restriction (X : SplitDiagram (Grothendieck s) C) (i : I) : SplitDiagram (B i) C :=
  (strictOnSlots_fiberInclusion s i).preservesSlots.pullObj X

def transition (X : SplitDiagram (Grothendieck s) C) : Transition s (restriction X) :=
  fun {i j} f =>
    ((strictOnSlots_fiberInclusion s i).preservesSlots.toPreservesCuts.pullNat C
      ((strictTransport s f).preservesSlots.toPreservesCuts.comp
          (strictOnSlots_fiberInclusion s j).preservesSlots.toPreservesCuts)
      ⟨lift s f, fun _ _ g => lift_nat s f g⟩ (active_lift s f)).app X

variable {X Y : SplitDiagram (Grothendieck s) C}
variable {y : Grothendieck s} {f : x ⟶ y}

lemma sameMap {J : Type} [SmallCategory J] [HasProjections J]
    (P : SplitDiagram J C) {x y : J} {f g : x ⟶ y} (e : f = g) (hf : Active f) (hg : Active g) :
    P.map hf = P.map hg := by subst g; rfl

lemma map_factor (X : SplitDiagram (Grothendieck s) C) (hf : Active f) :
    X.map hf = (transition X f.base).app x.fiber ≫
      (restriction X _).map ((active_iff _).mp hf) := by
  have := X.map_comp (active_lift s f.base x.fiber)
    ((strictOnSlots_fiberInclusion s y.base).preservesSlots.active ((active_iff _).mp hf))
  exact (sameMap X (factor s f).symm hf ((active_lift _ _ _).comp
    ((strictOnSlots_fiberInclusion s y.base).preservesSlots.active ((active_iff _).mp hf)))).trans this

def byRestriction (φ : ∀ i, restriction X i ⟶ restriction Y i)
    (sq : ∀ ⦃i j⦄ (g : i ⟶ j) (a : B i),
      (transition X g).app a ≫ (φ j).app ((s.act g).obj a) =
        (φ i).app a ≫ (transition Y g).app a) :
    X ⟶ Y where
  app x := (φ _).app x.fiber
  natural hf := by
    erw [map_factor X hf, map_factor Y hf, assoc, (φ _).natural, ← assoc, sq, assoc]
  unit hx := (φ _).unit hx
  split c := by
    cases generated c with | mk d =>
    exact (φ _).split d

variable {t} (h : Law t)

lemma restriction_map {a b : B i} {g : a ⟶ b} (hg : Active g) :
    (restriction (glue t h) i).map hg = (F i).map hg := by
  let z := (fiberInclusion s i).obj a
  have e : Hom.fiber (𝟙 z) ≫ g = ((fiberInclusion s i).map g).fiber :=
    (fiberInclusion_fiber s g).symm
  have l := (F i).map_comp ((active_iff _).mp (Active.id z)) hg
  replace l := (sameMap (F i) e.symm
    ((active_iff _).mp ((strictOnSlots_fiberInclusion s i).preservesSlots.active hg))
    (((active_iff _).mp (Active.id z)).comp hg)).trans l
  have r := congrArg ((t (𝟙 i)).app a ≫ ·) l
  refine r.trans ?_
  erw [← assoc]
  exact (congrArg (· ≫ _) (h.id z)).trans (id_comp _)

def restrictionIso (i : I) : restriction (glue t h) i ≅ F i where
  hom := {
    app _ := 𝟙 _
    natural hg := by erw [comp_id, id_comp]; exact restriction_map h hg
    unit _ := id_comp _
    split c := by
      erw [tensorHom_id, id_whiskerRight, id_comp, comp_id]
      exact (split_cut s F c).symm
  }
  inv := {
    app _ := 𝟙 _
    natural hg := by erw [comp_id, id_comp]; exact (restriction_map h hg).symm
    unit _ := id_comp _
    split c := by
      erw [tensorHom_id, id_whiskerRight, id_comp, comp_id]
      exact split_cut s F c
  }
  hom_inv_id := SplitDiagram.Hom.ext (funext fun _ => id_comp _)
  inv_hom_id := SplitDiagram.Hom.ext (funext fun _ => id_comp _)

lemma transition_glue_app (g : i ⟶ j) (a : B i) :
    (transition (glue t h) g).app a = (t g).app a := by
  change (t g).app a ≫ (F j).map (Active.id _) = _
  erw [SplitDiagram.map_id, comp_id]

end Fold

end

end OAI.CategoryTheory.DG.Grothendieck
