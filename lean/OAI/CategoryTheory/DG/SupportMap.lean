import OAI.CategoryTheory.DG.IndexedTensor

/-!
A morphism between subset diagrams may assign a support to each target subset. Composition
substitutes the corresponding supported maps.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

universe w
open MonoidalCategory
variable {I J K L : Type} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C]
  {R : SubsetDiagram I C} {S : SubsetDiagram J C} {T : SubsetDiagram K C} {V : SubsetDiagram L C}
  {X Y : C} {F : LaxLabels.{w} C}

structure SupportMap (R : SubsetDiagram I C) (S : SubsetDiagram J C) where
  component (t : Set J) : SupportedMap R (S.obj t)
  unit : (component ∅).post S.unit.hom = SupportedMap.unit R
  disj {a b : Set J} : Disjoint a b → Disjoint (component a).support (component b).support
  decompose {t a b : Set J} (p : DisjointUnion t a b) :
    (component t).post (S.decompose p) = (component a).pair (component b) (disj p.disj)

namespace SupportMap
variable (f : SupportMap R S)

/-- Wiring preimage on subsets. -/
abbrev support (t : Set J) : Set I := (f.component t).support

theorem ext {f g : SupportMap R S} (h : ∀ t, f.component t = g.component t) : f = g := by
  cases f; cases g; congr; exact funext h

theorem support_empty : f.support ∅ = ∅ := congrArg SupportedMap.support f.unit

theorem disjointUnion {t a b : Set J} (p : DisjointUnion t a b) :
    DisjointUnion (f.support t) (f.support a) (f.support b) :=
  ⟨f.disj p.disj, congrArg SupportedMap.support (f.decompose p).symm⟩

private theorem partition {a b : Set J} (h : a ⊆ b) : DisjointUnion b a (b \ a) :=
  ⟨Set.disjoint_sdiff_right, Set.union_sdiff_cancel h⟩

theorem mono : Monotone f.support := fun _a _b h => (f.disjointUnion (partition h)).left_sub

theorem support_union (a b : Set J) : f.support (a ∪ b) = f.support a ∪ f.support b := by
  apply Set.Subset.antisymm _ (Set.union_subset
    (f.mono Set.subset_union_left) (f.mono Set.subset_union_right))
  have p := partition (show a ⊆ a ∪ b from Set.subset_union_left)
  rw [← (f.disjointUnion p).union_eq]
  refine Set.union_subset_union (Set.Subset.refl _) (f.mono ?_)
  exact fun _ hx => hx.1.resolve_left hx.2

theorem support_eq [Finite J] (t : Set J) :
    f.support t = ⋃ j ∈ t, f.support {j} := by
  induction t, Set.toFinite t using Set.Finite.induction_on with
  | empty => simp [support_empty]
  | @insert j t _ _ ih =>
    rw [← Set.singleton_union, support_union, ih]
    simp only [Set.singleton_union, Set.biUnion_insert]

/-- Input action. -/
def act (a : F.Input R) : F.Input S where
  get t := (f.component t).eval a
  unit := by rw [← SupportedMap.post_eval, unit, SupportedMap.unit_eval]
  decompose p := by rw [← SupportedMap.post_eval, decompose, SupportedMap.pair_eval]

theorem ext_act {f g : SupportMap R S}
    (h : ∀ (F : LaxLabels.{v} C) (a : F.Input R), f.act a = g.act a) :
    f = g :=
  ext fun t => SupportedMap.ext_eval fun F a =>
    congrArg (fun b : F.Input S => b.get t) (h F a)

theorem component_eval (t) (a : F.Input R) :
    (f.component t).eval a = (f.act a).get t := rfl

/-- Constructor via testing coherent inputs. -/
def ofAct (e : ∀ t, SupportedMap R (S.obj t))
    (act : ∀ (F : LaxLabels.{v} C), F.Input R → F.Input S)
    (h : ∀ (F : LaxLabels.{v} C) (a : F.Input R) (t), (e t).eval a = (act F a).get t) :
    SupportMap R S where
  component := e
  unit := by
    apply SupportedMap.ext_eval
    intros F a
    rw [SupportedMap.post_eval, h, LaxLabels.Input.unit, SupportedMap.unit_eval]
  disj {u v} d := by
    by_contra n
    have p : DisjointUnion (u ∪ v) u v := ⟨d, rfl⟩
    have k := (act _ R.generic).decompose p
    rw [← h, ← SupportedMap.post_eval, ← h, ← h, SupportedMap.eval_generic,
      SupportedMap.eval_generic, SupportedMap.eval_generic, SupportedMap.partialLabel_pair_noneLabel _ _ n] at k
    exact SupportedMap.partialLabel_ne_noneLabel _ k
  decompose p := by
    apply SupportedMap.ext_eval
    intro F a
    rw [SupportedMap.post_eval, h, LaxLabels.Input.decompose, SupportedMap.pair_eval, h, h]

def substitute (q : SupportedMap S X) : SupportedMap R X :=
  (f.component q.support).post q.map

theorem substitute_eval (q : SupportedMap S X) (a : F.Input R) :
    (f.substitute q).eval a = q.eval (f.act a) := SupportedMap.post_eval ..

theorem substitute_var (t) : f.substitute (SupportedMap.var S t) = f.component t := by
  apply SupportedMap.ext_eval
  intros F a
  rw [substitute_eval, SupportedMap.var_eval, component_eval]

theorem substitute_post (q : SupportedMap S X) (g : X ⟶ Y) :
    f.substitute (q.post g) = (f.substitute q).post g := by
  apply SupportedMap.ext_eval
  intros F a
  rw [substitute_eval, SupportedMap.post_eval, SupportedMap.post_eval, substitute_eval]

theorem substitute_const (p : 𝟙_ C ⟶ X) :
    f.substitute ((SupportedMap.unit S).post p) = (SupportedMap.unit R).post p := by
  rw [substitute_post, show f.substitute (SupportedMap.unit S) = _ from f.unit]

def id (R : SubsetDiagram I C) : SupportMap R R :=
  ofAct (SupportedMap.var R) (fun _ a => a) (fun _ a t => SupportedMap.var_eval t a)

def comp (g : SupportMap S T) : SupportMap R T :=
  ofAct (fun t => f.substitute (g.component t))
    (fun _ a => g.act (f.act a))
    (fun _ a t => f.substitute_eval (g.component t) a)

variable (g : SupportMap S T)

theorem support_id (t) : (id R).support t = t := rfl

theorem component_comp (t) : (f.comp g).component t = f.substitute (g.component t) := rfl

theorem support_comp (t) : (f.comp g).support t = f.support (g.support t) := rfl

theorem id_act (a : F.Input R) : (id R).act a = a :=
  LaxLabels.Input.ext (fun t => SupportedMap.var_eval t a)

theorem comp_act (a : F.Input R) :
    (f.comp g).act a = g.act (f.act a) :=
  LaxLabels.Input.ext (fun t => f.substitute_eval (g.component t) a)

theorem id_substitute (q : SupportedMap R X) : (id R).substitute q = q := by
  apply SupportedMap.ext_eval
  intros F a
  rw [substitute_eval, id_act]

theorem comp_substitute (q : SupportedMap T X) :
    (f.comp g).substitute q = f.substitute (g.substitute q) := by
  apply SupportedMap.ext_eval
  intros F a
  rw [substitute_eval, comp_act, substitute_eval, substitute_eval]

theorem id_comp : (id R).comp f = f :=
  ext (fun t => id_substitute (f.component t))

theorem comp_id : f.comp (id S) = f :=
  ext (fun t => f.substitute_var t)

theorem assoc (h : SupportMap T V) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  ext (fun t => comp_substitute f g (h.component t))

def map {t s} (e : f.support t = s) : R.obj s ⟶ S.obj t := (f.component t).atSupport e

theorem map_eval {t s} (e : f.support t = s) (a : F.Input R) :
    F.map (f.map e) (a.get s) = (f.act a).get t :=
  ((f.component t).eval_atSupport e a).symm

theorem map_eq_iff {f f' : SupportMap R S} {t s}
    (e : f.support t = s) (e' : f'.support t = s) :
    f.map e = f'.map e' ↔ f.component t = f'.component t := by
  constructor
  · intro h
    apply SupportedMap.ext_eval
    intros F a
    rw [component_eval, component_eval, ← map_eval _ e, ← map_eval _ e', h]
  · intro h
    apply SubsetDiagram.ext_eval
    intros F a
    rw [map_eval, map_eval, ← component_eval, ← component_eval, h]

theorem map_id (t) : (id R).map (support_id t) = 𝟙 _ := by
  apply SubsetDiagram.ext_eval
  intros F a
  rw [map_eval, id_act, LaxLabels.map_id]

theorem map_comp {s t u} (e : f.support t = s) (e' : g.support u = t)
    (e'' : (f.comp g).support u = s) :
    (f.comp g).map e'' = f.map e ≫ g.map e' := by
  apply SubsetDiagram.ext_eval
  intros F a
  rw [map_eval, comp_act, LaxLabels.map_comp, map_eval, map_eval]

theorem map_unit :
    f.map f.support_empty ≫ S.unit.hom = R.unit.hom := by
  apply SubsetDiagram.ext_eval
  intros F a
  rw [LaxLabels.map_comp, map_eval, LaxLabels.Input.unit, LaxLabels.Input.unit]

theorem map_decompose {s a b t c d}
    (p : DisjointUnion s a b) (p' : DisjointUnion t c d)
    (e : f.support t = s) (el : f.support c = a) (er : f.support d = b) :
    f.map e ≫ S.decompose p' = R.decompose p ≫ (f.map el ⊗ₘ f.map er) := by
  apply SubsetDiagram.ext_eval
  intros F x
  rw [LaxLabels.map_comp, map_eval, LaxLabels.Input.decompose, LaxLabels.map_comp,
      LaxLabels.Input.decompose, LaxLabels.map_tensor, map_eval, map_eval]

section
variable (w : Set J → Set I)
    (m : ∀ {t s}, w t = s → (R.obj s ⟶ S.obj t))
    (w₀ : w ∅ = ∅)
    (w₂ : ∀ {t a b}, DisjointUnion t a b → DisjointUnion (w t) (w a) (w b))
    (u : m w₀ ≫ S.unit.hom = R.unit.hom)
    (a : ∀ {t a b} (p : DisjointUnion t a b),
      m rfl ≫ S.decompose p = R.decompose (w₂ p) ≫ (m rfl ⊗ₘ m rfl))

/-- Constructor by maps with given wiring. -/
def ofMaps : SupportMap R S where
  component t := ⟨w t, m rfl⟩
  unit := by
    suffices ∀ s (e : w ∅ = s),
        (⟨s, m e⟩ : SupportedMap R _).post S.unit.hom = SupportedMap.unit R from this _ rfl
    have h : (⟨∅, m w₀⟩ : SupportedMap R _).post S.unit.hom = SupportedMap.unit R :=
      congrArg (SupportedMap.mk _) u
    intro s e
    obtain rfl : s = ∅ := e.symm.trans w₀
    exact h
  disj d := (w₂ ⟨d, rfl⟩).disj
  decompose p := by
    rw [← SupportedMap.pairAt_eq _ _ (w₂ p)]
    exact congrArg (SupportedMap.mk _) (a p)

end

variable {S : SubsetDiagram I C}

def PreservesSupport (f : SupportMap R S) : Prop := ∀ t, f.support t = t

def hom (f : SupportMap R S) (h : f.PreservesSupport) : R ⟶ S where
  app t := f.map (h t)
  unit := f.map_unit
  split p := by
    rw [← R.decompose_parts, ← S.decompose_parts]
    exact f.map_decompose p.toDisjointUnion p.toDisjointUnion _ _ _

theorem push_hom (f : SupportMap R S) (h : f.PreservesSupport) (a : F.Input R) :
    a.push (f.hom h) = f.act a :=
  LaxLabels.Input.ext fun _ => f.map_eval (h _) a

def ofHom (f : R ⟶ S) : SupportMap R S :=
  ofAct (fun t => ⟨t, f.app t⟩) (fun _ a => a.push f) (by intros; rfl)

theorem ofHom_preservesSupport (f : R ⟶ S) : (ofHom f).PreservesSupport := fun _ => rfl

theorem ofHom_act (f : R ⟶ S) (a : F.Input R) : (ofHom f).act a = a.push f := rfl

theorem hom_ofHom (f : R ⟶ S) : (ofHom f).hom (ofHom_preservesSupport f) = f := by
  apply SubsetDiagram.hom_ext_push
  intros F a
  rw [push_hom, ofHom_act]

theorem ofHom_hom (f : SupportMap R S) (h : f.PreservesSupport) : ofHom (f.hom h) = f := by
  apply ext_act
  intros F a
  rw [ofHom_act, push_hom]

end SupportMap

namespace IndexedTensor

variable {D : J → C} [Finite J] (B : IndexedTensor D)
  (q : ∀ j, SupportedMap R (D j)) (d : SupportedMap.DisjointSupports q)

def supportMap : SupportMap R B.diagram :=
  SupportMap.ofAct (B.pack q d) (fun _ a => B.input fun j => (q j).eval a)
    (fun _ a t => B.pack_eval q d t a)

theorem supportMap_act (a : F.Input R) :
    (B.supportMap q d).act a = B.input fun j => (q j).eval a :=
  LaxLabels.Input.ext fun t => B.pack_eval q d t a

theorem supportMap_var (j) : (B.supportMap q d).substitute (B.var j) = q j := by
  apply SupportedMap.ext_eval
  intros F a
  rw [SupportMap.substitute_eval, supportMap_act, input_var]

theorem supportMap_ext {f g : SupportMap R B.diagram}
    (h : ∀ j, f.substitute (B.var j) = g.substitute (B.var j)) :
    f = g := by
  apply SupportMap.ext_act
  intros F a
  apply B.input_ext
  intro j
  rw [← SupportMap.substitute_eval, h, SupportMap.substitute_eval]

theorem component_congr {f g : SupportMap R B.diagram} (t : Set J)
    (h : ∀ j ∈ t, f.substitute (B.var j) = g.substitute (B.var j)) :
    f.component t = g.component t := by
  apply SupportedMap.ext_eval
  intro F a
  rw [SupportMap.component_eval, SupportMap.component_eval]
  apply B.get_congr
  intros j hj
  rw [← SupportMap.substitute_eval, h j hj, SupportMap.substitute_eval]

end IndexedTensor

namespace SupportedMap

def ofPoint (R : SubsetDiagram I C) (p : 𝟙_ C ⟶ X) : SupportedMap R X := (unit R).post p

theorem ofPoint_eval (p : 𝟙_ C ⟶ X) (a : F.Input R) :
    (ofPoint R p).eval a = F.map p F.unit := by rw [ofPoint, post_eval, unit_eval]

theorem post_ofPoint (p : 𝟙_ C ⟶ X) (f : X ⟶ Y) :
    (ofPoint R p).post f = ofPoint R (p ≫ f) := by
  apply ext_eval
  intros F a
  rw [post_eval, ofPoint_eval, ofPoint_eval, LaxLabels.map_comp]

def toPoint (q : SupportedMap R X) (h : q.support = ∅) : 𝟙_ C ⟶ X :=
  R.unit.inv ≫ q.atSupport h

theorem ofPoint_toPoint (q : SupportedMap R X) (h : q.support = ∅) :
    ofPoint R (q.toPoint h) = q := by
  apply ext_eval
  intros F a
  rw [ofPoint_eval, toPoint, LaxLabels.map_comp, eval_atSupport q h, ← a.unit,
      LaxLabels.map_hom_inv]

theorem ofPoint_injective (R : SubsetDiagram I C) : Function.Injective (ofPoint (X := X) R) := by
  intro p q h
  rw [← cancel_epi R.unit.hom]
  simpa [ofPoint, unit, post] using h

end SupportedMap

theorem SupportMap.substitute_ofPoint (f : SupportMap R S) (p : 𝟙_ C ⟶ X) :
    f.substitute (SupportedMap.ofPoint S p) = SupportedMap.ofPoint R p := f.substitute_const p

end

end OAI.CategoryTheory.DG
