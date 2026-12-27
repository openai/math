module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Bounded and kernel flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal

open _root_.CategoryTheory CategoryTheory Limits

inductive Child
| k | b | f
deriving DecidableEq

/-- Modes: actual, bounded, kernel, formal. -/
inductive Mode
| a
| child (p : Child)
deriving DecidableEq

namespace Mode

@[match_pattern] abbrev k : Mode := .child .k
@[match_pattern] abbrev b : Mode := .child .b
@[match_pattern] abbrev f : Mode := .child .f

@[elab_as_elim]
abbrev split {motive : Mode → Sort*} (k : motive k) (b : motive b)
    (a : motive a) (f : motive f) : ∀ i, motive i
  | .a => a
  | .k => k
  | .b => b
  | .f => f

abbrev rel : Mode → Mode → Prop
 | .k, _ => True
 | _, .k => False
 | .b, _ => True
 | .a, .a | .f, .f => True
 | _, _ => False

instance : PartialOrder Mode where
  le := rel
  le_refl i := by cases i using Mode.split <;> trivial
  le_trans i j l := by cases i using Mode.split <;> cases j using Mode.split <;> cases l using Mode.split <;> simp [rel]
  le_antisymm i j := by cases i using Mode.split <;> cases j using Mode.split <;> simp [rel]

abbrev kb : k ⟶ b := homOfLE trivial
abbrev bf : b ⟶ f := homOfLE trivial
abbrev ba : b ⟶ a := homOfLE trivial
abbrev ka : k ⟶ a := homOfLE trivial

end Mode

variable {D : Type*} [Category* D] [Abelian D]

structure FTag (x : D) where
  child : Child → D
  kb : child .k ⟶ child .b
  ba : child .b ⟶ x
  bf : child .b ⟶ child .f
  ses : IsSES kb bf
  mono : Mono ba

namespace FTag

variable {x y z : D}

attribute [instance] mono
instance mono_kb (t : FTag x) : Mono t.kb := t.ses.mono
instance epi_bf (t : FTag x) : Epi t.bf := t.ses.epi

abbrev k (t : FTag x) : D := t.child .k
abbrev b (t : FTag x) : D := t.child .b
abbrev f (t : FTag x) : D := t.child .f

def ka (t : FTag x) : t.k ⟶ x := t.kb ≫ t.ba

@[reassoc]
lemma kb_ba (t : FTag x) : t.kb ≫ t.ba = t.ka := rfl

instance (t : FTag x) : Mono t.ka := by unfold ka; infer_instance

abbrev modeObj (t : FTag x) : Mode → D
  | .child p => t.child p
  | .a => x

abbrev modeMap (t : FTag x) : ∀ i j : Mode, i ≤ j → (t.modeObj i ⟶ t.modeObj j)
  | .k, .k, _ | .b, .b, _ | .f, .f, _ | .a, .a, _ => 𝟙 _
  | .k, .b, _ => t.kb
  | .b, .a, _ => t.ba
  | .b, .f, _ => t.bf
  | .k, .a, _ => t.ka
  | .k, .f, _ => t.kb ≫ t.bf
  | .a, .k, h | .a, .b, h | .a, .f, h | .b, .k, h
  | .f, .k, h | .f, .b, h | .f, .a, h => False.elim h

abbrev mode (t : FTag x) : Mode ⥤ D where
  obj := t.modeObj
  map h := t.modeMap _ _ h.le
  map_id i := by cases i using Mode.split <;> rfl
  map_comp {i j p} h l := by
    have hi := h.le
    have hj := l.le
    cases i using Mode.split <;> cases j using Mode.split <;> cases p using Mode.split
      <;> first
       | exact False.elim hi
       | exact False.elim hj
       | exact (Category.id_comp _).symm
       | exact (Category.comp_id _).symm
       | rfl


-- Accessors as stated useful for rewriting.
lemma mode_obj_k (t : FTag x) : t.mode.obj .k = t.k := rfl
lemma mode_obj_b (t : FTag x) : t.mode.obj .b = t.b := rfl
lemma mode_obj_f (t : FTag x) : t.mode.obj .f = t.f := rfl
lemma mode_obj_a (t : FTag x) : t.mode.obj .a = x := rfl
lemma mode_map_kb (t : FTag x) : t.mode.map Mode.kb = t.kb := rfl
lemma mode_map_ba (t : FTag x) : t.mode.map Mode.ba = t.ba := rfl
lemma mode_map_bf (t : FTag x) : t.mode.map Mode.bf = t.bf := rfl
lemma mode_map_ka (t : FTag x) : t.mode.map Mode.ka = t.ka := rfl

/-- A flag-compatible arrow, specified just by its actual underlying map. -/
def Maps (t : FTag x) (u : FTag y) (g : x ⟶ y) : Prop :=
  ∃ f : t.mode ⟶ u.mode, f.app .a = g

variable {t : FTag x} {u : FTag y} {v : FTag z}

lemma hom_ext {f g : t.mode ⟶ u.mode} (e : f.app .a = g.app .a) : f = g := by
  have hb : f.app .b = g.app .b := by
    refine (cancel_mono u.ba).1 ?_
    exact ((f.naturality Mode.ba).symm.trans (by rw [e,g.naturality]))
  ext i
  cases i using Mode.split
  · exact (cancel_mono u.ka).1 ((f.naturality Mode.ka).symm.trans (by rw [e,g.naturality]))
  · exact hb
  · exact e
  · exact (cancel_epi t.bf).1 ((f.naturality Mode.bf).trans (by rw [hb,←g.naturality]))

namespace Maps

variable {g : x ⟶ y}

def arrowApp (h : t.Maps u g) : ∀ i, t.mode.obj i ⟶ u.mode.obj i
  | .a => g
  | .child p => h.choose.app (.child p)

/-- Unique mode lift (actual component definitionally the original). -/
@[instance_reducible]
def arrow (h : t.Maps u g) : t.mode ⟶ u.mode where
  app := h.arrowApp
  naturality i j f := by
    have eq : h.arrowApp = h.choose.app := by
      funext r
      cases r <;> first | rfl | exact h.choose_spec.symm
    rw [eq]
    exact h.choose.naturality f

lemma arrow_a (h : t.Maps u g) : h.arrow.app .a = g := rfl


lemma of_hom (f : t.mode ⟶ u.mode) : t.Maps u (f.app .a) := ⟨f,rfl⟩
@[simp] lemma of_hom_arrow (f : t.mode ⟶ u.mode) : (of_hom f).arrow = f :=
  hom_ext rfl

lemma eq {g' : x ⟶ y} (h : t.Maps u g) (e : g = g') : t.Maps u g' := e ▸ h

lemma congr_arrow {g' : x ⟶ y} (h : t.Maps u g) (h' : t.Maps u g') (e : g = g') :
    h.arrow = h'.arrow :=
  hom_ext e

lemma id (t : FTag x) : t.Maps t (𝟙 x) := ⟨𝟙 _,rfl⟩

@[simp] lemma arrow_id (t : FTag x) : (id t).arrow = 𝟙 _ := hom_ext rfl

lemma comp {i : y ⟶ z} (h : t.Maps u g) (k : u.Maps v i) :
    t.Maps v (g ≫ i) :=
  ⟨h.arrow ≫ k.arrow,rfl⟩

-- NB rewrites only if h,k made explicit
lemma arrow_comp {i : y ⟶ z} (h : t.Maps u g) (k : u.Maps v i) :
    (h.comp k).arrow = h.arrow ≫ k.arrow :=
  hom_ext rfl

lemma zero (t : FTag x) (u : FTag y) : t.Maps u 0 := ⟨0,rfl⟩

@[simp] lemma arrow_zero (t : FTag x) (u : FTag y) : (zero t u).arrow = 0 :=
  hom_ext rfl

lemma add {g' : x ⟶ y} (h : t.Maps u g) (h' : t.Maps u g') :
    t.Maps u (g+g') :=
  ⟨h.arrow + h'.arrow,rfl⟩

lemma arrow_add {g' : x ⟶ y} (h : t.Maps u g) (h' : t.Maps u g') :
    (h.add h').arrow = h.arrow + h'.arrow :=
  hom_ext rfl

lemma neg (h : t.Maps u g) : t.Maps u (-g) := ⟨-h.arrow,rfl⟩

@[simp] lemma arrow_neg (h : t.Maps u g) : h.neg.arrow = -h.arrow := hom_ext rfl

lemma sub {g' : x ⟶ y} (h : t.Maps u g) (h' : t.Maps u g') :
    t.Maps u (g-g') :=
  ⟨h.arrow - h'.arrow,rfl⟩

lemma arrow_sub {g' : x ⟶ y} (h : t.Maps u g) (h' : t.Maps u g') :
    (h.sub h').arrow = h.arrow - h'.arrow :=
  hom_ext rfl

lemma sum {I : Type*} (S : Finset I) (f : I → (x ⟶ y))
    (h : ∀ i∈S, t.Maps u (f i)) : t.Maps u (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using zero t u
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

end Maps
end FTag


namespace Mode

variable {C : Type*} [Category* C] {X Y : Mode ⥤ C}

/-- Naturality on the generators suffices. -/
lemma naturality (g : ∀ i, X.obj i ⟶ Y.obj i)
    (hkb : X.map kb ≫ g b = g k ≫ Y.map kb)
    (hba : X.map ba ≫ g a = g b ≫ Y.map ba)
    (hbf : X.map bf ≫ g f = g b ≫ Y.map bf)
    (i j : Mode) (u : i ⟶ j) :
    X.map u ≫ g j = g i ≫ Y.map u := by
  have h := u.le
  cases i using Mode.split <;> cases j using Mode.split
  all_goals first | exact False.elim h | exact hkb | exact hba | exact hbf | skip
  all_goals try rw [show u = 𝟙 _ from rfl, X.map_id, Y.map_id, Category.id_comp, Category.comp_id]
  · rw [show u = kb ≫ ba from rfl, X.map_comp, Y.map_comp, Category.assoc, hba,
      ← Category.assoc, hkb, Category.assoc]
  · rw [show u = kb ≫ bf from rfl, X.map_comp, Y.map_comp, Category.assoc, hbf,
      ← Category.assoc, hkb, Category.assoc]

/-- Assemble a function on the four modes. -/
abbrev tuple {P : Mode → Sort*} (ak : P k) (ab : P b) (aa : P a) (af : P f) :
    ∀ i, P i
  | .k => ak
  | .b => ab
  | .a => aa
  | .f => af

end Mode

namespace FTag.Maps

variable {x y : D} {t : FTag x} {u : FTag y} {g : x ⟶ y}

abbrev child (h : t.Maps u g) (p : Child) : t.child p ⟶ u.child p :=
  h.arrow.app (.child p)

abbrev k (h : t.Maps u g) : t.k ⟶ u.k := h.arrow.app .k
abbrev b (h : t.Maps u g) : t.b ⟶ u.b := h.arrow.app .b
abbrev f (h : t.Maps u g) : t.f ⟶ u.f := h.arrow.app .f

@[reassoc]
lemma kb (h : t.Maps u g) : t.kb ≫ h.b = h.k ≫ u.kb :=
  h.arrow.naturality Mode.kb

@[reassoc]
lemma ba (h : t.Maps u g) : h.b ≫ u.ba = t.ba ≫ g :=
  (h.arrow.naturality Mode.ba).symm

@[reassoc]
lemma ka (h : t.Maps u g) : h.k ≫ u.ka = t.ka ≫ g :=
  (h.arrow.naturality Mode.ka).symm

@[reassoc]
lemma bf (h : t.Maps u g) : t.bf ≫ h.f = h.b ≫ u.bf :=
  h.arrow.naturality Mode.bf

lemma iff_factors :
    t.Maps u g ↔
      (∃ h, h ≫ u.ka = t.ka ≫ g) ∧ (∃ h, h ≫ u.ba = t.ba ≫ g) := by
  constructor
  · exact fun h => ⟨⟨_,h.ka⟩,⟨_,h.ba⟩⟩
  rintro ⟨⟨gk,hk⟩,⟨gb,hb⟩⟩
  have h : t.kb ≫ gb = gk ≫ u.kb := by
    rw [← cancel_mono u.ba,Category.assoc, hb, t.kb_ba_assoc, Category.assoc, u.kb_ba,hk]
  have h0 : t.kb ≫ gb ≫ u.bf = 0 := by
    rw [← Category.assoc, h, Category.assoc, u.ses.zero, comp_zero]
  refine ⟨⟨Mode.tuple gk gb g (t.ses.desc _ h0), Mode.naturality _ ?_ ?_ ?_⟩,rfl⟩
  · exact h
  · exact hb.symm
  · exact t.ses.g_desc _ h0

lemma mk (gk : t.k ⟶ u.k) (gb : t.b ⟶ u.b)
    (hk : gk ≫ u.ka = t.ka ≫ g) (hb : gb ≫ u.ba = t.ba ≫ g) :
    t.Maps u g :=
  iff_factors.mpr ⟨⟨_,hk⟩,⟨_,hb⟩⟩

end FTag.Maps

namespace FTag.Maps

variable {x y z : D} {t : FTag x} {u : FTag y} {v : FTag z} {g : x ⟶ y}

/-- To compute the children of a flag map, it's enough to check three squares. -/
lemma child_eq (h : t.Maps u g) (d : ∀ p, t.child p ⟶ u.child p)
    (hkb : t.kb ≫ d .b = d .k ≫ u.kb)
    (hba : d .b ≫ u.ba = t.ba ≫ g)
    (hbf : t.bf ≫ d .f = d .b ≫ u.bf) (p) :
    h.child p = d p := by
  have eb : h.b = d .b := (cancel_mono u.ba).mp (h.ba.trans hba.symm)
  cases p
  · exact (cancel_mono u.kb).mp (h.kb.symm.trans (by rw [eb,hkb]))
  · exact eb
  · exact (cancel_epi t.bf).mp (h.bf.trans (by rw [eb,hbf]))

lemma mk' (d : ∀ p, t.child p ⟶ u.child p)
    (hkb : t.kb ≫ d .b = d .k ≫ u.kb)
    (hba : d .b ≫ u.ba = t.ba ≫ g) :
    t.Maps u g :=
  mk (d .k) (d .b) (by rw [← u.kb_ba,← Category.assoc,← hkb,Category.assoc,hba,t.kb_ba_assoc]) hba

lemma child_congr {g' : x ⟶ y} (h : t.Maps u g) (h' : t.Maps u g') (e : g = g')
    (p : Child) : h.child p = h'.child p := by
  subst g'; rfl

lemma child_id (t : FTag x) (p) : (id t).child p = 𝟙 _ :=
  NatTrans.congr_app (arrow_id _) (.child _)

lemma child_comp {i : y ⟶ z} (h : t.Maps u g) (k : u.Maps v i) (p) :
    (h.comp k).child p = h.child p ≫ k.child p :=
  NatTrans.congr_app (arrow_comp ..) (.child _)

lemma child_zero (t : FTag x) (u : FTag y) (p) : (zero t u).child p = 0 :=
  NatTrans.congr_app (arrow_zero ..) (.child _)

lemma child_add {g' : x ⟶ y} (h : t.Maps u g) (h' : t.Maps u g') (p) :
    (h.add h').child p = h.child p + h'.child p :=
  NatTrans.congr_app (arrow_add ..) (.child _)

lemma child_sq {w : D} {q : FTag w} {i : x ⟶ w} {j : w ⟶ z} {l : y ⟶ z}
    (h : t.Maps u g) (hl : u.Maps v l) (hi : t.Maps q i) (hj : q.Maps v j)
    (e : g ≫ l = i ≫ j) (p) :
    h.child p ≫ hl.child p = hi.child p ≫ hj.child p := by
  rw [← child_comp,← child_comp]
  exact child_congr _ _ e p
end FTag.Maps

namespace FTag

variable {x y x' y' : D}

/-- Change actual along a mono, keeping children literally. -/
abbrev onward (t : FTag x) (g : x ⟶ x') [Mono g] : FTag x' where
  child := t.child
  kb := t.kb
  bf := t.bf
  ba := t.ba ≫ g
  ses := t.ses
  mono := inferInstance

lemma maps_onward (t : FTag x) (g : x ⟶ x') [Mono g] :
    t.Maps (t.onward g) g :=
  Maps.mk' (fun _ => 𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Category.id_comp _)

lemma child_onward (t : FTag x) (g : x ⟶ x') [Mono g] (p) :
    (t.maps_onward g).child p = 𝟙 _ :=
  Maps.child_eq (t.maps_onward g) (fun _ => 𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.id_comp _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) p

namespace Maps
variable {t : FTag x} {u : FTag y} {g : x ⟶ y}

lemma onward (h : t.Maps u g) {i : x ⟶ x'} {j : y ⟶ y'} [Mono i] [Mono j]
    {g' : x' ⟶ y'} (e : i ≫ g' = g ≫ j) :
    (t.onward i).Maps (u.onward j) g' := by
  refine mk' h.child h.kb ?_
  change h.b ≫ u.ba ≫ j = (t.ba ≫ i) ≫ g'
  rw [Category.assoc,e,h.ba_assoc]

lemma onward_child (h : t.Maps u g) {i : x ⟶ x'} {j : y ⟶ y'} [Mono i] [Mono j]
    {g' : x' ⟶ y'} (e : i ≫ g' = g ≫ j) (p) :
    (h.onward e).child p = h.child p := by
  simpa [child_onward] using
    child_sq (t.maps_onward i) (h.onward e) h (u.maps_onward j) e p

end Maps

section
variable {C : Type*} [Category* C] [Abelian C] (E : D ⥤ C)
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]

/-- Apply an exact functor. -/
abbrev push (t : FTag x) : FTag (E.obj x) where
  child p := E.obj (t.child p)
  kb := E.map t.kb
  bf := E.map t.bf
  ba := E.map t.ba
  ses := t.ses.map E
  mono := inferInstance

lemma push_ka (t : FTag x) : (t.push E).ka = E.map t.ka :=
  (E.map_comp ..).symm

namespace Maps

variable {t : FTag x} {u : FTag y} {g : x ⟶ y}

lemma push (h : t.Maps u g) : (t.push E).Maps (u.push E) (E.map g) :=
  mk' (fun p => E.map (h.child p)) (E.map_comp _ _ |>.symm.trans (by rw [h.kb,E.map_comp]))
    (E.map_comp _ _ |>.symm.trans (by rw [h.ba,E.map_comp]))

lemma push_child (h : t.Maps u g) (p) : (h.push E).child p = E.map (h.child p) :=
  child_eq (h.push E) (fun p => E.map (h.child p))
    (E.map_comp _ _ |>.symm.trans (by rw [h.kb,E.map_comp]))
    (E.map_comp _ _ |>.symm.trans (by rw [h.ba,E.map_comp]))
    (E.map_comp _ _ |>.symm.trans (by rw [h.bf,E.map_comp])) p

end Maps
end



/-- The child arrows match the actual arrow. -/
structure Relates (t : FTag x) (u : FTag y) (g : x ⟶ y)
    (d : ∀ p, t.child p ⟶ u.child p) : Prop where
  kb : t.kb ≫ d .b = d .k ≫ u.kb
  ba : d .b ≫ u.ba = t.ba ≫ g
  bf : t.bf ≫ d .f = d .b ≫ u.bf

variable {z : D} {t : FTag x} {u : FTag y} {v : FTag z}
    {g g' : x ⟶ y} {d d' : ∀ p, t.child p ⟶ u.child p}

lemma Maps.relates (h : t.Maps u g) : t.Relates u g h.child :=
  ⟨h.kb,h.ba,h.bf⟩

namespace Relates

attribute [reassoc] kb ba bf

lemma maps (r : t.Relates u g d) : t.Maps u g :=
  Maps.mk' _ r.kb r.ba

lemma child (r : t.Relates u g d) (p) :
    r.maps.child p = d p :=
  r.maps.child_eq d r.kb r.ba r.bf p

lemma unique (r : t.Relates u g d) (s : t.Relates u g' d') (e : g = g') (p) :
    d p = d' p := by
  subst g'
  exact (r.child p).symm.trans (s.child p)

@[reassoc]
lemma ka (r : t.Relates u g d) : d .k ≫ u.ka = t.ka ≫ g := by
  rw [← u.kb_ba, ← Category.assoc, ← r.kb, Category.assoc, r.ba, t.kb_ba_assoc]

lemma congr (r : t.Relates u g d) (e : g = g') (f : ∀ p, d p = d' p) :
    t.Relates u g' d' :=
  funext f ▸ e ▸ r

lemma id (t : FTag x) : t.Relates t (𝟙 _) (fun _ => 𝟙 _) :=
  ⟨by simp,by simp,by simp⟩

lemma comp {i : y ⟶ z} {l : ∀ p, u.child p ⟶ v.child p}
    (r : t.Relates u g d) (s : u.Relates v i l) :
    t.Relates v (g ≫ i) (fun p => d p ≫ l p) :=
  ⟨by rw [r.kb_assoc,s.kb,Category.assoc],
    by rw [Category.assoc,s.ba,r.ba_assoc],
    by rw [r.bf_assoc,s.bf,Category.assoc]⟩

lemma zero (t : FTag x) (u : FTag y) : t.Relates u 0 (fun _ => 0) :=
  ⟨by simp,by simp,by simp⟩

lemma add (r : t.Relates u g d) (s : t.Relates u g' d') :
    t.Relates u (g+g') (fun p => d p + d' p) :=
  ⟨by simp [r.kb,s.kb],
    by simp [r.ba,s.ba],
    by simp [r.bf,s.bf]⟩

lemma neg (r : t.Relates u g d) : t.Relates u (-g) (fun p => -d p) :=
  ⟨by simp [r.kb],
    by simp [r.ba],
    by simp [r.bf]⟩

lemma sub (r : t.Relates u g d) (s : t.Relates u g' d') :
    t.Relates u (g-g') (fun p => d p - d' p) := by
  simp only [sub_eq_add_neg]
  exact r.add s.neg

lemma sum {I : Type*} (S : Finset I) (f : I → (x ⟶ y))
    (c : I → ∀ p, t.child p ⟶ u.child p)
    (h : ∀ i∈S, t.Relates u (f i) (c i)) :
    t.Relates u (∑ i ∈ S, f i) (fun p => ∑ i ∈ S, c i p) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using zero t u
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

lemma onward (r : t.Relates u g d) {i : x ⟶ x'} {j : y ⟶ y'} [Mono i] [Mono j]
    {g' : x' ⟶ y'} (e : i ≫ g' = g ≫ j) :
    (t.onward i).Relates (u.onward j) g' d :=
  (r.maps.onward e).relates.congr rfl (fun p => (r.maps.onward_child e _).trans (r.child p))

lemma push {C : Type*} [Category* C] [Abelian C] (E : D ⥤ C)
    [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    (r : t.Relates u g d) :
    (t.push E).Relates (u.push E) (E.map g) (fun p => E.map (d p)) :=
  (r.maps.push E).relates.congr rfl (fun p => by rw [r.maps.push_child E p,r.child])

end Relates

lemma relates_onward (t : FTag x) (g : x ⟶ x') [Mono g] :
    t.Relates (t.onward g) g (fun _ => 𝟙 _) :=
  (t.maps_onward g).relates.congr rfl (t.child_onward g)

end FTag
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal
