module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Basic.Real.Basic


@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

namespace Cast

open Category Preadditive

/-- One-axis stage, in units of a reference width. The coordinates represent the wet
direction, dry (adjustment) direction and a spare gate. Only the wet direction
has depth; the three directions are disjoint. -/
structure Act where
  wet : ℝ
  dry : ℝ
  gate : ℝ
  live : Prop
  depth : ℝ
  positive : 0 ≤ depth
  good : ¬ live → 0 ≤ wet + dry + gate

namespace Act

structure Lower (x y : Act) : Prop where
  wet : x.wet ≤ y.wet
  dry : x.dry ≤ y.dry
  gate : x.gate ≤ y.gate
  more : x.live → y.live
  tail : x.live → x.wet - x.depth ≤ y.wet - y.depth

instance : Preorder Act where
  le := Lower
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl, id, fun _ ↦ le_rfl⟩
  le_trans _ _ _ f g := ⟨f.wet.trans g.wet, f.dry.trans g.dry, f.gate.trans g.gate,
    g.more ∘ f.more, fun h ↦ (f.tail h).trans (g.tail (f.more h))⟩

def width (x : Act) : ℝ := x.wet + x.dry + x.gate

structure Wake (x y : Act) : Prop where
  asleep : ¬ x.live
  live : y.live
  wet : x.wet = y.wet
  dry : x.dry = y.dry
  gate : x.gate = y.gate
  width : x.width = y.depth

structure Jog (x y : Act) : Prop where
  live : x.live
  wet : x.wet = y.wet
  gate : x.gate = y.gate
  depth : x.depth = y.depth

/-- Disjoint complementary cuts. -/
structure Split (x y z : Act) : Prop where
  asleep : ¬ z.live
  wet : x.wet = z.wet ∨ y.wet = z.wet
  dry : x.dry = z.dry ∨ y.dry = z.dry
  gate : x.gate = z.gate ∨ y.gate = z.gate
  width : x.width + y.width = z.width

end Act

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {X Y Z T : C}

/-- Binary sum injections; no assumption that `C` has biproducts. -/
def Delta (i : X ⟶ Z) (j : Y ⟶ Z) : Prop :=
  ∃ (p : Z ⟶ X) (q : Z ⟶ Y), i ≫ p = 𝟙 X ∧ i ≫ q = 0 ∧ j ≫ p = 0 ∧ j ≫ q = 𝟙 Y ∧
    p ≫ i + q ≫ j = 𝟙 Z

namespace Delta

variable {i : X ⟶ Z} {j : Y ⟶ Z}

theorem ext (h : Delta i j) {f g : Z ⟶ T} (h₁ : i ≫ f = i ≫ g) (h₂ : j ≫ f = j ≫ g) :
    f = g := by
  obtain ⟨p, q, _, _, _, _, h⟩ := h
  rw [← id_comp f, ← id_comp g, ← h]
  simp only [add_comp, assoc, h₁, h₂]

theorem desc (h : Delta i j) (f : X ⟶ T) (g : Y ⟶ T) : ∃ a, i ≫ a = f ∧ j ≫ a = g := by
  obtain ⟨p, q, a, b, c, d, _⟩ := h
  exact ⟨p ≫ f + q ≫ g, by simp [comp_add, ← assoc, *]⟩

def proj (h : Delta i j) : Z ⟶ X := (h.desc (𝟙 _) 0).choose

theorem i_proj (h : Delta i j) : i ≫ h.proj = 𝟙 _ := (h.desc (𝟙 _) 0).choose_spec.1

theorem j_proj (h : Delta i j) : j ≫ h.proj = 0 := (h.desc (𝟙 _) 0).choose_spec.2

theorem proj_inv {i' : T ⟶ Z} (h : Delta i j) (h' : Delta i' j) :
    (i ≫ h'.proj) ≫ (i' ≫ h.proj) = 𝟙 X := by
  have a : h'.proj ≫ i' ≫ h.proj = h.proj := h'.ext (by rw [← assoc, i_proj, id_comp]) (by
    rw [← assoc, j_proj, zero_comp, j_proj])
  rw [assoc, a, i_proj]

/-- Exchange through the common quotient by the second summand. -/
def exchange {i' : T ⟶ Z} (h : Delta i j) (h' : Delta i' j) : X ≅ T where
  hom := i ≫ h'.proj
  inv := i' ≫ h.proj
  hom_inv_id := proj_inv h h'
  inv_hom_id := proj_inv h' h

end Delta

variable (C) in
structure Player where
  obj : Act → C
  arr : ∀ {x y}, x ≤ y → (obj x ⟶ obj y)
  refl : ∀ x, arr (le_refl x) = 𝟙 _
  comp : ∀ {x y z} (f : x ≤ y) (g : y ≤ z), arr (f.trans g) = arr f ≫ arr g
  wake : ∀ {x y} (f : x ≤ y), x.Wake y → IsIso (arr f)
  jog : ∀ {x y} (f : x ≤ y), x.Jog y → IsIso (arr f)
  split : ∀ {x y z} (f : x ≤ z) (g : y ≤ z), x.Split y z → Delta (arr f) (arr g)

/-- Split jointly epi. -/
def Hits (i : X ⟶ Z) (j : Y ⟶ Z) : Prop :=
  ∃ (p : Z ⟶ X) (q : Z ⟶ Y), p ≫ i + q ≫ j = 𝟙 Z

namespace Screenplay

variable (C) in
abbrev Line (x y : Act) := ∀ F : Player C, F.obj x ⟶ F.obj y

/-- Constructed simultaneously for all players, using ringoid operations and descent
along already constructed split covers (not necessarily with constructed splitting). -/
inductive Made : ∀ {x y}, Line C x y → Prop
  | arr {x y} (f : x ≤ y) : Made (fun F ↦ F.arr f)
  | zero {x y} : Made (0 : Line C x y)
  | sub {x y} {f g : Line C x y} : Made f → Made g → Made (f - g)
  | comp {x y z} {f : Line C x y} {g : Line C y z} :
      Made f → Made g → Made (fun F ↦ f F ≫ g F)
  | descend {w x y z} {a : Line C w y} {b : Line C x y} {f : Line C y z} :
      Made a → Made b → (∀ F, Hits (a F) (b F)) →
      Made (fun F ↦ a F ≫ f F) → Made (fun F ↦ b F ≫ f F) → Made f

variable (C) in
def lines (x y : Act) : AddSubgroup (Line C x y) :=
  AddSubgroup.ofSub {f | Made f} ⟨_, Made.zero⟩ (fun _ hf _ hg ↦ by
    rw [← sub_eq_add_neg]; exact Made.sub hf hg)

end Screenplay

open Screenplay

/-- A copy of `Act` carrying the constructed category. -/
structure Mark (C : Type u) where act : Act

instance : Category (Mark C) where
  Hom x y := ↥(lines C x.act y.act)
  id x := ⟨fun F ↦ 𝟙 _, show Made _ from by
    simpa only [Player.refl] using Made.arr (C := C) (le_refl x.act)⟩
  comp f g := ⟨_, Made.comp f.2 g.2⟩
  id_comp _ := Subtype.ext (funext fun _ ↦ id_comp _)
  comp_id _ := Subtype.ext (funext fun _ ↦ comp_id _)
  assoc _ _ _ := Subtype.ext (funext fun _ ↦ assoc ..)

instance : Preadditive (Mark C) where
  homGroup x y := inferInstanceAs (AddCommGroup ↥(lines C x.act y.act))
  add_comp _ _ _ _ _ _ := Subtype.ext (funext fun _ ↦ add_comp ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (funext fun _ ↦ comp_add ..)

variable (C) in
abbrev mark (x : Act) : Mark C := ⟨x⟩

variable (C) in
abbrev Hop (x y : Act) := mark C x ⟶ mark C y

variable {w x y z : Act}

def step (f : x ≤ y) : Hop C x y := ⟨_, Made.arr f⟩

def Player.play (F : Player C) (f : Hop C x y) : F.obj x ⟶ F.obj y := f.1 F

namespace Player

variable (F : Player C)

@[simp] theorem play_step (h : x ≤ y) : F.play (step h) = F.arr h := by rfl

@[simp] theorem play_id : F.play (𝟙 (mark C x)) = 𝟙 _ := by rfl

@[simp] theorem play_comp (f : Hop C x y) (g : Hop C y z) :
    F.play (f ≫ g) = F.play f ≫ F.play g := by rfl

@[simp] theorem play_zero : F.play (0 : Hop C x y) = 0 := by rfl

@[simp] theorem play_add (f g : Hop C x y) : F.play (f + g) = F.play f + F.play g := by rfl

@[simp] theorem play_sub (f g : Hop C x y) : F.play (f - g) = F.play f - F.play g := by rfl

end Player

theorem hop_ext {f g : Hop C x y} (h : ∀ F : Player C, F.play f = F.play g) :
    f = g := Subtype.ext (funext h)

@[simp] theorem step_refl : step (le_refl x) = 𝟙 (mark C x) :=
  hop_ext fun F ↦ F.refl x

@[reassoc (attr := simp)] theorem step_comp (f : x ≤ y) (g : y ≤ z) :
    step f ≫ step g = step (C := C) (f.trans g) :=
  hop_ext fun F ↦ (F.comp f g).symm

/-- Descent in the constructed category. -/
private theorem hop_descend (f : Line C y z) (a : Hop C w y) (b : Hop C x y)
    (h : ∀ F : Player C, Hits (F.play a) (F.play b))
    (i : Hop C w z) (j : Hop C x z)
    (ha : ∀ F, F.play a ≫ f F = F.play i) (hb : ∀ F, F.play b ≫ f F = F.play j) :
    Made f := by
  exact Made.descend a.2 b.2 h ((funext ha).symm ▸ i.2) ((funext hb).symm ▸ j.2)

theorem hop_iso (a : Hop C x y) (h : ∀ F : Player C, IsIso (F.play a)) :
    IsIso a := by
  have h' : ∀ F : Player C, Hits (F.play a) (F.play a) :=
    fun F ↦ ⟨inv (F.play a), 0, by simp⟩
  let b : Hop C y x := ⟨fun F ↦ inv (F.play a), hop_descend _ a a h' (𝟙 _) (𝟙 _)
    (fun F ↦ IsIso.hom_inv_id (F.play a)) (fun F ↦ IsIso.hom_inv_id (F.play a))⟩
  exact ⟨b, hop_ext (fun F ↦ IsIso.hom_inv_id (F.play a)),
    hop_ext (fun F ↦ IsIso.inv_hom_id (F.play a))⟩

theorem hop_delta (a : Hop C x z) (b : Hop C y z)
    (h : ∀ F : Player C, Delta (F.play a) (F.play b)) : Delta a b := by
  choose p q ap aq bp bq tot using h
  have hit := fun F ↦ show Hits _ _ from ⟨p F, q F, tot F⟩
  exact ⟨⟨p, hop_descend p a b hit (𝟙 _) 0 ap bp⟩,
    ⟨q, hop_descend q a b hit 0 (𝟙 _) aq bq⟩, hop_ext ap, hop_ext aq, hop_ext bp,
    hop_ext bq, hop_ext tot⟩

theorem step_wake (f : x ≤ y) (h : x.Wake y) : IsIso (step (C := C) f) :=
  hop_iso _ fun F ↦ F.wake f h

theorem step_jog (f : x ≤ y) (h : x.Jog y) : IsIso (step (C := C) f) :=
  hop_iso _ fun F ↦ F.jog f h

theorem step_split (f : x ≤ z) (g : y ≤ z) (h : x.Split y z) :
    Delta (step (C := C) f) (step g) :=
  hop_delta _ _ fun F ↦ F.split f g h

@[elab_as_elim]
theorem hop_induction {motive : ∀ {x y}, Hop C x y → Prop}
    (arr : ∀ {x y} (f : x ≤ y), motive (step f))
    (zero : ∀ {x y}, motive (0 : Hop C x y))
    (sub : ∀ {x y} (f g : Hop C x y), motive f → motive g → motive (f - g))
    (comp : ∀ {x y z} (f : Hop C x y) (g : Hop C y z),
      motive f → motive g → motive (f ≫ g))
    (descend : ∀ {w x y z} (a : Hop C w y) (b : Hop C x y) (f : Hop C y z),
      (∀ F : Player C, Hits (F.play a) (F.play b)) →
      motive a → motive b → motive (a ≫ f) → motive (b ≫ f) → motive f)
    (f : Hop C x y) :
    motive f := by
  suffices ∀ (g : Line C x y) (h : Made g), motive ⟨g, h⟩ from this f.1 f.2
  intro g h
  clear f
  induction h with
  | arr f => exact arr f
  | zero => exact zero
  | sub _ _ ih ig => exact sub _ _ ih ig
  | comp _ _ ih ig => exact comp _ _ ih ig
  | descend _ _ hits _ _ ia ib p q =>
      refine descend _ _ _ ?_ ia ib ?_ ?_
      · exact hits
      · exact p
      · exact q

theorem Hits.ext {i : X ⟶ Z} {j : Y ⟶ Z} (h : Hits i j) {f g : Z ⟶ T}
    (hi : i ≫ f = i ≫ g) (hj : j ≫ f = j ≫ g) : f = g := by
  obtain ⟨p, q, h⟩ := h
  rw [← id_comp f, ← id_comp g, ← h]
  simp only [add_comp, assoc, hi, hj]

universe v' u'
variable {D : Type u'} [Category.{v'} D] [Preadditive D]

variable (C D) in
/-- Also used to pass naturality through the metric ultraproduct. -/
structure Troupe where
  obj : Act → D
  map : ∀ {x y}, Hop C x y → (obj x ⟶ obj y)
  zero : ∀ {x y}, map (0 : Hop C x y) = 0
  sub : ∀ {x y} (f g : Hop C x y), map (f - g) = map f - map g
  comp : ∀ {x y z} (f : Hop C x y) (g : Hop C y z), map (f ≫ g) = map f ≫ map g
  hits : ∀ {x y z} (a : Hop C x z) (b : Hop C y z),
    (∀ F : Player C, Hits (F.play a) (F.play b)) → Hits (map a) (map b)

theorem Troupe.nat (F G : Troupe C D) (η : ∀ x, F.obj x ⟶ G.obj x)
    (natural : ∀ {x y} (h : x ≤ y), F.map (step h) ≫ η y = η x ≫ G.map (step h))
    (f : Hop C x y) : F.map f ≫ η y = η x ≫ G.map f := by
  induction f using hop_induction with
  | arr f => exact natural f
  | zero => rw [F.zero, G.zero, zero_comp, comp_zero]
  | sub _ _ p q => rw [F.sub, G.sub, sub_comp, p, q, comp_sub]
  | comp _ _ p q => rw [F.comp, G.comp, assoc, q, ← assoc, p, assoc]
  | descend a b f hit ha hb haf hbf =>
      apply (F.hits a b hit).ext
      · rw [← assoc, ← F.comp, haf, G.comp, ← assoc, ← ha, assoc]
      · rw [← assoc, ← F.comp, hbf, G.comp, ← assoc, ← hb, assoc]

def Player.troupe (F : Player C) : Troupe C C where
  obj := F.obj
  map := F.play
  zero := F.play_zero
  sub := F.play_sub
  comp := F.play_comp
  hits _ _ h := h F

theorem Player.nat (F G : Player C) (η : ∀ x, F.obj x ⟶ G.obj x)
    (natural : ∀ {x y} (h : x ≤ y), F.arr h ≫ η y = η x ≫ G.arr h)
    (f : Hop C x y) : F.play f ≫ η y = η x ≫ G.play f :=
  F.troupe.nat G.troupe η natural f

end Cast

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
