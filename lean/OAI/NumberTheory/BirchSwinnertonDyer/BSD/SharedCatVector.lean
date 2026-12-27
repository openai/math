module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd

/-!
# Vector calculus

We use vectors (arrows from a designated object) to streamline coherence
and naturality statements via elementwise language. The predicate
`Vec.Span` packages a detection principle that can be iterated through a
tree of external products.

* `[HasVectors C]`, object `vunit C`; `Vec X`, `v.hom`, `Vec.mk`,
  `Vec.one`, `v.ap f`.
* `[Vec.Push F]` equips the functor with a unit iso, `Vec.push F v`.
* `[Vec.Prod μ]` similarly for `BiAdd`, `Vec.prod μ v w`.
* `[VectorSpan C]` equips with a predicate `Vec.Span : Set (Vec X) → Prop`.
  A spanning set detects arrows to any spanned object (one with a spanning
  set). `[VectorSpanned C]` says all objects spanned.
* `[Vec.SpanPush F]`, `[Vec.SpanProd μ]`: images of spanning sets span.

For `Push`, `Prod` instances be mindful of diamonds (definitionally equal
functors); in particular we do NOT automatically infer identity or composite pushes.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD
open SharedCat

class HasVectors (C : Type*) where
  unit : C

abbrev vunit (C : Type*) [HasVectors C] : C := HasVectors.unit

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [HasVectors A] [HasVectors B] [HasVectors C]
  {X X' X'' : A} {Y Y' : B}

def Vec (X : A) := vunit A ⟶ X

namespace Vec

def hom (v : Vec X) : vunit A ⟶ X := v
def mk (f : vunit A ⟶ X) : Vec X := f

@[simp] theorem hom_mk (f : vunit A ⟶ X) : (mk f).hom = f := rfl
@[simp] theorem mk_hom (v : Vec X) : mk v.hom = v := rfl

@[ext] theorem ext {v w : Vec X} (h : v.hom = w.hom) : v = w := h

def one : Vec (vunit A) := mk (𝟙 _)

def ap (f : X ⟶ X') (v : Vec X) : Vec X' := mk (v.hom ≫ f)

@[simp] theorem hom_ap (f : X ⟶ X') (v : Vec X) :
    (v.ap f).hom = v.hom ≫ f := rfl
@[simp] theorem hom_one : (one : Vec (vunit A)).hom = 𝟙 _ := rfl

@[simp] theorem ap_id (v : Vec X) : v.ap (𝟙 X) = v := ext (by simp)
@[simp] theorem ap_comp (f : X ⟶ X') (g : X' ⟶ X'') (v : Vec X) :
    v.ap (f ≫ g) = (v.ap f).ap g := ext (by simp)

theorem ap_one (f : vunit A ⟶ X) : one.ap f = mk f := ext (by simp)

theorem ap_injective (f : X ⟶ X') [Mono f] : Function.Injective (ap f) :=
  fun _ _ h => ext ((cancel_mono f).mp (congrArg hom h))

@[simp] theorem ap_inv_ap_hom (e : X ≅ X') (v : Vec X) : (v.ap e.hom).ap e.inv = v :=
  ext (by simp)
@[simp] theorem ap_hom_ap_inv (e : X ≅ X') (v : Vec X') : (v.ap e.inv).ap e.hom = v :=
  ext (by simp)

section Add
variable [Preadditive A] {ι : Type*}

instance : AddCommGroup (Vec X) := inferInstanceAs (AddCommGroup (vunit A ⟶ X))

@[simp] theorem hom_zero : (0 : Vec X).hom = 0 := rfl
@[simp] theorem hom_add (v w : Vec X) : (v+w).hom = v.hom + w.hom := rfl
@[simp] theorem hom_neg (v : Vec X) : (-v).hom = -v.hom := rfl
@[simp] theorem hom_sub (v w : Vec X) : (v-w).hom = v.hom - w.hom := rfl
@[simp] theorem hom_sum (s : Finset ι) (v : ι → Vec X) :
    (∑ i ∈ s, v i).hom = ∑ i ∈ s, (v i).hom := rfl

@[simp] theorem zero_ap (f : X ⟶ X') : ap f 0 = 0 := ext (by simp)
@[simp] theorem add_ap (v w : Vec X) (f : X ⟶ X') :
    ap f (v+w) = ap f v + ap f w := ext (by simp)
@[simp] theorem neg_ap (v : Vec X) (f : X ⟶ X') :
    ap f (-v) = -ap f v := ext (by simp)
@[simp] theorem sub_ap (v w : Vec X) (f : X ⟶ X') :
    ap f (v-w) = ap f v - ap f w := ext (by simp)
@[simp] theorem sum_ap (s : Finset ι) (v : ι → Vec X) (f : X ⟶ X') :
    ap f (∑ i ∈ s, v i) = ∑ i ∈ s, ap f (v i) := ext (by simp [Preadditive.sum_comp])

@[simp] theorem ap_zero (v : Vec X) : ap (0 : X ⟶ X') v = 0 := ext (by simp)
@[simp] theorem ap_add (f g : X ⟶ X') (v : Vec X) :
    ap (f+g) v = ap f v + ap g v := ext (by simp)
@[simp] theorem ap_neg (f : X ⟶ X') (v : Vec X) : ap (-f) v = -ap f v := ext (by simp)
@[simp] theorem ap_sub (f g : X ⟶ X') (v : Vec X) :
    ap (f-g) v = ap f v - ap g v := ext (by simp)
@[simp] theorem ap_sum (s : Finset ι) (f : ι → (X ⟶ X')) (v : Vec X) :
    ap (∑ i ∈ s, f i) v = ∑ i ∈ s, ap (f i) v := ext (by simp [Preadditive.comp_sum])

end Add

/-- Pointed functor. The operation is redundant data to allow choosing
convenient definitional reductions; e.g., for identity. -/
class Push (F : A ⥤ B) where
  iso : vunit B ≅ F.obj (vunit A)
  op {X : A} : Vec X → Vec (F.obj X)
  law {X : A} (v : Vec X) : (op v).hom = iso.hom ≫ F.map v.hom

abbrev Push.ofIso {F : A ⥤ B} (iso : vunit B ≅ F.obj (vunit A)) : Push F :=
  ⟨iso, fun v => Vec.mk (iso.hom ≫ F.map v.hom), fun _ => rfl⟩

section
variable (F : A ⥤ B) [Push F]

def pushIso : vunit B ≅ F.obj (vunit A) := Push.iso
def push : Vec X → Vec (F.obj X) := Push.op

theorem hom_push (v : Vec X) :
    (push F v).hom = (pushIso F).hom ≫ F.map v.hom := Push.law v

@[simp] theorem push_ap (v : Vec X) (f : X ⟶ X') :
    (push F v).ap (F.map f) = push F (v.ap f) := ext (by simp [hom_push])

theorem push_one : push F one = mk (pushIso F).hom := ext (by simp [hom_push])

theorem push_injective [F.Faithful] : Function.Injective (push F (X := X)) := by
  intro v w h
  apply ext
  apply F.map_injective
  rw [← cancel_epi (pushIso F).hom, ← hom_push, ← hom_push, h]

theorem push_surjective [F.Full] : Function.Surjective (push F (X := X)) := by
  intro v
  exact ⟨mk (F.preimage ((pushIso F).inv ≫ v.hom)), ext (by simp [hom_push])⟩

variable (A) in
abbrev pushId : Push (𝟭 A) := ⟨Iso.refl _, fun v => v, by simp⟩

theorem push_id (v : Vec X) : letI := pushId A; push (𝟭 A) v = v := rfl

@[instance_reducible]
def pushComp (G : B ⥤ C) [Push G] : Push (F ⋙ G) where
  iso := pushIso G ≪≫ G.mapIso (pushIso F)
  op v := push G (push F v)
  law v := by erw [hom_push G, hom_push F]; simp

theorem push_comp (G : B ⥤ C) [Push G] (v : Vec X) :
    letI := pushComp F G
    push (F ⋙ G) v = push G (push F v) := rfl

end

section PushAdd
variable [Preadditive A] [Preadditive B] (F : A ⥤ B) [Push F] [F.Additive]

def pushAdd : Vec X →+ Vec (F.obj X) :=
  AddMonoidHom.mk' (push F) (by intros; exact ext (by simp [hom_push]))

@[simp] theorem push_zero : push F (0 : Vec X) = 0 := map_zero (pushAdd F)
@[simp] theorem push_add (v w : Vec X) : push F (v+w) = push F v + push F w :=
  map_add (pushAdd F) _ _
@[simp] theorem push_neg (v : Vec X) : push F (-v) = -push F v := map_neg (pushAdd F) _
@[simp] theorem push_sub (v w : Vec X) : push F (v-w) = push F v - push F w :=
  map_sub (pushAdd F) _ _
@[simp] theorem push_sum {ι : Type*} (s : Finset ι) (v : ι → Vec X) :
    push F (∑ i ∈ s, v i) = ∑ i ∈ s, push F (v i) := map_sum (pushAdd F) ..

end PushAdd

section
variable [Preadditive A] [Preadditive B] [Preadditive C]

class Prod (μ : BiAdd A B C) where
  iso : vunit C ≅ μ.obj (vunit A) (vunit B)
  op {X : A} {Y : B} : Vec X → Vec Y → Vec (μ.obj X Y)
  law {X : A} {Y : B} (v : Vec X) (w : Vec Y) :
    (op v w).hom = iso.hom ≫ μ.map v.hom w.hom

abbrev Prod.ofIso {μ : BiAdd A B C} (iso : vunit C ≅ μ.obj (vunit A) (vunit B)) : Prod μ :=
  ⟨iso, fun v w => Vec.mk (iso.hom ≫ μ.map v.hom w.hom), fun _ _ => rfl⟩

variable (μ : BiAdd A B C) [Prod μ]

def prodIso : vunit C ≅ μ.obj (vunit A) (vunit B) := Prod.iso
def prod : Vec X → Vec Y → Vec (μ.obj X Y) := Prod.op

theorem hom_prod (v : Vec X) (w : Vec Y) :
    (prod μ v w).hom = (prodIso μ).hom ≫ μ.map v.hom w.hom := Prod.law v w

@[simp] theorem prod_ap (v : Vec X) (w : Vec Y) (f : X ⟶ X') (g : Y ⟶ Y') :
    (prod μ v w).ap (μ.map f g) = prod μ (v.ap f) (w.ap g) :=
  ext (by simp [hom_prod, μ.map_comp])

theorem prod_one_one : prod μ one one = mk (prodIso μ).hom := ext (by simp [hom_prod])

instance : Prod μ.flip := ⟨prodIso μ, fun v w => prod μ w v, fun v w => hom_prod μ w v⟩

@[simp] theorem prod_flip (w : Vec Y) (v : Vec X) :
    prod μ.flip w v = prod μ v w := rfl

def prodAdd₁ (w : Vec Y) : Vec X →+ Vec (μ.obj X Y) :=
  AddMonoidHom.mk' (fun v => prod μ v w) (by intros; exact ext (by simp [hom_prod, μ.map_add₁]))

def prodAdd₂ (v : Vec X) : Vec Y →+ Vec (μ.obj X Y) :=
  prodAdd₁ μ.flip v

variable (w : Vec Y)
@[simp] theorem prod_zero₁ :
    prod μ (0 : Vec X) w = 0 :=
  map_zero (prodAdd₁ μ w)
@[simp] theorem prod_add₁ (x y : Vec X) :
    prod μ (x + y) w = prod μ x w + prod μ y w :=
  map_add (prodAdd₁ μ w) _ _
@[simp] theorem prod_neg₁ (x : Vec X) :
    prod μ (-x) w = -prod μ x w :=
  map_neg (prodAdd₁ μ w) _
@[simp] theorem prod_sub₁ (x y : Vec X) :
    prod μ (x - y) w = prod μ x w - prod μ y w :=
  map_sub (prodAdd₁ μ w) _ _
@[simp] theorem prod_sum₁ {ι : Type*} (s : Finset ι) (x : ι → Vec X) :
    prod μ (∑ i ∈ s, x i) w = ∑ i ∈ s, prod μ (x i) w :=
  map_sum (prodAdd₁ μ w) _ _

variable (v : Vec X)
@[simp] theorem prod_zero₂ :
    prod μ v (0 : Vec Y) = 0 :=
  map_zero (prodAdd₂ μ v)
@[simp] theorem prod_add₂ (x y : Vec Y) :
    prod μ v (x + y) = prod μ v x + prod μ v y :=
  map_add (prodAdd₂ μ v) _ _
@[simp] theorem prod_neg₂ (x : Vec Y) :
    prod μ v (-x) = -prod μ v x :=
  map_neg (prodAdd₂ μ v) _
@[simp] theorem prod_sub₂ (x y : Vec Y) :
    prod μ v (x - y) = prod μ v x - prod μ v y :=
  map_sub (prodAdd₂ μ v) _ _
@[simp] theorem prod_sum₂ {ι : Type*} (s : Finset ι) (x : ι → Vec Y) :
    prod μ v (∑ i ∈ s, x i) = ∑ i ∈ s, prod μ v (x i) :=
  map_sum (prodAdd₂ μ v) _ _

end
end Vec

class VectorSpan (A : Type*) [Category* A] [HasVectors A] where
  spans {X : A} : Set (Vec X) → Prop
  unit : spans {(Vec.one : Vec (vunit A))}
  mono {X : A} {s t : Set (Vec X)} : spans s → s ⊆ t → spans t
  iso {X Y : A} {s : Set (Vec X)} : spans s → (e : X ≅ Y) → spans (Vec.ap e.hom '' s)
  detect {X Y : A} {s : Set (Vec X)} {f g : X ⟶ Y} :
    spans s → spans (Set.univ : Set (Vec Y)) → (∀ v ∈ s, v.ap f = v.ap g) → f = g

variable [VectorSpan A] [VectorSpan B] [VectorSpan C]

def Vec.Span : Set (Vec X) → Prop := VectorSpan.spans

abbrev Vec.Spanned (X : A) := Span (Set.univ : Set (Vec X))

class VectorSpanned (A : Type*) [Category* A] [HasVectors A] [VectorSpan A] : Prop where
  all (X : A) : Vec.Spanned X

namespace Vec
variable {s t : Set (Vec X)}

theorem span_one : Span {(one : Vec (vunit A))} := VectorSpan.unit

theorem Span.mono (h : Span s) (le : s ⊆ t) : Span t := VectorSpan.mono h le

theorem Span.spanned (h : Span s) : Spanned X := h.mono (Set.subset_univ _)

theorem Span.iso (h : Span s) (e : X ≅ X') : Span (ap e.hom '' s) := VectorSpan.iso h e

theorem Spanned.of_iso (h : Spanned X) (e : X ≅ X') : Spanned X' := (h.iso e).spanned

theorem Span.ext (h : Span s) (h' : Spanned X') {f g : X ⟶ X'}
    (e : ∀ v ∈ s, v.ap f = v.ap g) : f = g := VectorSpan.detect h h' e

theorem span_univ [VectorSpanned A] (X : A) : Span (Set.univ : Set (Vec X)) :=
  VectorSpanned.all X

theorem hom_ext [VectorSpanned A] {f g : X ⟶ X'}
    (h : ∀ v : Vec X, v.ap f = v.ap g) : f = g :=
  (span_univ X).ext (span_univ X') (fun v _ => h v)

class SpanPush (F : A ⥤ B) [Push F] : Prop where
  map {X : A} {s : Set (Vec X)} : Span s → Span (push F '' s)

theorem Span.push (h : Span s) (F : A ⥤ B) [Push F] [SpanPush F] :
    Span (Vec.push F '' s) := SpanPush.map h

variable (A) in
theorem spanPush_id : letI := pushId A; SpanPush (𝟭 A) := by
  let := pushId A
  exact ⟨fun h => h.mono (fun v hv => ⟨v,hv,rfl⟩)⟩

theorem spanPush_comp (F : A ⥤ B) (G : B ⥤ C) [Push F] [Push G]
    [SpanPush F] [SpanPush G] :
    letI := pushComp F G
    SpanPush (F ⋙ G) := by
  let := pushComp F G
  constructor
  intro X s h
  apply ((h.push F).push G).mono
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  exact ⟨v,hv,rfl⟩

variable [Preadditive A] [Preadditive B] [Preadditive C]

class SpanProd (μ : BiAdd A B C) [Prod μ] : Prop where
  map {X : A} {Y : B} {s : Set (Vec X)} {t : Set (Vec Y)} :
    Span s → Span t → Span (Set.image2 (prod μ) s t)

variable {t : Set (Vec Y)}

theorem Span.prod (hs : Span s) (ht : Span t) (μ : BiAdd A B C) [Prod μ] [SpanProd μ] :
    Span (Set.image2 (Vec.prod μ) s t) := SpanProd.map hs ht

instance (μ : BiAdd A B C) [Prod μ] [SpanProd μ] : SpanProd μ.flip where
  map ht hs := (hs.prod ht μ).mono (by
    rintro _ ⟨v,hv,w,hw,rfl⟩
    exact ⟨w,hw,v,hv,rfl⟩)

end Vec
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
