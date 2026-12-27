module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DawnGlassDawn

/-!
# A fitting drapery

Treat a map as paid-for if after hazing it lifts. We must do this
even at non-representable objects of the formal abelian envelope.
It would be tempting to apply the `XP` change and evaluate in gated
sensors there, but this would require extending the gated sensor to
all such formal objects.

Here is instead a simple free construction. Keep ordinary representatives;
generate paths between them in the hazy category using ordinary arrows
and (between represented vertices) `XP` arrows. A path with represented
endpoints then always compresses to an `XP` arrow: the blocks of ordinary
arrows in such a path compose to ordinary arrows eligible for `XP` change.

We package this non-recursively via "legs". Thanks to compression,
a path starting represented is always just an `XP` arrow followed by an
ordinary arrow. Thus take as Hom predicate: preserves this shape of leg.
This might admit extra paths, but it is closed under composition for free.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Log P2 _root_.CategoryTheory CategoryTheory

universe u v w h

variable {R : Realization} [R.World]

namespace Dawn

variable {H : Horizon.{u,v} R} (X : Dawn H)
    {α I : Type} (b : Budget α) (C : α × ℕ → AxBlock ℝ I)

structure Collage (_X : Dawn H) (b : Budget α) (C : α × ℕ → AxBlock ℝ I) where
  x : Seen R b.bump C
  page : Rig (saw R b.bump C) x

namespace Collage

variable {X b C} (A B : Collage X b C)

abbrev sensor := (H.haze b C).obj A.x

abbrev Good := A.page.Represented

abbrev target (h : A.Good) : Rig (X.blur b C) A.sensor :=
  X.muted A.page h

def Leg (h : A.Good) (f : A.sensor ⟶ B.sensor) : Prop :=
  ∃ (D : Collage X b C) (h' : D.Good)
    (g : A.sensor ⟶ D.sensor) (k : D.x ⟶ B.x),
    (A.target h).Lift (D.target h') g ∧ D.page.Lift B.page k ∧
      g ≫ (H.haze b C).map k = f

def Valid (f : A.sensor ⟶ B.sensor) : Prop :=
  ∀ (D : Collage X b C) (h : D.Good) (g : D.sensor ⟶ A.sensor),
    Leg D A h g → Leg D B h (g ≫ f)

lemma leg_iff (h : A.Good) (h' : B.Good) (f : A.sensor ⟶ B.sensor) :
    Leg A B h f ↔ (A.target h).Lift (B.target h') f := by
  constructor
  · rintro ⟨D,hD,g,k,u,v,rfl⟩
    exact u.comp ((X.tint_lift hD h' v).after _)
  · exact fun u => ⟨B,h',_,_,u,B.page.lift_id,by rw [(H.haze b C).map_id, Category.comp_id]⟩

lemma valid (f : A.x ⟶ B.x) (l : A.page.Lift B.page f) :
    Valid A B ((H.haze b C).map f) := by
  rintro D h _ ⟨E,hE,g,k,u,v,rfl⟩
  exact ⟨E,hE,_,_,u,v.comp l,by rw [Functor.map_comp, Category.assoc]⟩

lemma valid_iff (h : A.Good) (h' : B.Good) (f : A.sensor ⟶ B.sensor) :
    Valid A B f ↔ (A.target h).Lift (B.target h') f := by
  constructor
  · intro v
    simpa using (leg_iff A B h h' _).mp
      (v A h _ ((leg_iff A A h h _).mpr (A.target h).lift_id))
  · intro l D hD g m
    exact (leg_iff D B hD h' _).mpr (((leg_iff D A hD h g).mp m).comp l)

instance : Category (Collage X b C) where
  Hom A B := {f : A.sensor ⟶ B.sensor // Valid A B f}
  id _ := ⟨𝟙 _, fun _ _ _ l => by simpa⟩
  comp f g := ⟨f.val ≫ g.val, fun D h _ l => by
    rw [← Category.assoc]
    exact g.property D h _ (f.property D h _ l)⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

end Collage

@[instance_reducible]
def via : Collage X b C ⥤ H.Dias b where
  obj := Collage.sensor
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

variable {b C}

def hazy {x} (u : Rig (saw R b.bump C) x) :
    Rig (X.via b C) ((H.haze b C).obj x) :=
  Rig.taut (X.via b C) ⟨_,u⟩

variable {x y} {u : Rig (saw R b.bump C) x} {v : Rig (saw R b.bump C) y}
    {f : (H.haze b C).obj x ⟶ (H.haze b C).obj y}

lemma lift_hazy_iff_valid :
    (X.hazy u).Lift (X.hazy v) f ↔
      Collage.Valid (X.hazy u).rep (X.hazy v).rep f := by
  constructor
  · rintro ⟨g,rfl⟩
    change Collage.Valid _ _ (𝟙 _ ≫ g.val ≫ 𝟙 _)
    simpa using g.property
  · intro h
    exact ⟨⟨_,h⟩,(Category.id_comp _).trans (Category.comp_id _)⟩

lemma lift {g : x ⟶ y} (h : u.Lift v g) :
    (X.hazy u).Lift (X.hazy v) ((H.haze b C).map g) :=
  (lift_hazy_iff_valid _).mpr (Collage.valid (X.hazy u).rep (X.hazy v).rep g h)

lemma lift_hazy_iff (hu : u.Represented) (hv : v.Represented) :
    (X.hazy u).Lift (X.hazy v) f ↔ (X.muted u hu).Lift (X.muted v hv) f :=
  (lift_hazy_iff_valid _).trans (Collage.valid_iff (X.hazy u).rep (X.hazy v).rep hu hv f)

lemma fits_of_collage {S : Drapery.{u,v,w,h} R} (X : Dawn S.toHorizon)
    (k : ∀ {α I} {b : Budget α} {B : α × ℕ → AxBlock ℝ I} {x y}
      {u : Rig (saw R b.bump B) x} {v : Rig (saw R b.bump B) y}
      {f : (S.haze b B).obj x ⟶ (S.haze b B).obj y},
      (S.hazy u).Lift (S.hazy v) f → (X.hazy u).Lift (X.hazy v) f) :
    X.Fits :=
  fun _ _ _ _ _ _ _ _ hu hv {_} g => (X.lift_hazy_iff hu hv).mp (k g)

lemma can (hu : u.Represented) (hv : v.Represented)
    {g : x ⟶ y}
    (h : (X.tint u hu).Lift (X.tint v hv) ((H.scrub b.bump C).map g)) :
    (X.hazy u).Lift (X.hazy v) ((H.haze b C).map g) :=
  (X.lift_hazy_iff hu hv).mpr (h.after _)

end Dawn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
