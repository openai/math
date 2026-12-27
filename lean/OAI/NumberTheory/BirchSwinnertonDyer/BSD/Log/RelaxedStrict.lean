module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP

/-!
# Working with unlicensed charts

A chart may be compatible without being licensed. When the tautological
chart is compatible we call the object `RelaxedStrict`. Similarly to
`IsConcrete`, this lets us work directly in raw matrices. We give also a
saturation procedure (license the tautological chart whenever compatible),
strict under pullback.

Also `VP.rename`: replace the underlying raw family via a pointwise
supported isomorphism.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log

variable {R : Type*} [Ring R] {I J : Type} {L : Plot R} {b : Budget I} {c : Budget J}
  {S : I → Subring R} {T : J → Subring R}

namespace VP

section Charts

variable {X Y Z : I → Raw R}
  {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
  {p : ∀ i, Presentation (X i)} {q : ∀ i, Presentation (Y i)}
  {r : ∀ i, Presentation (Z i)}

lemma chart_join (hf : L.Good b (present p q f)) (hg : L.Good b (present q r g)) :
    L.Good b (present p r (fun i => f i ≫ g i)) :=
  (hg.mul hf).congr fun i => (Presentation.encode_comp (p i) (q i) (r i) (f i) (g i)).symm

variable {p' : ∀ i, Presentation (X i)} {q' : ∀ i, Presentation (Y i)}

lemma switch_in (hp : L.Good b (present p' p (fun _ => 𝟙 _))) (hf : L.Good b (present p q f)) :
    L.Good b (present p' q f) := by simpa only [Category.id_comp] using VP.chart_join hp hf

lemma switch_out (hq : L.Good b (present q q' (fun _ => 𝟙 _))) (hf : L.Good b (present p q f)) :
    L.Good b (present p q' f) := by simpa only [Category.comp_id] using VP.chart_join hf hq

/-- The compatibility test. -/
def Agrees (L : Plot R) (b : Budget I) (l : (∀ i, Presentation (X i)) → Prop)
    (p : ∀ i, Presentation (X i)) : Prop :=
  ∀ ⦃p'⦄, l p' →
    L.Good b (present p p' (fun _ => 𝟙 _)) ∧ L.Good b (present p' p (fun _ => 𝟙 _))

abbrev tautFam (X : I → Raw R) := fun i => Presentation.taut (X i)

lemma present_from_taut (p : ∀ i, Presentation (X i)) :
    present (tautFam X) p (fun _ => 𝟙 _) = matrices (fun i => (p i).i) := by
  funext i
  simp only [present, Presentation.encode, Category.id_comp, Proj.Hom.matrix_comp]
  exact (p i).i.right_matrix

lemma present_to_taut (p : ∀ i, Presentation (X i)) :
    present p (tautFam X) (fun _ => 𝟙 _) = matrices (fun i => (p i).p) := by
  funext i
  simp only [present, Presentation.encode, Category.id_comp, Proj.Hom.matrix_comp]
  exact (p i).p.left_matrix

end Charts

variable {X Y : VP L b S}

/-- A compatible chart. Not required supported. -/
@[instance_reducible]
def Compatible (X : VP L b S) := Agrees L b X.Licensed

variable {p p' : ∀ i, Presentation (X.raw i)} {q : ∀ i, Presentation (Y.raw i)}

lemma Licensed.compatible (hp : X.Licensed p) : X.Compatible p :=
  fun _ h => ⟨X.compare hp h, X.compare h hp⟩

lemma Compatible.test (hp' : X.Licensed p')
    (h₁ : L.Good b (present p p' (fun _ => 𝟙 _)))
    (h₂ : L.Good b (present p' p (fun _ => 𝟙 _))) :
    X.Compatible p :=
  fun _ h => ⟨switch_in h₁ (X.compare hp' h), switch_in (X.compare h hp') h₂⟩

lemma Compatible.compare (hp : X.Compatible p) (hp' : X.Compatible p') :
    L.Good b (present p p' (fun _ => 𝟙 _)) := by
  obtain ⟨_,h⟩ := X.has
  exact switch_in (hp h).1 (hp' h).2

lemma good_iff_compatible (hp : X.Compatible p) (hq : Y.Compatible q)
    (f : ∀ i, X.raw i ⟶ Y.raw i) :
    Good X Y f ↔ L.Good b (present p q f) := by
  constructor
  · obtain ⟨_,hx⟩ := X.has
    obtain ⟨_,hy⟩ := Y.has
    exact fun h => switch_in (hp hx).1 (switch_out (hq hy).2 (h hx hy))
  · exact fun h _ _ hx hy => switch_in (hp hx).2 (switch_out (hq hy).1 h)

variable (r : J → I) (le : (b.comp r).Le c) (hS : ∀ j, S (r j) ≤ T j)

lemma Compatible.pull (hp : X.Compatible p) :
    ((VP.pull r le hS).obj X).Compatible (fun j => p (r j)) := by
  obtain ⟨_,hx⟩ := X.has
  exact Compatible.test (X.license_pull hx r le) ((hp hx).1.reindex r le) ((hp hx).2.reindex r le)

/-- The tautological chart is compatible. -/
@[instance_reducible]
def RelaxedStrict (X : VP L b S) : Prop :=
  X.Compatible (tautFam X.raw)

lemma RelaxedStrict.test (hp : X.Licensed p)
    (hi : L.Good b (matrices (fun i => (p i).i)))
    (hr : L.Good b (matrices (fun i => (p i).p))) : X.RelaxedStrict :=
  Compatible.test hp (by rw [present_from_taut]; exact hi) (by rw [present_to_taut]; exact hr)

lemma RelaxedStrict.charts (h : X.RelaxedStrict) (hp : X.Licensed p) :
    L.Good b (matrices (fun i => (p i).i)) ∧ L.Good b (matrices (fun i => (p i).p)) := by
  rw [← present_from_taut, ← present_to_taut]
  exact h hp

lemma good_iff_relaxedStrict (hx : X.RelaxedStrict) (hy : Y.RelaxedStrict)
    (f : ∀ i, X.raw i ⟶ Y.raw i) :
    Good X Y f ↔ L.Good b (matrices f) := by
  rw [good_iff_compatible hx hy f, present_taut]

lemma RelaxedStrict.good (h : X.RelaxedStrict) : L.Good b (pmatrix X.raw) :=
  (good_iff_relaxedStrict h h _).mp Good.id

lemma IsConcrete.relaxedStrict (h : X.IsConcrete) : X.RelaxedStrict :=
  Licensed.compatible h

lemma RelaxedStrict.pull (h : X.RelaxedStrict) : ((VP.pull r le hS).obj X).RelaxedStrict :=
  Compatible.pull r le hS h

/-- Saturation with respect to just the tautological chart. -/
def Saturated (X : VP L b S) : Prop :=
  ∀ {J : Type} (r : J → I) {c} (le : (b.comp r).Le c),
    ((reparam r le).obj X).RelaxedStrict → ((reparam r le).obj X).IsConcrete

lemma Saturated.concrete (h : X.Saturated) : X.RelaxedStrict → X.IsConcrete :=
  h (fun i => i) .rfl

lemma Saturated.pull (h : X.Saturated) : ((VP.pull r le hS).obj X).Saturated :=
  fun s _ e => h (fun k => r (s k)) (le.then e)

lemma IsConcrete.saturated (h : X.IsConcrete) : X.Saturated := by
  intro J r c le _
  exact X.license_pull h r le

/-! ## Adjoining tautological licenses -/

def AddTaut {X : I → Raw R} (L : Plot R) (b : Budget I)
    (l : (∀ i, Presentation (X i)) → Prop) (p : ∀ i, Presentation (X i)) : Prop :=
  l p ∨ (Agrees L b l p ∧ p = tautFam X)

lemma AddTaut.compatible (hp : AddTaut L b X.Licensed p) : X.Compatible p := by
  rcases hp with h | h
  · exact h.compatible
  · exact h.1

@[instance_reducible]
def satObj (X : VP L b S) : VP L b S where
  raw := X.raw
  over := X.over
  license r c le := AddTaut L c (X.license r c le)
  has := X.has.imp (fun _ h => Or.inl h)
  supported := by
    rintro J r c le p (h|⟨_,rfl⟩) j
    · exact X.supported h j
    · exact (Presentation.taut_over ..).mpr (X.over _)
  compare := by
    intro J r c le p q hp hq
    exact (AddTaut.compatible (X := (reparam r le).obj X) hp).compare (AddTaut.compatible hq)
  license_pull := by
    rintro J K r c le p (h|⟨h,rfl⟩) s d hd
    · exact Or.inl (X.license_pull h s hd)
    · exact Or.inr ⟨Compatible.pull (X := (reparam r le).obj X)
        s hd (fun _ => le_refl _) h,rfl⟩

lemma Licensed.sat (h : X.Licensed p) : X.satObj.Licensed p := Or.inl h

lemma sat_concrete (h : X.RelaxedStrict) : X.satObj.IsConcrete := Or.inr ⟨h,rfl⟩

lemma sat_concrete_iff : X.satObj.IsConcrete ↔ X.RelaxedStrict :=
  ⟨fun h => AddTaut.compatible h, sat_concrete⟩

lemma sat_saturated (X : VP L b S) : X.satObj.Saturated := by
  intro J r c le h
  exact sat_concrete (X := (reparam r le).obj X) (fun _ hp => h hp.sat)

@[instance_reducible]
def saturate : VP L b S ⥤ VP L b S where
  obj := satObj
  map {X Y} f := ⟨f.raw, f.over, by
    obtain ⟨p,hp⟩ := X.has
    obtain ⟨q,hq⟩ := Y.has
    exact Good.test (Licensed.sat hp) (Licensed.sat hq) (f.good hp hq)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (saturate (L := L) (b := b) (S := S)).Additive where
  map_add := rfl

def satIso (X : VP L b S) : X ≅ X.satObj where
  hom := ⟨fun _ => 𝟙 _, fun i => (X.over i).id, by
    obtain ⟨p,hp⟩ := X.has
    exact Good.test hp (Licensed.sat hp) (X.compare hp hp)⟩
  inv := ⟨fun _ => 𝟙 _, fun i => (X.over i).id, by
    obtain ⟨p,hp⟩ := X.has
    exact Good.test (Licensed.sat hp) hp (X.compare hp hp)⟩
  hom_inv_id := Hom.ext fun _ => Category.id_comp _
  inv_hom_id := Hom.ext fun _ => Category.id_comp _

lemma saturate_pull : pull (L := L) r le hS ⋙ saturate = saturate ⋙ pull r le hS := rfl

end VP

/-! ## Renaming -/

namespace Presentation

variable {X Y : Raw R} (e : X ≅ Y)

@[instance_reducible]
def slide (a : Presentation X) : Presentation Y where
  n := a.n
  i := e.inv ≫ a.i
  p := a.p ≫ e.hom
  ip := by rw [Category.assoc, a.ip_assoc, Iso.inv_hom_id]

lemma slide_over (a : Presentation X) (s : Subring R)
    (he : e.hom.over s ∧ e.inv.over s) (ha : a.over s) : (slide e a).over s :=
  ⟨he.2.comp ha.1, ha.2.comp he.1⟩

lemma slide_encode (a b : Presentation X) :
    (slide e a).encode (slide e b) (𝟙 _) = a.encode b (𝟙 _) := by
  simp [encode, slide]

lemma slide_encode_hom (a : Presentation X) :
    a.encode (slide e a) e.hom = a.encode a (𝟙 _) := by
  simp [encode, slide]

lemma slide_encode_inv (a : Presentation X) :
    (slide e a).encode a e.inv = a.encode a (𝟙 _) := by
  simp [encode, slide]

end Presentation

namespace VP

variable (X : VP L b S) (Y : I → Raw R)
  (e : ∀ i, X.raw i ≅ Y i)
  (he : ∀ i, (e i).hom.over (S i) ∧ (e i).inv.over (S i))

include he

/-- Replace the raw object via a family of supported isomorphisms. -/
@[instance_reducible]
def rename : VP L b S where
  raw := Y
  over i := by
    have h := (he i).2.comp (he i).1
    rw [Iso.inv_hom_id] at h
    exact h
  license r c le q := ∃ p, X.license r c le p ∧ q = fun j => (p j).slide (e (r j))
  has := by
    obtain ⟨p,hp⟩ := X.has
    exact ⟨_,p,hp,rfl⟩
  supported := by
    rintro J r c le _ ⟨p,hp,rfl⟩ j
    exact Presentation.slide_over _ _ _ (he _) (X.supported hp j)
  compare := by
    rintro J r c le _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact (X.compare hp hq).congr fun j =>
      (Presentation.slide_encode (e (r j)) (p j) (q j)).symm
  license_pull := by
    rintro J K r c le _ ⟨p,hp,rfl⟩ s d hd
    exact ⟨_,X.license_pull hp s hd,rfl⟩

lemma rename_licensed {p} (hp : X.Licensed p) :
    (X.rename Y e he).Licensed (fun i => (p i).slide (e i)) := ⟨p,hp,rfl⟩

def renameIso : X ≅ X.rename Y e he where
  hom := ⟨fun i => (e i).hom, fun i => (he i).1, by
    obtain ⟨p,hp⟩ := X.has
    apply Good.test hp (X.rename_licensed Y e he hp)
    exact (X.compare hp hp).congr fun i => (Presentation.slide_encode_hom (e i) (p i)).symm⟩
  inv := ⟨fun i => (e i).inv, fun i => (he i).2, by
    obtain ⟨p,hp⟩ := X.has
    apply Good.test (X.rename_licensed Y e he hp) hp
    exact (X.compare hp hp).congr fun i => (Presentation.slide_encode_inv (e i) (p i)).symm⟩
  hom_inv_id := Hom.ext fun i => (e i).hom_inv_id
  inv_hom_id := Hom.ext fun i => (e i).inv_hom_id

lemma renameIso_eval (i : I) : (eval i).mapIso (X.renameIso Y e he) = e i := rfl

lemma pull_rename (r : J → I) (le : (b.comp r).Le c) (hS : ∀ j, S (r j) ≤ T j) :
    (pull r le hS).obj (X.rename Y e he) =
      ((pull r le hS).obj X).rename (fun j => Y (r j)) (fun j => e (r j))
        (fun j => ⟨Proj.Hom.overMono (hS j) (he _).1, Proj.Hom.overMono (hS j) (he _).2⟩) := rfl

end VP
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
