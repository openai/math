module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramTheory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Sub

/-!
# Subtheories

`s : T.Sub` selects `s.obj X` a DG subgroup for each X, respected by pullbacks.
`W : T.Weight` is an increasing filtration of a theory.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

namespace Theory

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']

structure Sub (T : Theory C) where
  obj : ∀ X, (T.obj X).Sub
  pull_mem : ∀ {X Y} (f : X ⟶ Y) {x}, x ∈ obj Y → T.pull f x ∈ obj X

variable {T U V W : Theory C} {k l : ℤ}
  {R S : Type} [CommRing R] [CommRing S]

def Hom.Respects (α : T.Hom U k) (s : T.Sub) (t : U.Sub) : Prop :=
  ∀ X, ∀ x ∈ s.obj X, α.app X x ∈ t.obj X

def Pair.Respects (p : T.Pair U V) (s : T.Sub) (t : U.Sub) (r : V.Sub) : Prop :=
  ∀ X, ∀ x ∈ s.obj X, ∀ y ∈ t.obj X, p.app X x y ∈ r.obj X

namespace Sub

lemma obj_injective : Function.Injective (fun s : T.Sub => s.obj) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ e; cases e; rfl

@[ext] lemma ext {s t : T.Sub} (h : ∀ X, s.obj X = t.obj X) : s = t :=
  obj_injective (funext h)

instance : PartialOrder T.Sub :=
  PartialOrder.lift obj obj_injective

lemma le_def {s t : T.Sub} : s ≤ t ↔ ∀ X, s.obj X ≤ t.obj X := Iff.rfl

instance : Min T.Sub := ⟨fun s t => {
  obj X := s.obj X ⊓ t.obj X
  pull_mem f _ h := ⟨s.pull_mem f h.1, t.pull_mem f h.2⟩
}⟩

instance : Max T.Sub := ⟨fun s t => {
  obj X := s.obj X ⊔ t.obj X
  pull_mem f _ h := by
    obtain ⟨x,hx,y,hy,rfl⟩ := DG.Sub.mem_sup.mp h
    exact DG.Sub.mem_sup.mpr ⟨_,s.pull_mem f hx,_,t.pull_mem f hy,(map_add ..).symm⟩
}⟩

instance : Lattice T.Sub :=
  obj_injective.lattice _ Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : BoundedOrder T.Sub where
  top := { obj := fun _ => ⊤, pull_mem := fun _ _ _ => DG.Sub.mem_top }
  bot := { obj := fun _ => ⊥, pull_mem := by simp }
  le_top _ _ := le_top
  bot_le _ _ := bot_le

@[simp] lemma obj_inf (s t : T.Sub) (X) : (s ⊓ t).obj X = s.obj X ⊓ t.obj X := rfl
@[simp] lemma obj_sup (s t : T.Sub) (X) : (s ⊔ t).obj X = s.obj X ⊔ t.obj X := rfl
@[simp] lemma obj_top (T : Theory C) (X) : (⊤ : T.Sub).obj X = ⊤ := rfl
@[simp] lemma obj_bot (T : Theory C) (X) : (⊥ : T.Sub).obj X = ⊥ := rfl

@[instance_reducible] def pre (s : T.Sub) (F : C' ⥤ C) : (T.pre F).Sub where
  obj X := s.obj (F.obj X)
  pull_mem f _ h := s.pull_mem (F.map f) h

lemma pre_obj (s : T.Sub) (F : C' ⥤ C) (X) : (s.pre F).obj X = s.obj (F.obj X) := rfl

@[instance_reducible] def theory (s : T.Sub) : Theory C where
  obj X := (s.obj X).dg
  pull f := (T.pull f).restrict _ _ (fun _ h => s.pull_mem f h)
  pull_id X _ := Subtype.ext (T.pull_id X _)
  pull_comp f g _ := Subtype.ext (T.pull_comp f g _)

@[instance_reducible] def ι (s : T.Sub) : s.theory.Hom T where
  app X := (s.obj X).ι
  natural _ _ := rfl

lemma ι_mem (s : T.Sub) (X x) : s.ι.app X x ∈ s.obj X := x.2

def inclusion {s t : T.Sub} (h : s ≤ t) : s.theory.Hom t.theory where
  app X := DG.Sub.inclusion (h X)
  natural _ _ := Subtype.ext rfl

class Linear (s : T.Sub) (R : Type) [CommRing R] [∀ X, Module R (T.obj X)] : Prop where
  obj (X) : (s.obj X).Linear R

attribute [instance] Linear.obj

instance (s : T.Sub) : s.Linear ℤ where
  obj _ := inferInstance

section

variable [∀ X, Module R (T.obj X)]

instance (s : T.Sub) [s.Linear R] (X) : Module R (s.theory.obj X) :=
  (inferInstance : Module R (s.obj X).dg)

instance (s : T.Sub) [s.Linear R] [T.Linear R] : s.theory.Linear R where
  obj X := (inferInstance : (s.obj X).dg.Linear R)
  pull f r _ := Subtype.ext (T.pull_smul f r _)

instance (s : T.Sub) [s.Linear R] (F : C' ⥤ C) : (s.pre F).Linear R where
  obj X := (inferInstance : (s.obj (F.obj X)).Linear R)

instance : (⊤ : T.Sub).Linear R := ⟨by intro X; rw [obj_top]; infer_instance⟩
instance : (⊥ : T.Sub).Linear R := ⟨by intro X; rw [obj_bot]; infer_instance⟩

instance (s t : T.Sub) [s.Linear R] [t.Linear R] : (s ⊓ t).Linear R :=
  ⟨by intro X; rw [obj_inf]; infer_instance⟩
instance (s t : T.Sub) [s.Linear R] [t.Linear R] : (s ⊔ t).Linear R :=
  ⟨by intro X; rw [obj_sup]; infer_instance⟩

variable (R)

lemma ι_linear (s : T.Sub) [s.Linear R] : s.ι.Linear R :=
  fun _ _ _ => rfl

lemma inclusion_linear {s t : T.Sub} [s.Linear R] [t.Linear R] (h : s ≤ t) :
    (inclusion h).Linear R :=
  fun _ _ _ => rfl

end

end Sub

namespace Hom

variable {s : T.Sub} {t : U.Sub} {α : T.Hom U k}

def restrict (α : T.Hom U k) (s : T.Sub) (t : U.Sub) (h : α.Respects s t) :
    s.theory.Hom t.theory k where
  app X := (α.app X).restrict _ _ (h X)
  natural f _ := Subtype.ext (α.natural f _)

lemma Semilinear.restrict [∀ X, Module R (T.obj X)] [∀ X, Module S (U.obj X)]
    {σ : R →+* S} (hα : α.Semilinear σ)
    (s : T.Sub) (t : U.Sub) [s.Linear R] [t.Linear S] (h : α.Respects s t) :
    (α.restrict s t h).Semilinear σ :=
  fun X => (hα X).restrict _ _ (h X)

lemma ι_restrict (h : α.Respects s t) (X x) :
    t.ι.app X ((α.restrict s t h).app X x) = α.app X (s.ι.app X x) := rfl

lemma Respects.pre (h : α.Respects s t) (F : C' ⥤ C) :
    (α.pre F).Respects (s.pre F) (t.pre F) :=
  fun X => h (F.obj X)

lemma Respects.compose {r : V.Sub} {β : U.Hom V l}
    (hβ : β.Respects t r) (hα : α.Respects s t) :
    (β.compose α).Respects s r :=
  fun X x hx => hβ X _ (hα X x hx)

end Hom

lemma Sub.respects_nat (s : T.Sub) {F G : C' ⥤ C} (η : F ⟶ G) :
    (T.nat η).Respects (s.pre G) (s.pre F) :=
  fun X _ h => s.pull_mem (η.app X) h

namespace Pair

variable {s : T.Sub} {t : U.Sub} {r : V.Sub} {p : T.Pair U V}

def restrict (p : T.Pair U V) (s : T.Sub) (t : U.Sub) (r : V.Sub) (h : p.Respects s t r) :
    s.theory.Pair t.theory r.theory where
  app X := (p.app X).restrict _ _ _ (h X)
  natural f _ _ := Subtype.ext (p.natural f _ _)

lemma Bilinear.restrict [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)]
    [∀ X, Module R (V.obj X)] (hp : p.Bilinear R)
    (s : T.Sub) (t : U.Sub) (r : V.Sub) [s.Linear R] [t.Linear R] [r.Linear R]
    (h : p.Respects s t r) :
    (p.restrict s t r h).Bilinear R :=
  fun X => (hp X).restrict _ _ _ (h X)

lemma commSq_restrict (h : p.Respects s t r) :
    (p.restrict s t r h).CommSq p s.ι t.ι r.ι :=
  fun _ _ _ => rfl

lemma Respects.pre (h : p.Respects s t r) (F : C' ⥤ C) :
    (p.pre F).Respects (s.pre F) (t.pre F) (r.pre F) :=
  fun X => h (F.obj X)

end Pair

/-- Increasing filtration. On passing to a diagram, the steps are shifted according
to the vertex degrees. (For an unshifted filtration, just take subtheories.) -/
structure Weight (T : Theory C) where
  step : ℤ → T.Sub
  mono : Monotone step

namespace Weight

instance : CoeFun T.Weight (fun _ => ℤ → T.Sub) := ⟨step⟩

@[ext] lemma ext {w v : T.Weight} (h : ∀ n, w n = v n) : w = v := by
  have e : w.step = v.step := funext h
  cases w; cases v; congr

@[instance_reducible] def pre (w : T.Weight) (F : C' ⥤ C) : (T.pre F).Weight where
  step n := (w n).pre F
  mono _ _ h X := w.mono h (F.obj X)

@[instance_reducible] def const (s : T.Sub) : T.Weight where
  step _ := s
  mono _ _ _ := le_rfl

instance : Min T.Weight := ⟨fun w v => {
  step n := w n ⊓ v n
  mono _ _ h := inf_le_inf (w.mono h) (v.mono h)
}⟩

lemma pre_apply (w : T.Weight) (F : C' ⥤ C) (n) : w.pre F n = (w n).pre F := rfl

@[simp] lemma const_apply (s : T.Sub) (n) : const s n = s := rfl
@[simp] lemma inf_apply (w v : T.Weight) (n) : (w ⊓ v) n = w n ⊓ v n := rfl

variable [∀ X, Module R (T.obj X)]

instance (w : T.Weight) [∀ i, (w i).Linear R] (F : C' ⥤ C) (n) :
    (w.pre F n).Linear R := by rw [pre_apply]; infer_instance

instance (s : T.Sub) [s.Linear R] (n) : (const s n).Linear R := by
  rw [const_apply]; infer_instance

instance (w v : T.Weight) [∀ i, (w i).Linear R] [∀ i, (v i).Linear R] (n) :
    ((w ⊓ v) n).Linear R := by rw [inf_apply]; infer_instance

end Weight

end Theory
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
