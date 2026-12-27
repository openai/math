module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps

/-!
# Representing objects and maps

In the abelian category of tests, a presentation here is simply an
iso to a representative. For example, a presentation of a concentrated
slot-section exhibits that section by an object of the underlying
preadditive category of projectives.

Given two presentations there is an equivalence on arrows. We write
`Rel` for the graph of this equivalence, `send` to extract the
projective arrow and `back` for the inverse. This lets users transport
morphism equations without repeated iso juggling.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory

universe h
variable {P Q : Type*} [Category.{h} P] [Category.{h} Q]
  [Preadditive P] [Preadditive Q]

/-- A representing iso. -/
@[ext] structure RepBy (X : Obj P) (x : P) where
  iso : X ≅ (reps P).obj x

namespace RepBy
variable {X Y Z : Obj P} {x y z : P}
variable (r : RepBy X x) (s : RepBy Y y) (t : RepBy Z z)

def refl (x : P) : RepBy ((reps P).obj x) x := ⟨Iso.refl _⟩

@[simp] lemma refl_iso (x : P) : (refl x).iso = Iso.refl _ := rfl

lemma represented (r : RepBy X x) : (reps P).essImage X :=
  ⟨x,⟨r.iso.symm⟩⟩

lemma exists_repBy (h : (reps P).essImage X) : ∃ x, Nonempty (RepBy X x) := by
  obtain ⟨x,⟨i⟩⟩ := h
  exact ⟨x,⟨⟨i.symm⟩⟩⟩

/-- Correspondence of arrows at two presentations. -/
def Rel (f : X ⟶ Y) (a : x ⟶ y) : Prop :=
  f ≫ s.iso.hom = r.iso.hom ≫ (reps P).map a

/-- Extract the projective arrow. -/
def send (f : X ⟶ Y) : x ⟶ y :=
  (reps P).preimage (r.iso.inv ≫ f ≫ s.iso.hom)

def back (a : x ⟶ y) : X ⟶ Y :=
  r.iso.hom ≫ (reps P).map a ≫ s.iso.inv

lemma rel_send (f : X ⟶ Y) : r.Rel s f (r.send s f) := by
  simp [Rel, send]

lemma rel_back (a : x ⟶ y) : r.Rel s (r.back s a) a := by
  simp [Rel, back]

namespace Rel

lemma id : r.Rel r (𝟙 _) (𝟙 _) := by simp [Rel]
lemma zero : r.Rel s 0 0 := by simp [Rel]

lemma refl (a : x ⟶ y) : (refl x).Rel (refl y) ((reps P).map a) a := by simp [Rel]

lemma iso : r.Rel (RepBy.refl x) r.iso.hom (𝟙 _) := by simp [Rel]

variable {r s t} {f f' : X ⟶ Y} {a a' : x ⟶ y}

@[reassoc]
lemma hom (hf : r.Rel s f a) :
    f ≫ s.iso.hom = r.iso.hom ≫ (reps P).map a := hf

@[reassoc]
lemma inv (hf : r.Rel s f a) :
    (reps P).map a ≫ s.iso.inv = r.iso.inv ≫ f := by
  simp [← cancel_epi r.iso.hom, ← hf.hom_assoc]

lemma unique (hf : r.Rel s f a) (hf' : r.Rel s f a') : a = a' :=
  (reps P).map_injective ((cancel_epi _).1 (hf.hom.symm.trans hf'.hom))

lemma inject (hf : r.Rel s f a) (hf' : r.Rel s f' a) : f = f' :=
  (cancel_mono _).1 (hf.hom.trans hf'.hom.symm)

lemma send (hf : r.Rel s f a) : r.send s f = a := (r.rel_send s f).unique hf
lemma back (hf : r.Rel s f a) : r.back s a = f := (r.rel_back s a).inject hf

lemma comp {g : Y ⟶ Z} {b : y ⟶ z} (hf : r.Rel s f a) (hg : s.Rel t g b) :
    r.Rel t (f ≫ g) (a ≫ b) := by simp [Rel, hg.hom, hf.hom_assoc]

lemma symm {e : X ≅ Y} {i : x ≅ y} (he : r.Rel s e.hom i.hom) :
    s.Rel r e.inv i.inv := by
  rw [Rel, ← cancel_epi e.hom]
  simp [he.hom_assoc, ← Functor.map_comp]

lemma add (hf : r.Rel s f a) (hf' : r.Rel s f' a') : r.Rel s (f+f') (a+a') := by
  simp [Rel, Preadditive.add_comp, Preadditive.comp_add, hf.hom, hf'.hom]

lemma neg (hf : r.Rel s f a) : r.Rel s (-f) (-a) := by simp [Rel, hf.hom]

lemma sub (hf : r.Rel s f a) (hf' : r.Rel s f' a') : r.Rel s (f-f') (a-a') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hf.add hf'.neg

end Rel

@[simp] lemma send_id : r.send r (𝟙 _) = 𝟙 _ := (Rel.id _).send
@[simp] lemma back_id : r.back r (𝟙 _) = 𝟙 _ := (Rel.id _).back
@[simp] lemma send_zero : r.send s 0 = 0 := (Rel.zero ..).send
@[simp] lemma back_zero : r.back s 0 = 0 := (Rel.zero ..).back

lemma send_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    r.send t (f ≫ g) = r.send s f ≫ s.send t g :=
  ((r.rel_send s f).comp (s.rel_send t g)).send

lemma back_comp (a : x ⟶ y) (b : y ⟶ z) :
    r.back t (a ≫ b) = r.back s a ≫ s.back t b :=
  ((r.rel_back s a).comp (s.rel_back t b)).back

@[simp] lemma send_back (a : x ⟶ y) : r.send s (r.back s a) = a :=
  (r.rel_back ..).send
@[simp] lemma back_send (f : X ⟶ Y) : r.back s (r.send s f) = f :=
  (r.rel_send ..).back

@[simp] lemma send_refl (a : x ⟶ y) : (refl x).send (refl y) ((reps P).map a) = a :=
  (Rel.refl _).send
@[simp] lemma back_refl (a : x ⟶ y) : (refl x).back (refl y) a = (reps P).map a :=
  (Rel.refl _).back

def equiv : (X ⟶ Y) ≃+ (x ⟶ y) where
  toFun := r.send s
  invFun := r.back s
  left_inv := r.back_send s
  right_inv := r.send_back s
  map_add' f g := ((r.rel_send s f).add (r.rel_send s g)).send

@[simp] lemma send_inj {f g : X ⟶ Y} : r.send s f = r.send s g ↔ f = g :=
  (r.equiv s).injective.eq_iff

@[simp] lemma send_add (f g : X ⟶ Y) :
    r.send s (f + g) = r.send s f + r.send s g := map_add (r.equiv s) _ _

@[simp] lemma send_neg (f : X ⟶ Y) :
    r.send s (-f) = -r.send s f := map_neg (r.equiv s) _

@[simp] lemma send_sub (f g : X ⟶ Y) :
    r.send s (f - g) = r.send s f - r.send s g := map_sub (r.equiv s) _ _

@[simp] lemma send_sum {ι : Type*} (S : Finset ι) (f : ι → (X ⟶ Y)) :
    r.send s (∑ i ∈ S, f i) = ∑ i ∈ S, r.send s (f i) :=
  map_sum (r.equiv s) _ _

@[simp] lemma back_inj {f g : x ⟶ y} : r.back s f = r.back s g ↔ f = g :=
  (r.equiv s).symm.injective.eq_iff

@[simp] lemma back_add (f g : x ⟶ y) :
    r.back s (f + g) = r.back s f + r.back s g := map_add (r.equiv s).symm _ _

@[simp] lemma back_neg (f : x ⟶ y) :
    r.back s (-f) = -r.back s f := map_neg (r.equiv s).symm _

@[simp] lemma back_sub (f g : x ⟶ y) :
    r.back s (f - g) = r.back s f - r.back s g := map_sub (r.equiv s).symm _ _

@[simp] lemma back_sum {ι : Type*} (S : Finset ι) (f : ι → (x ⟶ y)) :
    r.back s (∑ i ∈ S, f i) = ∑ i ∈ S, r.back s (f i) :=
  map_sum (r.equiv s).symm _ _

lemma send_eq (f : X ⟶ Y) (a : x ⟶ y) : r.send s f = a ↔ r.Rel s f a :=
  ⟨by rintro rfl; exact r.rel_send s f, Rel.send⟩

lemma back_eq (a : x ⟶ y) (f : X ⟶ Y) : r.back s a = f ↔ r.Rel s f a :=
  ⟨by rintro rfl; exact r.rel_back s a, Rel.back⟩

variable {r s} in
lemma Rel.sum {ι : Type*} {S : Finset ι} {f : ι → (X ⟶ Y)} {a : ι → (x ⟶ y)}
    (h : ∀ i ∈ S, r.Rel s (f i) (a i)) :
    r.Rel s (∑ i ∈ S, f i) (∑ i ∈ S, a i) := by
  rw [← send_eq, send_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).send

def sendIso (e : X ≅ Y) : x ≅ y where
  hom := r.send s e.hom
  inv := s.send r e.inv
  hom_inv_id := by rw [← send_comp, e.hom_inv_id, send_id]
  inv_hom_id := by rw [← send_comp, e.inv_hom_id, send_id]

def backIso (i : x ≅ y) : X ≅ Y where
  hom := r.back s i.hom
  inv := s.back r i.inv
  hom_inv_id := by rw [← back_comp, i.hom_inv_id, back_id]
  inv_hom_id := by rw [← back_comp, i.inv_hom_id, back_id]

@[simp] lemma sendIso_hom (e : X ≅ Y) : (r.sendIso s e).hom = r.send s e.hom := rfl
@[simp] lemma sendIso_inv (e : X ≅ Y) : (r.sendIso s e).inv = s.send r e.inv := rfl
@[simp] lemma backIso_hom (i : x ≅ y) : (r.backIso s i).hom = r.back s i.hom := rfl
@[simp] lemma backIso_inv (i : x ≅ y) : (r.backIso s i).inv = s.back r i.inv := rfl

instance (f : X ⟶ Y) [IsIso f] : IsIso (r.send s f) :=
  inferInstanceAs (IsIso (r.sendIso s (asIso f)).hom)

instance (a : x ⟶ y) [IsIso a] : IsIso (r.back s a) :=
  inferInstanceAs (IsIso (r.backIso s (asIso a)).hom)

/-- Comparison of two presentations of the same object. -/
def cmp (u : RepBy X y) : x ≅ y := r.sendIso u (Iso.refl _)

lemma rel_cmp (u : RepBy X y) : r.Rel u (𝟙 _) (r.cmp u).hom := r.rel_send u (𝟙 _)

@[simp] lemma cmp_self : r.cmp r = Iso.refl x := by ext; exact r.send_id

@[simp] lemma cmp_trans (u : RepBy X y) (v : RepBy X z) :
    r.cmp u ≪≫ u.cmp v = r.cmp v := by
  ext
  exact (r.send_comp u v (𝟙 _) (𝟙 _)).symm.trans (by rw [Category.comp_id]; rfl)

lemma cmp_naturality {x' y'} (u : RepBy X x') (v : RepBy Y y') (f : X ⟶ Y) :
    r.send s f ≫ (s.cmp v).hom = (r.cmp u).hom ≫ u.send v f := by
  simpa [cmp] using
    (r.send_comp s v f (𝟙 _)).symm.trans ((by simp : r.send v (f ≫ 𝟙 _) = r.send v (𝟙 _ ≫ f)).trans
      (r.send_comp u v (𝟙 _) f))

def pre (i : Y ≅ X) : RepBy Y x := ⟨i ≪≫ r.iso⟩
def post (i : x ≅ y) : RepBy X y := ⟨r.iso ≪≫ (reps P).mapIso i⟩

@[simp] lemma pre_iso (i : Y ≅ X) : (r.pre i).iso = i ≪≫ r.iso := rfl
@[simp] lemma post_iso (i : x ≅ y) :
    (r.post i).iso = r.iso ≪≫ (reps P).mapIso i := rfl

lemma rel_pre (i : Y ≅ X) : (r.pre i).Rel r i.hom (𝟙 _) := by simp [Rel]
lemma rel_post (i : x ≅ y) : r.Rel (r.post i) (𝟙 _) i.hom := by simp [Rel]

lemma eq_iff (r' : RepBy X x) : r = r' ↔ r.Rel r' (𝟙 _) (𝟙 _) := by
  refine ⟨by rintro rfl; exact Rel.id _, fun h => ?_⟩
  apply RepBy.ext; apply Iso.ext
  simpa using h.hom.symm

lemma uniq_post {r₁ : RepBy Y y} {e : X ≅ Y} {a : x ⟶ y}
    (h : r.Rel s e.hom a) (h' : r.Rel r₁ e.hom a) : s = r₁ :=
  RepBy.ext (Iso.ext ((cancel_epi _).1 (h.hom.trans h'.hom.symm)))

variable (F : P ⥤ Q) [F.Additive]

def change : RepBy ((Obj.change F).obj X) (F.obj x) :=
  ⟨(Obj.change F).mapIso r.iso⟩

lemma change_iso : (r.change F).iso = (Obj.change F).mapIso r.iso := rfl

@[simp] lemma change_refl (x : P) : (refl x).change F = refl (F.obj x) := by
  apply RepBy.ext
  rw [change_iso, refl_iso, refl_iso, Functor.mapIso_refl]
  rfl

variable {r s} in
lemma Rel.change {f : X ⟶ Y} {a : x ⟶ y} (hf : r.Rel s f a) :
    (r.change F).Rel (s.change F) ((Obj.change F).map f) (F.map a) := by
  have h := congrArg (Obj.change F).map hf.hom
  rw [Functor.map_comp,Functor.map_comp] at h
  exact h

lemma change_send (f : X ⟶ Y) :
    (r.change F).send (s.change F) ((Obj.change F).map f) = F.map (r.send s f) :=
  ((r.rel_send s f).change F).send

lemma change_back (a : x ⟶ y) :
    (r.change F).back (s.change F) (F.map a) = (Obj.change F).map (r.back s a) :=
  ((r.rel_back s a).change F).back

variable {F} in
lemma rel_changeNat {G : P ⥤ Q} [G.Additive] (u : F ⟶ G) :
    (r.change F).Rel (r.change G) ((Obj.changeNat u).app X) (u.app x) :=
  (Obj.changeNat u).naturality r.iso.hom |>.symm

variable {r s} {f : X ⟶ Y} {a : x ⟶ y}

lemma Rel.mono (hf : r.Rel s f a) : Mono f ↔ IsSplitMono a := by
  rw [← mono_reps_iff]
  constructor
  · intro h
    have : Mono ((reps P).map a ≫ s.iso.inv) := by rw [hf.inv]; infer_instance
    exact mono_of_mono _ s.iso.inv
  · intro h
    have : Mono (f ≫ s.iso.hom) := by rw [hf.hom]; infer_instance
    exact mono_of_mono _ s.iso.hom

lemma Rel.epi (hf : r.Rel s f a) : Epi f ↔ IsSplitEpi a := by
  rw [← epi_reps_iff]
  constructor
  · intro h
    have : Epi (r.iso.hom ≫ (reps P).map a) := by rw [← hf.hom]; infer_instance
    exact epi_of_epi r.iso.hom _
  · intro h
    have : Epi (r.iso.inv ≫ f) := by rw [← hf.inv]; infer_instance
    exact epi_of_epi r.iso.inv _

variable (r s)

instance [Mono f] : IsSplitMono (r.send s f) := (r.rel_send s f).mono.mp inferInstance
instance [Epi f] : IsSplitEpi (r.send s f) := (r.rel_send s f).epi.mp inferInstance
instance [IsSplitMono a] : Mono (r.back s a) := (r.rel_back s a).mono.mpr inferInstance
instance [IsSplitEpi a] : Epi (r.back s a) := (r.rel_back s a).epi.mpr inferInstance

variable {R : Type*} [Category.{h} R] [Preadditive R]

lemma rel_changeId :
    (r.change (𝟭 P)).Rel r ((Obj.changeId P).hom.app X) (𝟙 _) := Rel.id _

lemma rel_changeComp (G : Q ⥤ R) [G.Additive] :
    (r.change (F ⋙ G)).Rel ((r.change F).change G)
      ((Obj.changeComp F G).hom.app X) (𝟙 _) := Rel.id _

end RepBy

variable {P' Q' : Type*} [Category.{h} P'] [Category.{h} Q']
    [Preadditive P'] [Preadditive Q']

variable {i : P ⥤ P'} {j : Q ⥤ Q'} {F : P ⥤ Q} {G : P' ⥤ Q'}
  [i.Additive] [j.Additive] [F.Additive] [G.Additive]

/-- Canonical square induced on observations by a square in additive categories. -/
def Obj.changeSq (sq : i ⋙ G ≅ F ⋙ j) :
    Obj.change i ⋙ Obj.change G ≅ Obj.change F ⋙ Obj.change j :=
  (Obj.changeComp i G).symm ≪≫ Obj.changeIso sq ≪≫ Obj.changeComp F j

lemma RepBy.rel_changeSq {X : Obj P} {x : P} (r : RepBy X x)
    (sq : i ⋙ G ≅ F ⋙ j) :
    ((r.change i).change G).Rel ((r.change F).change j)
      ((Obj.changeSq sq).hom.app X) (sq.hom.app x) := by
  have e := RepBy.Rel.symm (i := Iso.refl _) (e := (Obj.changeComp i G).app _) (r.rel_changeComp i G)
  have h := e.comp ((r.rel_changeNat sq.hom).comp (r.rel_changeComp F j))
  rw [Iso.refl_inv,Category.id_comp] at h
  erw [Category.comp_id (sq.hom.app x)] at h
  exact h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
