module

public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Natural transformations between additive functors

Whiskering (`pre` and `post`), composition, and fullness/faithfulness lemmas.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {B : Ac} {C : Ac} {D : Ac} {E : Ac}
variable {F G H K : AF C D} {X Y : C}

namespace AF

-- Composition already strictly unital/associative.
theorem id_seq (F : AF C D) : (id C).seq F = F := rfl
theorem seq_id (F : AF C D) : F.seq (id D) = F := rfl

theorem seq_assoc (F : AF B C) (G : AF C D) (H : AF D E) :
    (F.seq G).seq H = F.seq (G.seq H) := rfl

@[simp] theorem iso_hom (F : AF C D) (e : IsoA X Y) : (F.iso e).hom = F.map e.hom := rfl
@[simp] theorem iso_inv (F : AF C D) (e : IsoA X Y) : (F.iso e).inv = F.map e.inv := rfl

end AF

namespace AT

@[ext] theorem ext {α β : AT F G} (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α
  cases β
  congr
  exact funext h

theorem natural_seq (α : AT F G) (f : Mor X Y) {Z : D} (g : Mor (G Y) Z) :
    F.map f ≫ₐ α.app Y ≫ₐ g = α.app X ≫ₐ G.map f ≫ₐ g := by
  rw [← Mor.seq_assoc, α.natural, Mor.seq_assoc]

instance : Zero (AT F G) := ⟨⟨fun _ => 0, by simp⟩⟩

instance : Neg (AT F G) :=
  ⟨fun α => ⟨fun X => -α.app X, by simp [natural]⟩⟩

instance : Add (AT F G) :=
  ⟨fun α β => ⟨fun X => α.app X + β.app X, by simp [Mor.seq_add, Mor.add_seq, natural]⟩⟩

@[simp] theorem zero_app (X : C) : (0 : AT F G).app X = 0 := rfl
@[simp] theorem neg_app (α : AT F G) (X : C) : (-α).app X = -α.app X := rfl
@[simp] theorem add_app (α β : AT F G) (X : C) : (α + β).app X = α.app X + β.app X := rfl

instance : AddCommGroup (AT F G) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by intros; ext; simp [add_assoc]
  zero_add := by intro; ext; simp
  add_zero := by intro; ext; simp
  neg_add_cancel := by intro; ext; simp
  add_comm := by intros; ext; simp [add_comm]

def appHom (X : C) : AT F G →+ Mor (F X) (G X) :=
  AddMonoidHom.mk' (fun α => α.app X) fun _ _ => rfl

@[simp] theorem sub_app (α β : AT F G) (X : C) : (α - β).app X = α.app X - β.app X :=
  (appHom X).map_sub ..

def id (F : AF C D) : AT F F := ⟨fun X => aid (F X), by simp⟩

def seq (α : AT F G) (β : AT G H) : AT F H :=
  ⟨fun X => α.app X ≫ₐ β.app X, fun f => by rw [natural_seq, natural, Mor.seq_assoc]⟩

@[simp] theorem id_app (F : AF C D) (X) : (id F).app X = aid _ := rfl

@[simp] theorem seq_app (α : AT F G) (β : AT G H) (X) :
    (α.seq β).app X = α.app X ≫ₐ β.app X := rfl

@[simp] theorem id_seq (α : AT F G) : (id F).seq α = α := by ext; simp
@[simp] theorem seq_id (α : AT F G) : α.seq (id G) = α := by ext; simp

@[simp] theorem seq_assoc (α : AT F G) (β : AT G H) (γ : AT H K) :
    (α.seq β).seq γ = α.seq (β.seq γ) := by ext; simp

theorem add_seq (α β : AT F G) (γ : AT G H) :
    (α + β).seq γ = α.seq γ + β.seq γ := ext fun _ => Mor.add_seq ..

theorem seq_add (α : AT F G) (β γ : AT G H) :
    α.seq (β + γ) = α.seq β + α.seq γ := ext fun _ => Mor.seq_add ..

def pre (P : AF B C) (α : AT F G) : AT (P.seq F) (P.seq G) :=
  ⟨fun X => α.app (P X), fun f => α.natural (P.map f)⟩

def post (α : AT F G) (P : AF D E) : AT (F.seq P) (G.seq P) :=
  ⟨fun X => P.map (α.app X), fun f => by
    simp only [AF.seq_obj, AF.seq_map]
    rw [← P.map_seq, ← P.map_seq, α.natural]⟩

@[simp] theorem pre_app (P : AF B C) (α : AT F G) (X : B) :
    (α.pre P).app X = α.app (P X) := rfl

@[simp] theorem post_app (α : AT F G) (P : AF D E) (X : C) :
    (α.post P).app X = P.map (α.app X) := rfl

theorem exchange {P Q : AF D E} (α : AT F G) (β : AT P Q) :
    (α.post P).seq (β.pre G) = (β.pre F).seq (α.post Q) :=
  ext fun X => β.natural (α.app X)

theorem app_bip (α : AT F G) (X Y : C) :
    α.app (bip X Y) ≫ₐ (G.bipIso X Y).hom =
      (F.bipIso X Y).hom ≫ₐ bip.map (α.app X) (α.app Y) := by
  apply bip.ext_in <;> simp [α.natural]

end AT

namespace AI

@[ext] theorem ext {α β : AI F G} (h : ∀ X, (α.app X).hom = (β.app X).hom) : α = β := by
  cases α
  cases β
  congr
  exact funext fun X => IsoA.ext (h X)

def hom (α : AI F G) : AT F G := ⟨fun X => (α.app X).hom, α.natural⟩

@[simp] theorem hom_app (α : AI F G) (X) : α.hom.app X = (α.app X).hom := rfl

theorem natural_seq (α : AI F G) (f : Mor X Y) {Z : D} (g : Mor (G Y) Z) :
    F.map f ≫ₐ (α.app Y).hom ≫ₐ g = (α.app X).hom ≫ₐ G.map f ≫ₐ g :=
  α.hom.natural_seq f g

theorem inv_natural (α : AI F G) (f : Mor X Y) :
    G.map f ≫ₐ (α.app Y).inv = (α.app X).inv ≫ₐ F.map f := by
  apply (α.app X).hom_isIso.cancel_left.mp
  rw [← α.natural_seq]
  simp

def refl (F : AF C D) : AI F F := ⟨fun X => .refl (F X), by simp⟩

def symm (α : AI F G) : AI G F := ⟨fun X => (α.app X).symm, α.inv_natural⟩

def inv (α : AI F G) : AT G F := α.symm.hom

@[simp] theorem inv_app (α : AI F G) (X) : α.inv.app X = (α.app X).inv := rfl
@[simp] theorem hom_inv (α : AI F G) : α.hom.seq α.inv = .id F := by ext; simp
@[simp] theorem inv_hom (α : AI F G) : α.inv.seq α.hom = .id G := by ext; simp

def trans (α : AI F G) (β : AI G H) : AI F H :=
  ⟨fun X => (α.app X).trans (β.app X), (α.hom.seq β.hom).natural⟩

@[simp] theorem refl_app (F : AF C D) (X) : (refl F).app X = .refl (F X) := rfl

@[simp] theorem symm_app (α : AI F G) (X) : α.symm.app X = (α.app X).symm := rfl

@[simp] theorem trans_app (α : AI F G) (β : AI G H) (X) :
    (α.trans β).app X = (α.app X).trans (β.app X) := rfl

def pre (P : AF B C) (α : AI F G) : AI (P.seq F) (P.seq G) :=
  ⟨fun X => α.app (P X), (α.hom.pre P).natural⟩

def post (α : AI F G) (P : AF D E) : AI (F.seq P) (G.seq P) :=
  ⟨fun X => P.iso (α.app X), (α.hom.post P).natural⟩

@[simp] theorem pre_app (P : AF B C) (α : AI F G) (X : B) :
    (α.pre P).app X = α.app (P X) := rfl

@[simp] theorem post_app (α : AI F G) (P : AF D E) (X : C) :
    (α.post P).app X = P.iso (α.app X) := rfl

theorem conj (α : AI F G) (f : Mor X Y) :
    F.map f = (α.app X).hom ≫ₐ G.map f ≫ₐ (α.app Y).inv := by
  rw [← α.natural_seq]; simp

theorem inv_conj (α : AI F G) (f : Mor X Y) :
    G.map f = (α.app X).inv ≫ₐ F.map f ≫ₐ (α.app Y).hom := α.symm.conj f

def ofEq (h : F = G) : AI F G := h ▸ refl F

end AI

noncomputable def AT.iso (α : AT F G) (h : ∀ X, (α.app X).IsIso) : AI F G :=
  ⟨fun X => (h X).iso, α.natural⟩

namespace AF

theorem Faithful.id (C : Ac) : (AF.id C).Faithful := fun _ _ _ _ h => h

theorem Faithful.seq {P : AF D E} (hF : F.Faithful) (hP : P.Faithful) :
    (F.seq P).Faithful := fun _ _ _ _ h => hF (hP h)

theorem Faithful.of_seq {P : AF D E} (h : (F.seq P).Faithful) : F.Faithful :=
  fun _ _ _ _ h' => h (congrArg P.map h')

theorem Faithful.of_iso (hF : F.Faithful) (α : AI F G) : G.Faithful := by
  intro _ _ f g h
  apply hF
  rw [α.conj, α.conj g, h]

theorem Faithful.map_inj (hF : F.Faithful) {f g : Mor X Y} : F.map f = F.map g ↔ f = g :=
  ⟨fun h => hF h, congrArg _⟩

theorem Faithful.map_eq_zero (hF : F.Faithful) {f : Mor X Y} : F.map f = 0 ↔ f = 0 := by
  rw [← F.map_zero, hF.map_inj]

theorem faithful_iff : F.Faithful ↔ ∀ ⦃X Y⦄ (f : Mor X Y), F.map f = 0 → f = 0 := by
  refine ⟨fun h _ _ _ => h.map_eq_zero.mp, fun h _ _ f g hg => sub_eq_zero.mp (h _ ?_)⟩
  rw [F.map_sub, hg, sub_self]

theorem Faithful.of_map_isZero (hF : F.Faithful) (h : IsZeroA (F X)) : IsZeroA X := by
  apply hF
  rw [F.map_aid, F.map_zero]
  exact h

theorem Full.id (C : Ac) : (AF.id C).Full := fun _ _ f => ⟨f, rfl⟩

theorem Full.seq {P : AF D E} (hF : F.Full) (hP : P.Full) : (F.seq P).Full := by
  intro X Y f
  obtain ⟨g, rfl⟩ := hP f
  obtain ⟨f, rfl⟩ := hF g
  exact ⟨f, rfl⟩

theorem Full.of_seq {P : AF D E} (h : (F.seq P).Full) (hP : P.Faithful) : F.Full := by
  intro X Y f
  obtain ⟨g, hg⟩ := @h X Y (P.map f)
  exact ⟨g, hP hg⟩

theorem Full.of_iso (hF : F.Full) (α : AI F G) : G.Full := by
  intro X Y f
  obtain ⟨g, hg⟩ := hF ((α.app X).hom ≫ₐ f ≫ₐ (α.app Y).inv)
  exact ⟨g, by rw [α.inv_conj, hg]; simp⟩

noncomputable def Full.preimage (hF : F.Full) (f : Mor (F X) (F Y)) : Mor X Y :=
  Classical.choose (hF f)

@[simp] theorem Full.map_preimage (hF : F.Full) (f : Mor (F X) (F Y)) :
    F.map (hF.preimage f) = f := Classical.choose_spec (hF f)

noncomputable def Full.preimageIso (hF : F.Full) (hF' : F.Faithful)
    (e : IsoA (F X) (F Y)) : IsoA X Y :=
  ⟨hF.preimage e.hom, hF.preimage e.inv, hF' (by simp), hF' (by simp)⟩

@[simp] theorem Full.iso_preimageIso (hF : F.Full) (hF' : F.Faithful)
    (e : IsoA (F X) (F Y)) : F.iso (hF.preimageIso hF' e) = e :=
  IsoA.ext (hF.map_preimage _)

theorem EssSurj.id (C : Ac) : (AF.id C).EssSurj := fun X => ⟨X, ⟨.refl X⟩⟩

theorem EssSurj.seq {P : AF D E} (hF : F.EssSurj) (hP : P.EssSurj) :
    (F.seq P).EssSurj := by
  intro Z
  obtain ⟨Y, ⟨e⟩⟩ := hP Z
  obtain ⟨X, ⟨i⟩⟩ := hF Y
  exact ⟨X, ⟨(P.iso i).trans e⟩⟩

theorem EssSurj.of_seq {P : AF D E} (h : (F.seq P).EssSurj) : P.EssSurj := by
  intro Z
  obtain ⟨X, hX⟩ := h Z
  exact ⟨F X, hX⟩

theorem EssSurj.of_iso (hF : F.EssSurj) (α : AI F G) : G.EssSurj := by
  intro Y
  obtain ⟨X, ⟨e⟩⟩ := hF Y
  exact ⟨X, ⟨(α.app X).symm.trans e⟩⟩

noncomputable def EssSurj.preimage (hF : F.EssSurj) (Y : D) : C :=
  Classical.choose (hF Y)

noncomputable def EssSurj.iso (hF : F.EssSurj) (Y : D) : IsoA (F (hF.preimage Y)) Y :=
  Classical.choice (Classical.choose_spec (hF Y))

end AF

end OAI.NumberTheory.Langlands
