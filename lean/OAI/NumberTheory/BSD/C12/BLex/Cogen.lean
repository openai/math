module

public import OAI.NumberTheory.BSD.C12.BLex.Defs
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
import OAI.NumberTheory.BSD.C12.BLex.Integral
import OAI.NumberTheory.BSD.C06.Lex.Inj
import OAI.NumberTheory.BSD.C06.Lex.Biprod
import OAI.NumberTheory.BSD.C03.TFree

/-!
# Cogeneration

* Checking bundle-valuedness.
* Detection of compatibility of maps with generic fiber.
* Extension of bundle homs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness Stage AG Function

variable {S : LexChart} {ι : Type*}

theorem LexMod.free_of_embed {C : Stage}
    (F : LexMod S C) (U : S.Obj) (n : ℕ) (hu : TF (F.obj U)) (V : S.Obj)
    {f : V.vb ⟶ᵥ VB.pi (fun _ : Fin n => U.vb)} (hf : f.Inj) :
    TF (F.obj V) :=
  ((TF.pi (fun _ : Fin n => hu)).iso (F.piObjIso (fun _ => U)).symm).of_injective _
    (F.map_inj V _ hf)

theorem LexMod.free_of_cogen {C : Stage}
    (F : LexMod S C) (U : ι → S.Obj) (h : LexMod.Cogen U)
    (u : ∀ i, TF (F.obj (U i))) (V : S.Obj) :
    TF (F.obj V) := by
  obtain ⟨i, n, f, hf⟩ := h V.vb
  exact F.free_of_embed (U i) n (u i) V hf

namespace BLex
open AC

variable [LexCogenAPI]
variable {A : AC} {F G : BLex S A} (U : ι → S.Obj)

theorem Hom.cogen_ext (h : LexMod.Cogen U) {t t' : F.Hom G}
    (he : ∀ i, t.app (U i) = t'.app (U i)) :
    t = t' :=
  ext (LexMod.Hom.cogen_ext U h fun i => congrArg Bundle.Hom.obj (he i))

theorem Iso.cogen_ext (h : LexMod.Cogen U) {e e' : F.Iso G}
    (he : ∀ i, e.app (U i) = e'.app (U i)) :
    e = e' :=
  ext (LexMod.Iso.cogen_ext U h fun i => congrArg Bundle.Iso.obj (he i))

theorem Hom.injective_of_cogen (t : F.Hom G) (h : LexMod.Cogen U)
    (ht : ∀ i, Injective (t.app (U i)).obj) (V : S.Obj) :
    Injective (t.app V).obj :=
  t.over.injective_of_cogen U h ht V

theorem Hom.bijective_of_cogen (t : F.Hom G) (h : LexMod.Cogen U)
    (ht : ∀ i, Bijective (t.app (U i)).obj) (V : S.Obj) :
    Bijective (t.app V).obj :=
  t.over.bijective_of_cogen U h ht V

variable (F G)

theorem comm_of_cogen (h : LexMod.Cogen U) (over : F.over.Hom G.over) (gen : F.gen.Hom G.gen)
    (ht : ∀ i, (F.obj (U i)).link.relHom (G.obj (U i)).link
      (over.app (U i)) (gen.app (U i))) :
    ∀ V, (F.obj V).link.relHom (G.obj V).link (over.app V) (gen.app V) := by
  have eq : (F.ofHom G over).gen = gen :=
    LexMod.Hom.cogen_ext U h fun i => ht i
  rw [← eq]
  exact (F.ofHom G over).comm

section hom
variable (h : LexMod.Cogen U)
  (t : ∀ i, F.obj (U i) ⟶ᵦ G.obj (U i))
  (nat : ∀ i j (f : (U i).vb ⟶ᵥ (U j).vb),
    t j ∘ᵦ F.map (U i) (U j) f = G.map (U i) (U j) f ∘ᵦ t i)

def extendHom : F.Hom G where
  over :=
    LexMod.extendHom U h
      ⟨fun i => (t i).obj, fun i j f => congrArg Bundle.Hom.obj (nat i j f)⟩
  gen :=
    LexMod.extendHom U h
      ⟨fun i => (t i).fiber, fun i j f => congrArg Bundle.Hom.fiber (nat i j f)⟩
  comm :=
    F.comm_of_cogen G U h _ _ (fun i => by
      rw [LexMod.extendHom_app, LexMod.extendHom_app]
      exact (t i).comm)

@[simp] theorem extendHom_over :
    (F.extendHom G U h t nat).over = LexMod.extendHom U h
      ⟨fun i => (t i).obj, fun i j f => congrArg Bundle.Hom.obj (nat i j f)⟩ := rfl
@[simp] theorem extendHom_gen :
    (F.extendHom G U h t nat).gen = LexMod.extendHom U h
      ⟨fun i => (t i).fiber, fun i j f => congrArg Bundle.Hom.fiber (nat i j f)⟩ := rfl

@[simp] theorem extendHom_app (i) : (F.extendHom G U h t nat).app (U i) = t i :=
  Bundle.Hom.ext (LexMod.extendHom_app U h _ i)

end hom

section iso
variable (h : LexMod.Cogen U)
  (e : ∀ i, F.obj (U i) ≅ᵦ G.obj (U i))
  (nat : ∀ i j (f : (U i).vb ⟶ᵥ (U j).vb),
    (e j).hom ∘ᵦ F.map (U i) (U j) f = G.map (U i) (U j) f ∘ᵦ (e i).hom)

def extendIso : F.Iso G where
  over :=
    LexMod.extendIso U h
      ⟨fun i => (e i).obj, fun i j f => congrArg Bundle.Hom.obj (nat i j f)⟩
  gen :=
    LexMod.extendIso U h
      ⟨fun i => (e i).fiber, fun i j f => congrArg Bundle.Hom.fiber (nat i j f)⟩
  comm := (F.extendHom G U h (fun i => (e i).hom) nat).comm

@[simp] theorem extendIso_over :
    (F.extendIso G U h e nat).over = LexMod.extendIso U h
      ⟨fun i => (e i).obj, fun i j f => congrArg Bundle.Hom.obj (nat i j f)⟩ := rfl
@[simp] theorem extendIso_gen :
    (F.extendIso G U h e nat).gen = LexMod.extendIso U h
      ⟨fun i => (e i).fiber, fun i j f => congrArg Bundle.Hom.fiber (nat i j f)⟩ := rfl

theorem extendIso_hom :
    (F.extendIso G U h e nat).hom = F.extendHom G U h (fun i => (e i).hom) nat := rfl

@[simp] theorem extendIso_app (i) : (F.extendIso G U h e nat).app (U i) = e i :=
  Bundle.Iso.ext (LexMod.extendIso_app U h _ i)

end iso

end BLex
end OAI.NumberTheory.BSD
