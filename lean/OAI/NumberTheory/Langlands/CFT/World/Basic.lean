module

public import OAI.NumberTheory.Langlands.RingHom.ExplicitTower

/-!
# Worlds of finite extensions

An elementary setting to treat global and local fields uniformly without
fixing a common algebraic closure. We have objects (fields, possibly with
additional data such as a norm), and admissible field homomorphisms,
always finite. Any finite extension of an object is modeled in our world.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Function

/-- A setting closed under finite extensions. -/
structure World where
  Obj : Type 1
  F : Obj → Type
  [field : ∀ K, Field (F K)]
  [charZero : ∀ K, CharZero (F K)]
  valid : {K L : Obj} → (F K →+* F L) → Prop
  valid_id (K : Obj) : valid (.id (F K))
  valid_comp {K L M : Obj} {f : F K →+* F L} {g : F L →+* F M} :
    valid g → valid f → valid (g.comp f)
  over {K L M : Obj} {f : F K →+* F L} {g : F L →+* F M} :
    valid f → valid (g.comp f) → valid g
  finite {K L : Obj} {f : F K →+* F L} : valid f → f.Finite
  complete {K : Obj} {L : Type} [Field L] (f : F K →+* L) (hf : f.Finite) :
    ∃ (L' : Obj) (e : L ≃+* F L'), valid (e.toRingHom.comp f)

namespace World

attribute [instance] field charZero

variable {W : World} {K L M : W.Obj}

/-- Embedding in our world. -/
@[ext] structure Emb (K L : W.Obj) where
  hom : W.F K →+* W.F L
  valid : W.valid hom

namespace Emb

open Langlands

variable (f : Emb K L) (g : Emb L M)

abbrev id (K : W.Obj) : Emb K K :=
  ⟨_, W.valid_id _⟩

abbrev comp (g : Emb L M) (f : Emb K L) : Emb K M :=
  ⟨_, W.valid_comp g.valid f.valid⟩

abbrev Gal := f.hom.Gal

abbrev degree := f.hom.degree

abbrev IsGalois := f.hom.IsGalois

theorem finite : f.hom.Finite := W.finite f.valid

theorem degree_pos : 0 < f.degree := f.finite.degree_pos

theorem finiteGal : Finite f.Gal := f.finite.gal

@[simp] theorem comp_id : f.comp (.id K) = f := rfl
@[simp] theorem id_comp : (id L).comp f = f := rfl
theorem comp_assoc {M' : W.Obj} (i : Emb M M') :
    (i.comp g).comp f = i.comp (g.comp f) := rfl

theorem degree_comp : (g.comp f).degree = f.degree * g.degree :=
  RingHom.degree_comp ..

theorem card (h : f.IsGalois) : Nat.card f.Gal = f.degree :=
  h.card_gal f.finite

theorem tower {f : Emb K L} (hf : f.IsGalois)
    (i : Emb K M) (j : Emb M L) (e : j.comp i = f) : j.IsGalois :=
  RingHom.IsGalois.tower i.hom j.hom (congrArg hom e) hf

def auto (a : f.Gal) : Emb L L :=
  ⟨a.toRingHom, W.over f.valid (by
    rw [show a.toRingHom.comp f.hom = f.hom from RingHom.ext a.fix]
    exact f.valid)⟩

@[simp] theorem auto_one : f.auto 1 = .id L := rfl
theorem auto_mul (a b : f.Gal) :
    f.auto (a * b) = (f.auto a).comp (f.auto b) := rfl
@[simp] theorem auto_comp (a : f.Gal) : (f.auto a).comp f = f :=
  Emb.ext (RingHom.ext a.fix)

end Emb

end World
end OAI.NumberTheory.Langlands.CFT
