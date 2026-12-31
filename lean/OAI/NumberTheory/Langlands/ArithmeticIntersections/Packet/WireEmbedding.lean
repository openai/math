module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Names
public import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Embedding the wire supply in itself
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Type-respecting embeddings of the wire supply. -/
structure WireEmbedding where
  family : Tag → Copy ↪ Copy

namespace WireEmbedding

def app (e : WireEmbedding) (w : Wire) : Wire :=
  ⟨w.tag, e.family w.tag w.copy⟩

instance : CoeFun WireEmbedding (fun _ => Wire → Wire) := ⟨app⟩
attribute [coe] app

@[ext]
theorem ext {e f : WireEmbedding} (h : ∀ w, e w = f w) : e = f := by
  cases e; cases f; congr; funext t
  exact Function.Embedding.ext fun k => congrArg Wire.copy (h ⟨t, k⟩)

theorem injective (e : WireEmbedding) : Function.Injective e := by
  rintro ⟨t, k⟩ ⟨t', k'⟩ h
  have : t = t' := congrArg Wire.tag h
  subst t'
  exact congrArg (Wire.mk t) ((e.family t).injective (congrArg Wire.copy h))

@[simp] theorem tag_apply (e : WireEmbedding) (w) : (e w).tag = w.tag := rfl
theorem copy_apply (e : WireEmbedding) (w) :
    (e w).copy = e.family w.tag w.copy := rfl

instance : Monoid WireEmbedding where
  one := ⟨fun _ => .refl _⟩
  mul e f := ⟨fun t => (f.family t).trans (e.family t)⟩
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl

@[simp] theorem one_apply (w) : (1 : WireEmbedding) w = w := rfl
@[simp] theorem mul_apply (e f : WireEmbedding) (w) : (e * f) w = e (f w) := rfl

def ofSym : Sym →* WireEmbedding where
  toFun g := ⟨fun t => (g t).toEmbedding⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem ofSym_apply (g : Sym) (w) : ofSym g w = g • w := rfl

/-- Turn tag-respecting injection into a `WireEmbedding`. -/
def ofWire (f : Wire → Wire) (hi : Function.Injective f) (ht : ∀ w, (f w).tag = w.tag) :
    WireEmbedding where
  family t := {
    toFun := fun k => (f ⟨t, k⟩).copy
    inj' := fun k l h => congrArg Wire.copy <| hi <| Wire.ext
      ((ht ⟨t, k⟩).trans (ht ⟨t, l⟩).symm) h
  }

@[simp] theorem ofWire_apply (f : Wire → Wire) (hi ht w) : ofWire f hi ht w = f w :=
  Wire.ext (ht w).symm rfl

/-- Transport permutations along the embedding (trivial off the range). -/
def mapSym (e : WireEmbedding) : Sym →* Sym where
  toFun g t := Equiv.Perm.viaEmbeddingHom (e.family t) (g t)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

@[simp] theorem mapSym_smul_apply (e : WireEmbedding) (g : Sym) (w : Wire) :
    e.mapSym g • e w = e (g • w) :=
  Wire.ext rfl (Equiv.Perm.viaEmbedding_apply (g w.tag) (e.family w.tag) w.copy)

theorem mapSym_smul_of_notMem (e : WireEmbedding) (g : Sym) (w : Wire) (hw : w ∉ Set.range e) :
    e.mapSym g • w = w := by
  refine Wire.ext rfl
    (Equiv.Perm.viaEmbedding_apply_of_notMem (g w.tag) (e.family w.tag) w.copy ?_)
  rintro ⟨k, h⟩
  exact hw ⟨⟨w.tag, k⟩, Wire.ext rfl h⟩

end WireEmbedding
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
