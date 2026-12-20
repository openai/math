module

public import OAI.NumberTheory.BSD.C10.DSL.ConfigOps
public import OAI.NumberTheory.BSD.C10.Stage.Cover

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10

variable {P : Palette} {A B C X Y : Config P}

namespace Block

private lemma matchPart {α β γ δ : Type} {f f' : α ↪ δ} {g : β ↪ δ} {g' : γ ↪ δ}
    (hf : Partition f g) (hf' : Partition f' g') (h : f = f') (x : β) :
    ∃ y, g' y = g x := by
  subst f'
  exact (hf'.cover (g x)).resolve_left (fun ⟨i, hi⟩ => hf.disjoint _ _ hi)

private lemma matchRest (f : Block A B X) (g : Block A B Y) (h : f.toHom = g.toHom) :
    ∃ k : X.Hom Y, k.trans g.rest = f.rest :=
  f.rest.factor g.rest
    (matchPart f.auxPartition g.auxPartition (by rw [h]))
    (matchPart f.ordPartition g.ordPartition (by rw [h]))
    (matchPart f.ancPartition g.ancPartition (by rw [h]))

lemma exists_restIso (f : Block A B X) (g : Block A B Y) (h : f.toHom = g.toHom) :
    ∃ k : X.Iso Y, k.toHom.trans g.rest = f.rest := by
  obtain ⟨k, hk⟩ := matchRest f g h
  obtain ⟨l, hl⟩ := matchRest g f h.symm
  refine ⟨.ofSection k l ?_, hk⟩
  apply (Config.Hom.cancel_trans g.rest ..).mp
  rw [Config.Hom.trans_assoc, hk, hl]
  rfl

variable (f : Block A B X) (g : Block B C Y)

/-- Composite with the disjoint union of the remainders. -/
def chain : Block A C (X.sum Y) where
  toHom := f.toHom.trans g.toHom
  rest := (f.rest.trans g.toHom).elim g.rest
    { aux := fun _ _ => g.auxPartition.disjoint _ _
      ord := fun _ _ => g.ordPartition.disjoint _ _
      anc := fun _ _ => g.ancPartition.disjoint _ _ }
  auxPartition := f.auxPartition.swap g.auxPartition
  ordPartition := f.ordPartition.swap g.ordPartition
  ancPartition := f.ancPartition.swap g.ancPartition

@[simp] lemma chain_toHom :
    (f.chain g).toHom = f.toHom.trans g.toHom := rfl

@[simp] lemma inl_chain :
    (X.inl Y).trans (f.chain g).rest = f.rest.trans g.toHom := rfl

@[simp] lemma inr_chain :
    (X.inr Y).trans (f.chain g).rest = g.rest := rfl

end Block

namespace Config

def fromEmpty (A : Config P) : (blank P .empty).Hom A :=
  A.ofBlank _ (Function.Embedding.ofIsEmpty (α := Empty))

/-- Reinterpret an isomorphism as a block. -/
def Iso.unitBlock (e : A.Iso B) : Block A B (.blank P .empty) where
  toHom := e.toHom
  rest := B.fromEmpty
  auxPartition := Partition.of_surjective (β := Empty) e.aux_surj
  ordPartition := Partition.of_surjective (β := Empty) e.ord_surj
  ancPartition := Partition.of_surjective (β := Empty) e.anc_surj

@[simp] lemma Iso.unitBlock_toHom (e : A.Iso B) :
    e.unitBlock.toHom = e.toHom := rfl

@[simp] lemma Iso.unitBlock_rest (e : A.Iso B) :
    e.unitBlock.rest = B.fromEmpty := rfl

/-- Empty cover identifies with the empty configuration. -/
def Cover.emptyIso {I : Type} [IsEmpty I] {a : I → Config P} {f : ∀ i, (a i).Hom A}
    (h : Cover f) : (blank P .empty).Iso A where
  toHom := A.fromEmpty
  aux_surj i := (h.aux.isEmpty.false i).elim
  ord_surj i := (h.ord.isEmpty.false i).elim
  anc_surj i := (h.anc.isEmpty.false i).elim

end Config

end OAI.NumberTheory.BSD.C10
