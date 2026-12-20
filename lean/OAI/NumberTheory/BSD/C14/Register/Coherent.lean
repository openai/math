module

public import OAI.NumberTheory.BSD.C14.Register.Word
public import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Structural coherence interface

All assertions here are on *structural* isomorphisms and are to follow
from ordinary symmetric monoidal coherence (with all addresses present,
not just equality up to scalar). No arithmetic hypotheses.

The `Coherent` class is intended to be instantiated globally for all
`w`; using the class to decouple construction files from generic coherence.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14

/-! Short notation for stage isos (scope `Across`). -/

namespace Across
scoped infixr:80 " ⊗ᵢ " => ShaFiniteness.Stage.Obj.Iso.tens
scoped infixr:70 " ≪≫ₒ " => ShaFiniteness.Stage.Obj.Iso.trans
end Across

namespace Word
open ShaFiniteness Stage Obj
open scoped Across

variable {A : AC} [A.Tensor]

/-- The structural laws needed of the base coordinate tensors. -/
class Coherent (w : Word A) : Prop where
  merge_assoc {S T U ST TU V : Sites A}
      (d : Disjoint S T) (h : S ∪ T = ST)
      (e : Disjoint T U) (k : T ∪ U = TU)
      (d' : Disjoint ST U) (h' : ST ∪ U = V)
      (e' : Disjoint S TU) (k' : S ∪ TU = V) :
    w.merge d h ⊗ᵢ Iso.refl _ ≪≫ₒ w.merge d' h' =
      assoc _ _ _ ≪≫ₒ Iso.refl _ ⊗ᵢ w.merge e k ≪≫ₒ w.merge e' k'
  merge_braid {S T U : Sites A} (d : Disjoint S T) (h : S ∪ T = U) (k : T ∪ S = U) :
    w.merge d h = braid _ _ ≪≫ₒ w.merge d.symm k
  merge_empty_left (S : Sites A) :
    w.empty ⊗ᵢ Iso.refl _ ≪≫ₒ w.merge (Finset.disjoint_empty_left S) (Finset.empty_union S)
      = unitLeft _
  merge_empty_right (S : Sites A) :
    Iso.refl _ ⊗ᵢ w.empty ≪≫ₒ w.merge (Finset.disjoint_empty_right S) (Finset.union_empty S)
      = unitRight _

  reindex_one (S : Sites A) : w.reindex 1 (Rename.one_map S) = Iso.refl _
  reindex_mul {S T U : Sites A}
      (r s : Rename (Register A)) (hs : s.map S = T) (hr : r.map T = U) (ht : (r*s).map S = U) :
    w.reindex (r*s) ht = w.reindex s hs ≪≫ₒ w.reindex r hr
  reindex_congr {S T : Sites A} (r s : Rename (Register A))
      (hr : r.map S = T) (hs : s.map S = T) (h : Set.EqOn r s S) :
    w.reindex r hr = w.reindex s hs
  merge_reindex {S T U S' T' U' : Sites A}
      (r : Rename (Register A))
      (hs : r.map S = S') (ht : r.map T = T') (hu : r.map U = U')
      (d : Disjoint S T) (h : S ∪ T = U)
      (d' : Disjoint S' T') (h' : S' ∪ T' = U') :
    w.merge d h ≪≫ₒ w.reindex r hu =
      w.reindex r hs ⊗ᵢ w.reindex r ht ≪≫ₒ w.merge d' h'
  one_reindex (a) (r : Rename (Register A)) :
    w.one a ≪≫ₒ w.reindex r (r.map_singleton a) = w.one (r a)

  pageIso_merge {s t u : Finset ℕ}
      (d : Disjoint s t) (h : s ∪ t = u)
      (k : (bits s : Sites A) ∪ bits t = bits u) :
    w.pageIso s ⊗ᵢ w.pageIso t ≪≫ₒ w.merge (disjoint_bits.mpr d) k =
      tensorUnion (fun _ => w.bit.fiber) d h ≪≫ₒ w.pageIso u
  pageIso_reindex {s t : Finset ℕ} (r : Rename (Register A))
      (e : s ≃ t) (he : ∀ i : s, r.bit i = (e i : ℕ)) (h : r.map (bits s) = bits t) :
    w.pageIso s ≪≫ₒ w.reindex r h =
      tensorEquiv e (fun _ => w.bit.fiber) ≪≫ₒ w.pageIso t
  pageIso_singleton (i : ℕ)
      (h : (1 : Rename (Register A)).map (bits {i}) = {.bit i}) :
    w.pageIso {i} ≪≫ₒ w.reindex 1 h =
      tensorOne (fun _ : ({i} : Finset ℕ) => w.bit.fiber) ≪≫ₒ w.one (.bit i)
  pageIso_empty (h : (1 : Rename (Register A)).map (bits ∅) = ∅) :
    w.pageIso ∅ ≪≫ₒ w.reindex 1 h =
      tensorEmpty (fun _ : (∅ : Finset ℕ) => w.bit.fiber) ≪≫ₒ w.empty

end Word
end OAI.NumberTheory.BSD.C14
