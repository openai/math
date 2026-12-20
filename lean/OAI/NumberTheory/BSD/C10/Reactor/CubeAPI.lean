module
public import OAI.NumberTheory.BSD.C10.Twins.Operators
public import OAI.NumberTheory.BSD.C08.Slot.JointDefs
import OAI.NumberTheory.BSD.Cat.NVol

/-!
# Coherence for cube operations

`CubeAPI` supplies `P.ops`, a family of rewrite lemmas, e.g.
`P.ops.slot_comp` for composing slots. Includes compatibility
with `Shape` permutations, binary add, one.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {L M : Stage} [L.Tensor] [M.Tensor] (P : Carrier L M)

namespace Carrier

section
variable (I : Idx) {E T U : L.Obj}

theorem map_id (E : L.Obj) : P.map I E.id = (P.cube I E).id := (P.functor I).map_id E

theorem map_comp (g : T ⟶ₒ U) (f : E ⟶ₒ T) :
    P.map I (g ∘ₒ f) = P.map I g ∘ₒ P.map I f := (P.functor I).map_comp _ _

theorem map_zero : P.map I (0 : E ⟶ₒ T) = 0 := (P.functor I).map_zero

theorem map_add (f g : E ⟶ₒ T) : P.map I (f + g) = P.map I f + P.map I g :=
  (P.functor I).map_add _ _

variable [P.Good] [M.TensorVol]

theorem vol_pow : (P.pow I).vol = 1 := by simp [pow, Good.vol_piece]

theorem vol_cube (E : L.Obj) : (P.cube I E).vol = E.vol := by
  simp [cube, vol_pow]

instance : (P.functor I).Vol := ⟨P.vol_cube I⟩

end

def weaveHet (I : Idx) (s : C11.Shape I) (E : s.idx → L.Obj) :
    tensor (fun i => P.cube I (E i)) ≅ₒ P.cube (.of s.axis) (tensor E) :=
  (tensorTens (fun _ => P.pow I) (fun i => P.F.obj (E i))).trans
    ((P.powWeave I s).tens (P.F.tensorIso E).symm)

theorem weaveHet_const (I : Idx) (s : C11.Shape I) (E) :
    P.weaveHet I s (fun _ => E) = P.weave I s E := rfl

/-- Expose a factor of the coefficient, pushed by the carrier. -/
def outerSlot (I : Idx) {G E : L.Obj} (p : Slot G E) :
    Slot (P.F.obj G) (P.cube I E) :=
  (Slot.right _ _).comp ((P.F.root G).slot (P.F.root E) p)

structure Ops : Prop where
  braid_refl (I : Idx) {E T} (f : E ≅ₒ T) :
    P.braid I I (Equiv.refl _) f = P.mapIso I f
  braid_trans (I J K : Idx) (e : I ≃ J) (d : J ≃ K)
      {E T W} (f : E ≅ₒ T) (g : T ≅ₒ W) :
    (P.braid I J e f).trans (P.braid J K d g) =
    P.braid I K (e.trans d) (f.trans g)
  braid_symm (I J : Idx) (e : I ≃ J) {E T} (f : E ≅ₒ T) :
    (P.braid I J e f).symm = P.braid J I e.symm f.symm
  braid_natural (I J : Idx) (e : I ≃ J) {E T E' T'}
      (p : E ≅ₒ T) (p' : E' ≅ₒ T') (f : E ⟶ₒ E') (g : T ⟶ₒ T')
      (h : g ∘ₒ p.hom = p'.hom ∘ₒ f) :
    P.map J g ∘ₒ (P.braid I J e p).hom = (P.braid I J e p').hom ∘ₒ P.map I f
  block_natural (I J : Idx) {E T E' T'} (f : E ⟶ₒ E') (g : T ⟶ₒ T') :
    P.map (I.sum J) (f ⊗ₕ g) ∘ₒ (P.block I J E T).hom =
    (P.block I J E' T').hom ∘ₒ P.map I f ⊗ₕ P.map J g
  boost_natural (I : Idx) {E T E' T'} (f : E ⟶ₒ E') (g : T ⟶ₒ T') :
    P.map I (f ⊗ₕ g) ∘ₒ (P.boost I E T).hom =
    (P.boost I E' T').hom ∘ₒ P.map I f ⊗ₕ P.F.map g
  weave_one (I : Idx) (E) :
    (P.weave I (.one I) E).trans
      (P.mapIso I (tensorOne (fun _ : Unit => E))) =
    tensorOne (fun _ : Unit => P.cube I E)
  weaveHet_natural (I : Idx) (s : C11.Shape I) {E T : s.idx → L.Obj} (f : ∀ i, E i ⟶ₒ T i) :
    P.map (.of s.axis) (Hom.tensor f) ∘ₒ (P.weaveHet I s E).hom =
    (P.weaveHet I s T).hom ∘ₒ Hom.tensor (fun i => P.map I (f i))
  weaveHet_perm (I : Idx) (s t : C11.Shape I) (e : s.idx ≃ t.idx) (E : t.idx → L.Obj) :
    (P.weaveHet I s (fun i => E (e i))).trans
      (P.braid (.of s.axis) (.of t.axis) (s.permAxis t e) (tensorEquiv e E)) =
    (tensorEquiv e (fun i => P.cube I (E i))).trans (P.weaveHet I t E)
  weaveHet_add (I : Idx) (s t : C11.Shape I) (E : s.idx ⊕ t.idx → L.Obj) :
    (P.weaveHet I (s.add t) E).trans
      (P.mapIso (.of (s.add t).axis) (tensorSum E)) =
    (tensorSum (fun i => P.cube I (E i))).trans
      (((P.weaveHet I s (fun i => E (.inl i))).tens
        (P.weaveHet I t (fun i => E (.inr i)))).trans
        (P.block (.of s.axis) (.of t.axis) _ _))
  slot_id (I : Idx) (E) :
    P.slot I I (.refl _) (Slot.id E) = Slot.id _
  slot_comp (I J K : Idx) (e : I ↪ J) (d : J ↪ K)
      {E T W} (p : Slot E T) (q : Slot T W) :
    (P.slot J K d q).comp (P.slot I J e p) = P.slot I K (e.trans d) (q.comp p)
  slot_braid (I J : Idx) (e : I ≃ J) {E T} (f : E ≅ₒ T) :
    P.slot I J e.toEmbedding (Slot.iso f) = Slot.iso (P.braid I J e f)
  slot_block_left (I J : Idx) (E T) :
    P.slot I (I.sum J) .inl (Slot.left E T) =
    (Slot.iso (P.block I J E T)).comp (Slot.left _ _)
  slot_block_right (I J : Idx) (E T) :
    P.slot J (I.sum J) .inr (Slot.right E T) =
    (Slot.iso (P.block I J E T)).comp (Slot.right _ _)
  slot_boost (I : Idx) (E T) :
    P.slot I I (.refl _) (Slot.left E T) =
    (Slot.iso (P.boost I E T)).comp (Slot.left _ _)
  slot_weaveHet (I : Idx) (s : C11.Shape I) (i : s.idx)
      (hi : Function.Injective (s.pick i)) (E : s.idx → L.Obj) :
    P.slot I (.of s.axis) ⟨s.pick i, hi⟩ (Slot.single E i) =
    (Slot.iso (P.weaveHet I s E)).comp (Slot.single (fun j => P.cube I (E j)) i)
  powSlot_single (I J : Idx) (e : I ↪ J) (i : I) :
    (P.powSlot I J e).comp (Slot.single (fun _ => P.piece) i) =
      Slot.single (fun _ => P.piece) (e i)
  slot_square (I J : Idx) (e : I ↪ J)
      {E T E' T'} {p : Slot E T} {p' : Slot E' T'} {f g} (h : p.Square p' f g) :
    (P.slot I J e p).Square (P.slot I J e p') (P.map I f) (P.map J g)
  slot_joint {a : Type} [Finite a] (I : a → Idx) (J : Idx) (e : ∀ i, I i ↪ J)
      (h : Pairwise fun i j => Disjoint (Set.range (e i)) (Set.range (e j)))
      {E : a → L.Obj} {T} {p : ∀ i, Slot (E i) T} (hp : Slot.Joint p) :
    Slot.Joint (fun i => P.slot (I i) J (e i) (p i))
  outerSlot_end (I : Idx) {G E} (p : Slot G E) (f : G ⟶ₒ G) :
    (P.outerSlot I p).end (P.F.map f) = P.map I (p.end f)
  slot_comp_outerSlot (I J : Idx) (e : I ↪ J) {G E T}
      (p : Slot G E) (q : Slot E T) :
    (P.slot I J e q).comp (P.outerSlot I p) = P.outerSlot J (q.comp p)
  outerSlot_comp (I : Idx) {G E T} (q : Slot E T) (p : Slot G E) :
    P.outerSlot I (q.comp p) =
      (P.outerSlot I q).comp ((P.F.root G).slot (P.F.root E) p)
  outerSlot_boost (I : Idx) (E T) :
    P.outerSlot I (Slot.right E T) =
      (Slot.iso (P.boost I E T)).comp (Slot.right _ _)

namespace Ops
variable {P} (h : P.Ops)
include h

theorem weave_natural (I : Idx) (s : C11.Shape I) {E T} (f : s.idx → (E ⟶ₒ T)) :
    P.map (.of s.axis) (Hom.tensor f) ∘ₒ (P.weave I s E).hom =
    (P.weave I s T).hom ∘ₒ Hom.tensor (fun i => P.map I (f i)) :=
  h.weaveHet_natural I s (E := fun _ => E) (T := fun _ => T) f

theorem weave_perm (I : Idx) (s t : C11.Shape I) (e : s.idx ≃ t.idx) (E) :
    (P.weave I s E).trans
      (P.braid (.of s.axis) (.of t.axis) (s.permAxis t e)
        (tensorEquiv e (fun _ => E))) =
    (tensorEquiv e (fun _ => P.cube I E)).trans (P.weave I t E) :=
  h.weaveHet_perm I s t e (fun _ => E)

theorem weave_add (I : Idx) (s t : C11.Shape I) (E) :
    (P.weave I (s.add t) E).trans
      (P.mapIso (.of (s.add t).axis) (tensorSum (fun _ : s.idx ⊕ t.idx => E))) =
    (tensorSum (fun _ : s.idx ⊕ t.idx => P.cube I E)).trans
      (((P.weave I s E).tens (P.weave I t E)).trans
        (P.block (.of s.axis) (.of t.axis) _ _)) :=
  h.weaveHet_add I s t (fun _ => E)

theorem slot_weave (I : Idx) (s : C11.Shape I) (i : s.idx)
      (hi : Function.Injective (s.pick i)) (E) :
    P.slot I (.of s.axis) ⟨s.pick i, hi⟩ (Slot.single (fun _ => E) i) =
    (Slot.iso (P.weave I s E)).comp (Slot.single (fun _ => P.cube I E) i) :=
  h.slot_weaveHet I s i hi (fun _ => E)

end Ops
end Carrier

class CubeAPI : Prop where
  ops {L M : Stage} [L.Tensor] [M.Tensor] [L.TensorFlat] [M.TensorFlat]
      [L.TensorVol] [M.TensorVol] [L.Strict] [M.Strict] (P : Carrier L M) : P.Ops

theorem Carrier.ops [CubeAPI] [L.TensorFlat] [M.TensorFlat]
    [L.TensorVol] [M.TensorVol] [L.Strict] [M.Strict] : P.Ops :=
  CubeAPI.ops P

end OAI.NumberTheory.BSD.C10
