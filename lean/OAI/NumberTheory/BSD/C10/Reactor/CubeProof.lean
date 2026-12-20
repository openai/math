module
public import OAI.NumberTheory.BSD.C10.Reactor.CubeAPI
import OAI.NumberTheory.BSD.C10.Outer.PowSlot
import OAI.NumberTheory.BSD.C08.Slot.TransferOps
import OAI.NumberTheory.BSD.C08.Slot.Square
import OAI.NumberTheory.BSD.Cat.Pt
import OAI.NumberTheory.BSD.Cat.NaryLink

/-!
# Proof of CubeAPI

Check cube coherence on probe points: pure tensors of the axis points and
an arbitrary coefficient point. The coefficient compounds use packets
(the monoidal constraint applied to probe points). Packet rules below from
link transport. All operator checks then routine rewrites; in weave-permutation
write the inputs as reindexed from the target to avoid dependent casts.
For slots, trace the individual wires via slot calculus.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Carrier.CubeProof

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {L M : Stage} [L.Tensor] [M.Tensor]

/-! ### Coefficient points -/

section
variable (F : AddFun L M) [F.Monoidal]
variable {E T G U : L.Obj} {a b : Type} [Finite a] [Finite b]

def pair (x : (F.obj E).TPt) (y : (F.obj T).TPt) : (F.obj (E ⊗ₒ T)).TPt :=
  (F.tensIso _ _).symm.hom.pt (x ⊗ᵖ y)

def packet {A : a → L.Obj} (x : ∀ i, (F.obj (A i)).TPt) : (F.obj (tensor A)).TPt :=
  (F.tensorIso _).symm.hom.pt (TPt.tensor x)

theorem pair_nat (f : E ⟶ₒ T) (g : G ⟶ₒ U) (x : (F.obj E).TPt) (y : (F.obj G).TPt) :
    (F.map (f ⊗ₕ g)).pt (pair F x y) = pair F ((F.map f).pt x) ((F.map g).pt y) := by
  rw [pair, ← (F.tensIso_sq f g).vinv.w_pt, Hom.tens_pt, pair]

theorem packet_nat {A B : a → L.Obj} (f : ∀ i, A i ⟶ₒ B i) (x : ∀ i, (F.obj (A i)).TPt) :
    (F.map (Hom.tensor f)).pt (packet F x) = packet F (fun i => (F.map (f i)).pt (x i)) := by
  rw [packet, ← (F.tensorIso_sq f).vinv.w_pt, Hom.tensor_pt, packet]

open AddFun.Link

theorem root_tensor (A : a → L.Obj) :
    (AddFun.Link.tensor fun i => F.root (A i)).iso = F.tensorIso A := by
  apply Iso.ext_hom
  simp only [tensor_iso_hom, AddFun.root_iso, Iso.refl_hom, tensor_id, Hom.id_comp]

theorem root_rel_tensor (A : a → L.Obj) :
    (F.root (Obj.tensor A)).relIso (AddFun.Link.tensor fun i => F.root (A i))
      (.refl _) (F.tensorIso A) := by
  rw [← root_tensor, ← root_change]
  exact rel_change _ _

theorem root_rel_tens (E T : L.Obj) :
    (F.root (E ⊗ₒ T)).relIso ((F.root E).tens (F.root T)) (.refl _) (F.tensIso E T) := by
  have hi : ((F.root E).tens (F.root T)).iso = F.tensIso E T := by
    apply Iso.ext_hom
    simp only [tens_iso_hom, AddFun.root_iso, Iso.refl_hom, id_tens_id, Hom.id_comp]
  rw [← hi, ← root_change]
  exact rel_change _ _

theorem link_tens_symm_pt {X Y : M.Obj} (l : F.Link E X) (k : F.Link T Y)
    (x : X.TPt) (y : Y.TPt) :
    (l.tens k).iso.symm.hom.pt (x ⊗ᵖ y) =
    pair F (l.iso.symm.hom.pt x) (k.iso.symm.hom.pt y) := by
  apply Iso.symm_pt_of
  rw [tens_iso_hom, Hom.comp_pt, pair, Iso.pt_symm_pt, Hom.tens_pt,
    Iso.pt_symm_pt, Iso.pt_symm_pt]

theorem packet_one [Unique a] (A : a → L.Obj) (x : ∀ i, (F.obj (A i)).TPt) :
    (F.map (tensorOne A).hom).pt (packet F x) = x default := by
  rw [packet, ← root_tensor,
      ← (rel_tensorOne fun i => F.root (A i)).hom.sq.vinv.w_pt,
      tensorOne_pt, AddFun.root_iso, Iso.symm_refl, Iso.refl_hom, id_pt]

theorem packet_perm (e : a ≃ b) (B : b → L.Obj) (x : ∀ i, (F.obj (B i)).TPt) :
    (F.map (tensorEquiv e B).hom).pt (packet F fun i => x (e i)) = packet F x := by
  rw [packet, ← root_tensor,
      ← (rel_tensorEquiv e fun i => F.root (B i)).hom.sq.vinv.w_pt,
      tensorEquiv_comp_pt, root_tensor, packet]

theorem packet_sum (A : a ⊕ b → L.Obj) (x : ∀ i, (F.obj (A i)).TPt) :
    (F.map (tensorSum A).hom).pt (packet F x) =
    pair F (packet F fun i => x (.inl i)) (packet F fun i => x (.inr i)) := by
  rw [packet, ← root_tensor,
      ← (rel_tensorSum fun i => F.root (A i)).hom.sq.vinv.w_pt,
      tensorSum_pt, link_tens_symm_pt, root_tensor, root_tensor, packet, packet]

end

/-! ### Cube points -/

variable (P : Carrier L M)

def atom (I : Idx) {E : L.Obj} (x : I → P.piece.TPt) (y : (P.F.obj E).TPt) :
    (P.cube I E).TPt :=
  TPt.tensor (X := fun _ => P.piece) x ⊗ᵖ y

theorem spans (I : Idx) (E : L.Obj) :
    TPt.Spans (fun p : _ × _ => atom P I (E := E) p.1 p.2) :=
  .tens (.tensor fun _ => .all) .all

theorem map_eq (I : Idx) {E T : L.Obj} (f : E ⟶ₒ T) :
    P.map I f = (P.pow I).id ⊗ₕ P.F.map f := rfl

theorem map_pt (I : Idx) {E T : L.Obj} (f : E ⟶ₒ T)
    (x : I → P.piece.TPt) (y : (P.F.obj E).TPt) :
    (P.map I f).pt (atom P I x y) = atom P I x ((P.F.map f).pt y) := by
  rw [map_eq, atom, Hom.tens_pt, id_pt, atom]

theorem powBraid_pt (I J : Idx) (e : I ≃ J) (x : I → P.piece.TPt) :
    (P.powBraid I J e).hom.pt (TPt.tensor (X := fun _ => P.piece) x) =
    TPt.tensor (X := fun _ => P.piece) (fun j => x (e.symm j)) := by
  simpa only [Equiv.symm_apply_apply, powBraid] using
    (tensorEquiv_comp_pt e (fun _ => P.piece) (fun j => x (e.symm j)))

theorem braid_pt (I J : Idx) (e : I ≃ J) {E T : L.Obj} (f : E ≅ₒ T)
    (x : I → P.piece.TPt) (y : (P.F.obj E).TPt) :
    (P.braid I J e f).hom.pt (atom P I x y) =
    atom P J (fun j => x (e.symm j)) ((P.F.map f.hom).pt y) := by
  rw [braid, atom, Iso.tens_hom, AddFun.mapIso_hom, Hom.tens_pt, powBraid_pt, atom]

theorem interchange_pt {X Y Z T : M.Obj} (x : X.TPt) (y : Y.TPt) (z : Z.TPt) (t : T.TPt) :
    (interchange X Y Z T).hom.pt ((x ⊗ᵖ y) ⊗ᵖ (z ⊗ᵖ t)) = (x ⊗ᵖ z) ⊗ᵖ (y ⊗ᵖ t) := by
  simp [interchange]

theorem block_pt (I J : Idx) (E T : L.Obj)
    (x : I → P.piece.TPt) (y : (P.F.obj E).TPt) (z : J → P.piece.TPt) (w : (P.F.obj T).TPt) :
    (P.block I J E T).hom.pt (atom P I x y ⊗ᵖ atom P J z w) =
    atom P (I.sum J) (Sum.rec x z) (pair _ y w) := by
  rw [atom, atom, block, Iso.trans_pt, interchange_pt, Iso.tens_hom, Hom.tens_pt,
      powBlock, tensorSum_symm_pt, atom, pair]

theorem boost_pt (I : Idx) (E T : L.Obj)
    (x : I → P.piece.TPt) (y : (P.F.obj E).TPt) (z : (P.F.obj T).TPt) :
    (P.boost I E T).hom.pt (atom P I x y ⊗ᵖ z) = atom P I x (pair _ y z) := by
  rw [atom, boost, Iso.trans_pt, assoc_pt, Iso.tens_hom, Hom.tens_pt,
      Iso.refl_hom, id_pt, atom, pair]

theorem weave_pt (I : Idx) (s : C11.Shape I) (E : s.idx → L.Obj)
    (x : s.idx → I → P.piece.TPt) (y : ∀ i, (P.F.obj (E i)).TPt) :
    (P.weaveHet I s E).hom.pt (TPt.tensor fun i => atom P I (x i) (y i)) =
    atom P (.of s.axis) (fun j => x (s.coord j).1 (s.coord j).2) (packet _ y) := by
  unfold atom
  rw [weaveHet, Iso.trans_pt, tensorTens_pt, Iso.tens_hom, Hom.tens_pt, powWeave,
      Iso.trans_pt, tensorProd_symm_pt, powBraid_pt, Equiv.symm_symm, packet]

/-! ### Operator coherence -/

theorem braid_refl (I : Idx) {E T} (f : E ≅ₒ T) :
    P.braid I I (Equiv.refl _) f = P.mapIso I f := by
  refine TPt.test_iso (spans P I E) fun _ => ?_
  rw [braid_pt, mapIso_hom, map_pt]
  rfl

theorem braid_trans (I J K : Idx) (e : I ≃ J) (d : J ≃ K)
      {E T W} (f : E ≅ₒ T) (g : T ≅ₒ W) :
    (P.braid I J e f).trans (P.braid J K d g) =
    P.braid I K (e.trans d) (f.trans g) := by
  refine TPt.test_iso (spans P I E) fun _ => ?_
  rw [Iso.trans_pt, braid_pt, braid_pt, braid_pt, Iso.trans_hom, AddFun.map_comp,
      Hom.comp_pt]
  rfl

theorem braid_natural (I J : Idx) (e : I ≃ J) {E T E' T'}
      (p : E ≅ₒ T) (p' : E' ≅ₒ T') (f : E ⟶ₒ E') (g : T ⟶ₒ T')
      (h : g ∘ₒ p.hom = p'.hom ∘ₒ f) :
    P.map J g ∘ₒ (P.braid I J e p).hom = (P.braid I J e p').hom ∘ₒ P.map I f := by
  have k : Sq f g p.hom p'.hom := ⟨h⟩
  refine TPt.test (spans P I E) fun _ => ?_
  rw [Hom.comp_pt, braid_pt, map_pt, Hom.comp_pt, map_pt, braid_pt, (k.map P.F).w_pt]

theorem braid_symm (I J : Idx) (e : I ≃ J) {E T} (f : E ≅ₒ T) :
    (P.braid I J e f).symm = P.braid J I e.symm f.symm := by
  have h : (P.braid I J e f).trans (P.braid J I e.symm f.symm) = .refl _ := by
    rw [braid_trans, Equiv.self_trans_symm, Iso.trans_symm, braid_refl, mapIso, AddFun.mapIso_refl]
    rfl
  rw [← Iso.trans_refl (P.braid I J e f).symm, ← h, ← Iso.trans_assoc,
      Iso.symm_trans_self, Iso.refl_trans]

theorem block_natural (I J : Idx) {E T E' T'} (f : E ⟶ₒ E') (g : T ⟶ₒ T') :
    P.map (I.sum J) (f ⊗ₕ g) ∘ₒ (P.block I J E T).hom =
    (P.block I J E' T').hom ∘ₒ P.map I f ⊗ₕ P.map J g := by
  refine TPt.test (.tens (spans P I E) (spans P J T)) fun _ => ?_
  rw [Hom.comp_pt, block_pt, map_pt, Hom.comp_pt, Hom.tens_pt, map_pt, map_pt, block_pt,
      pair_nat]

theorem boost_natural (I : Idx) {E T E' T'} (f : E ⟶ₒ E') (g : T ⟶ₒ T') :
    P.map I (f ⊗ₕ g) ∘ₒ (P.boost I E T).hom =
    (P.boost I E' T').hom ∘ₒ P.map I f ⊗ₕ P.F.map g := by
  refine TPt.test (.tens (spans P I E) .all) fun _ => ?_
  rw [Hom.comp_pt, boost_pt, map_pt, Hom.comp_pt, Hom.tens_pt, map_pt, boost_pt, pair_nat]

theorem weave_one (I : Idx) (E) :
    (P.weave I (.one I) E).trans
      (P.mapIso I (tensorOne (fun _ : Unit => E))) =
    tensorOne (fun _ : Unit => P.cube I E) := by
  rw [← weaveHet_const]
  refine TPt.test_iso (.tensor fun _ => spans P I E) fun _ => ?_
  rw [Iso.trans_pt, weave_pt, mapIso_hom, map_pt, packet_one, tensorOne_pt]
  rfl

theorem weaveHet_natural (I : Idx) (s : C11.Shape I) {E T : s.idx → L.Obj} (f : ∀ i, E i ⟶ₒ T i) :
    P.map (.of s.axis) (Hom.tensor f) ∘ₒ (P.weaveHet I s E).hom =
    (P.weaveHet I s T).hom ∘ₒ Hom.tensor (fun i => P.map I (f i)) := by
  refine TPt.test (.tensor fun i => spans P I (E i)) fun _ => ?_
  simp only [Hom.comp_pt, Hom.tensor_pt, map_pt, weave_pt, packet_nat]

theorem weaveHet_add (I : Idx) (s t : C11.Shape I) (E : s.idx ⊕ t.idx → L.Obj) :
    (P.weaveHet I (s.add t) E).trans
      (P.mapIso (.of (s.add t).axis) (tensorSum E)) =
    (tensorSum (fun i => P.cube I (E i))).trans
      (((P.weaveHet I s (fun i => E (.inl i))).tens
        (P.weaveHet I t (fun i => E (.inr i)))).trans
        (P.block (.of s.axis) (.of t.axis) _ _)) := by
  refine TPt.test_iso (.tensor fun i => spans P I (E i)) fun _ => ?_
  rw [Iso.trans_pt, weave_pt, mapIso_hom, map_pt, packet_sum, Iso.trans_pt, tensorSum_pt,
      Iso.trans_pt, Iso.tens_hom, Hom.tens_pt, weave_pt, weave_pt, block_pt]
  congr 1
  funext j
  cases j <;> rfl

theorem weaveHet_perm (I : Idx) (s t : C11.Shape I) (e : s.idx ≃ t.idx) (E : t.idx → L.Obj) :
    (P.weaveHet I s (fun i => E (e i))).trans
      (P.braid (.of s.axis) (.of t.axis) (s.permAxis t e) (tensorEquiv e E)) =
    (tensorEquiv e (fun i => P.cube I (E i))).trans (P.weaveHet I t E) := by
  refine TPt.test_iso (.tensor fun i => spans P I (E (e i))) fun x => ?_
  obtain ⟨y, hy⟩ := (e.symm.piCongrLeft' (fun i =>
    (I → P.piece.TPt) × (P.F.obj (E i)).TPt)).surjective x
  change (fun i => y (e i)) = x at hy
  rw [← hy, Iso.trans_pt, weave_pt, braid_pt, packet_perm P.F e E (fun i => (y i).2),
      Iso.trans_pt, tensorEquiv_comp_pt e _ (fun i => atom P I (y i).1 (y i).2), weave_pt]
  congr 1
  funext j
  obtain ⟨i, c, rfl⟩ := t.exists_pick j
  rw [C11.Shape.symm_permAxis, C11.Shape.permAxis_pick, s.coord_pick, t.coord_pick]
  exact congrArg (fun k => (y k).1 c) (e.apply_symm_apply i)

/-! ### Slots -/

open Slot

variable [M.TensorVol] [M.Strict]

theorem powSlot_single (I J : Idx) (e : I ↪ J) (i : I) :
    (P.powSlot I J e).comp (Slot.single (fun _ => P.piece) i) =
      Slot.single (fun _ => P.piece) (e i) := by
  rw [powSlot_eq_inject, inject_comp_single]

theorem powSlot_refl (I : Idx) : P.powSlot I I (.refl _) = Slot.id _ := by
  rw [powSlot_eq_inject]
  exact inject_refl _

theorem slot_id (I : Idx) (E) :
    P.slot I I (.refl _) (Slot.id E) = Slot.id _ := by
  rw [slot, powSlot_refl, (P.F.root E).relSlot_id.eq]
  exact tens_id_id _ _

theorem Fcomp {E T W : L.Obj} (p : Slot E T) (q : Slot T W) :
    (P.F.root E).slot (P.F.root W) (q.comp p) =
    ((P.F.root T).slot (P.F.root W) q).comp ((P.F.root E).slot (P.F.root T) p) :=
  (((P.F.root T).rel_slot _ q).comp ((P.F.root E).rel_slot _ p)).eq

theorem slot_comp (I J K : Idx) (e : I ↪ J) (d : J ↪ K)
      {E T W} (p : Slot E T) (q : Slot T W) :
    (P.slot J K d q).comp (P.slot I J e p) = P.slot I K (e.trans d) (q.comp p) := by
  rw [slot, slot, slot, Fcomp, powSlot_eq_inject, powSlot_eq_inject, powSlot_eq_inject,
      inject_trans, tens_comp]

theorem outerSlot_comp (I : Idx) {G E T} (q : Slot E T) (p : Slot G E) :
    P.outerSlot I (q.comp p) =
      (P.outerSlot I q).comp ((P.F.root G).slot (P.F.root E) p) := by
  rw [outerSlot, outerSlot, Fcomp, comp_assoc]

theorem slot_comp_outerSlot (I J : Idx) (e : I ↪ J) {G E T}
      (p : Slot G E) (q : Slot E T) :
    (P.slot I J e q).comp (P.outerSlot I p) = P.outerSlot J (q.comp p) := by
  rw [outerSlot, outerSlot, slot, Fcomp, tens_comp_right_assoc]

theorem outerSlot_end (I : Idx) {G E} (p : Slot G E) (f : G ⟶ₒ G) :
    (P.outerSlot I p).end (P.F.map f) = P.map I (p.end f) := by
  rw [outerSlot, comp_end, right_end, map_eq,
      (((P.F.root G).rel_slot (P.F.root E) p).end (P.F.root_rel_map f)).unique
        (P.F.root_rel_map _)]

omit [M.TensorVol] [M.Strict] in
theorem slot_square (I J : Idx) (e : I ↪ J)
      {E T E' T'} {p : Slot E T} {p' : Slot E' T'} {f g} (h : p.Square p' f g) :
    (P.slot I J e p).Square (P.slot I J e p') (P.map I f) (P.map J g) := by
  rw [slot, slot, map_eq, map_eq]
  exact Square.tens (square_refl _) <| ((P.F.root E).rel_slot _ p).square
    ((P.F.root E').rel_slot _ p') (P.F.root_rel_map f) (P.F.root_rel_map g) h

open AddFun.Link (relSlot_iso)

theorem slot_braid (I J : Idx) (e : I ≃ J) {E T} (f : E ≅ₒ T) :
    P.slot I J e.toEmbedding (Slot.iso f) = Slot.iso (P.braid I J e f) := by
  have hb : P.powSlot I J e.toEmbedding = iso (P.powBraid I J e) := by
    apply ext_single
    intro i
    rw [powSlot_single, powBraid]
    exact (iso_tensorEquiv_comp_single ..).symm
  rw [slot, braid, hb, iso_tens, (relSlot_iso (P.F.root_rel_mapIso f)).eq]

variable [L.TensorVol] [L.Strict]

theorem slot_joint {a : Type} [Finite a] (I : a → Idx) (J : Idx) (e : ∀ i, I i ↪ J)
      (h : Pairwise fun i j => Disjoint (Set.range (e i)) (Set.range (e j)))
      {E : a → L.Obj} {T} {p : ∀ i, Slot (E i) T} (hp : Slot.Joint p) :
    Slot.Joint (fun i => P.slot (I i) J (e i) (p i)) := by
  unfold slot
  refine Joint.tens ?_ (AddFun.Link.relSlot_joint (fun i => (P.F.root _).rel_slot _ (p i)) hp)
  have k := joint_single (fun _ : J => P.piece)
  refine k.of_supported _ h (fun i => ?_)
  rw [powSlot_eq_inject]
  exact k.supported_select (e i)

-- Switch the output link back to the root link.
theorem Frestore {G E : L.Obj} {X : M.Obj} {l : P.F.Link E X}
    {f : P.F.obj E ≅ₒ X} (h : (P.F.root E).relIso l (.refl _) f)
    {p : Slot G E} {q} (hp : (P.F.root G).relSlot l p q) :
    (P.F.root G).slot (P.F.root E) p = (iso f.symm).comp q :=
  (((relSlot_iso h.symm).comp hp).congr (by rw [Iso.symm_refl, iso_refl, id_comp])).eq

theorem Fleft (E T : L.Obj) :
    (P.F.root E).slot (P.F.root _) (left E T) =
    (iso (P.F.tensIso E T).symm).comp (left _ _) :=
  Frestore P (root_rel_tens P.F E T) ((P.F.root E).relSlot_left _)

theorem Fright (E T : L.Obj) :
    (P.F.root T).slot (P.F.root _) (right E T) =
    (iso (P.F.tensIso E T).symm).comp (right _ _) :=
  Frestore P (root_rel_tens P.F E T) ((P.F.root E).relSlot_right _)

theorem Fsingle {a : Type} [Finite a] (E : a → L.Obj) (i : a) :
    (P.F.root _).slot (P.F.root _) (Slot.single E i) =
    (iso (P.F.tensorIso E).symm).comp (Slot.single (fun j => P.F.obj (E j)) i) :=
  Frestore P (root_rel_tensor P.F E) (AddFun.Link.relSlot_single (fun j => P.F.root (E j)) i)

theorem slot_boost (I : Idx) (E T) :
    P.slot I I (.refl _) (Slot.left E T) =
    (Slot.iso (P.boost I E T)).comp (Slot.left _ _) := by
  rw [slot, powSlot_refl, Fleft, boost]
  unfold cube
  apply ext_lr <;> simp

theorem outerSlot_boost (I : Idx) (E T) :
    P.outerSlot I (Slot.right E T) =
      (Slot.iso (P.boost I E T)).comp (Slot.right _ _) := by
  rw [outerSlot, Fright, boost]
  unfold cube
  simp

theorem slot_block_left (I J : Idx) (E T) :
    P.slot I (I.sum J) .inl (Slot.left E T) =
    (Slot.iso (P.block I J E T)).comp (Slot.left _ _) := by
  have hp : P.powSlot I (I.sum J) .inl =
      (iso (P.powBlock I J)).comp (left _ _) := by
    apply ext_single; intro i
    rw [powSlot_single, comp_assoc, powBlock]
    exact (iso_tensorSum_symm_comp_inl ..).symm
  rw [slot, hp, Fleft, tens_comp, block]
  unfold cube
  rw [iso_trans, comp_assoc, iso_interchange_comp_left, iso_tens]

theorem slot_block_right (I J : Idx) (E T) :
    P.slot J (I.sum J) .inr (Slot.right E T) =
    (Slot.iso (P.block I J E T)).comp (Slot.right _ _) := by
  have hp : P.powSlot J (I.sum J) .inr =
      (iso (P.powBlock I J)).comp (right _ _) := by
    apply ext_single; intro i
    rw [powSlot_single, comp_assoc, powBlock]
    exact (iso_tensorSum_symm_comp_inr ..).symm
  rw [slot, hp, Fright, tens_comp, block]
  unfold cube
  rw [iso_trans, comp_assoc, iso_interchange_comp_right, iso_tens]

theorem slot_weaveHet (I : Idx) (s : C11.Shape I) (i : s.idx)
      (hi : Function.Injective (s.pick i)) (E : s.idx → L.Obj) :
    P.slot I (.of s.axis) ⟨s.pick i, hi⟩ (Slot.single E i) =
    (Slot.iso (P.weaveHet I s E)).comp (Slot.single (fun j => P.cube I (E j)) i) := by
  have hp : P.powSlot I (.of s.axis) ⟨s.pick i, hi⟩ =
      (iso (P.powWeave I s)).comp (Slot.single (fun _ => P.pow I) i) := by
    apply ext_single; intro j
    rw [powSlot_single, comp_assoc, powWeave, iso_trans, comp_assoc, powBraid]
    unfold pow
    rw [iso_tensorProd_symm_comp, iso_tensorEquiv_comp_single]
    rfl
  rw [slot, hp, Fsingle, tens_comp, weaveHet]
  unfold cube
  rw [iso_trans, comp_assoc, iso_tensorTens_comp_single, iso_tens]

theorem ops : P.Ops where
  braid_refl := braid_refl P
  braid_trans := braid_trans P
  braid_symm := braid_symm P
  braid_natural := braid_natural P
  block_natural := block_natural P
  boost_natural := boost_natural P
  weave_one := weave_one P
  weaveHet_natural := weaveHet_natural P
  weaveHet_perm := weaveHet_perm P
  weaveHet_add := weaveHet_add P
  slot_id := slot_id P
  slot_comp := slot_comp P
  slot_braid := slot_braid P
  slot_block_left := slot_block_left P
  slot_block_right := slot_block_right P
  slot_boost := slot_boost P
  slot_weaveHet := slot_weaveHet P
  powSlot_single := powSlot_single P
  slot_square := slot_square P
  slot_joint := slot_joint P
  outerSlot_end := outerSlot_end P
  slot_comp_outerSlot := slot_comp_outerSlot P
  outerSlot_comp := outerSlot_comp P
  outerSlot_boost := outerSlot_boost P

end OAI.NumberTheory.BSD.C10.Carrier.CubeProof

namespace OAI.NumberTheory.BSD.C10

public theorem cubeAPI : CubeAPI where
  ops P := Carrier.CubeProof.ops P

end OAI.NumberTheory.BSD.C10
