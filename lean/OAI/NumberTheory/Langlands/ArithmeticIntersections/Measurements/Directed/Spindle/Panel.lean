module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Motor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FrameMove
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BoxAlg

/-!
# Reading a matrix gate on a panel

On a horizontal leaf (modeled using any alphabet), we can conjugate
the realization to use the given alphabet rather than box indices.
On an assembly of such leaves, we can assemble these conjugations via
the frame tensor isos. Consequently the image under Motor of a matrix
gate on that whole alphabet is conjugate to its matrix on the pure wire.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

open scoped Ac
open Filter

variable {I : Type} {c : Clock I} {C D : Ac.{0}} [Tensor C] [Tensor D] {k : Kit C}

/-- A way to assemble the letters on the loom. -/
structure Panel (A : Arbor c k) (X : PureWire c) where
  model : ∀ i, Box.Model (X.idx i)
  size : WireSize c.timer (fun i ↦ (model i).box) X.energy
  energy : A.energy = X.energy
  mount (i) : IsoA (A.obj i) ((model i).box.obj C)
  free (i) : k.Free (mount i).hom ∧ k.Free (mount i).inv

variable {A B : Arbor c k} {X Y : PureWire c}

namespace Panel

abbrev cable (p : Panel A X) : Cable c := ⟨_, _, p.size⟩

abbrev leaf (k : Kit C) (X : PureWire c) (m : ∀ i, Box.Model (X.idx i))
    (s : WireSize c.timer (fun i ↦ (m i).box) X.energy) :
    Panel (k := k) (.hor ⟨_, _, s⟩) X where
  model := m
  size := s
  energy := rfl
  mount _ := .refl _
  free _ := ⟨k.free_id _, k.free_id _⟩

abbrev pair (p : Panel A X) (q : Panel B Y) : Panel (A.pair B) (X.tensor Y) where
  model i := (p.model i).prod (q.model i)
  size := p.size.prod q.size
  energy := show A.energy + B.energy = X.energy + Y.energy by rw [p.energy, q.energy]
  mount i := (p.mount i).tensor (q.mount i)
  free i := ⟨k.free_tensor (p.free i).1 (q.free i).1, k.free_tensor (p.free i).2 (q.free i).2⟩

lemma safe_mount (p : Panel A X) : SafeMap A (.hor p.cable) (fun i ↦ (p.mount i).hom) :=
  ⟨p.energy, Temp.of_free (.of_forall fun i ↦ (p.free i).1)⟩

lemma safe_unmount (p : Panel A X) : SafeMap (.hor p.cable) A (fun i ↦ (p.mount i).inv) :=
  ⟨p.energy.symm, Temp.of_free (.of_forall fun i ↦ (p.free i).2)⟩

variable [QLinear C]

/-- A gate on two panelings. -/
def gate (p : Panel A X) (q : Panel B Y) (m : X.Mat Y) :
    Arr A.obj B.obj :=
  fun i ↦ (p.mount i).hom ≫ₐ (p.model i).mat C (q.model i) (m i) ≫ₐ (q.mount i).inv

lemma safe_gate (p : Panel A X) (q : Panel B Y) (h : X.energy = Y.energy) (m : X.Mat Y) :
    SafeMap A B (p.gate q m) :=
  ⟨p.energy.trans (h.trans q.energy.symm), Temp.of_free (.of_forall fun i ↦
    k.free_seq (p.free i).1 (k.free_seq (k.free_mat ..) (q.free i).2))⟩

variable {F : Frame c D} {M : Motor k F}

def contract (p : Panel A X) (l : M.Law) : IsoA (M.obj A) (F p.cable.wire) where
  hom := M.send A (.hor p.cable) (fun i ↦ (p.mount i).hom)
  inv := M.send (.hor p.cable) A (fun i ↦ (p.mount i).inv)
  hom_inv := by
    rw [← l.seq p.safe_mount p.safe_unmount]
    simp [l.id]
  inv_hom := by
    rw [← l.seq p.safe_unmount p.safe_mount]
    simp [l.id]

omit [QLinear C] in
def rename (p : Panel A X) (h : F.Law) : F.Iso p.cable.wire X :=
  h.moveIso (.of_forall fun _ ↦ rfl) (fun i ↦ (p.model i).index)

/-- Transform to the wire model. -/
def toWire (p : Panel A X) (h : F.Law) (l : M.Law) : IsoA (M.obj A) (F X) :=
  (p.contract l).trans (p.rename h).toIsoA

lemma toWire_leaf (h : F.Law) (l : M.Law) (m : ∀ i, Box.Model (X.idx i))
    (s : WireSize c.timer (fun i ↦ (m i).box) X.energy) :
    (leaf k X m s).toWire h l = ((leaf k X m s).rename h).toIsoA := by
  apply IsoA.ext
  change (M.send (.hor ⟨_, _, s⟩) (.hor ⟨_, _, s⟩) (fun _ ↦ aid _) ≫ₐ _) = _
  rw [l.id]
  simp

lemma contract_pair (l : M.Law) (p : Panel A X) (q : Panel B Y) :
    ((p.pair q).contract l).hom =
      (p.contract l).hom ⊗ₐ (q.contract l).hom ≫ₐ (F.mul _ _).hom := by
  change _ = M.send A (.hor p.cable) (fun i ↦ (p.mount i).hom) ⊗ₐ
    M.send B (.hor q.cable) (fun i ↦ (q.mount i).hom) ≫ₐ _
  have sf : SafeMap (k := k) (.pair (.hor p.cable) (.hor q.cable))
      (.hor (p.cable.pair q.cable)) (fun _ ↦ aid _) :=
    ⟨rfl, temp_id ..⟩
  rw [← l.tensor p.safe_mount q.safe_mount, ← l.fuse]
  refine Eq.trans ?_ (l.seq (p.safe_mount.tensor q.safe_mount) sf)
  unfold contract
  simp
  rfl

omit [QLinear C] in
lemma rename_pair (h : F.Law) (p : Panel A X) (q : Panel B Y) :
    (p.rename h).hom ⊗ₐ (q.rename h).hom ≫ₐ (F.mul _ _).hom =
      (F.mul _ _).hom ≫ₐ ((p.pair q).rename h).hom :=
  h.move_tensor (p.rename h).matches' (q.rename h).matches'
    (fun i ↦ (p.model i).index) (fun i ↦ (q.model i).index)

lemma toWire_pair (h : F.Law) (l : M.Law) (p : Panel A X) (q : Panel B Y) :
    (p.pair q).toWire h l =
      ((p.toWire h l).tensor (q.toWire h l)).trans (F.mul _ _) := by
  apply IsoA.ext
  change ((p.pair q).contract l).hom ≫ₐ ((p.pair q).rename h).hom =
    ((p.contract l).hom ≫ₐ (p.rename h).hom) ⊗ₐ
    ((q.contract l).hom ≫ₐ (q.rename h).hom) ≫ₐ _
  rw [tMap_seq, Mor.seq_assoc, rename_pair, contract_pair]
  exact Mor.seq_assoc ..

omit [QLinear C] in
lemma rename_map (h : F.Law) (p : Panel A X) (q : Panel B Y)
    (e : X.energy = Y.energy) (m : X.Mat Y) :
    F.map p.cable.wire q.cable.wire
        (fun i ↦ (m i).submatrix (q.model i).index (p.model i).index) ≫ₐ (q.rename h).hom =
      (p.rename h).hom ≫ₐ F.map X Y m := by
  classical
  have XY : X.Matches Y := .of_forall (congrFun e)
  change F.map _ _ _ ≫ₐ F.map q.cable.wire Y (fun i ↦ moveMatrix (q.model i).index) =
    F.map p.cable.wire X (fun i ↦ moveMatrix (p.model i).index) ≫ₐ _
  have pq : p.cable.wire.Matches q.cable.wire := XY
  rw [← h.map_seq pq (q.rename h).matches', ← h.map_seq (p.rename h).matches' XY]
  apply h.map_congr
  refine .of_forall fun i ↦ ?_
  let := Fintype.ofFinite (X.idx i)
  let := Fintype.ofFinite (q.cable.wire.idx i)
  ext y x
  obtain ⟨y, rfl⟩ := (q.model i).index.surjective y
  simp [PureWire.Mat.seq, mul_moveMatrix]
  simp [Matrix.mul_apply, moveMatrix_apply]

lemma contract_map (l : M.Law) (p : Panel A X) (q : Panel B Y)
    (e : X.energy = Y.energy) (m : X.Mat Y) :
    M.send A B (p.gate q m) ≫ₐ (q.contract l).hom =
      (p.contract l).hom ≫ₐ F.map p.cable.wire q.cable.wire
        (fun i ↦ (m i).submatrix (q.model i).index (p.model i).index) := by
  let f := fun i ↦ (p.model i).mat C (q.model i) (m i)
  have sf : SafeMap (k := k) (.hor p.cable) (.hor q.cable) f :=
    ⟨e, Temp.of_free (.of_forall fun _ ↦ k.free_mat ..)⟩
  refine (l.seq (p.safe_gate q e m) q.safe_mount).symm.trans ?_
  rw [← l.matrix p.cable q.cable e]
  refine Eq.trans ?_ (l.seq p.safe_mount sf)
  apply congrArg
  funext i
  simp [gate]
  rfl

/-- Panel gate formula. -/
lemma toWire_map (h : F.Law) (l : M.Law) (p : Panel A X) (q : Panel B Y)
    (e : X.energy = Y.energy) (m : X.Mat Y) :
    M.send A B (p.gate q m) ≫ₐ (q.toWire h l).hom =
      (p.toWire h l).hom ≫ₐ F.map X Y m := by
  change _ ≫ₐ (q.contract l).hom ≫ₐ (q.rename h).hom =
    ((p.contract l).hom ≫ₐ (p.rename h).hom) ≫ₐ _
  rw [← Mor.seq_assoc, contract_map l p q e, Mor.seq_assoc,
    rename_map h p q e, Mor.seq_assoc]

end Panel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
