module

public import OAI.NumberTheory.BSD.C08.Split.SyncGap
public import OAI.NumberTheory.BSD.C08.Sync.Readout
public import OAI.NumberTheory.BSD.C08.Slot.Core
import OAI.NumberTheory.BSD.C08.Slot.Nary
import OAI.NumberTheory.BSD.Cat.NVol

/-!
# Wiring slots for synchronization

Here we give basic slot lemmas (finite families, tower construction),
and arrange the slots for simultaneous realization of readouts.
The lemma `layout` applies to putting arrows along a cycle, or more
generally to any fixed-point-free function specifying the arrows.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness ShaFiniteness.Stage

variable {C : Stage} [C.Tensor] {V W A Y : C.Obj} {ι κ : Type}

namespace Sync

def restrictSlots (s : TestSlots V W A ι κ) {ι' κ' : Type}
    (f : ι' ↪ ι) (g : κ' ↪ κ) : TestSlots V W A ι' κ' where
  v i := s.v (f i)
  w k := s.w (g k)
  joint := s.joint.of_supported_singleton _ (f.sumMap g).injective (by
    rintro (i|k)
    · exact s.supported_v (f i)
    · exact s.supported_w (g k))

variable [Slot.Core C]

theorem edge_unique (s : TestSlots V W A ι κ) {i j k} (h : i ≠ j)
    (r : Slot ((V ⊗ₒ V) ⊗ₒ W) A)
    (hi : (r.comp (.left _ _)).comp (.left _ _) = s.v i)
    (hj : (r.comp (.left _ _)).comp (.right _ _) = s.v j)
    (hk : r.comp (.right _ _) = s.w k) : r = s.edge i j k h := by
  apply Slot.ext_lr
  · apply Slot.ext_lr <;> simp only [hi, hj, TestSlots.edge_comp_left,
      Slot.pair_comp_left, Slot.pair_comp_right]
  · rw [hk, TestSlots.edge_comp_right]

theorem edge_restrict (s : TestSlots V W A ι κ) {ι' κ' : Type}
    (f : ι' ↪ ι) (g : κ' ↪ κ) (i j k) (h : i ≠ j) :
    (restrictSlots s f g).edge i j k h =
      s.edge (f i) (f j) (g k) (f.injective.ne h) := by
  apply edge_unique
  all_goals simp only [TestSlots.edge_comp_left, TestSlots.edge_comp_right,
    Slot.pair_comp_left, Slot.pair_comp_right]
  all_goals rfl

/-- For finite index sets, all choices of test slots can be obtained
by postcomposing a common choice with a slot. -/
theorem common [C.TensorVol] (hV : V.vol = 1) (hW : W.vol = 1)
    (ι κ : Type) [Finite ι] [Finite κ] :
    ∃ (D : C.Obj) (t : TestSlots V W D ι κ), D.vol = 1 ∧
      ∀ (A : C.Obj) (s : TestSlots V W A ι κ),
        ∃ p : Slot D A, ∀ i j k h, p.comp (t.edge i j k h) = s.edge i j k h := by
  let X : ι ⊕ κ → C.Obj := Sum.elim (fun _ => V) (fun _ => W)
  let t : TestSlots V W (Obj.tensor X) ι κ := {
    v := fun i => Slot.single X (.inl i)
    w := fun k => Slot.single X (.inr k)
    joint := (Slot.joint_single X).of_supported_singleton id Function.injective_id (by
      rintro (i|k)
      · exact Slot.supported_singleton (Slot.single X) (.inl i)
      · exact Slot.supported_singleton (Slot.single X) (.inr k)) }
  refine ⟨_, t, ?_, ?_⟩
  · cases nonempty_fintype (ι ⊕ κ)
    rw [Obj.vol_tensor]
    apply Finset.prod_eq_one
    rintro (_|_) _
    · exact hV
    · exact hW
  intro A s
  let p := Slot.join _ s.joint
  have v i : p.comp (t.v i) = s.v i := Slot.join_comp_single _ s.joint (.inl i)
  have w k : p.comp (t.w k) = s.w k := Slot.join_comp_single _ s.joint (.inr k)
  refine ⟨p, fun i j k h => ?_⟩
  apply edge_unique
  · rw [Slot.comp_assoc p, Slot.comp_assoc, TestSlots.edge_comp_left, Slot.pair_comp_left, v]
  · rw [Slot.comp_assoc p, Slot.comp_assoc, TestSlots.edge_comp_left, Slot.pair_comp_right, v]
  · rw [Slot.comp_assoc, TestSlots.edge_comp_right, w]

section tower

variable {B : ℕ → C.Obj} (l : ∀ n, Slot V (B n)) (r : ∀ n, Slot (B (n+1)) (B n))

private def peel (n : ℕ) : ℕ → Slot V (B n)
  | 0 => l n
  | i+1 => (r n).comp (peel (n+1) i)

private theorem joint_peel (h : ∀ n, (l n).Apart (r n)) (n : ℕ) :
    Slot.Joint (peel l r n) := by
  have finite (k m : ℕ) : Slot.Joint (fun i : Fin k => peel l r m i) := by
    induction k generalizing m with
    | zero => exact Slot.joint_subsingleton _
    | succ k ih =>
      have t := (Slot.joint_subsingleton (fun _ : Unit => Slot.id V)).sum (ih (m+1)) (h m)
      simp only [Slot.comp_id] at t
      let f : Fin (k+1) → Unit ⊕ Fin k := Fin.cases (.inl ()) Sum.inr
      have inj : Function.Injective f := by
        have inv : Function.LeftInverse (Sum.elim (fun _ => 0) Fin.succ) f := by
          refine Fin.cases ?_ ?_
          · rfl
          · intro i; simp [f]
        exact inv.injective
      refine t.of_supported_singleton f inj ?_
      intro i
      refine Fin.cases ?_ ?_ i
      · rw [Fin.val_zero, peel]
        exact Slot.supported_singleton _ (Sum.inl ())
      · intro j
        rw [Fin.val_succ, peel, show f j.succ = Sum.inr j from Fin.cases_succ ..]
        exact Slot.supported_singleton _ (Sum.inr j)
  apply Slot.joint_of_finset
  intro I
  let f : I → Fin (I.sup id + 1) :=
    fun i => ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (congrArg Fin.val e)
  exact (finite _ n).reindex f inj

private theorem slots [HasTower C] (ι : Type) [Countable ι] (hV : V.vol = 1) :
    ∃ (A : C.Obj) (p : ι → Slot V A), A.vol = 1 ∧ Slot.Joint p := by
  obtain ⟨B, vol, iso⟩ := HasTower.exists_tower V hV
  let s n := Slot.iso (iso n).some
  let l n := (s n).comp (Slot.left _ _)
  let r n := (s n).comp (Slot.right _ _)
  have h (n) : (l n).Apart (r n) := (Slot.apart_left_right ..).post _
  obtain ⟨f, inj⟩ := Countable.exists_injective_nat ι
  exact ⟨_, _, vol 0, (joint_peel l r h 0).reindex f inj⟩

end tower

private def copies {I : Type} {p : I → Slot Y A}
    (j : Slot.Joint p) (b : TestSlots V W Y ι κ) : TestSlots V W A (I × ι) (I × κ) where
  v x := (p x.1).comp (b.v x.2)
  w x := (p x.1).comp (b.w x.2)
  joint := by
    have all := j.sigma (fun _ => b.joint)
    let f : (I × ι) ⊕ (I × κ) → Σ _ : I, ι ⊕ κ :=
      Sum.elim (fun x => ⟨x.1, .inl x.2⟩) (fun x => ⟨x.1, .inr x.2⟩)
    have inv : Function.LeftInverse
        (fun x => Sum.map (Prod.mk x.1) (Prod.mk x.1) x.2) f := by
      rintro (_|_) <;> rfl
    refine all.of_supported_singleton f inv.injective ?_
    rintro (x|x)
    · exact Slot.supported_singleton _ (f (.inl x))
    · exact Slot.supported_singleton _ (f (.inr x))

open Plate

/-- Slots for an entire infinite array. We won't need diagonal tests. -/
abbrev Frame (V W A : C.Obj) := TestSlots V W A ℕ (ℕ × ℕ)

/-- Slots in the new vertex: candidates, reserve, test slots for a readout,
and spare test slots to complete a frame. -/
abbrev Bench (V W Y : C.Obj) :=
  TestSlots V W Y (Bool × ℕ) (Edge ⊕ (ℕ × ℕ))

theorem bench [C.TensorVol] [HasTower C] (hV : V.vol = 1) (hW : W.vol = 1) :
    ∃ Y : C.Obj, Y.vol = 1 ∧ Nonempty (Bench V W Y) := by
  obtain ⟨X, p, vx, jp⟩ := slots (Bool × ℕ) hV
  obtain ⟨Y, q, vy, jq⟩ := slots (Edge ⊕ (ℕ × ℕ)) hW
  refine ⟨X ⊗ₒ Y, ?_, ⟨⟨_, _, jp.sum_tens jq⟩⟩⟩
  rw [TensorVol.vol_tens, vx, vy, mul_one]

/-- The frame has the slot placement needed to realize a readout. -/
structure Fits (b : Bench V W Y) (p q : Slot Y A)
    (s : Frame V W A) (f : Node ↪ ℕ) : Prop where
  reserve n : s.v (f (none, n)) = p.comp (b.v (true, n))
  left n : s.v (f (candidate false n)) = p.comp (b.v (false, n))
  right n : s.v (f (candidate true n)) = q.comp (b.v (false, n))
  test (e : Edge) : s.w (f e.val.1, f e.val.2) = p.comp (b.w (.inl e))

section fits
variable {b : Bench V W Y}

def edgeAt (s : Frame V W A) (f : Node ↪ ℕ) (e : Edge) :=
  s.edge (f e.val.1) (f e.val.2) (f e.val.1, f e.val.2) (f.injective.ne e.property.1)

variable {s₀ : Frame V W (Y ⊗ₒ Y)} {f₀ : Node ↪ ℕ}
  (base : Fits b (.left _ _) (.right _ _) s₀ f₀)
include base

theorem Fits.direct_slot :
    (edgeAt s₀ f₀ direct).comp (.left _ _) =
      (b.v (false, 0)).tens (b.v (false, 0)) := by
  rw [edgeAt, TestSlots.edge_comp_left]
  apply Slot.ext_lr
  · rw [Slot.pair_comp_left, Slot.tens_comp_left]
    exact base.left 0
  · rw [Slot.pair_comp_right, Slot.tens_comp_right]
    exact base.right 0

theorem Fits.edge_slot
    {p q : Slot Y A} {s : Frame V W A} {f : Node ↪ ℕ}
    (h : Fits b p q s f) (d : p.Apart q) (e : Edge) :
    (p.pair q d).comp (edgeAt s₀ f₀ e) = edgeAt s f e := by
  have v (x : Node) : (p.pair q d).comp (s₀.v (f₀ x)) = s.v (f x) := by
    rcases x with ⟨_|(_|_), n⟩
    · rw [base.reserve, h.reserve, ← Slot.comp_assoc, Slot.pair_comp_left]
    · rw [show (some false, n) = candidate false n from rfl, base.left, h.left,
          ← Slot.comp_assoc, Slot.pair_comp_left]
    · rw [show (some true, n) = candidate true n from rfl, base.right, h.right,
          ← Slot.comp_assoc, Slot.pair_comp_right]
  unfold edgeAt
  apply edge_unique
  · rw [Slot.comp_assoc (p.pair q d), Slot.comp_assoc, TestSlots.edge_comp_left, Slot.pair_comp_left, v]
  · rw [Slot.comp_assoc (p.pair q d), Slot.comp_assoc, TestSlots.edge_comp_left, Slot.pair_comp_right, v]
  · rw [Slot.comp_assoc, TestSlots.edge_comp_right, base.test e, h.test e,
        ← Slot.comp_assoc, Slot.pair_comp_left]

end fits

section geometry

variable {I : Type} (σ : I → I) (free : ∀ i, i ≠ σ i)

abbrev Vert (I : Type) := I × Bool × ℕ

private def place (i : I) : Node → Vert I
  | (none, n) => (i, true, n)
  | (some false, n) => (i, false, n)
  | (some true, n) => (σ i, false, n)

include free in
private theorem place_inj (i : I) : Function.Injective (place σ i) := by
  rintro ⟨_|(_|_), _⟩ ⟨_|(_|_), _⟩ <;>
    simp [place, free i, (free i).symm]

/-- On a placed pair needing a test, one can recover the source.
If the second endpoint is reserve, use it; otherwise use
the first (reserve or the left initial candidate). -/
private def source (x y : Vert I) : I :=
  if y.2.1 then y.1 else x.1

private theorem source_eq {x y : Node} (h : Needed x y) (i : I) :
    source (place σ i x) (place σ i y) = i := by
  rcases h.2 with h|h|⟨rfl, rfl⟩
  · rcases x with ⟨_, _⟩; cases h
    rcases y with ⟨_|(_|_), _⟩ <;> rfl
  · rcases y with ⟨_, _⟩; cases h; rfl
  · rfl

private theorem extend {E D : Type} [Nonempty I] (g : I × E ↪ D) :
    ∃ w : D ↪ I × (E ⊕ D), ∀ i e, w (g (i,e)) = (i, .inl e) := by
  classical
  let w (d : D) : I × (E ⊕ D) :=
    if h : ∃ x, g x = d then (h.choose.1, .inl h.choose.2)
      else (Classical.ofNonempty, .inr d)
  have inv : Function.LeftInverse
      (fun p => Sum.elim (fun e => g (p.1,e)) id p.2) w := by
    intro d
    unfold w
    split
    · rename_i h; exact h.choose_spec
    · rfl
  refine ⟨⟨w, inv.injective⟩, fun i e => ?_⟩
  have h : ∃ x, g x = g (i,e) := ⟨_, rfl⟩
  change w _ = _
  unfold w
  rw [dite_eq_left h, g.injective h.choose_spec]

end geometry

variable {I : Type} [Finite I] [Nonempty I]

section
omit [Finite I] [Nonempty I]
variable (b : Bench V W Y) {p : I → Slot Y A} (j : Slot.Joint p)
  (v : ℕ ↪ Vert I) (w : (ℕ × ℕ) ↪ I × (Edge ⊕ (ℕ × ℕ)))

private theorem copies_v (n : ℕ) :
    (restrictSlots (copies j b) v w).v n = (p (v n).1).comp (b.v (v n).2) :=
  rfl

private theorem copies_w (e : ℕ × ℕ) :
    (restrictSlots (copies j b) v w).w e = (p (w e).1).comp (b.w (w e).2) :=
  rfl

end

omit [Finite I] [Nonempty I] in
private theorem fits_layout (b : Bench V W Y) (σ : I → I)
    {p : I → Slot Y A} (j : Slot.Joint p) (i : I)
    (v : ℕ ↪ Vert I) (w : (ℕ × ℕ) ↪ I × (Edge ⊕ (ℕ × ℕ)))
    (f : Node ↪ ℕ)
    (vf : ∀ x, v (f x) = place σ i x)
    (hw : ∀ e : Edge, w (f e.val.1, f e.val.2) = (i, .inl e)) :
    Fits b (p i) (p (σ i)) (restrictSlots (copies j b) v w) f where
  reserve n := by rw [copies_v, vf]; rfl
  left n := by rw [copies_v, vf]; rfl
  right n := by rw [copies_v, vf]; rfl
  test e := by rw [copies_w, hw]

/-- Along any functional graph without loops, a single frame can
host all the edge readouts. Test-slot requests do not clash, and
all the remaining edges of the frame can use spare slots. -/
theorem layout (b : Bench V W Y) (σ : I → I) (free : ∀ i, i ≠ σ i)
    {p : I → Slot Y A} (j : Slot.Joint p) :
    ∃ (s : Frame V W A) (f : I → Node ↪ ℕ),
      (∀ i, Fits b (p i) (p (σ i)) s (f i)) ∧
      ∀ i, f i ∘ candidate true = f (σ i) ∘ candidate false := by
  let := Encodable.ofCountable I
  let := Denumerable.ofEncodableOfInfinite (Vert I)
  obtain ⟨num⟩ : Nonempty (Vert I ≃ ℕ) := ⟨Denumerable.eqv (Vert I)⟩
  let f (i : I) : Node ↪ ℕ :=
    ⟨num ∘ place σ i, num.injective.comp (place_inj σ free i)⟩
  let v := num.symm.toEmbedding
  have vf (i x) : v (f i x) = place σ i x := num.symm_apply_apply _
  let request : I × Edge → ℕ × ℕ :=
    fun (i,e) => (f i e.val.1, f i e.val.2)
  have inj : Function.Injective request := by
    rintro ⟨i,e⟩ ⟨j,d⟩ h
    have l : place σ i e.val.1 = place σ j d.val.1 :=
      num.injective (congrArg Prod.fst h)
    have r : place σ i e.val.2 = place σ j d.val.2 :=
      num.injective (congrArg Prod.snd h)
    have eq : i = j :=
      (source_eq σ e.property i).symm.trans
        ((congr (congrArg source l) r).trans (source_eq σ d.property j))
    subst j
    exact congrArg (Prod.mk i) (Subtype.ext
      (Prod.ext (place_inj σ free i l) (place_inj σ free i r)))
  obtain ⟨w, hw⟩ := extend ⟨request, inj⟩
  exact ⟨_, f, fun i => fits_layout b σ j i v w (f i) (vf i) (hw i), fun i => rfl⟩

/-- In particular, get a frame at the basic pair. -/
theorem base_layout (b : Bench V W Y) :
    ∃ (s : Frame V W (Y ⊗ₒ Y)) (f : Node ↪ ℕ),
      Fits b (.left _ _) (.right _ _) s f := by
  let p : Bool → Slot Y (Y ⊗ₒ Y)
    | false => .left _ _
    | true => .right _ _
  have j : Slot.Joint p := by
    have h := Slot.joint_subsingleton (fun _ : Unit => Slot.id Y)
    have t := h.sum_tens h
    simp only [Slot.comp_id] at t
    let e : Bool → Unit ⊕ Unit
      | false => .inl ()
      | true => .inr ()
    refine t.of_supported_singleton e ?_ ?_
    · rintro (_|_) (_|_) h <;> cases h <;> rfl
    · rintro (_|_)
      · exact Slot.supported_singleton _ (e false)
      · exact Slot.supported_singleton _ (e true)
  obtain ⟨s, f, fits, _⟩ := layout b Bool.not (by decide) j
  exact ⟨s, f false, fits false⟩

end Sync
end OAI.NumberTheory.BSD.C08.Split
