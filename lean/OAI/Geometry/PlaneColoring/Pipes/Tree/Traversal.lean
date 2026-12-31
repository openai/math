module

public import OAI.Geometry.PlaneColoring.Pipes.Tree
import OAI.Tactic.SIMD.ForallCodec
import OAI.Tactic.SIMD.Tactic

noncomputable section

namespace OAI.Geometry.PlaneColoring.Pipes.Tree

/-! Direct verification of the case tree data. -/

section

open OAI.Tactic
open Book SIMD

/-- bitmap of pins. -/
@[expose] public def pins (n : Node) (f u : Bool) : Layer :=
  (chunk n f u 2 ++ chunk n f u 1 ++ chunk n f u 0).setWidth 171

@[expose] public def Above (p c : Node) : Prop :=
  (links p).ok ∧ splits p ∧ (c = (links p).lo ∨ c = (links p).hi)

public theorem leaf_check : ∀ q : Q, q.valid →
    let n := leaf q
    (links n).ok ∧ (links n).ty = q.ty ∧
    (pins n false true = Layer.here q ∧ pins n false false = ~~~(Layer.here q)) ∧
    (if q.on then
      pins n true true = Layer.there q ∧ pins n true false = ~~~(Layer.there q)
    else
      pins n true true = 0 ∧ pins n true false = 0) := by
  refine all_codec ?_
  simd

public theorem root_check : ∀ t : Ty, (links (root t)).ty = t := by
  refine all_codec ?_
  simd

public theorem link_check : ∀ c : Node, (links c).ok →
    let l := links c
    (c = root l.ty ∨ (c < l.parent ∧ Above l.parent c)) ∧
    (links l.parent).ty = l.ty ∧
    (splits c → (links l.lo).parent = c ∧ (links l.hi).parent = c) := by
  refine all_codec ?_
  simd

public theorem pins_check : ∀ (f u : Bool) (c : Node), (links c).ok →
    let x := pins (links c).parent f u
    x &&& pins c f u = x := by
  refine all_codec₃ ?_
  simd

end

/-! Following a case-tree path. -/

section

open Book

public inductive Pick (q : Q) : Node → Prop where
  | leaf (h : q.valid) : Pick q (Tree.leaf q)
  | up {p c} (h : Pick q c) (e : Above p c) : Pick q p

variable {q : Q} {p c n : Node}

theorem Above.parent (e : Above p c) : (links c).parent = p := by
  have h := (link_check p e.1).2.2 e.2.1
  rcases e.2.2 with rfl | rfl
  · exact h.1
  · exact h.2

theorem Pick.ok (h : Pick q n) : (links n).ok := by
  cases h with
  | leaf h => exact (leaf_check q h).1
  | up _ e => exact e.1

theorem Pick.ty (h : Pick q n) : (links n).ty = q.ty := by
  induction h with
  | leaf h => exact (leaf_check q h).2.1
  | @up p c h e ih => rw [← e.parent, (link_check c h.ok).2.1, ih]

theorem Pick.root_of {n : Node} (h : Pick q n) : Pick q (root q.ty) := by
  rcases (link_check n h.ok).1 with e | ⟨lt, edge⟩
  · rw [h.ty] at e
    exact e ▸ h
  · exact Pick.root_of (h.up edge)
termination_by 8192 - n.toNat
decreasing_by
  change n.toNat < _ at lt
  have : n.toNat < 8192 := n.isLt
  omega

public theorem pick_root (h : q.valid) : Pick q (root q.ty) := (Pick.leaf h).root_of

public theorem root_eq {t} (h : Pick q (root t)) : t = q.ty :=
  (root_check t).symm.trans h.ty

theorem not_split (q : Q) : ¬ splits (leaf q) := by
  rw [splits, leaf, BitVec.msb, BitVec.getMsbD_append]
  simp

public theorem leaf_eq {q' : Q} (h : Pick q (leaf q')) : q' = q := by
  generalize e : leaf q' = n at h
  cases h with
  | leaf => exact (BitVec.append_right_inj _).mp e
  | up _ ha =>
    exfalso; exact not_split q' (e.symm ▸ ha.2.1)

public theorem fork (ok : (links n).ok) (s : splits n) :
    Pick q n ↔ Pick q (links n).lo ∨ Pick q (links n).hi := by
  constructor
  · intro h
    cases h with
    | leaf => exact False.elim (not_split q s)
    | up h e =>
      rcases e.2.2 with rfl | rfl
      · exact .inl h
      · exact .inr h
  · exact Or.rec (fun h => h.up ⟨ok, s, .inl rfl⟩) (fun h => h.up ⟨ok, s, .inr rfl⟩)

variable {f u : Bool} {i : Peg}

public theorem pins_bit (hi : i < 171) :
    (pins n f u).bit i = (chunk n f u (i.extractLsb' 6 2)).getLsbD (i.extractLsb' 0 6).toNat := by
  have lt : i.toNat < 171 := hi
  rw [pins, Layer.bit, BitVec.getLsbD_setWidth, decide_eq_true lt, Bool.true_and,
    BitVec.getLsbD_append]
  split
  next h₀ =>
    have e : i.extractLsb' 6 2 = 0 ∧ (i.extractLsb' 0 6).toNat = i.toNat := by
      clear hi lt; revert i; decide
    rw [e.1, e.2]
  next h₀ =>
    rw [BitVec.getLsbD_append]
    split
    next h₁ =>
      have e : i.extractLsb' 6 2 = 1 ∧ (i.extractLsb' 0 6).toNat = i.toNat-64 := by
        clear hi lt; revert i; decide
      rw [e.1, e.2]
    next h₁ =>
      have e : i.extractLsb' 6 2 = 2 ∧ (i.extractLsb' 0 6).toNat = i.toNat-64-64 := by
        clear hi; revert i; decide
      rw [e.1, e.2]

theorem pin_bit (h : pin n f i u) : (pins n f u).bit i := by
  rw [pins_bit h.1]
  exact h.2

theorem bit_leaf (h : Pick q n) (b : (pins n f u).bit i) :
    q.valid ∧ (pins (leaf q) f u).bit i := by
  induction h with
  | leaf h => exact ⟨h, b⟩
  | @up p c h e ih =>
    apply ih
    rw [← e.parent, ← pins_check f u c h.ok, Layer.bit, BitVec.getLsbD_and] at b
    exact (Bool.and_eq_true _ _ |>.mp b).2

theorem bit_pos {n : Node} {x : Layer}
    (e : pins n f true = x ∧ pins n f false = ~~~x)
    (b : (pins n f u).bit i) : x.bit i = u := by
  cases u
  · rw [e.2, Layer.bit, BitVec.getLsbD_not] at b
    simp at b
    exact b.2
  · rwa [← e.1]

public theorem pin_here (h : Pick q n) (b : pin n false i u) :
    (Layer.here q).bit i = u := by
  obtain ⟨hq, hb⟩ := bit_leaf h (pin_bit b)
  exact bit_pos (leaf_check q hq).2.2.1 hb

public theorem pin_there (h : Pick q n) (b : pin n true i u) :
    q.on ∧ (Layer.there q).bit i = u := by
  obtain ⟨hq, hb⟩ := bit_leaf h (pin_bit b)
  have e := (leaf_check q hq).2.2.2
  split at e
  · exact ⟨‹_›, bit_pos e hb⟩
  · have : pins (leaf q) true u = 0 := by cases u; exact e.2; exact e.1
    rw [this, Layer.bit, show (0 : Layer).getLsbD _ = false from BitVec.getLsbD_zero] at hb
    contradiction

end

end OAI.Geometry.PlaneColoring.Pipes.Tree
