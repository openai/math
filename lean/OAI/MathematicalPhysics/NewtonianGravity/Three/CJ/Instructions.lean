module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Runtime
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Baker.BakerSpec

/-!
# Compiling onto the padded board (§CJ)

We use the same mesh as the public interface but a wider cube.
This affords spare bits and lets us move to a bright region
(all coordinates positive and well-separated from zero).
Indices in the public board already correspond to labels here,
by sign extension. We *place* them: uncopy signs from padding bits,
set a marker. There are also two scratch bits.

Compile a public reversible circuit to instructions on this padded board:

* ordinary Toffoli;
* read any bus bit by XOR onto either scratch bit, only needed in
  the bright region.

This file has no dynamics or estimation.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CJ

/-! ## Trace of a list of edge labels -/

variable {A X : Type}

/-- Execute steps in list order. -/
inductive Trace (r : A → X → X → Prop) : List A → X → X → Prop
  | nil (x : X) : Trace r [] x x
  | cons {a x y w z} : r a x y → Trace r w y z → Trace r (a :: w) x z

namespace Trace

variable {r : A → X → X → Prop} {u v : List A} {x y z : X}

theorem single {a} (h : r a x y) : Trace r [a] x y :=
  .cons h (.nil _)

theorem append (h : Trace r u x y) (h' : Trace r v y z) : Trace r (u ++ v) x z := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h (ih h')

theorem reverse (sym : ∀ {a x y}, r a x y → r a y x) (h : Trace r u x y) :
    Trace r u.reverse y x := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => rw [List.reverse_cons]; exact ih.append (.single (sym h))

end Trace

/-! ## Flips on labels -/

variable {d w : ℕ}

abbrev Flip (d : ℕ) := Baker.Wire d × Option (Baker.Wire d) × Option (Baker.Wire d)

open Baker (bit Label Wire)

theorem label_ext {x y : Label d w} (h : ∀ t, t.2 < w → bit x t = bit y t) : x = y := by
  funext a
  exact BitVec.eq_of_getLsbD_eq fun i hi => h (a, i) hi

theorem bit_flip (x : Label d w) (t s : Wire d) (hs : s.2 < w) :
    bit (Baker.flip x t) s = (bit x s ^^ decide (s = t)) := by
  rcases t with ⟨a, i⟩
  rcases s with ⟨b, j⟩
  by_cases he : b = a
  · cases he
    simp only [bit, Baker.flip, Function.update_self, BitVec.getLsbD_xor,
      Prod.mk.injEq, true_and]
    change (_ ^^ (BitVec.ofNat w (1 <<< i)).getLsbD j) = _
    rw [BitVec.getLsbD_ofNat, Nat.one_shiftLeft, Nat.testBit_two_pow]
    rw [decide_eq_true hs, Bool.true_and]
    simp only [eq_comm]
  · simp [bit, Baker.flip, he]

def toggle (x : Label d w) (t : Wire d) (b : Bool) : Label d w :=
  if b then Baker.flip x t else x

theorem bit_toggle (x : Label d w) (t : Wire d) (b : Bool) {s : Wire d} (hs : s.2 < w) :
    bit (toggle x t b) s = (bit x s ^^ (b && decide (s = t))) := by
  cases b
  · rw [Bool.false_and, Bool.xor_false]; rfl
  · rw [Bool.true_and]; exact bit_flip _ _ _ hs

theorem toggle_toggle (x : Label d w) (t : Wire d) (b : Bool) :
    toggle (toggle x t b) t b = x := by
  apply label_ext
  intro s hs
  rw [bit_toggle _ _ _ hs, bit_toggle _ _ _ hs, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

namespace Flip

def valid (w : ℕ) (f : Flip d) : Prop :=
  f.1.2 < w ∧ Baker.Control w f.1 f.2.1 ∧ Baker.Control w f.1 f.2.2

def act (f : Flip d) (x : Label d w) : Label d w :=
  toggle x f.1 (f.2.1.elim true (bit x) && f.2.2.elim true (bit x))

theorem act_eq (f : Flip d) (x : Label d w) :
    f.act x = Baker.tof x f.1 f.2.1 f.2.2 :=
  rfl

theorem act_act {f : Flip d} (hf : f.valid w) (x : Label d w) :
    f.act (f.act x) = x := by
  have h o (ho : Baker.Control w f.1 o) :
      o.elim true (bit (f.act x)) = o.elim true (bit x) := by
    rcases o with _ | s
    · rfl
    obtain ⟨hne, hlt⟩ := ho s rfl
    change bit _ s = bit _ s
    rw [act, bit_toggle _ _ _ hlt, decide_eq_false hne, Bool.and_false, Bool.xor_false]
  rw [act, h _ hf.2.1, h _ hf.2.2]
  exact toggle_toggle ..

theorem valid_mk {t : Wire d} {o p : Option (Wire d)} (ht : t.2 < w)
    (ho : Baker.Control w t o) (hp : Baker.Control w t p) :
    valid w (t, o, p) :=
  ⟨ht, ho, hp⟩

end Flip

theorem control_none (t : Wire d) : Baker.Control w t none :=
  fun _ e => by cases e

theorem control_some {t s : Wire d} (hne : s ≠ t) (hs : s.2 < w) :
    Baker.Control w t (some s) := by
  rintro _ ⟨⟩
  exact ⟨hne, hs⟩

/-! ## Instruction set -/

abbrev Instr (d : ℕ) := Flip d ⊕ (Bool × ℕ)

namespace Board

variable (B : Board d)

abbrev Cell := Label d B.width

structure Ready : Prop where
  valid : B.grid.Valid
  side : 10 ≤ B.side
  room (a : Axis d) : B.grid.width a + 5 ≤ B.width

def Bright (l : B.Cell) : Prop :=
  ∀ a, bit l (a, B.width - 1) = false ∧ bit l (a, B.width - 2) = false ∧
    bit l (a, B.width - 3) = true

/-- Scratch slots. -/
def slot [NeZero d] (s : Bool) : Wire d :=
  (.inl 0, B.width - (if s then 5 else 4))

/-- Instruction semantics on labels. Right summand XORs a bus bit. -/
def step [NeZero d] (bus : ℕ) : Instr d → B.Cell → B.Cell → Prop
  | .inl f, x, y => f.valid B.width ∧ f.act x = y
  | .inr (s, i), x, y =>
      B.Bright x ∧ B.Bright y ∧ toggle x (B.slot s) (bus.testBit i) = y

theorem step_symm [NeZero d] {bus i x y} (h : B.step bus i x y) : B.step bus i y x := by
  rcases i with f | ⟨s, i⟩
  · rcases h with ⟨h, rfl⟩
    exact ⟨h, Flip.act_act h _⟩
  · rcases h with ⟨h, h', rfl⟩
    exact ⟨h', h, toggle_toggle ..⟩

def Public (t : Wire d) := t.2 < B.grid.width t.1

instance : DecidablePred B.Public :=
  fun t => Nat.decLt t.2 (B.grid.width t.1)

theorem wide (h : B.Ready) : 10 ≤ B.width :=
  h.side.trans (Nat.le_add_left ..)

theorem width_le (h : B.Ready) (a) : B.grid.width a ≤ B.width :=
  (Nat.le_add_right ..).trans (h.room a)

theorem public_lt (h : B.Ready) {t} (ht : B.Public t) : t.2 < B.width :=
  lt_of_lt_of_le ht (B.width_le h _)

/-! ## Embedding and placement -/

def embed (i : B.grid.Idx) : B.Cell :=
  fun a => (i a).signExtend _

abbrev Scratch := Bool → Bool

variable [NeZero d]

def placedBit (i : B.grid.Idx) (r : Scratch) (t : Wire d) : Bool :=
  if B.Public t then (i t.1).getLsbD t.2
  else if t.2 = B.width - 3 then true
  else if t = B.slot false then r false
  else if t = B.slot true then r true
  else false

def label (w : ℕ) (f : Wire d → Bool) : Label d w :=
  fun a => BitVec.ofNat _ (NC.bits w (fun i => f (a, i)))

def placed (i : B.grid.Idx) (r : Scratch) : B.Cell :=
  label _ (B.placedBit i r)

omit [NeZero d] in
private theorem bit_label (f : Wire d → Bool) {t : Wire d} (ht : t.2 < w) :
    bit (label w f) t = f t := by
  rw [bit, label, BitVec.getLsbD_ofNat, NC.testBit_bits, ite_eq_left ht,
    decide_eq_true ht, Bool.true_and]

theorem bit_placed (i r) {t : Wire d} (ht : t.2 < B.width) :
    bit (B.placed i r) t = B.placedBit i r t :=
  bit_label _ ht

theorem bit_placed_public (h : B.Ready) (i r) {t : Wire d} (ht : B.Public t) :
    bit (B.placed i r) t = (i t.1).getLsbD t.2 :=
  (B.bit_placed i r (B.public_lt h ht)).trans (ite_eq_left ht)

theorem slot_lt (h : B.Ready) (s) : (B.slot s).2 < B.width := by
  apply Nat.sub_lt
  · exact Nat.lt_of_lt_of_le (by decide) (B.wide h)
  split <;> decide

theorem slot_injective (h : B.Ready) : Function.Injective B.slot := by
  intro x y he
  have := B.wide h
  have eq := congrArg Prod.snd he
  cases x <;> cases y
  · rfl
  · change B.width - 4 = B.width - 5 at eq
    omega
  · change B.width - 5 = B.width - 4 at eq
    omega
  · rfl

omit [NeZero d] in
private theorem not_public_top (h : B.Ready) (a : Axis d) (i) (hi : i ≤ 5) :
    ¬ B.Public (a, B.width - i) :=
  Nat.not_lt_of_ge (Nat.le_sub_of_add_le
    ((Nat.add_le_add_left hi _).trans (h.room a)))

theorem slot_not_public (h : B.Ready) (s) : ¬ B.Public (B.slot s) :=
  B.not_public_top h _ _ (by split <;> decide)

theorem slot_lt_mark (h : B.Ready) (s) : (B.slot s).2 < B.width - 3 := by
  have := B.wide h
  unfold slot
  split <;> simp only <;> omega

theorem slot_ne (h : B.Ready) {t : Wire d} (ht : B.Public t) (s) : B.slot s ≠ t :=
  fun e => B.slot_not_public h s (e.symm ▸ ht)

theorem bit_placed_slot (h : B.Ready) (i r s) :
    bit (B.placed i r) (B.slot s) = r s := by
  rw [bit_placed _ _ _ (B.slot_lt h s), placedBit, ite_eq_right (B.slot_not_public h s),
    ite_eq_right (B.slot_lt_mark h s).ne]
  cases s
  · rw [ite_eq_left rfl]
  · rw [ite_eq_right ((B.slot_injective h).ne (by decide)), ite_eq_left rfl]

theorem bit_placed_other (i r) {t : Wire d} (ht : t.2 < B.width)
    (h : ¬ B.Public t) (hs : ∀ s, t ≠ B.slot s) :
    bit (B.placed i r) t = decide (t.2 = B.width - 3) := by
  rw [bit_placed _ _ _ ht, placedBit, ite_eq_right h, ite_eq_right (hs _), ite_eq_right (hs _)]
  split
  · rw [decide_eq_true ‹_›]
  · rw [decide_eq_false ‹_›]

theorem bright_placed (h : B.Ready) (i r) : B.Bright (B.placed i r) := by
  intro a
  have hw := B.wide h
  have e k (hk : 0 < k) (hk' : k ≤ 3) :
      bit (B.placed i r) (a, B.width - k) = decide (k = 3) := by
    rw [B.bit_placed_other _ _ (Nat.sub_lt (by omega) hk)
      (B.not_public_top h a k (by omega))]
    · apply decide_eq_decide.mpr
      change B.width - k = B.width - 3 ↔ _
      omega
    · exact fun s => mt (congrArg Prod.snd) ((B.slot_lt_mark h s).trans_le
        (Nat.sub_le_sub_left hk' _)).ne'
  exact ⟨e 1 (by decide) (by decide), e 2 (by decide) (by decide),
    e 3 (by decide) le_rfl⟩

/-- To prove equality with a placed label, check public bits, slots,
    and the rest of the padding. -/
private theorem eq_placed (h : B.Ready) {x : B.Cell} {i r}
    (hp : ∀ t, B.Public t → bit x t = (i t.1).getLsbD t.2)
    (hs : ∀ s, bit x (B.slot s) = r s)
    (hr : ∀ t, t.2 < B.width → ¬ B.Public t → (∀ s, t ≠ B.slot s) →
      bit x t = decide (t.2 = B.width - 3)) :
    x = B.placed i r := by
  apply label_ext
  intro t ht
  by_cases ht' : B.Public t
  · rw [hp _ ht', B.bit_placed_public h _ _ ht']
  by_cases ht'' : ∃ s, t = B.slot s
  · obtain ⟨s, rfl⟩ := ht''
    rw [hs, B.bit_placed_slot h]
  rw [hr _ ht ht' (not_exists.mp ht''), B.bit_placed_other _ _ ht ht' (not_exists.mp ht'')]

omit [NeZero d] in
theorem center_embed (h : B.Ready) (i) :
    B.padded.center (B.embed i) = B.grid.center i := by
  funext a
  exact congrArg (fun j : ℤ => ((j : ℝ) + 1 / 2) * B.grid.mesh)
    (BitVec.toInt_signExtend_of_le (x := i a) (B.width_le h a))

omit [NeZero d] in
theorem bit_embed (i) {t : Wire d} (ht : t.2 < B.width) :
    bit (B.embed i) t =
      if B.Public t then (i t.1).getLsbD t.2 else (i t.1).msb := by
  rw [bit, embed, BitVec.getLsbD_signExtend, decide_eq_true ht, Bool.true_and]
  rfl

/-! ## Independent layers for placement -/

def layer (ctrl : Wire d → Option (Wire d)) (ts : List (Wire d)) : List (Instr d) :=
  ts.map fun t => .inl (t, ctrl t, none)

open Classical in
/-- XORs with distinct targets, none used as controls. -/
private theorem trace_layer (bus) (ctrl : Wire d → Option (Wire d))
    (ts : List (Wire d))
    (hd : ts.Nodup)
    (hv : ∀ t ∈ ts, t.2 < B.width ∧ ∀ c ∈ ctrl t, c.2 < B.width ∧ c ∉ ts)
    {x y : B.Cell}
    (he : ∀ (s : Wire d), s.2 < B.width →
      bit y s = if s ∈ ts then bit x s ^^ (ctrl s).elim true (bit x) else bit x s) :
    Trace (B.step bus) (layer ctrl ts) x y := by
  induction ts generalizing x with
  | nil =>
    have : y = x := label_ext (fun _ hs => (he _ hs).trans (ite_eq_right List.not_mem_nil))
    rw [this]
    exact Trace.nil x
  | cons t ts ih =>
    rcases List.nodup_cons.mp hd with ⟨ht, hd⟩
    let z := toggle x t ((ctrl t).elim true (bit x))
    have step : B.step bus (.inl (t, ctrl t, none)) x z := by
      obtain ⟨h₁, h₂⟩ := hv _ List.mem_cons_self
      refine ⟨⟨h₁, ?_, control_none _⟩, ?_⟩
      · exact fun c hc => ⟨fun e => (h₂ c hc).2 (e ▸ List.mem_cons_self), (h₂ c hc).1⟩
      · change toggle _ _ (_ && true) = z
        rw [Bool.and_true]
    refine .cons step (ih hd ?_ ?_)
    · intro s hs
      obtain ⟨h₁, h₂⟩ := hv _ (.tail _ hs)
      exact ⟨h₁, fun c hc => ⟨(h₂ c hc).1, fun h => (h₂ c hc).2 (.tail _ h)⟩⟩
    · intro s hs
      have off (i : Wire d) (hi : i.2 < B.width) (hn : i ≠ t) : bit z i = bit x i := by
        rw [bit_toggle _ _ _ hi, decide_eq_false hn, Bool.and_false, Bool.xor_false]
      rw [he _ hs]
      by_cases hn : s = t
      · subst s
        rw [ite_eq_right ht, ite_eq_left List.mem_cons_self, bit_toggle _ _ _ hs,
          decide_eq_true rfl, Bool.and_true]
      rw [off _ hs hn]
      by_cases hm : s ∈ ts
      · rw [ite_eq_left hm, ite_eq_left (List.mem_cons_of_mem _ hm)]
        cases hc : ctrl s with
        | none => rfl
        | some i =>
          obtain ⟨hi, hni⟩ := (hv s (.tail _ hm)).2 i hc
          have hin : i ≠ t := fun e => hni (e ▸ List.mem_cons_self)
          rw [Option.elim_some, Option.elim_some, off _ hi hin]
      · rw [ite_eq_right hm, ite_eq_right (List.mem_cons.not.mpr (not_or.mpr ⟨hn, hm⟩))]

def marks : List (Wire d) :=
  Finset.univ.toList.map fun a => (a, B.width - 3)

def high : List (Wire d) :=
  Finset.univ.toList.flatMap fun a =>
    (List.range (B.width - B.grid.width a)).map fun i => (a, B.grid.width a + i)

def signCtrl (t : Wire d) : Option (Wire d) :=
  some (t.1, B.grid.width t.1 - 1)

/-- Uncopy signs, set markers. -/
def prepare : List (Instr d) :=
  layer B.signCtrl B.high ++ layer (fun _ => none) B.marks

section
omit [NeZero d]

private theorem nodup_marks : B.marks.Nodup :=
  List.Nodup.map (fun _ _ e => congrArg Prod.fst e) (Finset.nodup_toList _)

private theorem nodup_high : B.high.Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun a _ => ?_, ?_⟩
  · exact List.nodup_range.map fun _ _ e => Nat.add_left_cancel (congrArg Prod.snd e)
  · refine List.Pairwise.imp ?_ (Finset.nodup_toList _)
    intro a b hn t h h'
    obtain ⟨_, _, e⟩ := List.mem_map.mp h
    obtain ⟨_, _, e'⟩ := List.mem_map.mp h'
    exact hn (congrArg Prod.fst (e.trans e'.symm))

private theorem mem_marks (t) : t ∈ B.marks ↔ t.2 = B.width - 3 := by
  constructor
  · intro hm
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    rfl
  · intro he
    exact List.mem_map.mpr ⟨t.1, Finset.mem_toList.mpr (Finset.mem_univ _), Prod.ext rfl he.symm⟩

private theorem mem_high (t) : t ∈ B.high ↔ t.2 < B.width ∧ ¬ B.Public t := by
  constructor
  · intro h
    obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.lt_sub_iff_add_lt'.mp (List.mem_range.mp hk),
      Nat.not_lt.mpr (Nat.le_add_right ..)⟩
  · rintro ⟨h, h'⟩
    have hw : B.grid.width t.1 ≤ t.2 := Nat.not_lt.mp h'
    have e := Nat.add_sub_of_le hw
    refine List.mem_flatMap.mpr ⟨t.1, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
    refine List.mem_map.mpr ⟨_, List.mem_range.mpr ?_, Prod.ext rfl e⟩
    exact Nat.lt_sub_iff_add_lt'.mpr (e.symm ▸ h)

private def zeroPad (i : B.grid.Idx) : B.Cell :=
  label _ fun t => (i t.1).getLsbD t.2

private theorem bit_zeroPad (i) {t : Wire d} (ht : t.2 < B.width) :
    bit (B.zeroPad i) t = (i t.1).getLsbD t.2 :=
  bit_label _ ht

end

def clean : Scratch := fun _ => false

private theorem trace_uncopy (h : B.Ready) (bus i) :
    Trace (B.step bus) (layer B.signCtrl B.high) (B.embed i) (B.zeroPad i) := by
  have pub a : B.Public (a, B.grid.width a - 1) :=
    Nat.sub_lt (h.valid a) Nat.zero_lt_one
  apply trace_layer _ _ _ _ (B.nodup_high)
  · intro t ht
    refine ⟨((B.mem_high t).mp ht).1, ?_⟩
    rintro c ⟨⟩
    exact ⟨B.public_lt h (pub _), fun hm => ((B.mem_high _).mp hm).2 (pub _)⟩
  · intro s hs
    rw [B.bit_zeroPad i hs, B.bit_embed i hs]
    by_cases hp : B.Public s
    · rw [ite_eq_right (show s ∉ B.high from fun hm => ((B.mem_high _).mp hm).2 hp), ite_eq_left hp]
    · rw [ite_eq_left ((B.mem_high _).mpr ⟨hs, hp⟩), ite_eq_right hp,
        BitVec.getLsbD_of_ge _ _ (Nat.not_lt.mp hp)]
      rw [signCtrl, Option.elim_some, B.bit_embed i (B.public_lt h (pub _)), ite_eq_left (pub _)]
      rw [BitVec.msb, BitVec.getMsbD, Nat.sub_zero, decide_eq_true (h.valid _),
        Bool.true_and, Bool.xor_self]

theorem trace_prepare (h : B.Ready) (bus i) :
    Trace (B.step bus) B.prepare (B.embed i) (B.placed i clean) := by
  refine (B.trace_uncopy h bus i).append ?_
  apply trace_layer _ _ _ _ (B.nodup_marks)
  · intro t ht
    rw [(B.mem_marks t).mp ht]
    exact ⟨Nat.sub_lt ((by decide : 0 < 10).trans_le (B.wide h)) (by decide),
      fun _ e => by cases e⟩
  · intro s hs
    rw [B.bit_placed i _ hs, B.bit_zeroPad i hs, placedBit]
    by_cases hm : s ∈ B.marks
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
      have hn := B.not_public_top h a 3 (by decide)
      rw [ite_eq_right hn, ite_eq_left rfl, ite_eq_left hm,
        BitVec.getLsbD_of_ge _ _ (Nat.not_lt.mp hn)]
      rfl
    · rw [ite_eq_right hm, ite_eq_right ((B.mem_marks s).not.mp hm)]
      by_cases hp : B.Public s
      · rw [ite_eq_left hp]
      rw [ite_eq_right hp, BitVec.getLsbD_of_ge _ _ (Nat.not_lt.mp hp)]
      simp only [clean, ite_self]

/-! ## Compiling a packet -/

def addr (t : Wire d) : ℕ := B.grid.start t.1 + t.2

/-- Decode a public bit address. -/
def wire (j : ℕ) : Wire d :=
  if h : j < B.grid.bits then
    ((B.grid.exists_addr h).choose, (B.grid.exists_addr h).choose_spec.choose)
  else (.inl 0, 0)

theorem wire_spec {j} (hj : j < B.grid.bits) :
    B.Public (B.wire j) ∧ B.addr (B.wire j) = j := by
  rw [wire, dite_eq_left hj]
  exact (B.grid.exists_addr hj).choose_spec.choose_spec

def load (s : Bool) : Rev.Wire → List (Instr d)
  | .const false => []
  | .const true => [.inl (B.slot s, none, none)]
  | .bit j => if j < B.grid.bits then [.inl (B.slot s, some (B.wire j), none)]
              else [.inr (s, j - B.grid.bits)]

/-- Load the controls, edit, then unload by reversing the loads. -/
def packet (g : Rev.Gate) : List (Instr d) :=
  if g.target < B.grid.bits ∧ g.x ≠ .bit g.target ∧ g.y ≠ .bit g.target then
    let l := B.load false g.x ++ B.load true g.y
    l ++ [.inl (B.wire g.target, some (B.slot false), some (B.slot true))] ++ l.reverse
  else []

def bump (r : Scratch) (s : Bool) (b : Bool) : Scratch :=
  fun s' => r s' ^^ (b && decide (s' = s))

theorem toggle_slot (h : B.Ready) (i r s b) :
    toggle (B.placed i r) (B.slot s) b = B.placed i (bump r s b) := by
  apply B.eq_placed h
  · intro t ht
    rw [bit_toggle _ _ _ (B.public_lt h ht), decide_eq_false (B.slot_ne h ht s).symm,
      Bool.and_false, Bool.xor_false, B.bit_placed_public h _ _ ht]
  · intro s'
    rw [bit_toggle _ _ _ (B.slot_lt h s'), B.bit_placed_slot h, bump]
    simp only [(B.slot_injective h).eq_iff]
  · intro t ht h₁ h₂
    rw [bit_toggle _ _ _ ht, decide_eq_false (h₂ _), Bool.and_false, Bool.xor_false,
      B.bit_placed_other _ _ ht h₁ h₂]

theorem bit_placed_wire (h : B.Ready) (i r bus) {j} (hj : j < B.grid.bits) :
    bit (B.placed i r) (B.wire j) = (B.grid.pack i bus).testBit j :=
  (B.bit_placed_public h i r (B.wire_spec hj).1).trans <|
    (B.grid.testBit_pack_addr i bus (B.wire_spec hj).1).symm.trans <| congrArg _ (B.wire_spec hj).2

theorem trace_load (h : B.Ready) (bus i r s u) :
    Trace (B.step bus) (B.load s u) (B.placed i r)
      (B.placed i (bump r s (u.read (B.grid.pack i bus)))) := by
  rw [← B.toggle_slot h]
  rcases u with (_ | _) | j
  · exact .nil _
  · exact .single ⟨Flip.valid_mk (B.slot_lt h s) (control_none _) (control_none _), rfl⟩
  by_cases hj : j < B.grid.bits
  · rw [load, ite_eq_left hj]
    have hp := (B.wire_spec hj).1
    refine .single ⟨Flip.valid_mk (B.slot_lt h s) (control_some (B.slot_ne h hp s).symm
      (B.public_lt h hp)) (control_none _), ?_⟩
    change toggle _ _ (bit _ _ && true) = _
    rw [Bool.and_true, B.bit_placed_wire h i r bus hj]
    rfl
  rw [load, ite_eq_right hj, Rev.Wire.read, Grid.testBit_pack, ite_eq_right hj]
  refine .single ⟨B.bright_placed h _ _, ?_, rfl⟩
  rw [B.toggle_slot h]
  exact B.bright_placed h _ _

private theorem toggle_public (h : B.Ready) (i j bus r) {t} (ht : t < B.grid.bits) (b)
    (hj : B.grid.pack j bus = Rev.toggle (B.grid.pack i bus) t b) :
    toggle (B.placed i r) (B.wire t) b = B.placed j r := by
  obtain ⟨hp, he⟩ := B.wire_spec ht
  apply B.eq_placed h
  · intro s hs
    have he' : B.grid.start s.1 + s.2 = t ↔ s = B.wire t :=
      ⟨fun h' => Prod.ext_iff.mpr (B.grid.addr_inj hs hp (h'.trans he.symm)),
       by rintro rfl; exact he⟩
    rw [bit_toggle _ _ _ (B.public_lt h hs), B.bit_placed_public h _ _ hs,
      ← B.grid.testBit_pack_addr j bus hs, hj, Rev.testBit_toggle,
      B.grid.testBit_pack_addr _ _ hs]
    simp only [he']
  · intro s
    rw [bit_toggle _ _ _ (B.slot_lt h s), decide_eq_false (B.slot_ne h hp s),
      Bool.and_false, Bool.xor_false, B.bit_placed_slot h]
  · intro s hs h₁ h₂
    have hn : s ≠ B.wire t := fun e => h₁ (e ▸ hp)
    rw [bit_toggle _ _ _ hs, decide_eq_false hn, Bool.and_false, Bool.xor_false,
      B.bit_placed_other _ _ hs h₁ h₂]

theorem trace_packet (h : B.Ready) (bus i g) :
    Trace (B.step bus) (B.packet g) (B.placed i clean)
      (B.placed (B.grid.perm [g] bus i) clean) := by
  let j := B.grid.perm [g] bus i
  change Trace _ _ _ (B.placed j clean)
  by_cases ht : g.target < B.grid.bits
  swap
  · have hi : j = i := by
      rw [show j = _ from B.grid.perm_apply [g] bus i, Grid.clamp, List.filter_cons,
        decide_eq_false ht]
      exact B.grid.unpack_pack ..
    rw [packet, ite_eq_right (mt And.left ht), hi]
    exact Trace.nil _
  have he : B.grid.pack j bus =
      Rev.toggle (B.grid.pack i bus) g.target (g.ctrl (B.grid.pack i bus)) := by
    dsimp only [j]
    rw [Grid.pack_perm, Grid.clamp, List.filter_cons, decide_eq_true ht]
    rfl
  by_cases hm : g.x ≠ .bit g.target ∧ g.y ≠ .bit g.target
  swap
  · have : g.ctrl (B.grid.pack i bus) = false := by
      apply Bool.eq_false_iff.mpr
      rw [Rev.Gate.ctrl]
      simp only [ne_eq, Bool.and_eq_true, bne_iff_ne]
      exact fun h => hm h.1.1
    rw [this] at he
    have hi : j = i := (B.grid.unpack_pack j bus).symm.trans <|
      (congrArg B.grid.unpack he).trans (B.grid.unpack_pack i bus)
    rw [packet, ite_eq_right (mt And.right hm), hi]
    exact Trace.nil _
  obtain ⟨hx, hy⟩ := hm
  rw [packet, ite_eq_left ⟨ht, hx, hy⟩]
  let r := bump (bump clean false (g.x.read (B.grid.pack i bus))) true
    (g.y.read (B.grid.pack i bus))
  have endTrace := (B.trace_load h bus j clean false g.x).append
    (B.trace_load h bus j _ true g.y)
  rw [he, Rev.Wire.read_toggle hx, Rev.Wire.read_toggle hy] at endTrace
  refine Trace.append ?_ (Trace.reverse (fun h => B.step_symm h) endTrace)
  refine ((B.trace_load h bus i clean false g.x).append
    (B.trace_load h bus i _ true g.y)).append (Trace.single ?_)
  change B.step _ _ (B.placed i r) (B.placed j r)
  have hp := (B.wire_spec ht).1
  refine ⟨Flip.valid_mk (B.public_lt h hp)
    (control_some (B.slot_ne h hp _) (B.slot_lt h _))
    (control_some (B.slot_ne h hp _) (B.slot_lt h _)), ?_⟩
  change toggle _ _ (bit _ _ && bit _ _) = _
  rw [B.bit_placed_slot h, B.bit_placed_slot h]
  have eq : (r false && r true) = g.ctrl (B.grid.pack i bus) := by
    simp [r, bump, clean, Rev.Gate.ctrl, bne_iff_ne.mpr hx, bne_iff_ne.mpr hy]
  rw [eq]
  exact B.toggle_public h i j bus _ ht _ he

theorem length_load (s u) : (B.load s u).length ≤ 1 := by
  cases u with
  | const b => cases b <;> simp [load]
  | bit j =>
    rw [load]
    split <;> exact le_rfl

theorem length_packet (g) : (B.packet g).length ≤ 5 := by
  unfold packet
  split
  · simp only [List.length_append, List.length_singleton, List.length_reverse]
    have := B.length_load false g.x
    have := B.length_load true g.y
    omega
  · exact Nat.zero_le _

omit [NeZero d] in
theorem length_prepare :
    B.prepare.length ≤ Fintype.card (Axis d) * (B.width + 1) := by
  rw [prepare, layer, layer, List.length_append, List.length_map, List.length_map, marks,
    List.length_map, Finset.length_toList, Finset.card_univ, Nat.mul_add, Nat.mul_one]
  apply Nat.add_le_add_right
  rw [high, ← Finset.card_univ, ← Finset.length_toList]
  induction (Finset.univ : Finset (Axis d)).toList with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
      List.length_cons, Nat.succ_mul, Nat.add_comm (_ * _)]
    exact Nat.add_le_add (Nat.sub_le ..) ih

/-! ## Geometry of bright labels -/

section
omit [NeZero d]

theorem bright_toInt (h : B.Ready) {l : B.Cell} (hl : B.Bright l) (a) :
    (l a).toInt = (l a).toNat := by
  apply BitVec.toInt_eq_toNat_of_msb
  have hw : 0 < B.width := (by decide : 0 < 10).trans_le (B.wide h)
  rw [BitVec.msb, BitVec.getMsbD, Nat.sub_zero, decide_eq_true hw, Bool.true_and]
  exact (hl a).1

private theorem bright_range {l : B.Cell} (hl : B.Bright l) (a) :
    2 ^ (B.width - 3) ≤ (l a).toNat ∧ (l a).toNat < 2 ^ (B.width - 2) := by
  refine ⟨Nat.ge_two_pow_of_testBit ?_, Nat.lt_pow_two_of_testBit _ ?_⟩
  · exact (BitVec.testBit_toNat _).trans (hl a).2.2
  · intro i hi
    rw [BitVec.testBit_toNat]
    by_cases h : i ≥ B.width
    · exact BitVec.getLsbD_of_ge _ _ h
    rcases (show i = B.width - 1 ∨ i = B.width - 2 by omega) with rfl | rfl
    · exact (hl a).1
    · exact (hl a).2.1

private theorem pow_sub_mesh {i} (h : i ≤ B.width) :
    2 ^ (B.width - i) * B.padded.mesh = (2 : ℝ) ^ B.side / 2 ^ i := by
  change (2 : ℝ) ^ _ * (1 / 2 ^ B.grid.depth) = _
  rw [pow_sub₀ _ two_ne_zero h, ← div_eq_mul_inv, width, pow_add, div_mul_eq_mul_div,
    mul_one_div,
    mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]

theorem bright_cell (h : B.Ready) {l : B.Cell} (hl : B.Bright l) {z}
    (hz : z ∈ B.padded.cell l) (a) :
    2 ^ B.side / (2 : ℝ) ^ 3 ≤ z a ∧ z a < 2 ^ B.side / (2 : ℝ) ^ 2 := by
  rw [← B.pow_sub_mesh (show 3 ≤ B.width from (by decide : 3 ≤ 10).trans (B.wide h)),
    ← B.pow_sub_mesh (show 2 ≤ B.width from (by decide : 2 ≤ 10).trans (B.wide h)),
    ← le_div_iff₀ B.padded.mesh_pos, ← div_lt_iff₀ B.padded.mesh_pos]
  have he : ⌊z a / B.padded.mesh⌋ = (l a).toNat :=
    (B.padded.mem_cell_iff.mp hz a).trans (B.bright_toInt h hl a)
  obtain ⟨h₁, h₂⟩ := B.bright_range hl a
  have f (n : ℕ) : ((2 ^ n : ℤ) : ℝ) = (2 : ℝ) ^ n := by
    rw [Int.cast_pow, Int.cast_ofNat]
  rw [← f, ← f (B.width - 2), ← Int.le_floor, ← Int.floor_lt, he]
  exact_mod_cast And.intro h₁ h₂

end

end Board

end OAI.MathematicalPhysics.NewtonianGravity.Three.CJ
