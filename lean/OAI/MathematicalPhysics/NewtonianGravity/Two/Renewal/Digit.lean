module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Hardware
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Compiler
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Slot
import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Stacks
import OAI.MathematicalPhysics.NewtonianGravity.Read
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit

open Exec

open Dial Function
open ContinuousLinearMap renaming map_zero → clm_zero, map_add → clm_add, map_smul → clm_smul

variable {d n : ℕ} {s : Stock d} {A : ℕ}

/-- Hold the color on side r fixed and vary the other color. -/
def palette (r : Bool) (h : High n) (c b : Bits n) : High n × Color n :=
  if r then (h, b, c) else (h, c, b)

/-- The tapes used to position chambers, with the structural
conditions we'll need for exposure. -/
structure Shelved (s : Stock d) [NeZero d] (t : s.cfg.Chamber → Tape) : Prop where
  length (x r) : (t x r).length = s.k
  small (x r) : ‖(value (t x r) : Rn d)‖ ≤ (s.cfg.N ^ 8)⁻¹
  fixed (r h c b) : t (palette r h c b) r = t (palette r h c (dark _)) r
  additive (r h c) : ∃ w : Fin (2800*s.n) → Rn d, ∀ b,
    value (t (palette r h c b) (!r)) =
      value (t (palette r h c (dark _)) (!r)) + ∑ i, if b i then w i else 0

def Stock.zone (s : Stock d) (x : s.Record) := x.2.2.2.2.2.2

/-- Target records for door excursions; blank outside the zone. -/
def Stock.target (s : Stock d) : s.cfg.Port ↪ s.Record where
  toFun i := (0, 0, (0, 0), none, 0, (dark _, dark _), some (some i))
  inj' := fun _ _ h => Option.some.inj (Option.some.inj (congrArg s.zone h))

/-- The encoding and the layout of chambers we need it to match. -/
structure Code (s : Stock d) where
  bits : s.Record → s.Wire → Bool
  shelf : s.cfg.Chamber → Tape

def Code.stamp (e : Code s) (x : s.Record) : s.State :=
  Circuit.ready (e.bits x) false

/-- Good encoding. `signals` and `inj` ensure the circuit compiler
can implement masked swaps in memory; `spot` gets zoning right
(for idling and links). `target` and `bay` ensure alignment at
link bridgeheads and lanes, respectively. Knowing no more about
the shelf than `Shelved` is enough to realize ticks. -/
structure Coded [NeZero d] (e : Code s) : Prop where
  signals (i) : s.wires (fun x => e.bits x i)
  inj : Injective e.bits
  spot (x) : s.key (e.stamp x) = (rack s.req).spot (s.zone x)
  target (i) : center (s.tape (e.stamp (s.target i))) = (0 : PC d)
  bay (c b) : center (s.tape (e.stamp (s.bay c b))) =
    center (e.shelf c) + unit s.T • s.lanes.tag b
  shelf : Shelved s e.shelf

/-! ## Bits for stores -/

variable {X Y : Type}

def bit (l : List Bool) (i : ℕ) := (l[i]?).getD false

def pad (k) := List.replicate k false

/-- Bit layout respecting chunking `a`. -/
structure Stores (a : Wires X) (x : X) (k : ℕ) (f : X → List Bool) : Prop where
  length (z) : (f z).length = k
  injective : Injective f
  blank : f x = pad k
  wires (i) : a (fun z => bit (f z) i)

namespace Stores

variable {a : Wires X} {b : Wires Y} {x : X} {y : Y} {k m : ℕ}
  {f : X → List Bool} {g : Y → List Bool}

lemma prod (h : Stores a x k f) (h' : Stores b y m g) :
    Stores (a ×ᵥ b) (x, y) (k + m) (fun z => f z.1 ++ g z.2) where
  length z := by rw [List.length_append, h.length, h'.length]
  injective _ _ eq :=
    let parts := List.append_inj eq ((h.length _).trans (h.length _).symm)
    Prod.ext (h.injective parts.1) (h'.injective parts.2)
  blank := by rw [h.blank, h'.blank]; exact (List.replicate_add ..).symm
  wires i := by
    simp only [bit, List.getElem?_append, h.length]
    split
    · exact .inl ⟨_, h.wires i, rfl⟩
    · exact .inr ⟨_, h'.wires _, rfl⟩

lemma padded (h : Stores a x k f) (m : ℕ) :
    Stores a x (m+k) (fun z => pad m ++ f z) where
  length z := by rw [List.length_append, h.length, pad, List.length_replicate]
  injective _ _ eq := h.injective (List.append_cancel_left eq)
  blank := by rw [h.blank]; exact (List.replicate_add ..).symm
  wires i := by
    simp only [bit, List.getElem?_append, pad, List.getElem?_replicate, List.length_replicate]
    split
    · have g := h.wires k
      have q z : (f z)[k]? = none := List.getElem?_eq_none (h.length z).le
      simp only [bit, q] at g
      exact g
    · exact h.wires _

lemma literal (n) : Stores free (dark n) (2800*n) List.ofFn :=
  ⟨fun _ => List.length_ofFn, List.ofFn_injective, List.ofFn_const .., fun _ => trivial⟩

lemma exists_free [Finite X] (x : X) (h : Nat.card X ≤ 2^k) :
    ∃ f, Stores free x k f := by
  let := Fintype.ofFinite X
  have hh : Fintype.card X ≤ Fintype.card (Fin k → Bool) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact h
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le hh
  let σ := Equiv.swap (e x) (fun _ => false)
  refine ⟨_, fun _ => List.length_ofFn,
    List.ofFn_injective.comp (σ.injective.comp e.injective), ?_, fun _ => trivial⟩
  exact (congrArg List.ofFn (Equiv.swap_apply_left ..)).trans (List.ofFn_const ..)

end Stores

/-- Stored like a chunk of size `N^k`. -/
def Storable (n k : ℕ) (a : Wires X) (x : X) :=
  ∃ f, Stores a x (4*(k*n)) f

namespace Storable

lemma prod {a : Wires X} {b : Wires Y} {x : X} {y : Y} {k m}
    (h : Storable n k a x) (h' : Storable n m b y) :
    Storable n (k+m) (a ×ᵥ b) (x, y) := by
  unfold Storable
  rw [Nat.add_mul, Nat.mul_add]
  exact ⟨_, h.choose_spec.prod h'.choose_spec⟩

lemma field [Finite X] (x : X) {k} (h : Nat.card X ≤ cap n k) :
    Storable n k free x := by
  refine Stores.exists_free x ?_
  rw [pow_mul]
  exact h

lemma chunk (n k) : Storable n k free (0 : Chunk n k) :=
  field _ (card_chunk ..).le

end Storable

/-! ## Numerics of codes -/

variable [NeZero d]

def glyphs (l : List Bool) := l.map (·, false)

def placeValue (l : List Bool) : Rn d := value (glyphs l)

lemma place_append (l l') :
    (placeValue (l ++ l') : Rn d) =
      placeValue l + unit l.length • placeValue l' := by
  unfold placeValue glyphs
  rw [List.map_append, value_append, List.length_map]

lemma place_cons (b l) :
    (placeValue (b :: l) : Rn d) = (16:ℝ)⁻¹ • (mark (b, false) + placeValue l) := rfl

lemma place_pad (k) : placeValue (pad k) = (0 : Rn d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show pad (k+1) = false :: pad k from List.replicate_succ,
        place_cons, mark_zero, ih, add_zero, smul_zero]

lemma literal_sum (n : ℕ) :
    ∃ w : Fin n → Rn d, ∀ b,
      placeValue (List.ofFn b) = ∑ i, if b i then w i else 0 := by
  induction n with
  | zero =>
    refine ⟨0, fun _ => ?_⟩
    rw [List.ofFn_zero, Fin.sum_univ_zero]
    rfl
  | succ n ih =>
    obtain ⟨w, h⟩ := ih
    let r := (16:ℝ)⁻¹
    refine ⟨Fin.cons (r • mark (true, false)) (fun i => r • w i), fun b => ?_⟩
    rw [List.ofFn_succ, place_cons, h, smul_add, Finset.smul_sum, Fin.sum_univ_succ,
        Fin.cons_zero]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · cases (b 0)
      · rw [mark_zero, smul_zero]; rfl
      · rfl
    · rw [Fin.cons_succ]
      cases b i.succ
      · exact smul_zero _
      · rfl

omit [NeZero d] in
lemma glyphs_injective : Injective glyphs :=
  LeftInverse.injective (g := List.map Prod.fst)
    (by intro l; rw [glyphs, List.map_map]; exact List.map_id _)

lemma place_unique {l l' : List Bool} (hlen : l.length = l'.length)
    (h : (placeValue l : Rn d) = placeValue l') : l = l' := by
  have zero : ‖(0 : Rn d)‖ < 1/4 := by rw [norm_zero]; est
  refine glyphs_injective (stack_unique ?_ zero zero h)
  simp only [glyphs, List.length_map, hlen]

/-! ## Lanes -/

/-- The specified lane tags reflect a code at the very end
of the tape on each side. -/
def Last (l : Lanes d) :=
  ∃ f, Stores free (0 : l.Bin) (l.w+1) f ∧
    ∀ r b, placeValue (f b) = unit (l.w+1) • side r (l.tag b)

lemma lanes (w : ℕ) :
    ∃ l : Lanes d, l.Valid ∧ l.w = w ∧ Last l := by
  obtain ⟨f, hf⟩ := Stores.exists_free (0 : Fin (w+1))
    ((Nat.card_fin _).trans_le (Nat.lt_two_pow_self (n := w+1)).le)
  let tag b : PC d := ((16:ℝ) ^ (w+1)) • sides (fun _ => placeValue (f b))
  have he r b : placeValue (f b) = unit (w+1) • side r (tag b) := by
    rw [show side r (tag b) = _ from clm_smul (side r) _ _, side_sides,
        unit, inv_smul_smul₀ (pow_ne_zero _ (by est))]
  refine ⟨⟨w, tag⟩, ⟨?_, ?_⟩, rfl, f, hf, he⟩
  · intro b c h
    have h : tag b = tag c := h
    refine hf.injective (place_unique (d := d) ((hf.length _).trans (hf.length _).symm) ?_)
    rw [he false, he false, h]
  · exact fun b => DyadPoint.smul ((IsDyad.ofNat 16).pow _)
      (sides_dyad (fun _ => dyad_value _))

/-! ## Fields of the code -/

namespace Stock

variable (s : Stock d)
omit [NeZero d]

abbrev Data := High s.n × Low s.n × Reg s.n × Option s.Tok × Tag s.n

def clear : s.Data := (0, 0, 0, none, 0)

def dataW : Wires s.Data := highW ×ᵥ lowW ×ᵥ free ×ᵥ free ×ᵥ free

def data (x : s.Record) : s.Data :=
  (x.1, x.2.1, x.2.2.1.1, x.2.2.2.1, x.2.2.2.2.1)

def bin (x : s.Record) : s.cfg.Bin := x.2.2.1.2

def color (r : Bool) (x : s.Record) : Bits s.n :=
  let c := x.2.2.2.2.2.1
  if r then c.2 else c.1

abbrev Payload := (s.Data × Bits s.n) × s.cfg.Bin

def payloadW : Wires s.Payload := (s.dataW ×ᵥ free) ×ᵥ free

def payload (r : Bool) (x : s.Record) : s.Payload :=
  ((s.data x, s.color r x), s.bin x)

lemma payload_sends (r) :
    Sends s.wires s.payloadW (s.payload r) := by
  have h : Sends s.wires s.wires id := Sends.id
  have fields : Sends s.wires s.dataW s.data :=
    h.fst.pair <| h.snd.fst.pair <| h.snd.snd.fst.fst.pair <|
      h.snd.snd.snd.fst.pair h.snd.snd.snd.snd.fst
  have a : Sends free free (fun c : Color s.n => if r then c.2 else c.1) := Sends.any
  exact (fields.pair (a.comp h.snd.snd.snd.snd.snd.fst)).pair h.snd.snd.fst.snd

lemma zone_sends : Sends s.wires free s.zone :=
  let h : Sends s.wires s.wires id := Sends.id
  h.snd.snd.snd.snd.snd.snd

lemma record_ext {x y} (hz : s.zone x = s.zone y)
    (h : ∀ r, s.payload r x = s.payload r y) : x = y := by
  let read (a b : s.Payload) (z : Zone s.req) : s.Record :=
    let v := a.1.1
    (v.1, v.2.1, (v.2.2.1, a.2), v.2.2.2.1, v.2.2.2.2, (a.1.2, b.1.2), z)
  exact (congr (congrArg₂ read (h false) (h true)) hz :)

lemma storable (H : Large s A) [Finite s.Tok] :
    Storable s.n 5533 s.dataW s.clear := by
  have cache : Nat.card (Option s.Tok) ≤ cap s.n 1 := by
    rw [Finite.card_option, cap.base]
    exact (Nat.le_succ _).trans H.alphabet
  have small := Storable.chunk s.n 1
  have low : Storable s.n 65 lowW (0 : Low s.n) :=
    small.prod (Storable.chunk _ _)
  have page := (Storable.chunk s.n 1200).prod (Storable.chunk s.n 1200)
  have row := small.prod (small.prod (page.prod (Storable.chunk s.n 64)))
  exact ((row.prod page).prod (low.prod ((Storable.chunk _ 600).prod
    ((Storable.field none cache).prod small))) :)

end Stock

/-! ## Assembling the code -/

/-- Core encoding and lane suffix, padded to fit their depths exactly. -/
structure Blocks (s : Stock d) where
  head : s.Data × Bits s.n → List Bool
  tail : s.cfg.Bin → List Bool

namespace Blocks

structure Valid (b : Blocks s) : Prop where
  k : s.k ≤ s.T
  head : Stores (s.dataW ×ᵥ free) (s.clear, dark _) s.k b.head
  tail : Stores free 0 (s.T-s.k) b.tail
  small (z) : ‖(placeValue (b.head z) : Rn d)‖ ≤ (s.cfg.N ^ 8)⁻¹
  additive (z) : ∃ w : Fin (2800*s.n) → Rn d, ∀ c,
    placeValue (b.head (z, c)) =
      placeValue (b.head (z, dark _)) + ∑ i, if c i then w i else 0
  lane (r i) :
    placeValue (b.tail i) = unit (s.T-s.k) • side r (s.lanes.tag i)

private lemma app_literal (l : List Bool) (n : ℕ) :
    ∃ w : Fin n → Rn d, ∀ c,
      placeValue (l ++ List.ofFn c) =
        placeValue (l ++ pad n) + ∑ i, if c i then w i else 0 := by
  obtain ⟨w, hw⟩ := literal_sum (d := d) n
  refine ⟨fun i => unit l.length • w i, fun c => ?_⟩
  rw [place_append, place_append, place_pad, smul_zero, add_zero, hw, Finset.smul_sum]
  exact congrArg _ (Finset.sum_congr rfl (fun i _ => by split; rfl; exact smul_zero _))

private lemma pad_short (l : List Bool) {k j} (hle : j ≤ k) :
    ‖(placeValue (pad k ++ l) : Rn d)‖ ≤ unit j := by
  rw [place_append, place_pad, zero_add, pad, List.length_replicate, norm_smul,
      Real.norm_eq_abs, abs_of_pos (unit_pos _)]
  have h : ‖(placeValue l : Rn d)‖ ≤ 1 :=
    (norm_value_lt _).le.trans (by est)
  exact (mul_le_of_le_one_right (unit_pos _).le h).trans <|
    le_of_eq_of_le (show unit k = unit j * unit (k-j) by rw [← unit_add, Nat.add_sub_of_le hle])
      (mul_le_of_le_one_right (unit_pos _).le (unit_le _))

/-- Lay out the fields on each tape.
At the head: front padding, metadata encoding and literal color.
At the tail: padding then lane code. -/
private lemma blocks (H : Large s A) [Finite s.Tok] (hl : Last s.lanes) :
    ∃ b : Blocks s, b.Valid := by
  obtain ⟨f, hf⟩ := s.storable H
  obtain ⟨g, hg, eg⟩ := hl
  have u : 30000*s.n ≤ s.k := Nat.mul_le_mul_right _ (by have := H.C; omega)
  have v : s.k + s.n ≤ s.T := by
    change (s.C - 8)*s.n + s.n ≤ (3*s.C - 8)*s.n
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by have := H.C; omega)
  let m := s.k - (4*(5533*s.n) + 2800*s.n)
  let j := (s.T - s.k) - (s.lanes.w+1)
  have hm : m + (4*(5533*s.n) + 2800*s.n) = s.k := Nat.sub_add_cancel (by omega)
  have hj : j + (s.lanes.w+1) = s.T - s.k := Nat.sub_add_cancel (by have := H.lanes; omega)
  refine ⟨⟨(fun z => pad m ++ (f z.1 ++ List.ofFn z.2)), (fun i => pad j ++ g i)⟩, ?_⟩
  refine ⟨by omega, hm ▸ ((hf.prod (Stores.literal _)).padded m), hj ▸ hg.padded j, ?_, ?_, ?_⟩
  · intro z
    rw [← Large.unit_mul]
    exact pad_short _ (by unfold m; omega)
  · intro z
    simp only [← List.append_assoc]
    rw [show List.ofFn (dark s.n) = pad _ from List.ofFn_const ..]
    exact (app_literal (d := d) (pad m ++ f z) (2800*s.n) :)
  · intro r i
    dsimp only
    rw [place_append, place_pad, zero_add, pad, List.length_replicate,
        eg r, smul_smul, ← unit_add, hj]

variable (b : Blocks s)

def all (p : s.Payload) := b.head p.1 ++ b.tail p.2

def code : Code s where
  bits x
    | .inl i => lamp (s.zone x) i
    | .inr (r, i) => bit (b.all (s.payload r x)) i
  shelf c r := glyphs (b.head (s.payload r (s.bay c 0)).1)

namespace Valid

variable {b} (h : b.Valid)
include h

lemma stores : Stores s.payloadW ((s.clear, dark _), 0) s.T b.all := by
  have a := h.head.prod h.tail
  rw [Nat.add_sub_of_le h.k] at a
  exact a

lemma signals (i) : s.wires (fun x => b.code.bits x i) := by
  rcases i with i | ⟨r, i⟩
  · exact s.zone_sends (fun z => lamp z i) trivial
  · exact s.payload_sends r _ (h.stores.wires i)

lemma tape (x r) :
    s.tape (b.code.stamp x) r = glyphs (b.all (s.payload r x)) := by
  have len := h.stores.length (s.payload r x)
  apply List.ext_getElem
  · rw [s.tape_length, glyphs, List.length_map, len]
  · intro i hi hj
    simp only [Stock.tape, List.getElem_ofFn, glyphs, List.getElem_map]
    change (bit (b.all (s.payload r x)) i, false) = _
    rw [bit, List.getElem?_eq_getElem]
    rfl

lemma injective : Injective b.code.bits := by
  intro x y e
  have hz := lamp_injective (p := s.req)
    (show lamp (s.zone x) = lamp (s.zone y) from funext fun i => congrFun e (.inl i))
  apply s.record_ext hz
  intro r
  apply h.stores.injective
  apply glyphs_injective
  rw [← h.tape, ← h.tape, Code.stamp, Code.stamp, e]

lemma target (i) :
    center (s.tape (b.code.stamp (s.target i))) = (0 : PC d) := by
  refine side_ext fun r => ?_
  have ep : s.payload r (s.target i) = ((s.clear, dark _), 0) := by cases r <;> rfl
  rw [side_center, clm_zero, h.tape, ep, h.stores.blank]
  exact place_pad _

lemma bay (c i) :
    center (s.tape (b.code.stamp (s.bay c i))) =
      center (b.code.shelf c) + unit s.T • s.lanes.tag i := by
  refine side_ext fun r => ?_
  rw [clm_add, clm_smul, side_center, side_center, h.tape]
  let v := (s.payload r (s.bay c 0)).1
  change placeValue (b.head v ++ b.tail i) = placeValue (b.head v) + _
  rw [place_append, h.head.length, h.lane r, smul_smul, ← unit_add, Nat.add_sub_of_le h.k]

lemma shelf : Shelved s b.code.shelf where
  length x r := by
    change (glyphs (b.head _)).length = _
    rw [glyphs, List.length_map, h.head.length]
  small x r := h.small _
  fixed r _ _ _ := by cases r <;> rfl
  additive r a c := by
    cases r <;> exact (h.additive (a, 0, 0, none, 0) :)

end Valid
end Blocks

theorem encoded (H : Large s A) [Finite s.Tok] (hl : Last s.lanes) :
    ∃ e : Code s, Coded e := by
  obtain ⟨b, h⟩ := Blocks.blocks H hl
  exact ⟨b.code, h.signals, h.injective, fun _ => rfl, h.target, h.bay, h.shelf⟩

/-! ## Putting it together

Only one gap remains between `Primitives` and the entire live digital
memory: the chamber exposures, which must fit the shelves.
-/

/-- The required placement of exposures. -/
def Lit (s : Stock d) (hub : (rack s.req).Key → PC d)
    (shelf : s.cfg.Chamber → Tape) : Prop :=
  ∃ w : TickPlan s.cfg,
    w.Valid ∧
    (∀ c, w.origin c = hub (rack s.req).white + center (shelf c)) ∧
    ∀ t, ∀ shot ∈ w.shots t, s.safe true (hub (rack s.req).work) shot.token

variable {hub : (rack s.req).Key → PC d} {e : Code s}

private lemma Coded.dock (he : Coded e) (H : Large s A)
    {w : TickPlan s.cfg} (ho : ∀ c, w.origin c = hub (rack s.req).white + center (e.shelf c))
    (c b) : w.dock c b = s.pose hub (e.stamp (s.bay c b)) := by
  refine Equiv.ext fun z => ?_
  rw [H.pose, he.bay, he.spot, TickPlan.dock, TickPlan.box,
      Equiv.trans_apply, Equiv.trans_apply, s.cfg.lanes.enter_apply H.N.ne',
      dil_apply H.ell_pos.ne', Equiv.coe_addRight, ho, H.unit_depth, smul_smul]
  have eq : s.cfg.ell * (s.cfg.N ^ 24)⁻¹ = s.cfg.M⁻¹ := by
    rw [Config.ell, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ H.N.ne'), one_mul]
  rw [eq,
    show (rack s.req).spot (s.zone (s.bay c b)) = (rack s.req).white from rfl,
    smul_add, smul_smul, mul_comm _ (s.cfg.N ^ 8)]
  dsimp only
  rw [add_comm, add_comm (s.cfg.M⁻¹ • z), ← add_assoc, add_assoc (hub _)]

private lemma Mounted.placement (h : Mounted s (rack s.req) A hub) (H : Large s A) (x) :
    IsPlacement s.cfg.M (s.pose hub x) := by
  refine ⟨[], _, Word.dyadic_nil,
    Word.dyadic_translate ((h.dyad (s.key x)).add (dyad_center (s.tape x))),
    Equiv.ext (fun z => ?_)⟩
  rw [H.pose, Word.equiv_nil, Equiv.trans_apply, Equiv.trans_apply,
      Equiv.refl_apply, dil_apply (inv_ne_zero H.M.ne'),
      Word.coe_equiv, Word.act_translate, add_comm]

theorem Mounted.live (h : Mounted s (rack s.req) A hub)
    (H : Large s A) (hc : s.cfg.Valid)
    (he : Coded e) (hl : Lit s hub e.shelf) :
    ∃ b : Bench s, Live b := by
  obtain ⟨w, hw, ho, shots⟩ := hl
  obtain ⟨g, gap, waits⟩ := h.gap
  obtain ⟨r, hr, rest⟩ := h.rest
  let b : Bench s :=
    { toGap := g
      plan := w
      rest := r
      place x := s.pose hub (e.stamp x)
      target := s.target }
  have idles t (ht : s.idle (hub (rack s.req).work) t) : b.idles t :=
    fun x hx => H.idle (e.stamp x) (by rw [he.spot, show s.zone x = none from hx]; exact ht)
  have bridge i :
      b.place (b.target i) = scaled (hub ((rack s.req).target i)) s.cfg.M⁻¹ := by
    refine Equiv.ext fun z => ?_
    change s.pose hub (e.stamp (s.target i)) z = _
    rw [H.pose, he.target, he.spot, add_zero, scaled_apply _ (inv_ne_zero H.M.ne')]
    rfl
  exact ⟨b, {
    toValid := (funext bridge) ▸ gap
    config := hc
    resolution_lb := H.lb
    alphabet := H.alphabet
    lanes := H.lanes.trans H.n_le
    size x := H.tight _
    placement x := h.placement H _
    offset x z := by
      change s.pose _ _ _ = s.pose _ _ _ + _
      rw [H.pose, H.pose, smul_zero, add_zero]
    room x := by
      obtain ⟨_, v, hv, _, hm, _⟩ := H.idle (e.stamp x) (rest _)
      exact hm.mono_right (interior_subset.trans (hc.input r v hv))
    separate := by
      have hi : Injective e.stamp :=
        fun _ _ eq => he.inj
          (congrArg (fun x : s.State => fun i => (x.1 i).1) eq)
      exact fun _ _ ne => H.separate h (hi.ne ne)
    swap := by
      intro X Y _ f hs hi a a'
      exact (h.swap H (code := e.bits ∘ f) (fun i => hs _ (he.signals i)) (he.inj.comp hi) a a' :)
    rest := hr
    pause x := H.idle _ (rest _)
    plan := hw
    shots t shot hp := ⟨(shots t shot hp).1, idles _ ((shots t shot hp).2 rfl)⟩
    dock := he.dock H ho
    ports := H.valid.finite.to_subtype
    port_count := H.ports
    band := H.band
    target i := Option.some_ne_none _
    idles t ht := idles _ (waits t ht)
  }⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit

open Exec

namespace Exposure

variable {d : ℕ} {s : Stock d} {A : ℕ}

/-! ## The generators -/

/-- Reads only side r; writes only on the other side. -/
structure Reads (g : Gen d) (r : Bool) : Prop where
  zero (z) : side r (g.X z) = 0
  reads {z y} : side r z = side r y → g.X z = g.X y

lemma reads (g : Gen d) : ∃ r, Reads g r := by
  rcases g.shear with h | h
  · exact ⟨false, h.1, fun e => (h.2 _ _ e).1⟩
  · exact ⟨true, h.1, fun e => (h.2 _ _ e).1⟩

lemma homogeneous (g : Gen d) (c : ℝ) (z : PC d) :
    g.X (c • z) = c ^ arity g • g.X z := by
  cases g <;> simp only [Gen.X, arity, pow_zero, one_smul,
    Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  all_goals vector

lemma independent {g : Gen d} (h : arity g = 0) (z y : PC d) : g.X z = g.X y := by
  cases g <;> cases h <;> rfl

lemma low_degree (g : Gen d) : arity g ≤ 2 := by cases g <;> simp [arity]

lemma speed (g : Gen d) {N : ℝ} (hN : 1 ≤ N) {z : PC d} (hz : ‖z‖ ≤ N) :
    ‖g.X z‖ ≤ 2 * N ^ 2 := by
  have q i : |z.1 i| ≤ N := (norm_le_pi_norm _ i).trans ((norm_fst_le z).trans hz)
  have p i : |z.2 i| ≤ N := (norm_le_pi_norm _ i).trans ((norm_snd_le z).trans hz)
  have a (i : Fin d) : ‖eQ i‖ = 1 := by simp [eQ, Prod.norm_def, Pi.norm_single]
  have b (i : Fin d) : ‖eP i‖ = 1 := by simp [eP, Prod.norm_def, Pi.norm_single]
  cases g <;> simp only [Gen.X]
  case ct => rw [norm_zero]; est
  case q i => est [hN, b i]
  case p i => est [hN, a i]
  case qs i => est [hN, q i, b i]
  case ps i => est [hN, p i, a i]
  case qc i => est [q i, b i]
  case pc i => est [p i, a i]
  case mix i j => est [hN, q i, q j, b i, b j]

lemma range (t : Tick d) {N : ℝ} (hN : 16 ≤ N) {z : PC d} (hz : ‖z‖ ≤ N) :
    ‖t.equiv z‖ ≤ N ^ 2 := by
  have time : |t.time| = 1/4 := by unfold Tick.time; split <;> est
  rw [Tick.equiv_apply, Gen.step]
  est [hN, hz, time, speed t.gen (by est [hN]) hz]

/-! ## Threading many chambers through each pane-path -/

open Set Metric
open ContinuousLinearMap renaming map_zero → clm_zero, map_add → clm_add, map_smul → clm_smul

variable {r : Bool} {I : Type} {aliasOf : s.cfg.Chamber → I}
  {ξ : s.cfg.Chamber → Aut d}

/-- A family of small chamber placements in pane coordinates,
grouped by aliases. Varying the color on the side opposite r
only varies additive offsets. -/
structure Film (s : Stock d) (r : Bool) {I : Type} (aliasOf : s.cfg.Chamber → I)
    (ξ : s.cfg.Chamber → Aut d) : Prop where
  poly (a) : IsPoly 2 (ξ a)
  small (a z) : ‖z‖ ≤ s.cfg.N → ‖ξ a z‖ ≤ (s.cfg.N ^ 5)⁻¹
  fixed (h c b) : aliasOf (palette r h c b) = aliasOf (palette r h c (dark _))
  offsets (h c) :
    ∃ w : Fin (2800*s.n) → PC d, ∀ b z,
      ξ (palette r h c b) z =
        ξ (palette r h c (dark _)) z + ∑ i, if b i then w i else 0

lemma Film.fits (h : Film s r aliasOf ξ) (H : Large s A) (a) :
    MapsTo (ξ a) (closedBall 0 s.cfg.N) (pane d) := by
  intro z hz
  have b : s.cfg.N ≤ s.cfg.N ^ 5 := le_self_pow₀ H.one (by decide)
  exact (h.small a z (mem_closedBall_zero_iff.mp hz)).trans_lt (by est [H.high, b])

/-- A sequence of shots shared among chambers. -/
def Passage (s : Stock d) {I : Type} (aliasOf : s.cfg.Chamber → I)
    (ts : List s.Tok) (F G : s.cfg.Chamber → Aut d) : Prop :=
  ∃ l : List (Shot s.cfg),
    l.map Shot.token = ts ∧
    (∀ p ∈ l, p.Valid ∧ ∀ a b, aliasOf a = aliasOf b → p.ver a = p.ver b) ∧
    ∀ a, Follows a (F a) l (G a)

lemma follows_append {c : Config d} {a : c.Chamber} {f g h} {l l'}
    (h₁ : Follows a f l g) (h₂ : Follows a g l' h) :
    Follows a f (l ++ l') h := by
  induction l generalizing f with
  | nil =>
    rw [Follows] at h₁
    exact h₁ ▸ h₂
  | cons _ _ ih =>
    rw [Follows] at h₁
    rw [List.cons_append, Follows]
    exact ⟨h₁.1, ih h₁.2⟩

lemma Passage.append {ts ts'} {F G H} (h₁ : Passage s aliasOf ts F G)
    (h₂ : Passage s aliasOf ts' G H) : Passage s aliasOf (ts ++ ts') F H := by
  obtain ⟨l, rfl, hl, al⟩ := h₁
  obtain ⟨k, rfl, hk, ak⟩ := h₂
  exact ⟨l ++ k, List.map_append,
    List.forall_mem_append.mpr ⟨hl, hk⟩,
    fun a => follows_append (al a) (ak a)⟩

lemma poly_trans {f g : Aut d} {R} (hf : IsPoly 2 f)
    (hg : IsAffineBound R g) : IsPoly 2 (f.trans g) := by
  obtain ⟨L, _, e⟩ := hg
  exact ((IsPoly.const (g 0)).add (hf.clm L)).congr (fun z => (e (f z)).symm)

/-- Turn one path step into a shot: the pane origin at this step
serves as the common site within the group. -/
lemma Film.single (h : Film s r aliasOf ξ) (H : Large s A)
    {t} {f g : I → Aut d}
    (hm : ∀ i, s.motion (pane d) (A+1) t (f i) (g i)) :
    Passage s aliasOf [t] (fun a => (ξ a).trans (f (aliasOf a)))
      (fun a => (ξ a).trans (g (aliasOf a))) := by
  choose v mem convex fits next using fun i => (hm i).2
  let p : Shot s.cfg := {
    token := t
    ver := fun a => v (aliasOf a)
    before := fun a => (ξ a).trans (f (aliasOf a))
    site := fun a => f (aliasOf a) 0 }
  suffices hp : p.Valid by
    refine ⟨[p], rfl, List.forall_mem_singleton.mpr ⟨hp, fun _ _ e => congrArg v e⟩,
      fun a => ?_⟩
    rw [Follows, Follows]
    exact ⟨rfl, congrArg (ξ a).trans (next _)⟩
  have free u c : p.Free (palette r u c) := by
    obtain ⟨w, e⟩ := h.offsets u c
    obtain ⟨L, _, lin⟩ := (hm (aliasOf (palette r u c (dark _)))).1
    refine ⟨fun b => congrArg v (h.fixed u c b),
      fun b => congrArg (fun i => f i 0) (h.fixed u c b),
      fun i => L (w i), fun b z => ?_⟩
    dsimp only [p, Equiv.trans_apply]
    rw [e b z, h.fixed u c b, lin (_ + _), lin (ξ _ z),
        clm_add, map_sum, ← add_assoc]
    simp only [apply_ite L, clm_zero]
  have zero : (0 : PC d) ∈ pane d := by change ‖(0 : PC d)‖ < _; rw [norm_zero]; est
  refine {
    mem _ := mem _
    convex _ := convex _
    site_mem _ := fits _ zero
    fits a := (fits _).comp (h.fits H a)
    poly a := poly_trans (h.poly a) (hm _).1
    small := fun a z hz => ?_
    free := fun u => by
      cases r
      · exact Or.inl (free u)
      · exact Or.inr (free u) }
  refine ((hm (aliasOf a)).1.norm_sub_le (ξ a z) 0).trans ?_
  rw [sub_zero]
  refine (mul_le_mul H.bound (h.small a z (hz.trans H.one)) (norm_nonneg _) H.N.le).trans ?_
  rw [pow_succ _ 4, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ H.N.ne', one_mul]

/-- Thread the chambers through the paths (one path per alias). -/
lemma Film.thread (h : Film s r aliasOf ξ) (H : Large s A)
    {ts} {f g : I → Aut d}
    (hm : ∀ i, runAt s A ts (f i) (g i)) :
    Passage s aliasOf ts (fun a => (ξ a).trans (f (aliasOf a)))
      (fun a => (ξ a).trans (g (aliasOf a))) := by
  induction ts generalizing f with
  | nil =>
    obtain rfl : f = g := funext hm
    exact ⟨[], rfl, List.forall_mem_nil _, fun _ => by rw [Follows]⟩
  | cons t ts ih =>
    choose k step rest using hm
    exact (h.single H step).append (ih rest)

/-! ## Chamber placements -/

/-- What we are given to realize: tick and rack of chambers,
including choice r of the side to read. -/
structure Lens (s : Stock d) [NeZero d] where
  t : Tick d
  tape : s.cfg.Chamber → Tape
  r : Bool
  shear : Reads t.gen r
  shelf : Shelved s tape

variable [NeZero d]

namespace Lens

variable (l : Lens s)

def degree := arity l.t.gen

/-- Burrow this many digits: normally the whole shelf tape on the
side read, but zero in the case of translations. -/
def count := if l.degree = 0 then 0 else s.k

abbrev Slip := {u : List Glyph // u.length = l.count}

/-- Group chambers by what is read. -/
def slip (a : s.cfg.Chamber) : l.Slip :=
  ⟨if l.degree = 0 then [] else l.tape a l.r, by
    rw [count]
    split
    · rfl
    · exact l.shelf.length ..⟩

/-- Digits at chamber level. -/
def entry (u : l.Slip) : Tape := addStack l.r u.val (fun _ => [])

/-- Digits once burrowed. -/
def focus (u : l.Slip) : Tape := addStack (!l.r) u.val.reverse (fun _ => [])

/-- Scale of chamber data in pane coordinates. Write `σ := unit s.k`.
Then `ell = σ³` is the uniform chamber scale in machine coordinates.
On the side we pop we have `gain = σ²`, compensating for `splice`
which scales by `σ` there at entry.
-/
def gain (i : Bool) :=
  if i = l.r ∧ l.degree ≠ 0 then unit s.k ^ 2 else s.cfg.ell

/-- Hidden offsets (digits kept off-window, in pane coordinates). -/
def base (a : s.cfg.Chamber) : PC d :=
  sides fun i => if i = l.r ∧ l.degree ≠ 0 then 0 else value (l.tape a i)

/-- Chamber to pane placement. -/
def place (a : s.cfg.Chamber) : Aut d :=
  (stretch (l.gain false) (l.gain true)).trans (.addLeft (l.base a))

lemma side_base (a i) :
    side i (l.base a) =
      if i = l.r ∧ l.degree ≠ 0 then 0 else value (l.tape a i) := side_sides ..

lemma base_small (a) : ‖l.base a‖ ≤ (s.cfg.N ^ 8)⁻¹ := by
  have h i : ‖side i (l.base a)‖ ≤ (s.cfg.N ^ 8)⁻¹ := by
    have hs := l.shelf.small a i
    rw [side_base]
    split
    · rw [norm_zero]
      exact (norm_nonneg _).trans hs
    · exact hs
  rw [norm_sides false]
  exact max_le (h _) (h _)

variable (H : Large s A)
include H

lemma gain_pos (i) : 0 < l.gain i := by
  rw [gain]
  split
  · exact pow_pos (unit_pos _) _
  · exact H.ell_pos

lemma gain_small (i) : l.gain i ≤ (s.cfg.N ^ 8)⁻¹ := by
  have h : unit s.k ≤ (s.cfg.N ^ 8)⁻¹ := by
    rw [Stock.k, zoom, Large.unit_mul]
    exact inv_anti₀ (pow_pos H.N _)
      (pow_le_pow_right₀ H.one (by have := H.C; omega))
  refine le_trans ?_ h
  rw [gain, H.ell]
  split <;> exact pow_le_of_le_one (unit_pos _).le (unit_le _) (by decide)

lemma side_place (a i z) :
    side i (l.place a z) = side i (l.base a) + l.gain i • side i z := by
  rw [place, Equiv.trans_apply,
    stretch_apply (l.gain_pos H _).ne' (l.gain_pos H _).ne']
  cases i <;> rfl

lemma place_small (a) {z} (hz : ‖z‖ ≤ s.cfg.N ^ 2) :
    ‖l.place a z‖ ≤ (s.cfg.N ^ 5)⁻¹ := by
  have size : 1 + s.cfg.N ^ 2 ≤ s.cfg.N ^ 3 := by est [H.high]
  have mag i : ‖side i (l.place a z)‖ ≤ (s.cfg.N ^ 5)⁻¹ := by
    rw [l.side_place H]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (l.gain_pos H _)]
    refine (add_le_add ((norm_side_le _ _).trans (l.base_small _))
      (mul_le_mul (l.gain_small H _) ((norm_side_le _ _).trans hz)
        (norm_nonneg _) (inv_pos.mpr (pow_pos H.N _)).le)).trans ?_
    rw [← mul_one_add, inv_mul_le_iff₀ (pow_pos H.N _), show 8 = 3 + 5 from rfl, pow_add,
        mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ H.N.ne'), mul_one]
    exact size
  rw [norm_sides false]
  exact max_le (mag _) (mag _)

omit H in
lemma skip : ¬ ((!l.r) = l.r ∧ l.degree ≠ 0) := fun h => Bool.not_ne_self _ h.1

/-- The placements make a film. We can run this either
before the tick or after it (precomposed by the tick). -/
lemma film (k : Aut d) (hp : IsPoly 2 k)
    (hk : ∀ z, ‖z‖ ≤ s.cfg.N → ‖k z‖ ≤ s.cfg.N ^ 2) :
    Film s l.r l.slip (fun a => k.trans (l.place a)) where
  poly a := poly_trans hp
    ((stretchBound (l.gain_pos H _).ne' (l.gain_pos H _).ne').trans (.addLeft _))
  small a z hz := l.place_small H a (hk z hz)
  fixed h c b := Subtype.ext (by
    dsimp only [slip]
    rw [l.shelf.fixed l.r h c b])
  offsets h c := by
    obtain ⟨w, e⟩ := l.shelf.additive l.r h c
    refine ⟨fun i => sides fun r => if r = l.r then 0 else w i, fun b z => ?_⟩
    rw [Equiv.trans_apply, Equiv.trans_apply]
    apply side_ext' l.r
    · rw [l.side_place H, clm_add, l.side_place H, map_sum, side_base, side_base,
          l.shelf.fixed l.r h c b]
      simp only [apply_ite (side l.r), side_sides, ite_true, clm_zero,
        ite_self, Finset.sum_const_zero, add_zero]
    · rw [l.side_place H, clm_add, l.side_place H, map_sum, side_base, side_base,
          ite_eq_right l.skip, ite_eq_right l.skip, e b, add_right_comm]
      simp only [apply_ite (side (!l.r)), side_sides, ite_eq_right (Bool.not_ne_self _), clm_zero]

lemma before : Film s l.r l.slip l.place :=
  l.film H (.refl _) (IsPoly.id.mono (by decide))
    (fun _ h => h.trans (le_self_pow₀ H.one (by decide)))

lemma after : Film s l.r l.slip (fun a => l.t.equiv.trans (l.place a)) :=
  l.film H l.t.equiv (l.t.gen.isPoly _) (fun _ => range _ H.high)

/-! ## Alignment at entry -/

lemma aligned (a z) :
    splice (l.entry (l.slip a)) (l.place a z) =
      center (l.tape a) + s.cfg.ell • z := by
  apply side_ext' l.r
  · rw [side_splice, entry, addStack_here, List.append_nil, l.side_place H, clm_add,
        side_center, clm_smul, side_base, gain]
    dsimp only [slip]
    by_cases h : l.degree = 0
    · have hh : ¬ (l.r = l.r ∧ l.degree ≠ 0) := fun e => e.2 h
      rw [ite_eq_left h, ite_eq_right hh, ite_eq_right hh, stack_empty]
    · rw [ite_eq_right h, ite_eq_left ⟨rfl, h⟩, ite_eq_left ⟨rfl, h⟩, zero_add, stack_eq,
          l.shelf.length, smul_smul, H.ell, pow_succ' _ 2]
  · rw [side_splice, entry, addStack_there, stack_empty, l.side_place H, clm_add,
        side_center, clm_smul, side_base, gain, ite_eq_right l.skip, ite_eq_right l.skip]

/-! ## Alignment under stroke

In the positive-degree case, focus scales by `σ²` on the
side read and `σ⁴` on the other side. On the side read there
is no offset at focus (relative to hub). Thus the field of our
shear evaluates there as on chamber data, times `σ²` to the
field degree (`field`). The ink factor supplies exactly what's
missing (`rate`) to get `σ⁴`: this is what we need since
displacement is on the unread side.

For zero-degree we have instead `σ³` on both sides and possible
offset, and ink factor `σ³`.
-/

/-- Chamber placement at focus, relative to hub. -/
def here (a) (z) := splice (l.focus (l.slip a)) (l.place a z)

lemma read (a z) :
    side l.r (l.here a z) =
      side l.r (l.base a) + l.gain l.r • side l.r z := by
  have e : l.focus (l.slip a) l.r = [] := by
    rw [focus, addStack, Function.update_of_ne (Bool.not_ne_self _).symm]
  rw [here, side_splice, e, stack_empty, l.side_place H]

lemma unread (a z) :
    side (!l.r) (l.here a z) = value (l.slip a).val.reverse +
      unit l.count • (side (!l.r) (l.base a) + s.cfg.ell • side (!l.r) z) := by
  rw [here, side_splice, focus, addStack_here, List.append_nil,
    stack_eq, List.length_reverse, (l.slip a).prop, l.side_place H, gain, ite_eq_right l.skip]

lemma field (a z) :
    l.t.gen.X (l.here a z) = l.gain l.r ^ l.degree • l.t.gen.X z := by
  refine Eq.trans ?_ (homogeneous _ _ _)
  by_cases h : l.degree = 0
  · exact independent h _ _
  apply l.shear.reads
  rw [l.read H, side_base, ite_eq_left ⟨rfl, h⟩, zero_add, clm_smul]

lemma rate :
    ink s.C s.n l.t * l.gain l.r ^ l.degree =
      unit l.count * s.cfg.ell * l.t.time := by
  rw [ink, pow_mul, ← inv_pow]
  change l.t.time * unit s.k ^ loss l.degree * _ = _
  rw [gain, count, H.ell]
  have h : l.degree ≤ 2 := low_degree _
  rcases (show l.degree = 0 ∨ l.degree = 1 ∨ l.degree = 2 by omega) with e | e | e <;>
    simp [e, loss, unit_zero] <;> vector

lemma tick_on_placement (a z) (c : ℝ) :
    l.here a (z + c • l.t.gen.X z) =
      l.here a z + (unit l.count * s.cfg.ell * c) • l.t.gen.X z := by
  apply side_ext' l.r
  · rw [l.read H, clm_add, clm_add, l.read H, clm_smul, clm_smul,
        l.shear.zero, smul_zero, smul_zero, add_zero, add_zero]
  · rw [l.unread H, clm_add, clm_add, l.unread H, clm_smul, clm_smul]
    vector

lemma stroke (a z) :
    l.t.gen.step (ink s.C s.n l.t) (l.here a z) =
      l.here a (l.t.equiv z) := by
  rw [Gen.step, l.field H, smul_smul, l.rate H, Tick.equiv_apply, Gen.step,
    l.tick_on_placement H]

/-- The stroke macro at focus implements the tick in
chamber coordinates. Only the stroke macro's strictly-prior
placements (`Stock.motion`) are asked to be affine, not
necessarily its final one! -/
lemma fire (o : PC d) {ts}
    (h : s.acts A ts o (l.t.gen.step (ink s.C s.n l.t))) :
    Passage s l.slip ts
      (fun a => (l.place a).trans (window o (l.focus (l.slip a))))
      (fun a => (l.t.equiv.trans (l.place a)).trans (window o (l.focus (l.slip a)))) := by
  choose g stroke move using fun u =>
    h.place (window_bound o (l.focus u)) (window_fits ..)
  have bridge a :
      (l.t.equiv.trans (l.place a)).trans (window o (l.focus (l.slip a))) =
        (l.place a).trans ((window o (l.focus (l.slip a))).trans (g (l.slip a))) :=
    Equiv.ext fun z => by
      simp only [Equiv.trans_apply, window_apply, stroke]
      exact congrArg (o + ·) (l.stroke H a z).symm
  rw [funext bridge]
  exact (l.before H).thread H move

end Lens

/-! ## The exposure script -/

def chamber (s : Stock d) (o : PC d)
    (tape : s.cfg.Chamber → Tape) (a : s.cfg.Chamber) : Aut d :=
  (dil s.cfg.ell).trans (.addRight (o + center (tape a)))

variable {hub : (rack s.req).Key → PC d}

namespace Lens

variable (l : Lens s) (H : Large s A)
include H

lemma box (o a) :
    chamber s o l.tape a =
      (l.place a).trans (window o (l.entry (l.slip a))) :=
  Equiv.ext fun z => by
    rw [chamber, Equiv.trans_apply, dil_apply H.ell_pos.ne',
        Equiv.trans_apply, window_apply, l.aligned H]
    exact (add_comm ..).trans (add_assoc ..)

/-- The whole script: inwards on the original film, the stroke,
outwards on the film-with-tick. -/
lemma run (h : Mounted s (rack s.req) A hub) :
    ∃ ts, Budgeted s hub true (resolution s.n) ts ∧
      (l.degree = 0 → ts.length = 1) ∧
      Passage s l.slip ts
        (chamber s (hub (rack s.req).white) l.tape)
        (fun a => l.t.equiv.trans (chamber s (hub (rack s.req).white) l.tape a)) := by
  obtain ⟨go, bg, inwards⟩ := h.burrow true l.r l.count
  obtain ⟨mid, lm, one, safe, stroke⟩ := h.stroke l.t
  obtain ⟨back, bb, outwards⟩ := h.burrow_back true l.r l.count
  refine ⟨go ++ mid ++ back, ?_, ?_, ?_⟩
  · have bm : Budgeted s hub true A mid := ⟨lm, safe⟩
    refine ((bg.append bm).append bb).mono (le_trans ?_ H.click)
    have len : l.count ≤ s.T := by
      rw [count]
      split
      · exact Nat.zero_le _
      · exact Nat.mul_le_mul_right _ (by omega)
    have le := Nat.mul_le_mul_right (braidCost A) len
    exact Nat.add_le_add (Nat.add_le_add le (Nat.le_add_left ..)) le
  · intro e
    rw [count, ite_eq_left e, Nat.zero_mul] at bg bb
    rw [List.length_append, List.length_append, one e,
        Nat.eq_zero_of_le_zero bg.length, Nat.eq_zero_of_le_zero bb.length]
  · rw [funext (l.box H _)]
    let o := hub (rack s.req).white
    let f u := window o (l.entry u)
    let g u := window o (l.focus u)
    have inward u : runAt s A go (f u) (g u) :=
      inwards _ (fun _ => rfl) _ u.prop _
    have outward u : runAt s A back (g u) (f u) :=
      outwards _ (fun _ => rfl) _ u.prop _
    exact (((l.before H).thread H inward).append (l.fire H o stroke)).append
      ((l.after H).thread H outward)

end Lens

lemma shots (H : Large s A) (h : Mounted s (rack s.req) A hub)
    {tape} (hs : Shelved s tape) (t : Tick d) :
    ∃ shots : List (Shot s.cfg),
      shots.length ≤ resolution s.n ∧
      (∀ p ∈ shots, p.Valid) ∧
      (∀ p ∈ shots, s.safe true (hub (rack s.req).work) p.token) ∧
      (∀ a, Follows a (chamber s (hub (rack s.req).white) tape a) shots
        (t.equiv.trans (chamber s (hub (rack s.req).white) tape a))) ∧
      (arity t.gen = 0 → ∃ p, shots = [p] ∧ ∃ v, ∀ a, p.ver a = v) := by
  obtain ⟨r, hr⟩ := reads t.gen
  let l : Lens s := ⟨t, tape, r, hr, hs⟩
  obtain ⟨_, b, one, shots, rfl, hv, foll⟩ := l.run H h
  refine ⟨shots, by simpa only [List.length_map] using b.length,
    fun _ hp => (hv _ hp).1,
    fun _ hp => b.safe _ (List.mem_map_of_mem hp),
    foll, fun e => ?_⟩
  rw [List.length_map] at one
  change l.degree = 0 at e
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (one e)
  refine ⟨p, rfl, p.ver (0, dark _, dark _), fun a => (hv p (by simp)).2 _ _ ?_⟩
  exact Subtype.ext (by simp [Lens.slip, e])

end Exposure

variable {d : ℕ} [NeZero d] {s : Stock d} {A : ℕ} {hub : (rack s.req).Key → PC d}

/-- Exposure at the shelf chambers, given mounted primitives. -/
theorem Mounted.lit (h : Mounted s (rack s.req) A hub)
    (H : Large s A) {tape} (hs : Shelved s tape) : Lit s hub tape := by
  choose shots len valid safe follows single using Exposure.shots H h hs
  let plan : TickPlan s.cfg :=
    ⟨fun c => hub (rack s.req).white + center (tape c), shots⟩
  exact ⟨plan,
    ⟨follows, len, valid, fun _ => single _ rfl, fun _ => single _ rfl⟩,
    fun _ => rfl, safe⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit

/-! # Assembly -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit

open Exec

/-- Digit programming and geometry for reproduction. -/
public theorem hardware : Hardware := by
  intro d C hd hc req hp
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Tok, T, B, A, radius, finite, templates, hr, ready⟩ :=
    primitives hd hc req hp (rack req) (rack_valid hp)
  refine ⟨Tok, T, B, radius, finite, templates, hr, fun w => ?_⟩
  obtain ⟨l, hl, hw, last⟩ := lanes (d := d) w
  refine ⟨l, hl, hw, ?_⟩
  filter_upwards [ready l, large hc hp A l Tok radius] with n ha hb
  obtain ⟨slot, air, valid, model, hub, mount⟩ := ha
  let s : Stock d := { n, C, req, lanes := l, Tok, radius, slot, air }
  refine ⟨s.cfg.toPorts, slot, air, valid, model, ?_⟩
  have H : Large s A := hb _ _
  have : Finite s.Tok := finite
  obtain ⟨e, he⟩ := encoded H last
  obtain ⟨b, live⟩ := mount.live H valid he (mount.lit H he.shelf)
  exact live.programmable

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit
