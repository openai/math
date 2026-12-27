module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Payload
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Append
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Access

/-!
# The final device as plate payload

After the chain of compression steps, we have some family of devices.
Their structure per cell matches the per-lane evaluation in plate tasks.
Codes for local gates are at private memory locations specified by
a static pointer (given caching). We describe how to set up the payload and
that it is valid. Later we see that its public information can be produced
with little more work.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

open Rows
variable {p : Params} {S : Shape p.rLo} {P Z : Type} {a : ISA S.Slot Z}

/-- Convert bundled pins to the lane-wise words of a device. -/
def words (p : Params) (y : P → p.Bundle) : P × p.Low → Msg :=
  fun i => ⟨p.w,y i.1 i.2⟩

namespace Shape
variable {q : ℕ} (S : Shape q)
abbrev CR := Row (Binary q) S.Cell
abbrev AR := Row (Binary q) S.Arc
end Shape


abbrev Channels {q : ℕ} (S : Shape q) (Z : Type) := Option (S.Slot ⊕ Z)

/-- The data needed for device realization. -/
structure Backend {Ω : Type} (m : Log p Ω) (n : Ω → Device S P a) where
  ptr : S.Cell → m.V × p.Low
  sh : ShiftEq p.Low ptr
  key : Plate.Word → Option a.Key
  decode (ω v) : key (m.mem ω (ptr v)) = some ((n ω).key v)
  port : Channels S Z ↪ p.Port

namespace Backend
variable {Ω : Type} {m : Log p Ω} {n : Ω → Device S P a} (k : Backend m n)

lemma get [Finite Z] (h : m.Cached (fun ω => (n ω).key))
    (cap : Nat.card (Channels S Z) ≤ p.portCount) :
    Nonempty (Backend m n) := by
  obtain ⟨ptr,sh,cached⟩ := h
  obtain ⟨port⟩ := embed (show Nat.card (Channels S Z) ≤ Nat.card p.Port by simpa only [Params.Port,Nat.card_fin] using cap)
  let rel y key := ∃ ω v, m.mem ω (ptr v) = y ∧ (n ω).key v = key
  exact ⟨{
    ptr := ptr
    sh := sh
    port := port
    key := fun y => if e : ∃ k, rel y k then some e.choose else none
    decode := by
      intro ω v
      have e : ∃ k, rel (m.mem ω (ptr v)) k := ⟨_,_,_,rfl,rfl⟩
      obtain ⟨_,_,h₁,h₂⟩ := e.choose_spec
      rw [_root_.dite_eq_left e, ← h₂]
      exact congrArg some (cached _ _ _ _ h₁)
  }⟩


def edge (d : Device S P a) (s : S.Slot) (v : S.Cell) := (d.g.inc s v).2

lemma edge_sh (d : Device S P a) (s) : ShiftEq p.Low (edge d s) :=
  fun v l => congrArg Prod.snd (d.g.shift_inc s v l)

def channel (i : p.Port) : Channels S Z := (find? k.port i).getD none

lemma channel_port (s) : k.channel (k.port s) = s := by
  simp [channel, find?_some k.port.injective]

lemma of_channel_some {i} {s} (h : k.channel i = some s) :
    i = k.port (some s) := by
  unfold channel at h
  cases e : find? k.port i with
  | none => simp [e] at h
  | some t =>
    rw [e,Option.getD_some] at h
    rw [← h]
    exact (find?_eq e).symm

/-- Reference/displacement pair at a channel. -/
def target (d : Device S P a) (r : S.CR) :
    Channels S Z → Option ((m.V ⊕ S.AR) ⊕ P) × p.Low
  | none => (some (.inl (.inl (rowMap p.Low k.ptr r))), displ p.Low k.ptr r)
  | some (.inl s) =>
    (some (.inl (.inr (rowMap p.Low (edge d s) r))), displ p.Low (edge d s) r)
  | some (.inr z) =>
    ((backRow p.Low d.dock (z,r)).map Sum.inr, backDispl p.Low d.dock (z,r))

def width (d : Device S P a) (v : S.AR) := ∑ l, d.w (pair v l)


def localGate (code : Plate.Word) (slot : S.Slot → Msg) (ext : Z → Msg) : ℚ :=
  (k.key code).elim 0 fun t =>
    if ∀ s, (slot s).1 = a.width t s then a.gate t slot ext else 0

def pay : Payload m S.CR S.AR P where
  width ω := width (n ω)
  ref ω r i := (k.target (n ω) r (k.channel i)).1
  shift ω r i := (k.target (n ω) r (k.channel i)).2
  gate _ inp := k.localGate (inp (k.port none))
    (fun s => inp (k.port (some (.inl s))))
    (fun z => inp (k.port (some (.inr z))))
  dig _ _ := by
    unfold localGate
    cases k.key _ with
    | none => exact .zero
    | some t =>
      rw [Option.elim_some]
      split
      · exact a.dig ..
      · exact .zero

/-! ## Evaluation -/

variable (ω : Ω) (y : P → p.Bundle) (x : k.pay.Vars ω)

def msg (e : S.Arc) := (x (row p.Low e)).1 (lane p.Low e)

lemma msg_pair (v : S.AR) (l) : k.msg ω x (pair v l) = (x v).1 l := by
  unfold msg; rw [row_pair,lane_pair]

lemma mem_input (r : S.CR) (l) :
    k.pay.atPort ω y x r l (k.port none) = m.mem ω (k.ptr (pair r l)) := by
  rw [apply_pair k.sh]
  unfold Payload.atPort
  simp only [pay,channel_port,target]
  rfl

lemma edge_input (r : S.CR) (l s) :
    k.pay.atPort ω y x r l (k.port (some (.inl s))) =
      k.msg ω x (edge (n ω) s (pair r l)) := by
  rw [apply_pair (edge_sh _ _), msg_pair]
  unfold Payload.atPort
  simp only [pay,channel_port,target]


lemma ext_input (r : S.CR) (l z) :
    k.pay.atPort ω y x r l (k.port (some (.inr z))) =
      (n ω).ports (words p y) (pair r l) z := by
  unfold Device.ports Payload.atPort
  simp only [pay,channel_port,target]
  cases h : backRow p.Low (n ω).dock (z,r) with
  | none =>
    exact (raster_else (backRow_none (n ω).dock_inj (n ω).dock_shift h l) _ _).symm
  | some i =>
    have e := backRow_pair (n ω).dock_inj (n ω).dock_shift h l
    change _ = (z,pair r l) at e
    rw [← e, raster_apply (n ω).dock_inj]
    rfl

def atCell (v : S.Cell) :=
  if ∀ s, (k.msg ω x (edge (n ω) s v)).1 = (n ω).w (edge (n ω) s v)
    then (n ω).score (words p y) (fun i => k.msg ω x i.2) v
    else 0

lemma gate_eval (r : S.CR) (l) :
    k.pay.gate l (k.pay.atPort ω y x r l) = k.atCell ω y x (pair r l) := by
  change k.localGate _ _ _ = _
  simp only [mem_input,edge_input,ext_input,localGate,k.decode,Option.elim_some,
    Device.width,atCell,Device.score,edge]


section
variable (cap : ∀ e, (n ω).w e ≤ p.wordMax)

def inject (cap : ∀ e, (n ω).w e ≤ p.wordMax) (z : Pack (n ω).w) : k.pay.Vars ω :=
  fun v => ⟨fun l => z.get (pair v l), fun _ => (z.len _).trans_le (cap _),
    Finset.sum_congr rfl (fun _ _ => z.len _)⟩

lemma msg_inject (z) (e) : k.msg ω (k.inject ω cap z) e = z.get e := by
  change z.get (pair _ _) = _
  rw [pair_eq]

lemma inject_inj : Function.Injective (k.inject ω cap) := by
  intro z z' h
  exact Pack.ext (fun e => by rw [← k.msg_inject ω cap, h, msg_inject])

lemma not_zero (h : (∏ v, k.atCell ω y x v) ≠ 0) :
    x ∈ Set.range (k.inject ω cap) := by
  refine ⟨⟨k.msg ω x,?_⟩,funext fun v => Subtype.ext (funext (k.msg_pair ω x v))⟩
  rintro ⟨i,v⟩
  have nz := Finset.prod_ne_zero_iff.mp h v (Finset.mem_univ _)
  unfold atCell at nz
  split at nz
  · rename_i cond
    exact cond (false,i)
  · contradiction


include cap in
lemma eval [Fintype S.CR] [Fintype S.AR] :
    k.pay.eval ω y = (n ω).eval (words p y) := by
  unfold Payload.eval Device.eval
  simp_rw [gate_eval, prod_pair]
  symm
  apply Fintype.sum_of_injective _ (k.inject_inj ω cap)
  · intro x hx
    exact by_contra fun h => hx (k.not_zero ω y x cap h)
  · intro z
    simp only [atCell,msg_inject,z.len,implies_true,↓reduceIte,Device.weight]

end


/-! ## Validity -/

lemma cover (v : S.AR) :
    ∃ r i, k.pay.ref ω r i = some (.inl (.inr v)) := by
  obtain ⟨j,r⟩ := v
  refine ⟨r,k.port (some (.inl (false,j))),?_⟩
  simp only [pay,channel_port,target]
  rfl

lemma pins (z : P) :
    ∃! ri : S.CR × p.Port, k.pay.ref ω ri.1 ri.2 = some (.inr z) := by
  obtain ⟨⟨u,r⟩,hr⟩ : ∃ v, rowMap p.Low (n ω).dock z = v := ⟨_,rfl⟩
  refine ⟨(r,k.port (some (.inr u))),?_,?_⟩
  · simp only [pay,channel_port,target,
      (backRow_iff (n ω).dock_inj (n ω).dock_shift _ _).mpr hr, Option.map_some]
  rintro ⟨r',i⟩ h
  simp only [pay] at h
  rcases hc : k.channel i with _|(s|u') <;> rw [hc,target] at h
  · cases h
  · cases h
  simp only [Option.map_eq_some_iff, Sum.inr.injEq, exists_eq_right,
    backRow_iff (n ω).dock_inj (n ω).dock_shift] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hr.symm.trans h)
  rw [k.of_channel_some hc]


lemma cost_row (r : S.CR) :
    (∑ i, k.pay.cost ω r i) =
      ∑ l, ∑ s, (n ω).w (edge (n ω) s (pair r l)) := by
  symm
  rw [Finset.sum_comm]
  apply Fintype.sum_of_injective (fun s => k.port (some (.inl s)))
  · exact k.port.injective.comp (Option.some_injective _ |>.comp Sum.inl_injective)
  · intro i hi
    simp only [Payload.cost, pay]
    rcases hc : k.channel i with _|(s|z)
    · rfl
    · exact (hi ⟨s,(k.of_channel_some hc).symm⟩).elim
    · rw [target]
      cases backRow p.Low (n ω).dock (z,r) <;> rfl
  · intro s
    simp only [Payload.cost,pay,channel_port,target]
    simp_rw [apply_pair (edge_sh _ _)]
    exact Equiv.sum_comp (Equiv.addLeft _)
      (fun l => (n ω).w (pair (rowMap p.Low (edge (n ω) s) r) l))


variable [Fintype S.CR]

lemma cost :
    (∑ r, ∑ i, k.pay.cost ω r i) = 2 * (n ω).volume := by
  simp_rw [cost_row]
  rw [sum_pair (L := p.Low) (f := fun v => ∑ s, (n ω).w (edge (n ω) s v)), Finset.sum_comm]
  have e := Equiv.sum_comp (n ω).g.slotEquiv.symm (fun i => (n ω).w i.2)
  rw [Fintype.sum_prod_type] at e
  refine e.trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool]
  rfl

omit [Fintype S.CR] in
structure Limits (m : Log p Ω) (n : Ω → Device S P a) : Prop where
  tasks : Payload.SmallTasks m S.CR
  tags : Nat.card m.H < 2^p.headerBits
  cap : memBits p ≤ p.wordMax
  width (ω e) : (n ω).w e ≤ p.wordMax
  cost (ω : Ω) : 2^(p.s + 5) * (Payload.logCost m S.CR + 2 * (n ω).volume) ≤ p.T * p.P

lemma valid (h : Limits m n) : k.pay.Valid where
  tasks := h.tasks
  tags := h.tags
  cap := h.cap
  width ω v := by
    change ∑ l, (n ω).w (pair v l) ≤ _
    refine (Finset.sum_le_sum (fun _ _ => h.width ω _)).trans_eq ?_
    simp [Params.q]
  cover := k.cover
  pins := k.pins
  cost ω := by rw [cost]; exact h.cost ω


omit [Fintype S.CR] in
include k in
lemma var_count [Finite Z] :
    Nat.card (m.V ⊕ S.AR) ≤ Nat.card (m.V ⊕ S.CR) * p.portCount := by
  rw [Nat.card_sum,Nat.card_sum,Nat.add_mul]
  have h := Nat.card_le_card_of_injective k.port k.port.injective
  rw [card_option,Nat.card_sum, Nat.card_prod,Nat.card_fin,Nat.card_fin] at h
  have hb : Nat.card Bool = 2 := by simp
  rw [hb] at h
  refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) ?_
  change Nat.card (Fin S.d × S.CR) ≤ _
  rw [Nat.card_prod,Nat.card_fin,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Backend
