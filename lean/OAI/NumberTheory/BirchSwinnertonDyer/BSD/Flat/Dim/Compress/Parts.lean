module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Batch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Workshop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Seat

/-!
# Parts after joint substitution

Given one bid, we set up its workshop. Parts are old cells and occurrence
roles, carrying respectively the old score and the kernel from the template
at the appropriate point. Columns:
* the old incidences, becoming local
* bypasses
* supplies.

All the incidence/routing data here (which port reads what) uses just the
layout and the placement bit.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

variable {q : ℕ} {S : Shape q} {m : Motif} {P Z : Type}
variable {f : Frame m S} {a : ISA S.Slot Z} {k : Book m}

namespace Motif
variable (m)

/-- Ports at a part: old-cell slots, demand ends and supply ends.
Only applicable ports for the part are used. -/
abbrev Port (S : Shape q) := S.Slot ⊕ ((m.D × Bool) ⊕ (m.E × Bool))

end Motif

namespace Book.Piece
variable (p : k.Piece)

def inputsD (input : m.Port S → Msg) : Ends p.dem :=
  fun d c => bitsAt _ (input (.inr (.inl (d,c))))

def inputsE (input : m.Port S → Msg) : Ends p.width :=
  fun e c => bitsAt _ (input (.inr (.inr (e,c))))

def roleWidth : m.Port S → ℕ
  | .inl _ => 0
  | .inr (.inl (d,_)) => p.dem d
  | .inr (.inr (e,_)) => p.width e

def roleGate (u : m.P) (input : m.Port S → Msg) : ℚ :=
  p.move.ker u (p.inputsD input) (p.inputsE input)

end Book.Piece

namespace Book
variable (k : Book m) (a : ISA S.Slot Z)

/-- Part keys. -/
abbrev Entry := a.Key ⊕ (m.P × k.Piece)

/-- Part formats put old and role factors together. -/
def parts : ISA (m.Port S) Z where
  Key := k.Entry a
  width := Sum.elim (fun i => Sum.elim (a.width i) (fun _ => 0))
    (fun p => p.2.roleWidth)
  gate := Sum.elim (fun i x e => a.gate i (fun j => x (.inl j)) e)
    (fun p x _ => p.2.roleGate p.1 x)
  dig := by
    rintro (i|p) x e
    · exact a.dig ..
    · exact p.2.move.digit ..

end Book

namespace Frame
variable (f)

/-- Columns in the workshop. -/
abbrev Col := S.Inc ⊕ (S.Arc ⊕ f.Sup)

/-- New device code format. -/
def code (a : ISA S.Slot Z) (k : Book m) (h : ℕ) :=
  Workshop.code f.dst f.Seat (k.parts a) h

end Frame

namespace Layout
variable {g : Grid S} (l : Layout f g)

def readsD (d : m.D) (o : f.Occ) : Bool → Bool × f.Col
  | false => (true,.inl (l.which (d,o)))
  | true => ((l.which (d,o)).1, .inr (.inl (l.which (d,o)).2))

def reads : f.Part → m.Port S → Option (Bool × f.Col)
  | .inl v, .inl j => some (false,.inl (g.inc j v))
  | .inr (p,o), .inr (.inl (d,c)) =>
      if m.dem d c = p then some (l.readsD d o c) else none
  | .inr (p,o), .inr (.inr (e,c)) =>
      if m.sup e c = p then some (c, .inr (.inr (e,o))) else none
  | _, _ => none

def tapDemand (i : S.Inc) (c : Bool) : f.Part × m.Port S :=
  let d := l.which.symm i
  (.inr (m.dem d.1 c,d.2), .inr (.inl (d.1,c)))

def tap : Bool → f.Col → f.Part × m.Port S
  | false, .inl i => (.inl (g.place i), .inl (Grid.slot i))
  | true, .inl i => l.tapDemand i false
  | b, .inr (.inl e) => l.tapDemand (b,e) true
  | b, .inr (.inr (e,o)) => (.inr (m.sup e b,o), .inr (.inr (e,b)))

lemma tap_ok (b c) :
    l.reads (l.tap b c).1 (l.tap b c).2 = some (b,c) := by
  rcases c with i|e|⟨e,o⟩
  · cases b <;> simp [tap, tapDemand, reads, readsD]
  · simp [tap, tapDemand, reads, readsD]
  · simp [tap, reads]

def via (b : Bool) : f.Col → f.dst.Bank
  | .inl i => .inl ((l.rt b).move (g.place i))
  | .inr (.inl e) => (l.rt b).bypass e
  | .inr (.inr s) => (l.rt b).bank s

end Layout

namespace Bid
variable (b : Bid f P a k)

def key : f.Part → k.Entry a
  | .inl v => .inl (b.n.key v)
  | .inr (p,o) => .inr (p,b.piece o)

def len : f.Col → ℕ
  | .inl i => b.endWidth i
  | .inr (.inl e) => b.n.w e
  | .inr (.inr s) => b.supply s

theorem coherent {x j t c} (h : b.l.reads x j = some (t,c)) :
    b.r.grid.endAt t (b.l.via b.pick c) = (b.r.pos x).2 ∧
      (k.parts a).width (b.key x) j = b.len c := by
  rcases x with v|⟨p,o⟩
  · rcases j with j|z
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨?_,b.n.width v j⟩
      exact congrArg b.r.move (b.n.g.place_inc ..)
    · contradiction
  rcases j with j|⟨d,i⟩|⟨e,i⟩
  · contradiction
  · rw [Layout.reads] at h
    split at h
    case isFalse => contradiction
    subst p
    cases i with
    | false =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨b.l.near b.pick d o,rfl⟩
    | true =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨b.l.far b.pick d o,rfl⟩
  · rw [Layout.reads] at h
    split at h
    case isFalse => contradiction
    subst p
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨b.r.supply ..,rfl⟩

/-- Workshop produced by this expansion choice. -/
def shop : Workshop f.dst f.Part f.Col f.Seat (k.parts a) where
  g := b.r.grid
  pos := b.r.pos
  inj := Routing.pos_inj b.l b.pick
  key := b.key
  bank := b.l.via b.pick
  width := b.len
  read := b.l.reads
  tap := b.l.tap
  tap_ok := b.l.tap_ok
  coherent := b.coherent

/-! ## Pin movement -/

def carry (t : Z × S.Cell) : (f.Seat × Z) × f.dst.Cell :=
  let rv := b.shop.pos (.inl t.2)
  ((rv.1,t.1),rv.2)

theorem carry_inj : Function.Injective b.carry := by
  intro x y h
  simp only [carry,Prod.mk.injEq] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  exact Prod.ext h₂ (Sum.inl.inj (b.shop.inj (Prod.ext h₁ h₃)))

theorem carry_shift : ShiftEq (Binary q) b.carry := by
  intro t u
  have h : b.shop.pos (Rows.shift (.inl t.2) u) = _ := b.r.pos_shift _ u
  exact congrArg (fun z => ((z.1,t.1),z.2)) h

def dock : Workshop.Dock f.dst (f.Seat × Z) P where
  map := b.carry ∘ b.n.dock
  inj := b.carry_inj.comp b.n.dock_inj
  shift := b.carry_shift.comp b.n.dock_shift

/-- The next device (with digits selected). -/
def next (h : ℕ) (i : f.dst.Cell → Fin (h+1)) :
    Device f.dst P (f.code a k h) :=
  b.shop.device h b.dock i

/-! ## Width comparison -/

theorem arc_eq (a' : f.dst.Arc) : b.shop.arc a' = b.outWidth a' := by
  rw [Workshop.arc, b.shop.volume_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hz (i : S.Inc) : b.shop.bank (.inl i) ≠ .inr a' := by
    change Sum.inl _ ≠ _
    simp
  simp only [hz, ↓reduceIte, Finset.sum_const_zero, zero_add]
  rw [outWidth, Routing.width, Routing.direct]
  refine congrArg₂ (·+·) ?_ ?_
  all_goals
    symm
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro x hx
      exact _root_.ite_eq_right fun he => hx ⟨⟨x,he⟩,rfl⟩
    · intro x
      exact (_root_.ite_eq_left x.property).symm

theorem next_width (h : ℕ) (i : f.dst.Cell → Fin (h+1)) :
    (b.next h i).w = b.outWidth := funext b.arc_eq

/-- Any bank holds at most the slot count times maximum column width.
Used for local digitization and the max-width invariant. -/
theorem volume_cap {M : ℕ} (hw : ∀ e, b.n.w e ≤ M) (hs : ∀ s, b.supply s ≤ M)
    (t : f.dst.Bank) :
    b.shop.volume t ≤ Fintype.card (f.Seat × m.Port S) * M := by
  have hcol : ∀ c, b.shop.width c ≤ M := by
    rintro (i|e|s)
    · exact hw _
    · exact hw _
    · exact hs _
  have hp : ∀ u, b.shop.profile t u ≤ M := by
    intro u
    unfold Workshop.profile raster
    cases find? b.shop.addr (t,u)
    · exact Nat.zero_le _
    · exact hcol _
  exact Finset.sum_le_card_nsmul _ _ _ (fun i _ => hp i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Bid
