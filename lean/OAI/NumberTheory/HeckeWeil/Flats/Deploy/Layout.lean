module

public import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Worker
public import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Scan

/-!
# Compilation from admissible layouts

`eval_eq`: with good keypad, evaluation of the roster can be achieved
exactly by a worker command. Circuits: `compile_gates`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

open scoped Classical
open Finset

namespace Scale.Theater

variable (c : Scale) (n : ℕ)

@[oom_inline] abbrev Tick := Fin c.T
@[oom_inline] abbrev Occ := Fin n × c.Size
@[oom_inline] abbrev Seat := Tick c × c.Bank × c.Position

/-- Starting seat per job. Slot index per occurrence (input chunk of job). -/
structure Layout where
  seat : Fin n → Seat c
  index : Occ c n → Fin c.T

derive_bus Layout c n

variable {c n} (r : c.Roster n) (l : Layout c n)

open Script Seg

@[wire_rule] def active (o : Occ c n) : Prop := o.2 ≤ (r.jobs o.1).size

/-- Seat of occurrence; ticks/banks fixed throughout job. -/
@[wire_rule] def shifted (o : Occ c n) : Seat c :=
  let s := l.seat o.1
  (s.1, s.2.1, move s.2.2 o.2)

attribute [local wire_rule] Script.move

/-- Slot in page designated by job. -/
@[wire_rule] def jack (o : Occ c n) : Tick c × c.Slot :=
  ((l.seat o.1).1, ((r.jobs o.1).src o.2).1, l.index o)

/-- Non-collision among active occurrences. -/
structure Safe : Prop where
  spot ⦃o o'⦄ : active r o → active r o' → shifted l o = shifted l o' → o = o'
  pin ⦃o o'⦄ : active r o → active r o' → jack r l o = jack r l o' → o = o'

/-- Script entries placed at starting seats. -/
@[wire_rule] def content : Seat c → Option (c.Size × c.TaskKey) :=
  scatter (fun j => (l.seat j, some ((r.jobs j).size, (r.jobs j).key)))

/-- Mapping seats to slots at that tick. -/
@[wire_rule] def sockets : Seat c → c.Slot :=
  let a := scatter (fun o => (shifted l o, if active r o then some (jack r l o).2 else none))
  fun s => (a s).getD (⟨0, by oom⟩, ⟨0, by oom⟩)

/-- Mapping slots to addresses in their page. -/
@[wire_rule] def patch : Tick c → c.Slot → c.Addr :=
  let a := scatter (fun o => (jack r l o,
    if active r o then some (((r.jobs o.1).src o.2).2) else none))
  fun t s => (a (t, s)).getD ⟨0, by oom⟩

@[wire_rule] def pageants (k : c.Keypad) : Tick c → c.Pageant :=
  let entries := content r l
  let order := sockets r l
  fun t => ⟨k, fun b j => entries (t, b, j), fun b j => order (t, b, j)⟩

/-- Compile with given keypad. -/
def compile (k : c.Keypad) : c.Cmd :=
  let p := pageants r l k
  ⟨fun t => (p t).showing, patch r l, r.exponent⟩

lemma compile_gates (k : c.Keypad) (hn : n ≤ c.taskCost) :
    Gates (fun x : c.Roster n × Layout c n => compile x.1 x.2 k)
      (c.E / c.J ^ 7) := by
  unfold compile; wire; oom

namespace Safe

variable {r l} (h : Safe r l)
include h

lemma seat_inj : Function.Injective l.seat := by
  let a : c.Size := ⟨0, by oom⟩
  have ac (j) : active r (j, a) := Nat.zero_le _
  intro i j e
  exact congrArg Prod.fst (h.spot (ac i) (ac j) (by simp [shifted, e]))

lemma filled (j : Fin n) :
    content r l (l.seat j) = some ((r.jobs j).size, (r.jobs j).key) :=
  scatter_eq _ (i := j) rfl (fun _ _ e => h.seat_inj (congrArg Prod.fst e))

lemma tick_reads {o : Occ c n} (ho : active r o) :
    sockets r l (shifted l o) = (jack r l o).2 := by
  simp only [sockets]
  rw [scatter_eq _ (i := o) (b := (jack r l o).2) (by rw [ite_eq_left ho])]
  · rfl
  · intro j u e
    split at e
    · exact h.spot ‹_› ho (congrArg Prod.fst e)
    · simp only [Prod.mk.injEq] at e; cases e.2

lemma tick_addr {o : Occ c n} (ho : active r o) :
    patch r l (l.seat o.1).1 (jack r l o).2 = ((r.jobs o.1).src o.2).2 := by
  simp only [patch]
  rw [scatter_eq _ (i := o) (b := ((r.jobs o.1).src o.2).2) (by rw [ite_eq_left ho]; rfl)]
  · rfl
  · intro j u e
    split at e
    · exact h.pin ‹_› ho (congrArg Prod.fst e)
    · simp only [Prod.mk.injEq] at e; cases e.2

lemma fits (k : c.Keypad) (t : Tick c) (b : c.Bank) : ((pageants r l k t).script b).fits := by
  let cell (j : c.Position) := content r l (t, b, j)
  -- Total requested chunks on this bank; each belongs to an active
  -- occurrence so has its own seat here.
  let A := Σ j, Fin (itemSize (cell j))
  have aux (a : A) : ∃ o : Occ c n,
      l.seat o.1 = (t, b, a.1) ∧ o.2.val = a.2.val ∧ active r o := by
    have hlt := a.2.isLt
    generalize a.2.val = v at hlt ⊢
    cases e : cell a.1 with
    | none =>
      rw [e] at hlt; exact (Nat.not_lt_zero _ hlt).elim
    | some key =>
      obtain ⟨j, ej⟩ := scatter_has _ e
      have et : ((r.jobs j).size, (r.jobs j).key) = key :=
        Option.some.inj (congrArg Prod.snd ej)
      rw [e, ← et] at hlt
      have le : v ≤ (r.jobs j).size.val := Nat.le_of_lt_succ hlt
      exact ⟨(j, ⟨_, le.trans_lt (r.jobs j).size.isLt⟩), congrArg Prod.fst ej, rfl, le⟩
  choose o seat index ok using aux
  let f := fun a => (shifted l (o a)).2.2
  have inj : Function.Injective f := by
    intro a d e
    have eq : o a = o d :=
      h.spot (ok a) (ok d) (Prod.ext (by simp [shifted, seat])
        (Prod.ext (by simp [shifted, seat]) e))
    have : a.1 = d.1 := by simpa [seat] using congrArg (fun z => l.seat z.1) eq
    have eqi : a.2.val = d.2.val := by rw [← index, ← index, eq]
    rcases a with ⟨j, i⟩; rcases d with ⟨j', i'⟩
    change j = j' at this; subst j'
    rw [show i = i' from Fin.ext eqi]
  change (∑ j, itemSize (cell j)) ≤ c.bankLen
  simpa [A] using Fintype.card_le_of_injective f inj

lemma input_eq (k : c.Keypad) (x : c.Exterior) (u : c.Scratch) (j : Fin n) :
    let s := l.seat j
    input s.2.2 (r.jobs j).size ((pageants r l k s.1).reading
        ((compile r l k).socket x u s.1) s.2.1) = (r.jobs j).input x u := by
  dsimp only
  funext i z
  simp only [input, Job.input]
  split
  · have ac : active r (j, i) := ‹_›
    let o := (j, i)
    change fetch x u (sockets r l (shifted l o)).1
      (patch r l (l.seat o.1).1 (sockets r l (shifted l o))) z = _
    rw [h.tick_reads ac, h.tick_addr ac]; rfl
  · rfl

lemma eval_eq {d : c.Dictionary} {k : c.Keypad} (hd : k.Opens d)
    {w : c.Worker} (hw : Presents w) (x : c.Exterior) :
    r.eval d x = (compile r l k).eval w x := by
  let page := pageants r l k
  let cmd := compile r l k
  unfold Roster.eval Cmd.eval
  refine congrArg (_ * ·) (sum_congr rfl (fun u _ => ?_))
  -- Compare via product over seats.
  let vote (s : Seat c) : ℚ :=
    itemSign d ((page s.1).reading (cmd.socket x u s.1) s.2.1)
      s.2.2 (content r l s)
  refine Eq.trans (b := ∏ s, vote s) ?_ ?_
  · apply Fintype.prod_of_injective _ h.seat_inj
    · intro s hs
      have : content r l s = none := by
        cases e : content r l s with
        | none => rfl
        | some a =>
          obtain ⟨j, ej⟩ := scatter_has _ e
          exact (hs ⟨j, congrArg Prod.fst ej⟩).elim
      simp [vote, this, itemSign]
    · intro j
      simp only [vote, h.filled, itemSign, Option.elim_some, page, cmd, h.input_eq]
      rfl
  · rw [Fintype.prod_prod_type]
    refine prod_congr rfl (fun t _ => Eq.trans ?_ (hw (page t) d hd (h.fits k t) _).symm)
    rw [Fintype.prod_prod_type]
    exact prod_congr rfl fun b _ => by rw [value, cast_sign_prod]; rfl

end OAI.NumberTheory.HeckeWeil.Flats.Scale.Theater.Safe
