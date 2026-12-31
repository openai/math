module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Manifest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.BlockKit

/-!
# Tanner hardware

`Gear` assembles port words, vertex locks, and a rig in which
we can pay compatible targets on ports and locks. This file
concludes with replication and placement properties.

## Port algebra

Properties of the wiring's port words. In particular we may choose
a locator on each such word (either the mark or else a designated
principal leg), yielding a normalized system. This will help put
even the lock equations into normal form.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open Det ZoomCalc

/-! ### Utilities -/

theorem feed {A B C R S T : Type} [Reps A R] [Reps B S] [Reps C T]
    {g : B → C} (hg : Lifts g) {f : A → B} {U : Set A} (hf : LiftsOn f U) :
    LiftsOn (fun x => g (f x)) U :=
  hg.comp hf (Set.mapsTo_univ ..)

section
variable {A B C R S T : Type} [Reps A R] [Reps B S] [Reps C T]

/-- Case splitting on a standard finite argument. -/
theorem branch [Finite B] [Nonempty B] [DiscreteZ B]
    {f : A → B} {U : Set A} (hf : LiftsOn f U)
    {g : A → C} (hg : ∀ b, LiftsOn g {a | a ∈ U ∧ f a = b}) :
    LiftsOn g U := by
  classical
  let := Fintype.ofFinite B
  suffices ∀ s : Finset B, ∀ V ⊆ U, (∀ a ∈ V, f a ∈ s) → LiftsOn g V from
    this Finset.univ U Set.Subset.rfl (fun _ _ => Finset.mem_univ _)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro V _ h
    exact (hg (Classical.arbitrary B)).mono fun a ha => (Finset.notMem_empty _ (h a ha)).elim
  | insert b s _ ih =>
    intro V hv h
    refine ((hf.mono hv).eq (.const b)).split ((hg b).mono fun _ ha => ⟨hv ha.1,ha.2⟩)
      (ih _ (fun _ ha => hv ha.1) (fun a ha => ?_))
    exact (Finset.mem_insert.mp (h a ha.1)).resolve_left ha.2

theorem fetch [Finite B] [Nonempty B] [DiscreteZ B] (g : B → C)
    {f : A → B} {U : Set A} (hf : LiftsOn f U) :
    LiftsOn (fun x => g (f x)) U :=
  branch hf (fun b => (LiftsOn.const (g b)).congr fun _ ha => congrArg g ha.2.symm)

variable {D P E Q : Type} [Reps D P] [Reps E Q]
variable [Finite B] [Nonempty B] [DiscreteZ B]
variable [Finite D] [Nonempty D] [DiscreteZ D]
variable [Finite E] [Nonempty E] [DiscreteZ E]

theorem fetch₂ (g : B → D → C)
    {f : A → B} {l : A → D} {U : Set A} (hf : LiftsOn f U) (hl : LiftsOn l U) :
    LiftsOn (fun x => g (f x) (l x)) U := by
  have := fetch (fun p : B × D => g p.1 p.2) (hf.pair hl)
  exact this

theorem fetch₃ (g : B → D → E → C)
    {f : A → B} {l : A → D} {n : A → E} {U : Set A}
    (hf : LiftsOn f U) (hl : LiftsOn l U) (hn : LiftsOn n U) :
    LiftsOn (fun x => g (f x) (l x) (n x)) U := by
  have := fetch (fun p : B × D × E => g p.1 p.2.1 p.2.2) (hf.pair (hl.pair hn))
  exact this

end

namespace Stave

variable {N : ℕ} {A B : Type}

theorem Simple.coeff {l : Stave N A} (h : l.Simple) {a} (ha : a ∈ l.word.support) :
    (l.word a).natAbs = 1 := by
  obtain ⟨_,rfl⟩ := h.mem.mp ha
  rw [h.entry, Int.units_natAbs]

theorem Simple.bound {l : Stave N A} (h : l.Simple) (a) :
    (l.word a).natAbs ≤ 1 := by
  by_cases ha : l.word a = 0
  · rw [ha]; decide
  · exact (h.coeff (Finsupp.mem_support_iff.mpr ha)).le

theorem Simple.len {l : Stave N A} (h : l.Simple) :
    l.word.len = 5 + N := by
  rw [Word.len_eq, ← Finset.sum_of_injOn (fun i => (l i).2) (s := Finset.univ)
    (f := fun _ => (1 : ℕ))]
  · rw [Finset.sum_const, Finset.card_univ, card_quire, smul_eq_mul, mul_one]
  · exact h.injOn
  · exact fun i _ => h.mem.mpr ⟨i,rfl⟩
  · intro a ha hn
    obtain ⟨i,rfl⟩ := h.mem.mp ha
    exact (hn ⟨i, Finset.mem_univ _, rfl⟩).elim
  · intro i _
    rw [h.entry, Int.units_natAbs]

theorem word_push (f : A → B) (l : Stave N A) :
    l.word.push f = word (fun i => ((l i).1, f (l i).2)) := by
  suffices ∀ v w : Word B, v.dot Word.one = w.dot Word.one → v = w by
    apply this; rw [Word.push_dot, dot, dot]
  exact fun v w => by rw [Word.dot_one, Word.dot_one]; exact id
end Stave

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {h : Header s} {t : Ticket h}

/-! ## Public legs and private mates -/

namespace Cab

variable (c : Cab s) (b : Bool)

/-- The panel word at a port. -/
def front : Stave (c.n b) (Panel s) :=
  fun i => (markSign i, c.seat b i)

def page := (c.front b).word

theorem simple : (c.front b).Simple := c.seat_injective b

theorem page_seat (i) : c.page b (c.seat b i) = (markSign i).val :=
  (c.simple b).entry i

/-- Assigning tuning legs. All non-mark. -/
def dial : Dial s → Quire (c.extra b) :=
  Fin.cases (.inl 0) (fun k => .inr (k.castLE (c.fits b)))

theorem dial_injective : Function.Injective (c.dial b) := by
  intro k l
  cases k using Fin.cases <;> cases l using Fin.cases <;>
    simp only [dial, Fin.cases_zero, Fin.cases_succ]
  · exact fun _ => trivial
  · intro h; contradiction
  · intro h; contradiction
  · intro e
    have h := congrArg Fin.val (Sum.inr.inj e)
    exact congrArg Fin.succ (Fin.ext h)

theorem sign_dial (k) : markSign (c.dial b k) = 1 := by
  cases k using Fin.cases
  · rfl
  · rw [dial, Fin.cases_succ]; rfl

def plug (k) := c.seat b (c.dial b k).old

theorem plug_light (k) : c.light (c.plug b k) = !b := by
  rw [plug, seat_old, light_bank]

/-- Locator modes. -/
def pin : Bool → Quire (c.n b)
  | false => .inl 0
  | true => Quire.last

def hole (m) := c.seat b (c.pin b m)

end Cab

namespace Rack

variable (r : Rack t)

theorem leg_injective (u) : Function.Injective (r.leg u) := r.port_simple u

theorem arm_injective (p) : Function.Injective (r.arm p) :=
  fun _ _ e => congrArg Prod.snd (Sum.inl.inj e)

theorem leg_unique {u v} {i j} (e : r.leg u i = r.leg v j) : u = v := by
  obtain ⟨p,b⟩ := u
  obtain ⟨q,d⟩ := v
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj (Sum.inl.inj e)
  cases e₁
  exact congrArg _ ((r.cab p).seat_eq e₂)

theorem port_eq (u) :
    r.port u = ((r.cab u.1).page u.2).push (r.arm u.1) :=
  (Stave.word_push (r.arm u.1) ((r.cab u.1).front u.2)).symm

theorem port_lifts (ht : t.Valid) : Lifts r.port := by
  rw [show r.port = _ from funext r.port_eq]
  have hu : Lifts (fun u : r.Port => (r.cab u.1,u.2)) :=
    .pair (feed (r.cab_lifts ht) (.fst .id)) (.snd .id)
  have hf := fetch (fun p : Cab s × Bool => p.1.page p.2) hu
  exact hf.word_push (.inl (.pair (.fst (.fst .id)) (.snd .id)))

theorem port_mem (u) {i} :
    i ∈ (r.port u).support ↔ ∃ j, r.leg u j = i := (r.port_simple u).mem

theorem port_leg (u j) : r.port u (r.leg u j) = (markSign j).val :=
  (r.port_simple u).entry j

theorem port_other {u v} (e : u ≠ v) (j) : r.port u (r.leg v j) = 0 :=
  Stave.out _ (fun _ h => e (r.leg_unique h))

theorem port_wire (u c a) : r.port u (r.wire c a) = 0 :=
  Stave.out _ (fun _ e => by contradiction)

/-- A wave on a private mate. -/
def rear (p : r.Pair) (k : Fin (mass s)) := r.arm p (some k,true)

theorem port_rear (u p k) : r.port u (r.rear p k) = 0 := by
  apply Stave.out
  intro i e
  have ee : (r.cab u.1).seat u.2 i = (some k,true) :=
    (Prod.mk.inj (Sum.inl.inj e)).2
  cases i using tailCases
  · rw [Cab.seat_old] at ee
    cases ee
  · rw [Cab.seat_last] at ee
    cases ee

def mark (u : r.Port) := r.arm u.1 (none,u.2)

theorem leg_mark (u) : r.leg u Quire.last = r.mark u := by
  rw [leg, Cab.seat_last]; rfl

/-- Public wave classification. -/
@[elab_as_elim]
theorem waveCases {motive : r.Wave → Prop}
    (leg : ∀ u i, motive (r.leg u i))
    (rear : ∀ p k, motive (r.rear p k))
    (wire : ∀ c a, motive (r.wire c a))
    (x : r.Wave) : motive x := by
  rcases x with ⟨p,(_|k),b⟩ | ⟨c,a⟩
  · have := leg (p,b) Quire.last
    rw [leg_mark] at this
    exact this
  · cases b
    · refine Cab.bankCases (motive := fun j => motive (r.arm p (some j,false))) (r.cab p)
        (fun b i => ?_) k
      have := leg (p,b) i.old
      rw [Rack.leg, Cab.seat_old] at this
      exact this
    · exact rear p k
  · exact wire c a

def mate (u : r.Port) : r.Port := (u.1,!u.2)

theorem mate_mate (u) : r.mate (r.mate u) = u := by
  rcases u with ⟨_,_|_⟩ <;> rfl

theorem mate_lifts : Lifts r.mate := .pair (.fst .id) ((LiftsOn.snd .id).standard Bool.not)

theorem mark_lifts : Lifts r.mark :=
  .inl (.pair (.fst .id) (.pair (.const none) (.snd .id)))

theorem mark_leg (u) : r.port u (r.mark u) = 1 := by
  rw [← leg_mark, port_leg]; rfl

theorem bond_mark (u) : r.bond (r.mark u) = r.mark (r.mate u) := rfl

theorem bond_old (u : r.Port) (i : Quire ((r.cab u.1).extra u.2)) :
    r.bond (r.leg u i.old) = r.rear u.1 ((r.cab u.1).bank ⟨u.2,i⟩) := by
  rw [leg, Cab.seat_old]
  rfl

/-! ## Tuning legs of a port -/

def tuner (u : r.Port) (k : Dial s) :=
  r.arm u.1 ((r.cab u.1).plug u.2 k)

theorem tuner_lifts (ht : t.Valid) : Lifts (Function.uncurry r.tuner) := by
  exact .inl (.pair (.fst (.fst .id))
    (fetch₃ Cab.plug (feed (r.cab_lifts ht) (.fst (.fst .id))) (.snd (.fst .id)) (.snd .id)))

theorem tuner_zero (u) : r.tuner u 0 = r.leg u (.inl 0) := rfl

theorem tuner_leg (u k) :
    r.tuner u k = r.leg u ((r.cab u.1).dial u.2 k).old := rfl

theorem tuner_rear (u k) : ∃ j, r.bond (r.tuner u k) = r.rear u.1 j :=
  ⟨_, r.bond_old ..⟩

theorem tuner_first (u k) : r.first (r.tuner u k) = true := by
  rw [tuner_leg, leg, Cab.seat_old]; rfl

theorem tuner_entry (u k) : r.port u (r.tuner u k) = 1 := by
  rw [tuner_leg, port_leg, markSign_old, Cab.sign_dial]; rfl

theorem tuner_injective (u) : Function.Injective (r.tuner u) := by
  intro k l e
  refine (r.cab u.1).dial_injective u.2 ?_
  have := (r.leg_injective u) e
  have e := congrArg (snoc id (.inl 0)) this
  rwa [snoc_old, snoc_old] at e

/-! ## Locators -/

def loc (m : Bool) (u : r.Port) := r.arm u.1 ((r.cab u.1).hole u.2 m)

theorem loc_leg (m u) :
    r.loc m u = r.leg u ((r.cab u.1).pin u.2 m) := rfl

theorem loc_mark (u) : r.loc true u = r.mark u := r.leg_mark u

theorem loc_tuner (u) : r.loc false u = r.tuner u 0 := rfl

theorem loc_injective (m) : Function.Injective (r.loc m) :=
  fun _ _ e => r.leg_unique e

theorem loc_lifts (ht : t.Valid) (m) : Lifts (r.loc m) := by
  exact .inl (.pair (.fst .id)
    (fetch₃ Cab.hole (feed (r.cab_lifts ht) (.fst .id)) (.snd .id) (.const _)))

theorem loc_entry (m u) : r.port u (r.loc m u) = 1 := by
  rw [loc_leg, port_leg]; cases m <;> rfl

/-- The port subsystem alone. One dial suffices if we want
only locators. -/
def locators (m : Bool) : Rig r.Wave where
  Bay := Tablet.of r.Port
  demand := r.port
  early _ := true
  M := 0
  tuner u _ := r.loc m u

theorem locators_valid (ht : t.Valid) (m) : (r.locators m).Valid 1 where
  demand_lifts := r.port_lifts ht
  early_lifts := .const true
  tuner_lifts := feed (r.loc_lifts ht m) (.fst .id)
  bound u := (r.port_simple u).bound
  injective := by
    rintro ⟨u,(k : Fin 1)⟩ ⟨v,l⟩ e
    exact Prod.ext (r.loc_injective m e) (Subsingleton.elim (α := Fin 1) _ _)
  own u _ := r.loc_entry m u
  away _ _ _ e _ := r.port_other e _

/-- Purge the locator entries using port words. -/
def purge (m : Bool) : Word r.Wave → Word r.Wave := (r.locators m).shadow

/-- The port coefficients removed. -/
def fee (m : Bool) : Word r.Wave → Word r.Port := (r.locators m).stencil

/-- Post on the locators only. -/
def leave (m : Bool) {A : Type} [Zero A] : (r.Port → A) → r.Wave → A :=
  fun f => Function.extend (r.loc m) f 0

theorem leave_loc {A : Type} [Zero A] (m) (f : r.Port → A) (u) :
    r.leave m f (r.loc m u) = f u :=
  (r.loc_injective m).extend_apply ..

theorem leave_out {A : Type} [Zero A] (m) (f : r.Port → A) {i} (hi : i ∉ Set.range (r.loc m)) :
    r.leave m f i = 0 := Function.extend_apply' _ _ _ hi

variable (ht : t.Valid) (m : Bool)
include ht

theorem purge_lifts : Lifts (r.purge m) := (r.locators_valid ht m).shadow_lifts

theorem fee_lifts : Lifts (r.fee m) := by
  have hf : Lifts (r.leave m Word.one) :=
    lifts_extend (r.loc_lifts ht m) (r.loc_injective m) (.word_one .id) (.const 0)
  exact .word_dot (f := fun _ => r.leave m Word.one) .id (feed hf (.snd .id))

variable (w : Word r.Wave)

theorem purge_eq : r.purge m w = w - (r.fee m w).dot r.port :=
  (r.locators_valid ht m).shadow_eq w

theorem purge_dot {A : Type} [AddCommGroup A] (f : r.Wave → A) :
    (r.purge m w).dot f = w.dot f - (r.fee m w).dot (fun u => (r.port u).dot f) := by
  rw [r.purge_eq ht, Word.sub_dot, Word.dot_dot]

theorem fee_dot {A : Type} [AddCommGroup A] (f : r.Port → A) :
    (r.fee m w).dot f = w.dot (r.leave m f) :=
  (r.locators_valid ht m).stencil_dot ..

theorem fee_entry (u) : r.fee m w u = w (r.loc m u) :=
  (r.locators_valid ht m).stencil_apply ..

theorem purge_loc (u) : r.purge m w (r.loc m u) = 0 :=
  (r.locators_valid ht m).shadow_pivot ..

omit ht in
theorem ports_wire (z : Word r.Port) (c a) :
    z.dot r.port (r.wire c a) = 0 := by
  rw [Word.dot_apply, show (fun u => r.port u _) = 0 from funext (fun _ => r.port_wire ..),
    Word.dot_zero]

omit ht in
theorem ports_rear (z : Word r.Port) (p k) :
    z.dot r.port (r.rear p k) = 0 := by
  rw [Word.dot_apply, show (fun u => r.port u _) = 0 from funext (fun _ => r.port_rear ..),
    Word.dot_zero]

omit ht in
theorem ports_leg (z : Word r.Port) (u j) :
    z.dot r.port (r.leg u j) = z u * (markSign j).val := by
  classical
  rw [Word.dot_apply, show (fun v => r.port v (r.leg u j)) =
    (fun v => if v = u then (markSign j).val else 0) from ?_,
    Word.dot_single, zsmul_eq_mul, Int.cast_id]
  funext v
  split
  · subst v; exact r.port_leg u j
  · exact r.port_other ‹_› _

theorem purge_wire (c a) :
    r.purge m w (r.wire c a) = w (r.wire c a) := by
  rw [r.purge_eq ht, Finsupp.sub_apply, ports_wire, sub_zero]

theorem purge_rear (p k) :
    r.purge m w (r.rear p k) = w (r.rear p k) := by
  rw [r.purge_eq ht, Finsupp.sub_apply, ports_rear, sub_zero]

theorem purge_leg (u j) :
    r.purge m w (r.leg u j) =
      w (r.leg u j) - w (r.loc m u) * (markSign j).val := by
  rw [r.purge_eq ht, Finsupp.sub_apply, ports_leg, r.fee_entry ht]

theorem purge_bound (B : ℕ) (hw : ∀ i, (w i).natAbs ≤ B) (i) :
    (r.purge m w i).natAbs ≤ 2 * B := by
  have easy i : (w i).natAbs ≤ 2 * B := le_trans (hw i) (by omega)
  cases i using waveCases with
  | wire => rw [r.purge_wire ht]; exact easy _
  | rear => rw [r.purge_rear ht]; exact easy _
  | leg =>
    rw [r.purge_leg ht]
    refine (Int.natAbs_sub_le ..).trans ?_
    rw [Int.natAbs_mul, Int.units_natAbs, mul_one, two_mul]
    exact Nat.add_le_add (hw _) (hw _)

end Rack
end

/-!
# Building vertex locks

Work with a certified manifest and a block (brace). Each check
is implemented by an independent copy of the block, with some
boundary attachments.

Each occurrence of a port in a check is presented four times.
It is broken up into attachments, landing on vertices of the
block according to dock address. Thus the total lock word on a
block expresses four times the row, in port words.
-/

section
open Det ZoomCalc

/-! ### Lifting tools -/

section
variable {A R B S C T D V : Type} [Reps A R] [Reps B S] [Reps C T] [Reps D V]

theorem switch₁ {f : (A ⊕ B) × C → D}
    (hl : Lifts (fun p : A × C => f (.inl p.1,p.2)))
    (hr : Lifts (fun p : B × C => f (.inr p.1,p.2))) :
    Lifts f := by
  refine ⟨fun p => Sum.elim (fun a => hl.model (a,p.2)) (fun b => hr.model (b,p.2)) p.1, ?_⟩
  rintro ⟨a|b,c⟩ - x ⟨⟨y,hy,e⟩,hc⟩
  · exact (hl.models (a := (a,c)) (Set.mem_univ _) (hy.pair hc)).congr
      (e.mono fun e => by dsimp only at e ⊢; rw [e]; rfl)
  · exact (hr.models (a := (b,c)) (Set.mem_univ _) (hy.pair hc)).congr
      (e.mono fun e => by dsimp only at e ⊢; rw [e]; rfl)

theorem switch₂ {f : C × (A ⊕ B) → D}
    (hl : Lifts (fun p : C × A => f (p.1,.inl p.2)))
    (hr : Lifts (fun p : C × B => f (p.1,.inr p.2))) :
    Lifts f := by
  have hf : Lifts (fun p : (A ⊕ B) × C => f (p.2,p.1)) :=
    switch₁ (feed hl (.pair (.snd .id) (.fst .id))) (feed hr (.pair (.snd .id) (.fst .id)))
  exact feed hf (f := Prod.swap) (.pair (.snd .id) (.fst .id))

theorem opt₂ {f : A × Option B → C}
    (hl : Lifts (fun a => f (a,none)))
    (hr : Lifts (fun p : A × B => f (p.1,some p.2))) :
    Lifts f := by
  refine ⟨fun p => Option.elim p.2 (hl.model p.1) (fun b => hr.model (p.1,b)), ?_⟩
  rintro ⟨a,_|b⟩ - x ⟨ha,hb⟩
  · exact (hl.models (a := a) (Set.mem_univ _) ha).congr
      ((reads_none_iff.mp hb).mono fun e => by dsimp only at e ⊢; rw [e]; rfl)
  · obtain ⟨_,hy,e⟩ := reads_some_iff.mp hb
    exact (hr.models (a := (a,b)) (Set.mem_univ _) (ha.pair hy)).congr
      (e.mono fun e => by dsimp only at e ⊢; rw [e]; rfl)

theorem opt {f : Option A → B}
    (h : Lifts (fun a => f (some a))) : Lifts f := by
  have hu : Lifts (fun p : Unit × Option A => f p.2) :=
    opt₂ (.const (f none)) (feed h (.snd .id))
  exact feed hu (f := fun p => ((),p)) (.pair (.const ()) .id)

theorem times [AddCommGroup B] [AddCommGroup S] [RepsGroup B S]
    {f : A → ℤ} {g : A → B} {U : Set A}
    (h : LiftsOn f U) (j : LiftsOn g U) :
    LiftsOn (fun a => f a • g a) U :=
  ⟨fun x => h.model x • j.model x, fun _ ha _ hx =>
    (h.models ha hx).std_zsmul (j.models ha hx)⟩
end

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {h : Header s} {t : Ticket h}

/-- Bundled block and manifest inputs. -/
structure Gear (r : Rack t) where
  b : Brace h.deck
  m : Manifest r
  hb : b.Valid
  hm : m.Valid
  ht : t.Valid

/-! ## Filling one boundary slot -/

namespace Cab

variable (c : Cab s) (b : Bool)

/-- Panel address receives the corresponding edge sign, if public. -/
def paint (σ : ℤˣ) : Panel s → Option ℤˣ :=
  Function.extend (c.seat b) (fun i => some (σ * markSign i)) (fun _ => none)

theorem paint_seat (σ i) : c.paint b σ (c.seat b i) = some (σ * markSign i) :=
  (c.seat_injective b).extend_apply ..

theorem paint_out (σ) {a} (ha : a ∉ Set.range (c.seat b)) :
    c.paint b σ a = none :=
  Function.extend_apply' _ _ _ ha

/-- Offering an attachment at the given panel address.
Here `p` can be an actual pair or a replicated slot. -/
def offer {A : Type} (σ : ℤˣ) (p : A) (a : Panel s) : Option (ℤˣ × A × Panel s) :=
  (c.paint b σ a).map fun v => (v,p,a)

theorem offer_some {A : Type} {σ} {p : A} {a t} (e : c.offer b σ p a = some t) :
    t.2 = (p,a) ∧ ∃ i, a = c.seat b i := by
  constructor
  · unfold offer at e
    revert e; cases c.paint b σ a <;> rintro ⟨⟩
    rfl
  · by_contra! hn
    rw [offer, c.paint_out b σ (by rintro ⟨i,rfl⟩; exact hn i rfl)] at e
    cases e

theorem offer_lifts {A R B S : Type} [Reps A R] [Reps B S]
    {c : A → Cab s} {b : A → Bool} {σ : A → ℤˣ} {p : A → B}
    (hc : Lifts c) (hb : Lifts b) (hs : Lifts σ) (hp : Lifts p) (a : Panel s) :
    Lifts (fun x => (c x).offer (b x) (σ x) (p x) a) := by
  have hu := fetch₃ (fun (c : Cab s) b σ => c.paint b σ a) hc hb hs
  have hv : Lifts (fun y : B × Option ℤˣ => y.2.map fun v => (v,y.1,a)) := by
    refine opt₂ (.const none) ?_
    change Lifts (fun p : B × ℤˣ => some (p.2,p.1,a))
    exact .opt_some (.pair (.snd .id) (.pair (.fst .id) (.const _)))
  have := feed hv (hp.pair hu)
  exact this

end Cab

namespace Rack

variable (r : Rack t)

def offer (a : Panel s) : Tag r.Port → Option r.Edge
  | none => none
  | some (σ,u) => (r.cab u.1).offer u.2 σ u.1 a

theorem offer_lifts (ht : t.Valid) (a) : Lifts (r.offer a) :=
  opt (Cab.offer_lifts (feed (r.cab_lifts ht) (.fst (.snd .id))) (.snd (.snd .id))
    (.fst .id) (.fst (.snd .id)) a)

theorem offer_some {a t e} (he : r.offer a t = some e) :
    ∃ σ u, t = some (σ,u) ∧ e.2 = (u.1,a) ∧ ∃ i, a = (r.cab u.1).seat u.2 i := by
  rcases t with _|⟨σ,u⟩
  · cases he
  exact ⟨σ,u,rfl,Cab.offer_some _ _ he⟩

theorem sum_offer (t) :
    ∑ a, r.tailWord (r.offer a t) = Tag.act t r.port := by
  rcases t with _|⟨σ,⟨p,b⟩⟩
  · exact Finset.sum_const_zero
  change _ = (σ : ℤ) • (r.portList (p,b)).word
  rw [Stave.word, Finset.smul_sum]
  refine Eq.symm (Finset.sum_of_injOn ((r.cab p).seat b)
    ((r.cab p).seat_injective b).injOn (fun _ _ => Finset.mem_univ _) ?_ ?_)
  · intro a _ ha
    rw [offer, Cab.offer, Cab.paint_out]
    · rfl
    · rwa [Finset.coe_univ, Set.image_univ] at ha
  · intro i _
    rw [offer, Cab.offer, Cab.paint_seat, Option.map_some, tailWord,
      Finsupp.smul_single, zsmul_eq_mul, Int.cast_id]
    rfl

theorem offer_annul (a t p a') (h : a ≠ a') :
    r.tailWord (r.offer a t) (r.arm p a') = 0 := by
  cases he : r.offer a t
  · rfl
  obtain ⟨_,_,_,e,_⟩ := r.offer_some he
  rw [tailWord, e, Finsupp.single_eq_of_ne]
  exact fun eq => h (Prod.mk.inj (Sum.inl.inj eq.symm)).2

theorem tail_len (e) : (r.tailWord e).len ≤ 1 := by
  cases e
  · rw [tailWord, Word.len_zero]; exact Nat.zero_le _
  · rw [tailWord, Word.len_single, Int.units_natAbs]

theorem tail_bound (e i) : (r.tailWord e i).natAbs ≤ 1 := by
  classical
  cases e
  · exact Nat.zero_le _
  · rw [tailWord, Finsupp.single_apply]
    split
    · rw [Int.units_natAbs]
    · exact Nat.zero_le _

theorem tail_wire (e c a) : r.tailWord e (r.wire c a) = 0 := by
  cases e
  · rfl
  · exact Finsupp.single_eq_of_ne (fun h => by contradiction)

theorem tail_lifts : Lifts r.tailWord :=
  opt (.word_single (.inl (.snd .id)) ((LiftsOn.fst .id).standard Units.val))

theorem core_lifts : Lifts (fun l => (r.core l).word) := by
  refine LiftsOn.sum (f := fun i l => Finsupp.single (r.core l i).2 (r.core l i).1.val)
    (fun i _ => ?_)
  exact .word_single (.inr (.pair (.fst .id)
    ((LiftsOn.snd .id).standard (fun x => h.deck.lamp x i))))
    ((LiftsOn.snd .id).standard (fun x => (h.deck.sign x i).val))

theorem core_arm (l p a) : (r.core l).word (r.arm p a) = 0 :=
  Stave.out _ (fun _ e => by contradiction)

theorem core_other {c d : r.Check} (e : c ≠ d) (x a) :
    (r.core (c,x)).word (r.wire d a) = 0 :=
  Stave.out _ (fun _ h => e (Prod.mk.inj (Sum.inr.inj h)).1)

theorem core_wire (c x a) :
    (r.core (c,x)).word (r.wire c a) = h.deck.pulse x a := by
  unfold Deck.pulse
  dsimp only
  split
  next e =>
    have g := (r.core_simple (c,x)).entry (h.deck.hue a.1)
    change (r.core _).word (r.wire c (h.deck.lamp x _)) = _ at g
    rw [e] at g
    exact g
  next e =>
    apply Stave.out
    intro i hi
    have ha : h.deck.lamp x i = a := (Prod.mk.inj (Sum.inr.inj hi)).2
    subst a
    rw [h.deck.hue_lamp] at e
    exact e rfl

end Rack

/-! ## Attaching according to docket -/

namespace Gear

variable {r : Rack t} (g : Gear r)

abbrev V (_g : Gear r) := h.deck.V

/-- Fill in data at all dock addresses, leaving `none` elsewhere. -/
def fill {A : Type} (f : Dock s → Option A) : g.V → Option A :=
  Function.extend g.b.park f (fun _ => none)

theorem fill_park {A : Type} (f : Dock s → Option A) (d) :
    g.fill f (g.b.park d) = f d :=
  g.b.park.injective.extend_apply ..

theorem fill_out {A : Type} (f : Dock s → Option A) {x} (hx : x ∉ Set.range g.b.park) :
    g.fill f x = none := Function.extend_apply' _ _ _ hx

/-- Lifting with constant dock indices. -/
theorem fill_lifts {A R B S : Type} [Reps A R] [Reps B S]
    {f : A → Dock s → Option B} (hf : ∀ d, Lifts (fun a => f a d))
    {v : A → g.V} (hv : Lifts v) :
    Lifts (fun a => g.fill (f a) (v a)) := by
  refine branch hv (fun x => ?_)
  by_cases hx : x ∈ Set.range g.b.park
  · obtain ⟨d,rfl⟩ := hx
    exact ((hf d).mono (Set.subset_univ _)).congr fun _ ha => by rw [ha.2, fill_park]
  · exact (LiftsOn.const none).congr fun _ ha => by rw [ha.2, g.fill_out _ hx]

/-- Attachment in a lock. -/
def edge (l : r.Lock) :=
  g.fill (fun d => r.offer d.2.2 (g.m.line l.1 d.1)) l.2

/-- Locks of the wiring. -/
def lock (l : r.Lock) : Word r.Wave := r.vertex g.edge l

def tail (l : r.Lock) := r.tailWord (g.edge l)

theorem edge_lifts : Lifts g.edge :=
  g.fill_lifts (fun _ => feed (r.offer_lifts g.ht _) (feed (g.hm.line_lifts.apply _) (.fst .id)))
    (.snd .id)

theorem lock_lifts : Lifts g.lock :=
  r.core_lifts.add (feed r.tail_lifts g.edge_lifts)

theorem edge_park (c d) :
    g.edge (c, g.b.park d) = r.offer d.2.2 (g.m.line c d.1) :=
  g.fill_park ..

theorem edge_out (c) {x} (hx : x ∉ Set.range g.b.park) :
    g.edge (c,x) = none :=
  g.fill_out _ hx

/-- This check uses this port. -/
def Uses (c : r.Check) (u : r.Port) : Prop :=
  ∃ i σ, g.m.line c i = some (σ,u)

theorem edge_uses {l a} (he : g.edge l = some a) :
    ∃ u, g.Uses l.1 u ∧ a.2.1 = u.1 ∧ ∃ i, r.leg u i = Sum.inl a.2 := by
  obtain ⟨c,x⟩ := l
  by_cases hx : x ∈ Set.range g.b.park
  · obtain ⟨d,rfl⟩ := hx
    rw [edge_park] at he
    obtain ⟨σ,u,e,ha,i,hi⟩ := r.offer_some he
    exact ⟨u, ⟨_,σ,e⟩, congrArg Prod.fst ha, i, by rw [ha,hi]; rfl⟩
  · rw [g.edge_out _ hx] at he; contradiction

theorem lock_arm (l p a) :
    g.lock l (r.arm p a) = g.tail l (r.arm p a) := by
  rw [lock, Rack.vertex, Finsupp.add_apply, Rack.core_arm, zero_add]
  rfl

theorem arm_uses {l p a} (hi : g.lock l (r.arm p a) ≠ 0) :
    ∃ u, g.Uses l.1 u ∧ r.port u (r.arm p a) ≠ 0 := by
  classical
  rw [lock_arm, tail] at hi
  cases he : g.edge l with
  | none => rw [he] at hi; exact (hi rfl).elim
  | some e =>
    rw [he, Rack.tailWord, Finsupp.single_apply] at hi
    split at hi
    next h =>
      obtain ⟨u,hu,_,i,hi⟩ := g.edge_uses he
      exact ⟨u,hu,Finsupp.mem_support_iff.mp ((r.port_mem _).mpr ⟨i,hi.trans h⟩)⟩
    contradiction

theorem lock_rear (l p k) : g.lock l (r.rear p k) = 0 := by
  by_contra h
  obtain ⟨_,_,hn⟩ := g.arm_uses h
  exact hn (r.port_rear ..)

theorem lock_wire (c x a) : g.lock (c,x) (r.wire c a) = h.deck.pulse x a := by
  rw [lock, Rack.vertex, Finsupp.add_apply, Rack.tail_wire, add_zero, Rack.core_wire]

theorem lock_other {c d} (e : c ≠ d) (x a) :
    g.lock (c,x) (r.wire d a) = 0 := by
  rw [lock, Rack.vertex, Finsupp.add_apply, Rack.tail_wire, add_zero, r.core_other e]

/-! ## Total and cost formulas -/

theorem sum_docks {A : Type} [AddCommMonoid A] (f : g.V → A)
    (hf : ∀ x, x ∉ Set.range g.b.park → f x = 0) :
    ∑ x, f x = ∑ d, f (g.b.park d) :=
  (Finset.sum_of_injOn g.b.park g.b.park.injective.injOn (fun _ _ => Finset.mem_univ _)
    (by rw [Finset.coe_univ, Set.image_univ]; exact fun x _ => hf x) (fun _ _ => rfl)).symm

theorem tail_out (c) {x} (hx : x ∉ Set.range g.b.park) : g.tail (c,x) = 0 := by
  rw [tail, g.edge_out _ hx]
  rfl

include g in
theorem sum_core (c : r.Check) : ∑ x, (r.core (c,x)).word = 0 := by
  ext i
  rw [Finsupp.finsetSum_apply, Finsupp.zero_apply]
  rcases i with ⟨p,a⟩|⟨d,a⟩
  · exact Finset.sum_eq_zero (fun _ _ => r.core_arm ..)
  · by_cases hcd : c = d
    · subst d
      exact (Finset.sum_congr rfl (fun x _ => r.core_wire c x a)).trans (g.hb.cancel a)
    · exact Finset.sum_eq_zero (fun x _ => r.core_other hcd x a)

theorem sum_tail (c) :
    ∑ x, g.tail (c,x) = 4 • g.m.read r.port c := by
  rw [g.sum_docks _ (fun _ => g.tail_out c), Fintype.sum_prod_type,
    Manifest.read, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [tail, edge_park, Rack.sum_offer, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]

theorem sum_lock (c) :
    ∑ x, g.lock (c,x) = 4 • g.m.read r.port c := by
  change ∑ x, ((r.core (c,x)).word + g.tail (c,x)) = _
  rw [Finset.sum_add_distrib, g.sum_core, zero_add, sum_tail]

theorem dot_sum (c) {A : Type} [AddCommGroup A] (f : r.Wave → A) :
    ∑ x, (g.lock (c,x)).dot f =
    4 • g.m.read (fun u => (r.port u).dot f) c := by
  change ∑ x, Word.eval f _ = _
  rw [← map_sum, sum_lock, map_nsmul, Manifest.read, map_sum, Manifest.read]
  refine congrArg (4 • ·) (Finset.sum_congr rfl fun i _ => ?_)
  rcases g.m.line c i with _|⟨_,_⟩
  · exact map_zero _
  · exact map_zsmul (Word.eval f) _ _

theorem tail_bound (c) (z : g.V → ℤ) (hz : ∀ x, (z x).natAbs ≤ 1) (p a) :
    (∑ x, z x * g.tail (c,x) (r.arm p a)).natAbs ≤ s.m.v 230.092 * 4 := by
  have cell (i : Lane s) (k : Fin 4) :
      (∑ b, z (g.b.park (i,k,b)) *
        g.tail (c,g.b.park (i,k,b)) (r.arm p a)).natAbs ≤ 1 := by
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), Int.natAbs_mul]
    · exact (Nat.mul_le_mul (hz _) (r.tail_bound _ _))
    · intro b _ hba
      rw [tail, edge_park, r.offer_annul b _ _ _ hba, mul_zero]
  rw [g.sum_docks, Fintype.sum_prod_type]
  · have bound : ∑ _ : Lane s, 4 = s.m.v 230.092 * 4 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← bound]
    refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Fintype.sum_prod_type]
    refine (Int.natAbs_sum_le ..).trans ?_
    exact (Finset.sum_le_sum (fun k _ => cell i k)).trans (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one])
  · intro x hx
    rw [g.tail_out c hx, Finsupp.zero_apply, mul_zero]

/-! ## The cuts -/

abbrev Key := Fin g.b.n

abbrev Switch := r.Check × g.Key

/-- A cut combination of locks. -/
def cut (k : g.Switch) :=
  ∑ x, g.b.cut k.2 x • g.lock (k.1,x)

theorem cut_lifts : Lifts g.cut := by
  unfold cut
  refine LiftsOn.sum (s := Finset.univ (α := h.deck.V))
    (f := fun x (k : g.Switch) => g.b.cut k.2 x • g.lock (k.1,x)) (fun x _ => ?_)
  exact times ((LiftsOn.snd .id).standard (fun a => g.b.cut a x))
    (feed g.lock_lifts (.pair (.fst .id) (.const x)))

theorem cut_dot {A : Type} [AddCommGroup A] (k) (f : r.Wave → A) :
    (g.cut k).dot f = ∑ x, g.b.cut k.2 x • (g.lock (k.1,x)).dot f := by
  rw [cut, ← Word.eval_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_zsmul (Word.eval f) _ _

theorem cut_apply (k i) :
    g.cut k i = ∑ x, g.b.cut k.2 x * g.lock (k.1,x) i := by
  rw [cut, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, zsmul_eq_mul, Int.cast_id]

theorem cut_rear (k p a) : g.cut k (r.rear p a) = 0 := by
  rw [cut_apply]
  simp only [lock_rear, mul_zero, Finset.sum_const_zero]

theorem cut_wire (c k a) :
    g.cut (c,k) (r.wire c a) = h.deck.flow (g.b.cut k) a := by
  rw [cut_apply]
  simp only [lock_wire, Deck.flow]

theorem cut_other {c d} (e : c ≠ d) (k a) :
    g.cut (c,k) (r.wire d a) = 0 := by
  rw [cut_apply]; simp only [g.lock_other e, mul_zero, Finset.sum_const_zero]

theorem cut_uses {k u j} (hi : g.cut k (r.leg u j) ≠ 0) : g.Uses k.1 u := by
  by_contra hn
  apply hi
  rw [cut_apply]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  rw [show g.lock (k.1,x) (r.leg u j) = 0 from ?_, mul_zero]
  by_contra h
  obtain ⟨v,hv,ne⟩ := g.arm_uses h
  have e : v ≠ u := by rintro rfl; exact hn hv
  exact ne (r.port_other e j)

theorem cut_bound (k i) : (g.cut k i).natAbs ≤ s.m.v 230.092 * 4 := by
  rcases i with ⟨p,a⟩ | ⟨d,a⟩
  · change (g.cut k (r.arm p a)).natAbs ≤ _
    rw [cut_apply]; simp only [lock_arm]
    exact g.tail_bound _ _ (g.hb.small _) _ _
  · obtain ⟨c,k⟩ := k
    change (g.cut (c,k) (r.wire d a)).natAbs ≤ _
    by_cases e : c = d
    · subst d; rw [cut_wire]
      exact (g.hb.entry _ _).trans (by eprice [])
    · rw [g.cut_other e]; exact Nat.zero_le _

/-- A cut with locator entries cleared. -/
def clip (m : Bool) (k : g.Switch) : Word r.Wave :=
  r.purge m (g.cut k)

/-- Port coefficients removed. -/
def bill (m : Bool) (k : g.Switch) := r.fee m (g.cut k)

theorem clip_lifts (m) : Lifts (g.clip m) :=
  feed (r.purge_lifts g.ht m) g.cut_lifts

theorem bill_lifts (m) : Lifts (g.bill m) :=
  feed (r.fee_lifts g.ht m) g.cut_lifts

theorem clip_eq (m k) :
    g.clip m k = g.cut k - (g.bill m k).dot r.port :=
  r.purge_eq g.ht ..

theorem clip_loc (m k u) : g.clip m k (r.loc m u) = 0 :=
  r.purge_loc g.ht ..

theorem clip_rear (m k p a) : g.clip m k (r.rear p a) = 0 := by
  rw [clip, r.purge_rear g.ht, cut_rear]

theorem clip_wire (m c k a) :
    g.clip m (c,k) (r.wire c a) = h.deck.flow (g.b.cut k) a := by
  rw [clip, r.purge_wire g.ht, cut_wire]

theorem clip_other {c d} (e : c ≠ d) (m k a) :
    g.clip m (c,k) (r.wire d a) = 0 := by
  rw [clip, r.purge_wire g.ht, g.cut_other e]

theorem bill_uses {m k u} (hu : u ∈ (g.bill m k).support) : g.Uses k.1 u := by
  rw [Finsupp.mem_support_iff, bill, r.fee_entry g.ht, Rack.loc_leg] at hu
  exact g.cut_uses hu

theorem clip_uses {m k u j} (hi : g.clip m k (r.leg u j) ≠ 0) : g.Uses k.1 u := by
  by_contra hn
  have zero i : g.cut k (r.leg u i) = 0 := by
    by_contra h; exact hn (g.cut_uses h)
  apply hi
  rw [clip, r.purge_leg g.ht, Rack.loc_leg, zero, zero, zero_mul, sub_self]

theorem clip_mem {m k i} (hi : i ∈ (g.clip m k).support) :
    (∃ a, i = r.wire k.1 a) ∨ (∃ u, g.Uses k.1 u ∧ ∃ j, i = r.leg u j) := by
  rw [Finsupp.mem_support_iff] at hi
  cases i using Rack.waveCases with
  | leg => exact .inr ⟨_,g.clip_uses hi, _, rfl⟩
  | rear => exact (hi (g.clip_rear ..)).elim
  | wire c a =>
    by_cases e : k.1 = c
    · subst c; exact .inl ⟨_,rfl⟩
    · exact (hi (g.clip_other e ..)).elim

theorem clip_bound (m k i) : (g.clip m k i).natAbs ≤ depth s :=
  (r.purge_bound g.ht m _ _ (g.cut_bound k) i).trans (by eprice [])

theorem clip_dot {A : Type} [AddCommGroup A] (m k) (f : r.Wave → A) :
    (g.clip m k).dot f = (g.cut k).dot f -
      (g.bill m k).dot (fun u => (r.port u).dot f) :=
  r.purge_dot g.ht ..

theorem bill_dot {A : Type} [AddCommGroup A] (m k) (f : r.Port → A) :
    (g.bill m k).dot f = (g.cut k).dot (r.leave m f) :=
  r.fee_dot g.ht ..

/-! ## Rig

Two sweeps: first ports, then clipped cuts. On the second sweep every
equation already ignores all the first-sweep pivots.
-/

def tuner (k : g.Switch) (i : Dial s) :=
  r.wire k.1 (g.b.tune k.2 i)

theorem tuner_injective (k) : Function.Injective (g.tuner k) :=
  fun _ _ e => g.hb.tune_inj k.2 ((Prod.mk.inj (Sum.inr.inj e)).2)

theorem clip_tuner (k i) : g.clip false k (g.tuner k i) = 1 := by
  obtain ⟨_,_⟩ := k
  rw [tuner, clip_wire, g.hb.own, ite_eq_left rfl]

theorem clip_away {k l} (e : k ≠ l) (i) : g.clip false k (g.tuner l i) = 0 := by
  obtain ⟨c,k⟩ := k
  obtain ⟨d,l⟩ := l
  by_cases eq : c = d
  · subst d
    rw [tuner, clip_wire, g.hb.own, ite_eq_right]
    exact fun h => e (Prod.ext rfl h)
  · exact g.clip_other eq ..

abbrev Bay := r.Port ⊕ g.Switch

def rig : Rig r.Wave where
  Bay := Tablet.of g.Bay
  demand := Sum.elim r.port (g.clip false)
  early := Sum.elim (fun _ => true) (fun _ => false)
  M := knobs s
  tuner := Sum.elim r.tuner g.tuner

set_option backward.isDefEq.respectTransparency.types false in
theorem rig_injective : Function.Injective (Function.uncurry g.rig.tuner) := by
  rintro ⟨u|k,i⟩ ⟨v|l,j⟩ e
  · change r.tuner u i = r.tuner v j at e
    have h := r.leg_unique e
    subst v
    rw [r.tuner_injective _ e]
  · contradiction
  · contradiction
  · change g.tuner k i = g.tuner l j at e
    by_cases h : k = l
    · subst l; rw [g.tuner_injective _ e]
    · have := g.clip_tuner k i
      rw [e, g.clip_away h] at this
      contradiction

theorem rig_valid : g.rig.Valid (depth s) where
  demand_lifts := lifts_sum_elim (r.port_lifts g.ht) (g.clip_lifts false)
  early_lifts := lifts_sum_elim (.const true) (.const false)
  tuner_lifts := by
    apply switch₁ (r.tuner_lifts g.ht)
    change Lifts (fun p : g.Switch × Dial s => g.tuner p.1 p.2)
    exact .inr (.pair (.fst (.fst .id)) (fetch₂ g.b.tune (.snd (.fst .id)) (.snd .id)))
  bound := by
    rintro (u|k) i
    · exact ((r.port_simple u).bound i).trans (by eprice [])
    · exact g.clip_bound ..
  injective := g.rig_injective
  own := by
    rintro (u|k) i
    · exact r.tuner_entry ..
    · exact g.clip_tuner ..
  away := by
    rintro (u|k) (v|l) i e h
    · exact r.port_other (fun eq => e (congrArg _ eq)) _
    · exact r.port_wire ..
    · rcases h with h | h | rfl
      · contradiction
      · contradiction
      exact g.clip_loc false k v
    · exact g.clip_away (fun eq => e (congrArg _ eq)) _

theorem tuner_first (j i) : r.first (g.rig.tuner j i) = true := by
  rcases j with u|k
  · exact r.tuner_first u i
  · exact congrArg Bool.not (g.hb.first k.2 i)

theorem idle_left (p u i) :
    g.rig.demand p (r.bond (r.tuner u i)) = 0 := by
  obtain ⟨_,e⟩ := r.tuner_rear u i
  rw [e]
  rcases p with _|_
  · exact r.port_rear ..
  · exact g.clip_rear ..

set_option backward.isDefEq.respectTransparency.types false in
theorem idle (p j i) :
    g.rig.demand p (r.bond (g.rig.tuner j i)) = 0 := by
  rcases j with u|⟨d,k⟩
  · exact g.idle_left ..
  change g.rig.demand p (r.wire d (h.deck.flip (g.b.tune k i))) = 0
  rcases p with u|⟨c,l⟩
  · exact r.port_wire ..
  by_cases e : c = d
  · subst d
    change g.clip false (c,l) _ = _
    rw [clip_wire, Deck.flow]
    simp only [g.hb.vacant, mul_zero, Finset.sum_const_zero]
  · exact g.clip_other e ..

/-! ## Paying -/

variable {A : Type} [AddCommGroup A]

/-- Given intended values on locks. -/
def test (v : r.Lock → A) (k : g.Switch) :=
  ∑ x, g.b.cut k.2 x • v (k.1,x)

/-- Port/lock targets recalculated for clipped cuts. -/
def price (m : Bool) (y : r.Port → A) (v : r.Lock → A) (k : g.Switch) :=
  g.test v k - (g.bill m k).dot y

def Compatible (y : r.Port → A) (v : r.Lock → A) : Prop :=
  ∀ c, 4 • g.m.read y c = ∑ x, v (c,x)

def order (y : r.Port → A) (v : r.Lock → A) : g.Bay → A :=
  Sum.elim y (g.price false y v)

theorem test_zero (k) : g.test (A := A) 0 k = 0 :=
  Finset.sum_eq_zero fun _ _ => smul_zero _

theorem price_zero (m k) : g.price (A := A) m 0 0 k = 0 := by
  rw [price, test_zero, Word.dot_zero, sub_self]

theorem order_zero : g.order (A := A) 0 0 = 0 := by
  funext j
  rcases j with _|_
  · rfl
  · exact g.price_zero ..

theorem compatible_zero : g.Compatible (A := A) 0 0 := by
  intro c
  rw [Manifest.read, Finset.sum_eq_zero, smul_zero]
  · exact Finset.sum_const_zero.symm
  intro i _
  cases g.m.line c i
  · rfl
  · exact smul_zero _

theorem recover (m) (f : r.Wave → A) {y v} (h : g.Compatible y v)
    (hp : ∀ u, (r.port u).dot f = y u)
    (hc : ∀ k, (g.clip m k).dot f = g.price m y v k) :
    ∀ l, (g.lock l).dot f = v l := by
  rintro ⟨c,x⟩
  apply sub_eq_zero.mp
  refine g.hb.detect (fun x => (g.lock (c,x)).dot f - v (c,x)) ?_ ?_ x
  · rw [Finset.sum_sub_distrib, dot_sum, funext hp, h, sub_self]
  · intro k
    simp only [smul_sub, Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    have := hc (c,k)
    rw [clip_dot, price, funext hp, sub_left_inj, cut_dot] at this
    exact this

theorem readout_iff (f : r.Wave → A) {y v} (h : g.Compatible y v) :
    g.rig.readout f = g.order y v ↔
      (∀ u, (r.port u).dot f = y u) ∧ ∀ l, (g.lock l).dot f = v l := by
  constructor
  · intro e
    have hp (u) : (r.port u).dot f = y u := congrFun e (.inl u)
    exact ⟨hp, g.recover false f h hp (fun k => congrFun e (.inr k))⟩
  · rintro ⟨hp,hv⟩
    funext j
    rcases j with u|k
    · exact hp u
    · change (g.clip false k).dot f = g.price false y v k
      rw [clip_dot, cut_dot, funext hp, price]
      simp only [hv, test]

theorem null_iff (f : r.Wave → A) :
    g.rig.readout f = 0 ↔ (∀ u, (r.port u).dot f = 0) ∧ ∀ l, (g.lock l).dot f = 0 := by
  have := g.readout_iff f g.compatible_zero
  rw [order_zero] at this
  exact this

theorem project_small (f : r.Wave → ℝ) (e : ℝ)
    (he : 0 ≤ e) (hp : ∀ u, (r.port u).dot f = 0)
    (hv : ∀ l, |(g.lock l).dot f| ≤ e) (i) :
    |g.rig.project f i - f i| ≤ h.deck.v * e := by
  rw [g.rig_valid.project_eq, Pi.sub_apply, sub_sub_cancel_left, abs_neg]
  by_cases hi : i ∈ Set.range g.rig.pivot
  · obtain ⟨j,rfl⟩ := hi
    rw [g.rig_valid.post_pivot]
    rcases j with u|k
    · change |(r.port u).dot f| ≤ _
      rw [hp, abs_zero]
      positivity
    · change |(g.clip false k).dot f| ≤ _
      rw [clip_dot, show (fun u => (r.port u).dot f) = 0 from funext hp,
        Word.dot_zero, sub_zero, cut_dot]
      have bd : (∑ _ : g.V, e) = h.deck.v * e := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← bd]
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [zsmul_eq_mul, abs_mul]
      have : |(g.b.cut k.2 x : ℝ)| ≤ 1 := by
        have hh : |g.b.cut k.2 x| ≤ 1 := by have := g.hb.small k.2 x; rw [abs_le]; omega
        exact_mod_cast hh
      exact (mul_le_mul this (hv _) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  · rw [g.rig.post_out _ hi, abs_zero]
    positivity

end Gear
end

/-!
# Replication

Each probe experiment has a significant subnetwork indexed in
the same way. Each Latin batch of experiments sees literally the
same local diagram there. In addition, ports can be cloned across
batches.

Here we describe these copies and verify that the equations of the
rig respect them. We also assign colors to control where certain
valve choices will be tied in laying out the hardware.
-/

open Det ZoomCalc

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {h : Header s} {t : Ticket h}

/-! ## Repetition on ports -/

namespace Rack

variable (r : Rack t) {A : Type}

def Repeats (f : r.Wave → A) : Prop :=
  ∀ i j, r.Copy i j → f i = f j

def RepPort (y : r.Port → A) : Prop :=
  ∀ x y' k, r.twin x y' k → y (r.primary x k) = y (r.primary y' k)

theorem port_rep [AddCommGroup A] (ht : t.Valid) {f : r.Wave → A} (hf : r.Repeats f) :
    r.RepPort (fun u => (r.port u).dot f) := by
  intro x y k e
  dsimp only [primary]
  rw [port_eq, port_eq, Word.push_dot, Word.push_dot]
  change ((r.cab (r.lit x k)).page false).dot _ = ((r.cab (r.lit y k)).page false).dot _
  rw [← r.twin_cab ht e]
  refine Word.dot_congr _ (fun a ha => hf _ _ (.arm e ?_))
  obtain ⟨_,rfl⟩ := (Cab.simple _ _).mem.mp ha
  exact Cab.light_seat ..

theorem twin_symm (ht : t.Valid) {x y k} (e : r.twin x y k) : r.twin y x k :=
  e.imp Eq.symm fun h => ⟨h.1,ht.symm h.2⟩

theorem copy_symm (ht : t.Valid) {i j} (e : r.Copy i j) : r.Copy j i := by
  cases e with
  | arm e l =>
    exact .arm (r.twin_symm ht e) (by rwa [← r.twin_cab ht e])
  | wire _ _ e => exact .wire _ _ e.symm

theorem bond_copy {i j} (e : r.Copy i j) : r.Copy (r.bond i) (r.bond j) := by
  cases e with
  | @arm _ _ _ a e l =>
    obtain ⟨_,b⟩ := a
    exact .arm e ((Cab.light_arm _ _ (!b) b).trans l)
  | wire _ _ e => exact .wire _ _ e

theorem first_rep : r.Repeats r.first := fun _ _ e => by cases e <;> rfl

theorem weight_rep : r.Repeats r.weight := fun _ _ e => by cases e <;> rfl

theorem tuner_copy (ht : t.Valid) {x y k} (e : r.twin x y k) (n) :
    r.Copy (r.tuner (r.primary x k) n) (r.tuner (r.primary y k) n) := by
  dsimp only [tuner, primary]
  rw [← r.twin_cab ht e]
  exact .arm e (Cab.plug_light _ false n)

theorem copy_tuner (ht : t.Valid) {u n j} (e : r.Copy (r.tuner u n) j) :
    ∃ x y k, r.twin x y k ∧ u = r.primary x k ∧ j = r.tuner (r.primary y k) n := by
  obtain ⟨p,b⟩ := u
  dsimp only [tuner] at e
  generalize ei : r.arm _ _ = i at e
  cases e with
  | wire => contradiction
  | @arm x y k a e l =>
    obtain ⟨rfl,ea⟩ := Prod.mk.inj (Sum.inl.inj ei)
    subst a
    rw [Cab.plug_light] at l
    cases b
    · refine ⟨x,y,k,e,rfl,?_⟩
      dsimp only [tuner, primary]
      rw [r.twin_cab ht e]
    · contradiction

theorem leave_rep (ht : t.Valid) [Zero A] {v : r.Port → A} (hv : r.RepPort v) :
    r.Repeats (r.leave false v) := by
  intro i j e
  by_cases hi : i ∈ Set.range (r.loc false)
  · obtain ⟨u,rfl⟩ := hi
    obtain ⟨_,_,_,htw,rfl,rfl⟩ := r.copy_tuner ht (n := 0) e
    rw [leave_loc, ← loc_tuner, leave_loc]
    exact hv _ _ _ htw
  · rw [r.leave_out _ _ hi, r.leave_out]
    rintro ⟨u,rfl⟩
    obtain ⟨_,_,_,_,_,rfl⟩ := r.copy_tuner ht (n := 0) (r.copy_symm ht e)
    exact hi ⟨_, r.loc_tuner _⟩

end Rack

def Ticket.ref (t : Ticket h) (b : t.Batch) : t.Ex :=
  (b,Classical.arbitrary _)

theorem Ticket.ref_lifts (t : Ticket h) : Lifts (t.ref) :=
  .pair .id (.const _)

/-! ## The replicated edge lists -/

namespace Gear

variable {r : Rack t} (g : Gear r)

def refOffer (r : Rack t) (a : Panel s) (b : t.Batch) : Tag r.Slot → Option r.Lug
  | none => none
  | some (σ,k) => (r.cab (r.lit (t.ref b) k)).offer false σ k a

theorem refOffer_lifts (a) (ht : t.Valid) :
    Lifts (Function.uncurry (refOffer r a)) := by
  apply opt₂ (.const none)
  change Lifts (fun p : t.Batch × ℤˣ × r.Slot =>
    (r.cab (r.lit (t.ref p.1) p.2.2)).offer false p.2.1 p.2.2 a)
  exact Cab.offer_lifts (feed (r.cab_lifts ht)
      (.inl (.pair (feed t.ref_lifts (.fst .id)) (.snd (.snd .id)))))
    (.const false) (.fst (.snd .id)) (.snd (.snd .id)) a

def lug (p : t.Batch × r.bin × g.V) : Option r.Lug :=
  g.fill (fun d => refOffer r d.2.2 p.1 (g.m.link p.2.1 d.1)) p.2.2

theorem lug_lifts : Lifts g.lug :=
  g.fill_lifts (fun d => feed (refOffer_lifts d.2.2 g.ht)
      (.pair (.fst .id) (feed (g.hm.link_lifts.apply d.1) (.fst (.snd .id)))))
    (.snd (.snd .id))

theorem lug_edge (x k v) :
    g.edge (r.row x k, v) = (g.lug (x.1,k,v)).map (r.attach x) := by
  dsimp only [lug]
  by_cases hv : v ∈ Set.range g.b.park
  · obtain ⟨d,rfl⟩ := hv
    rw [edge_park, fill_park, g.hm.chain]
    rcases g.m.link k d.1 with _|⟨σ,j⟩
    · rfl
    · change (r.cab (r.lit x j)).offer false σ (r.lit x j) d.2.2 =
        ((r.cab (r.lit (t.ref x.1) j)).offer false σ j d.2.2).map _
      rw [r.twin_cab g.ht (x := x) (y := t.ref x.1) (.inl rfl)]
      unfold Cab.offer
      cases Cab.paint .. <;> rfl
  · rw [g.edge_out _ hv, g.fill_out _ hv]; rfl

theorem row_uses {x k u} (h : g.Uses (r.row x k) u) :
    ∃ j, u = r.primary x j := by
  obtain ⟨i,σ,e⟩ := h
  rw [g.hm.chain] at e
  revert e
  rcases g.m.link k i with _|⟨_,_⟩ <;> rintro ⟨⟩
  exact ⟨_,rfl⟩

theorem head {x : t.Ex} {k v l} (hl : g.lug (x.1,k,v) = some l) :
    ∃ i, l.2.2 = (r.cab (r.lit x l.2.1)).seat false i := by
  have he := g.lug_edge x k v
  rw [hl, Option.map_some] at he
  obtain ⟨u,hu,eu,i,ei⟩ := g.edge_uses he
  obtain ⟨_,rfl⟩ := g.row_uses hu
  rw [show r.lit x _ = _ from eu]
  exact ⟨i, (Prod.mk.inj (Sum.inl.inj ei)).2.symm⟩

/-! ## Repetition through locks -/

def RepSwitch {A : Type} (f : g.Switch → A) : Prop :=
  ∀ x y : t.Ex, x.1 = y.1 → ∀ k i, f (r.row x k,i) = f (r.row y k,i)

section

variable {A : Type} [AddCommGroup A]

theorem tail_rep {f : r.Wave → A} (hf : r.Repeats f) {x y : t.Ex} (e : x.1 = y.1) (k v) :
    (g.tail (r.row x k,v)).dot f = (g.tail (r.row y k,v)).dot f := by
  rw [tail, tail, lug_edge, lug_edge, ← e]
  cases h : g.lug (x.1,k,v) with
  | none => rfl
  | some l =>
    rw [Option.map_some, Option.map_some, Rack.tailWord, Rack.tailWord,
      Word.single_dot, Word.single_dot]
    refine congrArg (l.1.val • ·) (hf _ _ (.arm (.inl e) ?_))
    obtain ⟨_,hi⟩ := g.head (x := x) h
    rw [hi]
    exact Cab.light_seat ..

theorem lock_rep {f : r.Wave → A} (hf : r.Repeats f) {x y : t.Ex} (e : x.1 = y.1) (k v) :
    (g.lock (r.row x k,v)).dot f = (g.lock (r.row y k,v)).dot f := by
  rw [lock, lock, Rack.vertex, Rack.vertex, Word.add_dot, Word.add_dot]
  refine congrArg₂ (· + ·) ?_ (g.tail_rep hf e k v)
  rw [Stave.dot, Stave.dot]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg ((h.deck.sign v i).val • ·) (hf _ _ (.wire k _ e))

theorem cut_rep {f : r.Wave → A} (hf : r.Repeats f) :
    g.RepSwitch (fun k => (g.cut k).dot f) := by
  intro x y e k i
  dsimp only
  rw [cut_dot, cut_dot]
  exact Finset.sum_congr rfl fun v _ => congrArg (g.b.cut i v • ·) (g.lock_rep hf e k v)

theorem bill_rep {v : r.Port → A} (hv : r.RepPort v) :
    g.RepSwitch (fun k => (g.bill false k).dot v) := by
  intro x y e k i
  dsimp only
  rw [bill_dot, bill_dot]
  exact g.cut_rep (r.leave_rep g.ht hv) x y e k i

theorem clip_rep {f : r.Wave → A} (hf : r.Repeats f) :
    g.RepSwitch (fun k => (g.clip false k).dot f) := by
  intro x y e k i
  dsimp only
  rw [clip_dot, clip_dot]
  exact congrArg₂ _ (g.cut_rep hf x y e k i) (g.bill_rep (r.port_rep g.ht hf) x y e k i)

end

/-- Copies of bays in the replicated subnetworks. -/
inductive Pairing : g.Bay → g.Bay → Prop
  | port {x y : t.Ex} {k} : r.twin x y k →
      Pairing (.inl (r.primary x k)) (.inl (r.primary y k))
  | row {x y : t.Ex} {k i} : x.1 = y.1 →
      Pairing (.inr (r.row x k,i)) (.inr (r.row y k,i))

def priority : g.Bay → Bool
  | .inl (.inl _, b) => !b
  | .inl (.inr _, _) => false
  | .inr (.inl _, _) => true
  | .inr (.inr _, _) => false

theorem priority_lifts : Lifts g.priority :=
  .sum_cases (switch₁ ((LiftsOn.snd .id).standard Bool.not) (.const false))
    (switch₁ (.const true) (.const false))

theorem paired_priority {i j} (e : g.Pairing i j) : g.priority i = true ∧ g.priority j = true := by
  cases e <;> exact ⟨rfl,rfl⟩

theorem priority_port {u} (e : g.priority (.inl u) = true) :
    ∃ x k, u = r.primary x k := by
  rcases u with ⟨(⟨_,_⟩|_),_|_⟩ <;> cases e
  exact ⟨_,_,rfl⟩

theorem priority_row {c i} (e : g.priority (.inr (c,i)) = true) :
    ∃ x k, c = r.row x k := by
  rcases c with ⟨_,_⟩|_ <;> cases e
  exact ⟨_,_,rfl⟩

theorem paired_knobs {i j} (e : g.Pairing i j) (k) :
    r.Copy (g.rig.tuner i k) (g.rig.tuner j k) := by
  cases e with
  | port e => exact r.tuner_copy g.ht e k
  | row e => exact .wire _ _ e

theorem copy_tuner {i k y} (e : r.Copy (g.rig.tuner i k) y) :
    ∃ j, g.Pairing i j ∧ y = g.rig.tuner j k := by
  rcases i with u | ⟨c,p⟩
  · obtain ⟨_,_,_,ht,rfl,ey⟩ := r.copy_tuner g.ht (u := u) (n := k) e
    exact ⟨_,.port ht,ey⟩
  · change r.Copy (r.wire c (g.b.tune p k)) y at e
    generalize ex : r.wire _ _ = x at e
    cases e with
    | arm => contradiction
    | wire _ _ hb =>
      cases Sum.inr.inj ex
      exact ⟨_,.row hb,rfl⟩

theorem paired_early {i j} (e : g.Pairing i j) : g.rig.early i = g.rig.early j := by
  cases e <;> rfl

theorem paired_readout {A : Type} [AddCommGroup A] {i j} (e : g.Pairing i j)
    {f : r.Wave → A} (hf : r.Repeats f) :
    g.rig.readout f i = g.rig.readout f j := by
  cases e with
  | port e => exact r.port_rep g.ht hf _ _ _ e
  | row e => exact g.clip_rep hf _ _ e _ _

theorem price_free {A : Type} [AddCommGroup A] (v : r.Port → A) (k) :
    g.order v 0 (.inr k) = -(g.bill false k).dot v := by
  change g.price false v 0 k = _
  rw [price, test_zero, zero_sub]

theorem paired_free {A : Type} [AddCommGroup A] {i j} (e : g.Pairing i j)
    {v : r.Port → A} (hv : r.RepPort v) :
    g.order v 0 i = g.order v 0 j := by
  cases e with
  | port e => exact hv _ _ _ e
  | row e => rw [price_free, price_free]; exact congrArg Neg.neg (g.bill_rep hv _ _ e _ _)

end Gear

/-! ## Colors

Colors use a reference line in each batch. Even some waves which
are not required to repeat can have the same color. Pods have no
color.
-/

namespace Rack

variable (r : Rack t)

def fixed : r.Wave → Bool
  | .inl (.inl (_, none), _) => true
  | _ => false

theorem fixed_pod (x a) : r.fixed (r.arm (r.pod x) a) = true := rfl

theorem fixed_iff (i) : r.fixed i ↔ ∃ x a, i = r.arm (r.pod x) a := by
  refine ⟨?_, by rintro ⟨_,_,rfl⟩; rfl⟩
  rcases i with ⟨(⟨_,_|_⟩|_),_⟩ | _ <;> rintro ⟨⟩
  exact ⟨_,_,rfl⟩

theorem fixed_lifts : Lifts r.fixed := by
  have hl : Lifts (fun k : r.Slot => Option.isNone k) := opt (.const false)
  refine .sum_cases (switch₁ ?_ (.const false)) (.const false)
  exact (feed hl (f := fun p : (t.Ex × r.Slot) × Panel s => p.1.2) (.snd (.fst .id))).congr
    (by rintro ⟨⟨_,_|_⟩,_⟩ - <;> rfl)

def label (f : t.Batch → t.Ex) : r.Wave → r.Wave
  | .inl (.inl (x,k), a) => r.arm (r.lit (f x.1) k) a
  | .inl (.inr d, a) => r.arm (.inr d) a
  | .inr (.inl (x,k), a) => r.wire (r.row (f x.1) k) a
  | .inr (.inr d, a) => r.wire (.inr d) a

theorem label_lifts : Lifts (r.label t.ref) := by
  refine .sum_cases (switch₁ ?_ (.inl (.pair (.inr (.fst .id)) (.snd .id))))
    (switch₁ ?_ (.inr (.pair (.inr (.fst .id)) (.snd .id))))
  · exact .inl (.pair (.inl (.pair
      (feed t.ref_lifts (.fst (.fst (.fst .id)))) (.snd (.fst .id)))) (.snd .id))
  · exact .inr (.pair (.inl (.pair
      (feed t.ref_lifts (.fst (.fst (.fst .id)))) (.snd (.fst .id)))) (.snd .id))

def color (i : r.Wave) : Option r.Wave :=
  if r.fixed i then none else some (r.label t.ref i)

theorem color_lifts : Lifts r.color :=
  (r.fixed_lifts.eq (.const true)).if_then_else (.const none) r.label_lifts.opt_some

theorem color_none (i) : r.color i = none ↔ ∃ x a, i = r.arm (r.pod x) a := by
  rw [color, ← fixed_iff]
  split
  · exact ⟨fun _ => ‹_›,fun _ => rfl⟩
  · exact ⟨by intro e; contradiction,fun h => (‹¬_› h).elim⟩

theorem color_some {i c} (e : r.color i = some c) : r.label t.ref i = c := by
  unfold color at e
  split at e
  · contradiction
  · exact Option.some.inj e

theorem color_rep : r.Repeats r.color := by
  intro i j e
  cases e with
  | @arm x y k a e =>
    cases k with
    | none => rfl
    | some k =>
      change some (r.arm (r.lit (t.ref x.1) (some k)) a) =
        some (r.arm (r.lit (t.ref y.1) (some k)) a)
      rcases e with h|⟨h,_⟩
      · rw [h]
      · contradiction
  | @wire x y k a e =>
    change some (r.wire (r.row (t.ref x.1) k) a) =
      some (r.wire (r.row (t.ref y.1) k) a)
    rw [e]

def castLine (l : Line × Fin 3) := r.label (fun b => (b,l))

theorem copy_back (i) : ∃ l, r.castLine l (r.label t.ref i) = i := by
  let l := Classical.arbitrary (Line × Fin 3)
  rcases i with ⟨(⟨x,_⟩|_),_⟩ | ⟨(⟨x,_⟩|_),_⟩
  · exact ⟨x.2,rfl⟩
  · exact ⟨l,rfl⟩
  · exact ⟨x.2,rfl⟩
  · exact ⟨l,rfl⟩

theorem multiplicity (c) : Set.Finite {i | r.color i = some c} := by
  refine (Set.finite_range (fun l => r.castLine l c)).subset ?_
  intro i e
  rw [← r.color_some e]
  exact r.copy_back i

theorem same_color {c i j} (hi : r.color i = some c) (hj : r.color j = some c) :
    ∃ l, r.castLine l (r.label t.ref i) = j := by
  rw [r.color_some hi, ← r.color_some hj]
  exact r.copy_back j

/-! ## Positions -/

def spot : r.Wave → r.Spot
  | .inl (p,_) => .inl p
  | .inr (c,_) => .inr c

abbrev Seat (_r : Rack t) := Panel s ⊕ h.deck.Patch

def seat : r.Wave → r.Seat
  | .inl (_,a) => .inl a
  | .inr (_,a) => .inr a

theorem spot_lifts : Lifts r.spot := .sum_cases (.inl (.fst .id)) (.inr (.fst .id))

theorem seat_lifts : Lifts r.seat := .sum_cases (.inl (.snd .id)) (.inr (.snd .id))

theorem spot_seat {i j} (e : r.spot i = r.spot j) (ee : r.seat i = r.seat j) : i = j := by
  cases i <;> cases j
  · exact congrArg _ (Prod.ext (Sum.inl.inj e) (Sum.inl.inj ee))
  · contradiction
  · contradiction
  · exact congrArg _ (Prod.ext (Sum.inr.inj e) (Sum.inr.inj ee))

theorem spot_bond (i) : r.spot (r.bond i) = r.spot i := by cases i <;> rfl

end Rack

namespace Gear
open scoped DPrice

variable {r : Rack t} (g : Gear r)

def pos : r.Wave → K := g.m.pos ∘ r.spot

def bucket : r.Wave → Zed := g.m.bucket ∘ r.spot

theorem pos_lifts : Lifts g.pos := feed g.hm.pos_lifts r.spot_lifts

theorem bucket_lifts : Lifts g.bucket := feed g.hm.bucket_lifts r.spot_lifts

theorem stamped :
    ∃ (A : Tablet) (stamp : r.Wave → A), Price 0 (tabCard A) ∧ Lifts stamp ∧
      Function.Injective (fun i => (g.bucket i, stamp i)) := by
  obtain ⟨I,f,hI,hf,hi⟩ := g.hm.stamps
  refine ⟨Tablet.of (I × r.Seat), fun i => (f (r.spot i), r.seat i), ?_,
    .pair (feed hf r.spot_lifts) r.seat_lifts, ?_⟩
  · change Price _ (tabCard (I × r.Seat))
    rw [tabCard_prod, tabCard_fintype (A := r.Seat)]
    dprice s.weight_pos [hI]
  · intro i j e
    obtain ⟨e,h⟩ := Prod.mk.inj e
    obtain ⟨e',e''⟩ := Prod.mk.inj h
    exact r.spot_seat (hi (Prod.ext e e')) e''

theorem pos_bond (i) : g.pos (r.bond i) = g.pos i := congrArg g.m.pos (r.spot_bond i)

theorem pos_here (i) : |g.pos i / mon (-s.belt) - 0.5| ≤ 0.048 :=
  g.hm.location _

theorem bucket_iff (i j) :
    Price 0 ((g.bucket i).val - (g.bucket j).val) ↔ Price 0 (g.pos i - g.pos j) :=
  g.hm.close _ _

theorem pos_bound (i) : Price (-s.belt) (g.pos i) := by
  have ha : |g.pos i / mon (-s.belt)| ≤ |(1 : K)| := by
    rw [abs_one, abs_le]
    obtain ⟨a,b⟩ := abs_le.mp (g.pos_here i)
    constructor <;> linarith only [a,b]
  rw [abs_div, div_le_iff₀ (abs_pos.mpr (mon_pos _).ne'), abs_one, one_mul] at ha
  exact Price.of_abs_le (by dprice s.weight_pos []) ha

theorem apart {x y} (h : Price 0 (g.m.pos (r.focus x) - g.m.pos (r.focus y))) : x = y := by
  by_contra e
  exact g.hm.far e (h.high (by eprice [s.weight_pos]))

theorem sparse {c i j} (hi : r.color i = some c) (hj : r.color j = some c)
    (h : Price 0 (g.pos i - g.pos j)) : i = j := by
  obtain ⟨l,rfl⟩ := r.same_color hi hj
  rcases i with ⟨(⟨x,k⟩|_),a⟩ | ⟨(⟨x,k⟩|_),a⟩
  · change Price _ (g.m.pos (.inl (r.lit x k)) - g.m.pos (.inl (r.lit (x.1,l) k))) at h
    rw [g.hm.lit, g.hm.lit (x.1,l) k] at h
    exact congrArg (fun x => r.arm (r.lit x k) a) (g.apart h)
  · rfl
  · change Price _ (g.m.pos (.inr (r.row x k)) - g.m.pos (.inr (r.row (x.1,l) k))) at h
    rw [g.hm.row, g.hm.row] at h
    exact congrArg (fun x => r.wire (r.row x k) a) (g.apart h)
  · rfl

def center (i : g.Bay) := g.pos (g.rig.pivot i)

theorem center_port (u) : g.center (.inl u) = g.m.pos (.inl u.1) := rfl

theorem center_cut (k) : g.center (.inr k) = g.m.pos (.inr k.1) := rfl

theorem adjacent {c u} (hu : g.Uses c u) :
    Shadows (g.m.pos (.inl u.1) - g.m.pos (.inr c)) 0 := by
  obtain ⟨_,_,e⟩ := hu
  exact g.hm.adjacent e

theorem edge_neighbor {l a} (e : g.edge l = some a) :
    Shadows (g.m.pos (.inl a.2.1) - g.m.pos (.inr l.1)) 0 := by
  obtain ⟨_,hu,eu,_⟩ := g.edge_uses e
  rw [eu]
  exact g.adjacent hu

theorem demand {j i} (hi : i ∈ (g.rig.demand j).support) :
    Shadows (g.pos i - g.center j) 0 := by
  rcases j with u|k
  · obtain ⟨_,rfl⟩ := (r.port_mem u).mp hi
    change Shadows (g.center (.inl u) - g.center (.inl u)) _
    rw [sub_self]; exact .zero
  · rcases g.clip_mem (k := k) (m := false) hi with ⟨_,rfl⟩|⟨_,hu,_,rfl⟩
    · change Shadows (g.center (.inr k) - _) _
      rw [sub_self]; exact .zero
    · exact g.adjacent hu

theorem point {j i} (hp : g.priority j = true) (hi : i ∈ (g.rig.demand j).support) :
    g.pos i = g.center j := by
  rcases j with u|⟨c,k⟩
  · obtain ⟨_,rfl⟩ := (r.port_mem u).mp hi; rfl
  obtain ⟨x,l,rfl⟩ := g.priority_row hp
  rcases g.clip_mem (k := (r.row x l,k)) (m := false) hi with ⟨_,rfl⟩|⟨u,hu,_,rfl⟩
  · rfl
  · obtain ⟨_,rfl⟩ := g.row_uses hu
    exact (g.hm.lit _ _).trans (g.hm.row _ _).symm

end Gear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code
