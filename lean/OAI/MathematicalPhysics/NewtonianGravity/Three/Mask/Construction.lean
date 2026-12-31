module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Emulation
import OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code.Node
import OAI.MathematicalPhysics.NewtonianGravity.Three.ProgramNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.PiRuns
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import Mathlib.Algebra.BigOperators.Pi
import OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code.CompileArrow
import Mathlib.Order.Filter.Finite

noncomputable section

/-!
## NC re-encryption

Cheap evaluation of both records, and the guarded recovery procedure.
All the indexing sets to sum over—sites, slots etc.—are fixed.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code
open NC

variable {K : ℕ} {ι α : Type} {C : Ctx ι}

@[local nc] theorem runs_sum {f : ι → α → ℕ} (s : Finset α)
    (h : ∀ j, Runs .nc C (fun i => f i j)) :
    Runs .nc C (fun i => ∑ j ∈ s, f i j) :=
  (Finset.sum_induction (fun j i => f i j) (Runs .nc C)
    (fun _ _ => Runs.add) (.const 0) (s := s) (fun j _ => h j)).congr
    (Filter.Eventually.of_forall fun _ => Finset.sum_apply ..)

@[local nc] theorem runs_sum_int {f : ι → α → ℤ} (s : Finset α)
    (h : ∀ j, Runs .nc C (fun i => f i j)) :
    Runs .nc C (fun i => ∑ j ∈ s, f i j) :=
  (Finset.sum_induction (fun j i => f i j) (Runs .nc C)
    (fun _ _ => Runs.intAdd) (.const 0) (s := s) (fun j _ => h j)).congr
    (Filter.Eventually.of_forall fun _ => Finset.sum_apply ..)

@[local nc] theorem runs_prod {f : ι → α → ℕ} (s : Finset α)
    (h : ∀ j, Runs .nc C (fun i => f i j)) :
    Runs .nc C (fun i => ∏ j ∈ s, f i j) :=
  (Finset.prod_induction (fun j i => f i j) (Runs .nc C)
    (fun _ _ => Runs.mul) (.const 1) (s := s) (fun j _ => h j)).congr
    (Filter.Eventually.of_forall fun _ => Finset.prod_apply ..)

/-! ### Radix operations -/

open Box

@[local nc_pred]
structure Box.Fast [Encode α] (C : Ctx ι) (b : ι → Box α) : Prop where
  cap : Runs .nc C (fun i => (b i).cap)
  pack : ∀ {x}, Runs .nc C x → Runs .nc C (fun i => (b i).pack (x i))
  unpack : ∀ {a}, Runs .nc C a → Runs .nc C (fun i => (b i).unpack (a i))

attribute [local nc] Fast.cap Fast.pack Fast.unpack

@[local nc] theorem fast_range {x} (hx : Runs .nc C x) :
    Fast C (fun i => range (x i)) := ⟨hx, fun h => h, fun h => h⟩

@[local nc] theorem fast_pi [Encode α] {N} {b : ι → Fin N → Box α}
    (h : ∀ j, Fast C (fun i => b i j)) :
    Fast C (fun i => pi (b i)) := by
  constructor
  · dsimp only [pi]; nc
  · intro x hx
    dsimp only [pi, join, weight]; nc
  · intro a ha
    dsimp only [pi, digit, weight]; nc

theorem runs_acc_read (c) {x} (hx : Runs .nc C x) :
    Runs .nc C (fun i => Acc.read c (x i)) := by
  have h : Runs .nc C (fun i (a : Acc c) => (x i).testBit (label a)) := by nc
  exact h.finite (fun t => ∑ a, if t a then a else 0)

@[local nc] theorem fast_coin (c) : Box.Fast C (fun _ => coinBox c) := by
  refine ⟨.const _, fun hx => (runs_acc_read c hx).finite label, ?_⟩
  intro x hx
  exact (Runs.finMk (hx.mod (.const _)) (hb := fun _ => Nat.mod_lt _ Nat.card_pos)).finite
    (fun i => Acc.heat ((Finite.equivFin (Acc c)).symm i))

variable (d : Deck K) {n : ι → ℕ} (hn : Runs .nc C n) (pn : C.Poly n)
include hn pn

@[local nc] theorem runs_base (c : Channel) :
    Runs .nc C (fun i => c.base (n i)) := by
  unfold Channel.base
  nc

@[local nc] theorem fast_packet (c) : Box.Fast C (fun i => d.packet (n i) c) := by
  unfold Deck.packet Deck.row
  apply fast_pi
  intro l
  apply fast_pi
  intro j
  by_cases hj : j ∈ d.sites
  · by_cases hl : l = 0
    · simp only [Deck.cell, ite_eq_left hj, Deck.letter, ite_eq_left hl]; nc
    · simp only [Deck.cell, ite_eq_left hj, Deck.letter, ite_eq_right hl]; nc
  · simp only [Deck.cell, ite_eq_right hj]; nc

/-! ### Roles -/

omit pn in
@[local nc] theorem runs_slots : Runs .nc C (fun i => d.slots (n i)) := by
  unfold Deck.slots; nc

omit hn in
@[local nc] theorem poly_slots : C.Poly (fun i => d.slots (n i)) := by
  unfold Deck.slots; nc

@[local nc] theorem runs_radix (c) : Runs .nc C (fun i => d.radix (n i) c) := by
  unfold Deck.radix; nc

@[local nc] theorem runs_block : Runs .nc C (fun i => d.block (n i)) := by
  unfold Deck.block; nc

@[local nc]
theorem Deck.runs_q : Runs .nc C (fun i => d.q (n i)) := by
  unfold Deck.q; nc

@[local nc]
theorem Deck.runs_hop : Runs .nc C (fun i => (d.rotor (n i)).hop) := by
  dsimp only [Deck.rotor, Deck.jump]; nc

@[local nc] theorem runs_offset (b) : Runs .nc C (fun i => d.offset (n i) b) := by
  unfold Deck.offset Rotor.jump; nc

@[local nc] theorem runs_cross (k) {a} (ha : Runs .nc C a) :
    Runs .nc C (fun i => d.cross (n i) k (a i)) := by
  have h : Runs .nc C (fun i => (d.rotor (n i)).q) := d.runs_q hn pn
  cases k <;> dsimp only [Deck.cross, Leg.cross, Rotor.crossesUp, Rotor.crossesDown,
    Rotor.jump]
  · apply Runs.decide; nc
  · nc
  · apply Runs.decide; nc
  · nc

@[local nc] theorem runs_goods (χ) {a} (ha : Runs .nc C a) :
    Runs .nc C (fun i => d.goods (n i) χ (a i)) := by
  unfold Deck.goods Deck.digit Deck.rotate
  nc

@[local nc] theorem runs_role (χ) {g} (hg : Runs .nc C g) :
    Runs .nc C (fun i => d.role (n i) χ (g i)) := by
  unfold Deck.role Deck.join Deck.unrotate
  nc

/-! ### Records -/

omit hn pn in
@[local nc] theorem runs_pad (j) {r} (hr : Runs .nc C r) :
    Runs .nc C (fun i => d.pad (r i) j) := by
  unfold Deck.pad; nc

@[local nc] theorem runs_encrypt (c j) {r x} (hr : Runs .nc C r) (hx : Runs .nc C x) :
    Runs .nc C (fun i => d.encrypt (n i) c (r i) j (x i)) := by
  unfold Deck.encrypt Deck.residue; nc

@[local nc] theorem runs_decrypt (c j) {r y} (hr : Runs .nc C r) (hy : Runs .nc C y) :
    Runs .nc C (fun i => d.decrypt (n i) c (r i) j (y i)) := by
  unfold Deck.decrypt Deck.residue; nc

@[local nc] theorem runs_plain (j : Fin K) {x} (hx : Runs .nc C x) :
    Runs .nc C (fun i => plain (n i) (x i) j) := by
  unfold plain chunk; nc

omit hn pn in
@[local nc 2000] theorem runs_dite {p : ι → Prop} [DecidablePred p] [Encode α]
    {x : (i : ι) → p i → α} {y : (i : ι) → ¬ p i → α} (hp : Runs .nc C p)
    (hx : ∀ {D}, Ext C D Subtype.val →
      Runs .nc D (fun i : Subtype p => x i.val i.property))
    (hy : ∀ {D}, Ext C D Subtype.val →
      Runs .nc D (fun i : {i // ¬ p i} => y i.val i.property)) :
    Runs .nc C (fun i => if h : p i then x i h else y i h) :=
  hp.dite (hx (.pull ..)) (hy (.pull ..))

@[local nc] theorem runs_stitch (j : Fin K) {p} (hp : Runs .nc C p) :
    Runs .nc C (fun i => stitch (n i) j (p i)) := by
  unfold stitch; nc

@[local nc] theorem runs_record (k) {g p} (hg : Runs .nc C g) (hp : Runs .nc C p) :
    Runs .nc C (fun i => d.record (n i) k (g i) (p i)) := by
  apply Runs.pi
  rintro ⟨j, col⟩
  cases col <;> dsimp only [Deck.record, Goods.seed] <;> nc

@[local nc] theorem runs_store (S) {p a} (hp : Runs .nc C p) (ha : Runs .nc C a) :
    Runs .nc C (fun i => d.store (n i) S (p i) (a i)) := by
  unfold Deck.store; nc

@[local nc] theorem runs_load (S j) {u} (hu : Runs .nc C u) :
    Runs .nc C (fun i => d.load (n i) S j (u i)) := by
  unfold Deck.load Deck.decrypts Deck.extract coins Deck.seedRow
  nc

omit hn pn

/-! ### Node operations -/

variable {A : Type} [Encode A]

theorem runs_span {M : ι → Mealy K A} (h : Mealy.Easy C M) (e)
    {b x} (hb : Runs .nc C b) (hx : Runs .nc C x) :
    Runs .nc C (fun i => span (M i) (b i) e (x i)) := by
  unfold span
  nc [h.step.eval hx, h.back.eval hx]

theorem runs_look {M : ι → Mealy K A} (h : Mealy.Easy C M) (g e)
    {b p} (hb : Runs .nc C b) (hp : Runs .nc C p) :
    Runs .nc C (fun i => g = look (M i) (b i) e (p i)) := by
  simp only [look, Finset.ext_iff]
  have hptr : Runs .nc C (fun i => if e && b i then (M i).dec (p i) else p i) := by
    nc [h.dec.eval hp]
  exact (Runs.pi fun j => (h.dep j).eval hptr).finite (fun t => ∀ j, j ∈ g ↔ t j)

variable [Finite A]

attribute [local nc] runs_span
attribute [local nc 2000] runs_look

namespace Kit

variable (u : Kit K A) {M : ι → Mealy K A} (h : Mealy.Easy C M) (k : Leg)
include h

@[local nc] theorem runs_msg (N) {b z} (hb : Runs .nc C b) (hz : Runs .nc C z) :
    Runs .nc C (fun i => u.msg (M i) k N (b i) (z i)) := by
  unfold msg
  exact (hz.eval _).pair ((hb.pair (h.emit.eval (hz.eval false))).finite
    (fun p => label (if N.display && p.1 then u.react k p.2 else u.blank)))

theorem runs_log (N) {x} (hx : Runs .nc C x) :
    Runs .nc C (fun i => u.log (M i) k N (x i)) := by
  unfold log post
  nc [h.width, h.small]

theorem runs_read (N P q g) {v} (hv : Runs .nc C v) :
    Runs .nc C (fun i => u.read (M i) k N P q g (v i)) := by
  dsimp only [read]
  nc [h.width, h.small]

theorem easy_arrow (N P) :
    Arrow.Easy C (fun i => u.arrow (M i) k N P) :=
  ⟨fun _ _ _ e _ hx => u.runs_log (h.lift e) k N hx,
   fun _ _ _ e _ hx => u.runs_log (h.lift e) k P hx,
   fun q g _ _ _ e _ hv => u.runs_read (h.lift e) k N P q g hv⟩

end Kit
end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Code

/-! ## Stage assembly -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask
open NC Filter

namespace Code

variable {ι A : Type} {K ℓ : ℕ}

/-! ### Stations on the paths -/

def regular (b s : Bool) : Station := ⟨⟨b, s⟩, lowChan b, false⟩

structure Place where
  side : Bool
  node : Node

/-- Regular boundary place. -/
def port (b s e : Bool) : Place := ⟨b, regular b s, e, false⟩

/-- Mid-shift. -/
def joint (b : Bool) : Place :=
  ⟨!b, ⟨⟨b, false⟩, lowChan b, true⟩, b, true⟩

/-- Bridge in direction `b`'s format, on the other side from `port b`. -/
def bridge (b : Bool) : Place :=
  ⟨!b, ⟨⟨b, false⟩, .w, b⟩, false, true⟩

theorem link_shift (d : Deck K) (n) (b s) :
    d.Link n (shiftLeg b) (regular b s) (joint b).node.station :=
  ⟨fun h => Bool.false_ne_true (congrArg Prod.snd h),
   d.free_shift n b s false, d.free_shift n b s false⟩

theorem link_outer (d : Deck K) (n) (b c) :
    d.Link n (switchLeg b) (regular c false) (bridge c).node.station :=
  ⟨by cases c <;> decide, d.free_outer n b c _, d.free_outer n b c _⟩

theorem link_bridge (d : Deck K) (n) (b) :
    d.Link n (switchLeg b) (bridge b).node.station (bridge (!b)).node.station :=
  ⟨by cases b <;> decide,
   d.free_bridge n b b (!b), d.free_bridge n b b (!b)⟩

theorem rotate_store (d : Deck K) (n) (b s p a) :
    d.store n (regular b s) p a =
      d.store n (regular b false) p (d.rotate n ⟨b, s⟩ a) := by
  rfl

namespace Kit
variable [Finite A]

/-! ### Joining stages -/

section
variable (u : Kit K A) (M : Mealy K A) (m : ℕ) (k : Leg)

def picture (P : Place) : View := fun x =>
  (u.world M m k).frame P.side (u.log M k P.node x)

abbrev Passage (S : Stage ℓ A) (P Q : Place) :=
  Path.Correct S (u.world M m k) u.blank (u.picture M m k P) (u.picture M m k Q)

omit [Finite A] in
theorem frame_eq (b v) :
    (u.world M m k).frame b v = (u.world M m .plus).frame b v := by
  rfl

/-- Boundary memory as a function of state and role. -/
def dock (b : Bool) (x : State) (a : ℕ) :=
  (u.world M m .plus).frame b
    (u.deck.store M.width (regular b false) (x, label u.blank) a)

/-- Child state on exit (right for plus, left for minus). -/
def exitState (x : State) (a : ℕ) :=
  span M (u.deck.cross M.width k a) (entry k) x (!entry k)

theorem picture_port (b s e x a) :
    u.picture M m k (port b s e) (x, a) =
      u.dock M m b (span M (u.deck.cross M.width k a) (entry k) x e)
        (u.deck.rotate M.width ⟨b, s⟩ a) := by
  rw [picture, frame_eq]
  simp only [log, port, post, msg, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [rotate_store]
  rfl

variable {u M m k}

theorem splice (h : u.OK M) {S S' : Stage ℓ A} {P Q b s} {k' : Leg}
    (hs : u.Passage M m k S P (port b s (!entry k)))
    (hs' : u.Passage M m k' S' (port b false (entry k')) Q)
    {x} (hx : M.Valid x) {a} (ha : a < u.deck.q M.width) :
    S.stop x a = S'.start (u.exitState M k x a) (u.deck.rotate M.width ⟨b, s⟩ a) := by
  let x' := u.exitState M k x a
  let a' := u.deck.rotate M.width ⟨b, s⟩ a
  have hx' : M.Valid x' := valid_span h.ok _ _ hx _
  have ha' : a' < u.deck.q M.width := u.deck.rotate_lt M.width _ ha
  refine (hs.stopped (x := (x, a)) ⟨hx, ha⟩).trans
    (Eq.trans ?_ (hs'.started (x := (x', a')) ⟨hx', ha'⟩).symm)
  rw [picture_port, picture_port, span_self]
  rfl

end

def inward : Leg → Bool
  | .plus | .toMinus => false
  | _ => true

def outward : Leg → Bool
  | .plus | .toPlus => false
  | _ => true

def shifting : Leg → Bool
  | .plus | .minus => true
  | _ => false

def initial (k : Leg) := port (inward k) false (entry k)
def final (k : Leg) := port (outward k) (shifting k) (!entry k)

theorem assemble {u : Kit K A} {M : Mealy K A} {m} (h : u.OK M)
    {S : Leg → Stage ℓ A}
    (hs : ∀ k, u.Passage M m k (S k) (initial k) (final k)) :
    (Emulation.mk (u.deck.rotor M.width) S).OK M m u.blank u.rev u.deck.T (depCost u.D) where
  rotor := u.deck.rotor_ok ..
  stage k := (hs k).toOK
  plus _ hx _ ha := splice h (hs .plus) (hs .toMinus) hx ha
  toMinus _ hx _ ha := splice h (hs .toMinus) (hs .minus) hx ha
  minus _ hx _ ha := splice h (hs .minus) (hs .toPlus) hx ha
  toPlus _ hx _ ha := splice h (hs .toPlus) (hs .plus) hx ha

/-! ### Compiling a compatible input -/

attribute [local irreducible] log World.frame

abbrev Walk (u : Kit K A) (C : Ctx ι) (ℓ) (M : ι → Mealy K A) (m : ι → ℕ) (k) (P Q) :=
  Reach C (ℓ + 1) (fun i => u.world (M i) (m i) k) u.blank
    (fun i => u.picture (M i) (m i) k P)
    (fun i => u.picture (M i) (m i) k Q)

def Trip (u : Kit K A) (C : Ctx ι) (ℓ : ℕ) (M : ι → Mealy K A) (m : ι → ℕ)
    (k : Leg) (P Q : Place) : Prop :=
  ∃ S : ι → Stage (ℓ + 1) A, Stage.Easy C S ∧
    ∀ᶠ i in C.l, u.Passage (M i) (m i) k (S i) P Q

variable [Encode A] {C : Ctx ι} {M : ι → Mealy K A} {m : ι → ℕ}
variable (u : Kit K A) (h : EmulationInput C (ℓ + 1) u.deck.T u.D M m)
include h

omit [Finite A] in
theorem ok : ∀ᶠ i in C.l, u.OK (M i) := by
  have large (n) : ∀ᶠ i in C.l, n ≤ (M i).width :=
    h.wide.eventually (eventually_ge_atTop n)
  filter_upwards [h.ok, h.fits, large u.deck.scale, large 27, large (arity A)]
    with i hi hf hs hc ht
  exact ⟨hi, hf, hs.trans (Nat.lt_two_pow_self).le, by omega, by omega⟩

omit [Finite A] in
theorem ready (k) : World.Ready C (fun i => u.world (M i) (m i) k) ℓ := by
  have hK : 0 < K := lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.succ_pos _)) h.segments
  refine ⟨⟨h.width, (Runs.const 6).mul h.easy.width, h.small,
    (IsPoly.const 6).mul h.easy.small⟩, hK, h.arity_le, ?_⟩
  filter_upwards [h.room, h.wide.eventually (eventually_ge_atTop (ℓ + 1))]
    with i hi (hw : ℓ + 1 ≤ (M i).width)
  refine ⟨hK, hw.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 6)), ?_⟩
  change 23 * (6 * (M i).width) ≤ m i
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (by decide : 23 * 6 ≤ stretch)).trans hi

theorem arrow_ready (k N P) (L : ∀ i, u.Linked (M i) k N P) :
    Arrow.Ready C (fun i => u.world (M i) (m i) k) (u.rule N)
      (fun i => u.arrow (M i) k N P) :=
  ⟨u.easy_arrow h.easy k N P, (u.ok h).mono fun i hi => hi.arrow_ok (L i) (m i)⟩

theorem walk (k) (P Q : Place) (hs : Q.side = !P.side)
    (L : ∀ i, u.Linked (M i) k P.node Q.node) :
    u.Walk C ℓ M m k P Q := by
  unfold Walk picture
  rw [hs]
  exact edge (u.ready h k) (u.arrow_ready h k P.node Q.node L)
    (u.arrow_ready h k Q.node P.node (fun i => Deck.Link.symm (L i)))
    (fun _ => rfl) (fun _ => rfl) u.blank P.side

theorem journey {k P Q} (R : Place) (hd : R.node.display = true)
    (hl : u.Walk C ℓ M m k P R) (hr : u.Walk C ℓ M m k R Q) :
    u.Trip C ℓ M m k P Q :=
  stage (u.ready h k) R.side (fun i => u.log (M i) k R.node) hl hr
    (Eventually.of_forall fun i x _ => u.display (M i) k (m i) hd x)

/-- Regular → display → regular. -/
theorem trip_shift (b) :
    u.Trip C ℓ M m (shiftLeg b) (port b false b) (port b true (!b)) :=
  u.journey h (joint b) rfl
    (u.walk h (shiftLeg b) (port b false b) (joint b) rfl
      (fun _ => link_shift _ _ b false))
    (u.walk h (shiftLeg b) (joint b) (port b true (!b)) (Bool.not_not _).symm
      (fun _ => (link_shift _ _ b true).symm))

/-- Regular → bridge; cross the bridge (change format);
bridge → regular. Use the first bridge node for display (blank). -/
theorem trip_switch (b) :
    u.Trip C ℓ M m (switchLeg b) (port b false false) (port (!b) false true) :=
  u.journey h (bridge b) rfl
    (u.walk h (switchLeg b) (port b false false) (bridge b) rfl
      (fun _ => link_outer _ _ b b))
    (Reach.trans
      (u.walk h (switchLeg b) (bridge b) (bridge (!b)) rfl
        (fun _ => link_bridge _ _ b))
      (u.walk h (switchLeg b) (bridge (!b)) (port (!b) false true) (Bool.not_not _).symm
        (fun _ => (link_outer _ _ b (!b)).symm)))

theorem trip (k) : u.Trip C ℓ M m k (initial k) (final k) := by
  cases k
  · exact u.trip_shift h false
  · exact u.trip_switch h false
  · exact u.trip_shift h true
  · exact u.trip_switch h true

theorem compile :
    ∃ E : ι → Emulation (ℓ + 1) A, Emulation.Easy C E ∧ ∀ᶠ i in C.l,
      (E i).OK (M i) (m i) u.blank u.rev u.deck.T (depCost u.D) ∧
      (E i).rotor.q.size ≤ stretch * (u.deck.T + 1) * (M i).width := by
  choose S es hs using u.trip h
  let E i : Emulation (ℓ + 1) A := ⟨u.deck.rotor (M i).width, fun k => S k i⟩
  refine ⟨E, ⟨u.deck.runs_q h.easy.width h.easy.small,
    u.deck.runs_hop h.easy.width h.easy.small, es⟩, ?_⟩
  filter_upwards [u.ok h, eventually_all.mpr hs,
    h.wide.eventually (eventually_ge_atTop 1)] with i hi hs hw
  exact ⟨assemble hi hs, u.deck.size_q _ hw⟩

end Kit
end Code

public theorem emulationTheorem : EmulationTheorem := by
  intro ι A _ _ K C d T D M m h blank rev
  cases d with
  | zero =>
    exact absurd ((le_max_left ..).trans h.arity_le) (by decide : ¬ 12 ≤ 0)
  | succ ℓ =>
    obtain ⟨deck, rfl⟩ := Code.Deck.exists_of_le T
      ((Nat.mul_le_mul_right _ (by decide : 2 ≤ 100)).trans h.segments)
    exact (Code.Kit.mk deck D blank rev).compile h

end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask
