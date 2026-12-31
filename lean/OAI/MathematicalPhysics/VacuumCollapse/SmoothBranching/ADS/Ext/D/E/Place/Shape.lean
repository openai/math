module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Tactic.DeriveFintype
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Rung
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Packet address spaces

See ADS `dann` and F.D3. Standard finite index sets, defined even before committing
to placements in physical space. Each packet has the shape of a small hypergraph,
whose edges are intended resonances; every edge contains one leg of each part.
For filler we use complete bipartite incidence (legs indexed by row-column pairs),
allowing one dependency among its edges. Tags are deterministic here:
arrange parts in a square and successively hide a single row or column.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section

noncomputable section

/-- Coarse parameters; also used in planning the Design. -/
structure Dim where
  /-- Frequency exponent. -/
  freq : ℕ
  /-- Arity of paid interaction; number of parts. -/
  order : ℕ
  /-- Number of fabrics in a loom. -/
  lanes : ℕ
  big : 40000 ≤ order
  lanes_pos : 0 < lanes

namespace Dim

variable (d : Dim)

instance : NeZero d.order := ⟨(lt_of_lt_of_le (by decide) d.big).ne'⟩
instance : NeZero d.lanes := ⟨d.lanes_pos.ne'⟩

abbrev Part := ZMod d.order
def base := Nat.sqrt d.order + 1

instance : NeZero d.base := ⟨by simp [base]⟩

abbrev Tag := Bool × Fin d.base

lemma base_bound : 100 * d.base ≤ d.order := by
  unfold base
  have h : 200 ≤ Nat.sqrt d.order := Nat.le_sqrt.mpr d.big
  have := Nat.mul_le_mul_right (Nat.sqrt d.order) h
  have := Nat.sqrt_le d.order
  omega

lemma card_tag : Fintype.card d.Tag = 2 * d.base := by simp [Tag]

def serial : d.Part ↪ (Bool → Fin d.base) :=
  Classical.choice <| Function.Embedding.nonempty_of_card_le <| by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [ZMod.card]
    exact (Nat.lt_succ_sqrt' d.order).le

/-- Part holds the tag. -/
def sees (p : d.Part) (t : d.Tag) : Prop := d.serial p t.1 ≠ t.2

instance : DecidableRel d.sees := fun _ _ => inferInstanceAs (Decidable (_ ≠ _))

lemma not_sees (p : d.Part) : ∃ t, ¬ d.sees p t :=
  ⟨(false, d.serial p false), fun h => h rfl⟩

lemma sees_sep {p p' : d.Part} (h : p ≠ p') : ∃ t, d.sees p t ∧ ¬ d.sees p' t := by
  obtain ⟨b, hb⟩ := Function.ne_iff.mp (d.serial.injective.ne h)
  exact ⟨(b, _), hb, fun h => h rfl⟩

open Finset in
lemma hidden_bound (t : d.Tag) : #{p | ¬ d.sees p t} ≤ d.base := by
  apply le_trans (card_le_card_of_injOn (t := univ) (fun p => d.serial p (!t.1)) (by simp) ?_)
  · simp
  intro p hp p' hp' h
  have hp : d.serial p t.1 = t.2 := by simpa [sees] using hp
  have hp' : d.serial p' t.1 = t.2 := by simpa [sees] using hp'
  apply d.serial.injective
  funext b
  rcases show b = t.1 ∨ b = !t.1 from by cases b <;> cases t.1 <;> decide with rfl | rfl
  · exact hp.trans hp'.symm
  · exact h

open Finset in
lemma has_badge : ∃ f, Function.Injective f ∧ ∀ t, d.sees (f t) t := by
  have Hall := all_card_le_biUnion_card_iff_existsInjective' (fun t => {p | d.sees p t})
  suffices h : _ by
    simpa using Hall.mp h
  intro s
  rcases s.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · simp
  apply le_trans _ (card_le_card (subset_biUnion_of_mem _ ht))
  apply le_trans s.card_le_univ
  rw [card_tag]
  have H := card_filter_add_card_filter_not (s := univ) (d.sees · t)
  rw [card_univ, ZMod.card] at H
  have := d.hidden_bound t
  have := d.base_bound
  omega

/-- Payee (owner) of a tag. -/
def badge : d.Tag ↪ d.Part := ⟨d.has_badge.choose, d.has_badge.choose_spec.1⟩

lemma sees_badge (t : d.Tag) : d.sees (d.badge t) t :=
  d.has_badge.choose_spec.2 t

def stamp : d.Tag := (false, 0)

/-- Part of the marked leg on a single edge. -/
def mark : d.Part := d.badge d.stamp

/-- Unmarked leg used for echoing a Fourier mode. -/
def mate : d.Part := d.mark + 1

instance : Fact (1 < d.order) := ⟨lt_of_lt_of_le (by decide) d.big⟩

lemma mate_ne : d.mate ≠ d.mark := by simp [mate]

/-- First half of an edge. -/
def half : Finset d.Part := {p | p.val < d.order / 2}

open Finset in
lemma card_half : #d.half = d.order / 2 := by
  let r := range (d.order / 2)
  have h (n) (hn : n ∈ r) := ZMod.val_natCast_of_lt
    ((mem_range.mp hn).trans_le (Nat.div_le_self _ _))
  refine Eq.trans ?_ (card_range _)
  refine card_bij' (fun a _ => a.val) (fun n _ => (n : d.Part)) ?_ ?_
    (fun p _ => ZMod.natCast_zmod_val p) h
  · simp [half]
  · intro n hn
    simpa [half, h n hn] using hn

end Dim

/-! ## Graphs -/

set_option backward.isDefEq.respectTransparency.types false in
/-- Packet kind. `pair` is for non-roots only. A stand-alone cloth (`square`) is also
provided, e.g. for doing interpolation. -/
inductive Kind | cut | star | loom | pair | square
  deriving Fintype, DecidableEq

namespace Dim
variable (d : Dim)

/-- A cloth is a square, with leg set `Point` and edge set `Stripe`. -/
abbrev Point := d.Part × d.Part

/-- `false` for rows; `true` for columns. -/
abbrev Stripe := Bool × d.Part

abbrev Peg := Bool × d.Part

abbrev Lane := Fin d.lanes

abbrev Leg : Kind → Type
  | .cut => Bool × d.Part
  | .star => d.Part
  | .square => d.Point
  | .loom => d.Lane × d.Point
  | .pair => d.Peg × d.Point

abbrev Edge : Kind → Type
  | .cut => Bool
  | .star => Unit
  | .square => d.Stripe
  | .loom => d.Lane × d.Stripe
  | .pair => (d.Peg × d.Stripe) ⊕ Bool

/-- Indexes copies of cloths. -/
abbrev Fiber : Kind → Type
  | .cut | .star => Empty
  | .square => Unit
  | .loom => d.Lane
  | .pair => d.Peg

variable (k : Kind)

instance : DecidableEq (d.Leg k) := by revert k; apply Kind.rec <;> infer_instance
instance : DecidableEq (d.Edge k) := by revert k; apply Kind.rec <;> infer_instance
instance : DecidableEq (d.Fiber k) := by revert k; apply Kind.rec <;> infer_instance
instance : Fintype (d.Leg k) := by revert k; apply Kind.rec <;> infer_instance
instance : Fintype (d.Edge k) := by revert k; apply Kind.rec <;> infer_instance
instance : Fintype (d.Fiber k) := by revert k; apply Kind.rec <;> infer_instance
instance : Nonempty (d.Leg k) := by revert k; apply Kind.rec <;> infer_instance
instance : Nonempty (d.Edge k) := by revert k; apply Kind.rec <;> infer_instance

def pointPart (x : d.Point) : d.Part := x.1 + x.2

def atStripe (e : d.Stripe) (p : d.Part) : d.Point :=
  if e.1 then (p - e.2, e.2) else (e.2, p - e.2)

lemma atStripe_row (x : d.Point) : d.atStripe (false, x.1) (d.pointPart x) = x := by
  simp [atStripe, pointPart]

lemma atStripe_col (x : d.Point) : d.atStripe (true, x.2) (d.pointPart x) = x := by
  simp [atStripe, pointPart]

lemma pointPart_atStripe (e : d.Stripe) (p : d.Part) : d.pointPart (d.atStripe e p) = p := by
  simp only [atStripe, pointPart]
  split <;> simp

def glued (b : Bool) (p : d.Part) : d.Leg .pair := ((b, p), 0, p)

def part : {k : Kind} → d.Leg k → d.Part
  | .cut => Prod.snd
  | .star => id
  | .square => d.pointPart
  | .loom => fun x => d.pointPart x.2
  | .pair => fun x => d.pointPart x.2

/-- Edge lists its legs by part. -/
def hit : {k : Kind} → d.Edge k → d.Part → d.Leg k
  | .cut => Prod.mk
  | .star => fun _ p => p
  | .square => d.atStripe
  | .loom => fun e p => (e.1, d.atStripe e.2 p)
  | .pair => Sum.elim (fun e p => (e.1, d.atStripe e.2 p)) d.glued

variable {k}

lemma part_hit (e : d.Edge k) (p : d.Part) : d.part (d.hit e p) = p := by
  cases k
  · rfl
  · rfl
  · exact d.pointPart_atStripe e.2 p
  · cases e with
    | inl e => exact d.pointPart_atStripe e.2 p
    | inr => exact zero_add p
  · exact d.pointPart_atStripe e p

lemma hit_inj (e : d.Edge k) : Function.Injective (d.hit e) :=
  (show Function.LeftInverse d.part (d.hit e) from d.part_hit e).injective

def patch : {k : Kind} → d.Fiber k → d.Point → d.Leg k
  | .cut | .star => Empty.elim
  | .square => fun _ => id
  | .loom => Prod.mk
  | .pair => Prod.mk

def stitch : {k : Kind} → d.Fiber k → d.Stripe → d.Edge k
  | .cut | .star => Empty.elim
  | .square => fun _ => id
  | .loom => Prod.mk
  | .pair => fun f e => Sum.inl (f, e)

lemma patch_inj {f f' : d.Fiber k} {x y : d.Point} :
    d.patch f x = d.patch f' y ↔ f = f' ∧ x = y := by
  cases k
  · cases f
  · cases f
  · exact Prod.mk.injEq .. |>.to_iff
  · exact Prod.mk.injEq .. |>.to_iff
  · cases f; cases f'; rw [and_iff_right rfl]; rfl

lemma stitch_inj {f f' : d.Fiber k} {s t : d.Stripe} :
    d.stitch f s = d.stitch f' t ↔ f = f' ∧ s = t := by
  cases k
  · cases f
  · cases f
  · simp [stitch]
  · simp [stitch]
  · cases f; cases f'; rw [and_iff_right rfl]; rfl

lemma part_patch (f : d.Fiber k) (x : d.Point) :
    d.part (d.patch f x) = d.pointPart x := by cases k <;> first | rfl | cases f

lemma hit_stitch (f : d.Fiber k) (s : d.Stripe) (p : d.Part) :
    d.hit (d.stitch f s) p = d.patch f (d.atStripe s p) := by
  cases k <;> first | rfl | cases f

def Feature : {k : Kind} → d.Edge k → Prop
  | .pair => fun e => e.isRight = true
  | _ => fun _ => False

instance : DecidablePred (d.Feature (k := k)) := by
  revert k
  apply Kind.rec <;> unfold Feature <;> intro e <;> infer_instance

lemma not_feature_stitch (f : d.Fiber k) (s : d.Stripe) : ¬ d.Feature (d.stitch f s) := by
  cases k <;> simp [Feature, stitch]

lemma edge_fill (e : d.Edge k) (h₁ : k ≠ .cut) (h₂ : k ≠ .star) (h : ¬ d.Feature e) :
    ∃ f : d.Fiber k, ∃ t, d.stitch f t = e := by
  cases k
  · contradiction
  · contradiction
  · exact ⟨e.1, e.2, rfl⟩
  · cases e with
    | inl e => exact ⟨e.1, e.2, rfl⟩
    | inr _ => exact (h rfl).elim
  · exact ⟨(), e, rfl⟩

lemma leg_fill (i : d.Leg k) (h₁ : k ≠ .cut) (h₂ : k ≠ .star) :
    ∃ f : d.Fiber k, ∃ x, d.patch f x = i := by
  cases k
  · contradiction
  · contradiction
  · exact ⟨i.1, i.2, rfl⟩
  · exact ⟨i.1, i.2, rfl⟩
  · exact ⟨(), i, rfl⟩

def On (e : d.Edge k) (i : d.Leg k) : Prop := d.hit e (d.part i) = i
instance : DecidableRel (d.On (k := k)) := fun _ _ => inferInstanceAs (Decidable (_ = _))

lemma on_hit (e : d.Edge k) (p : d.Part) : d.On e (d.hit e p) := by
  rw [On, part_hit]

lemma feature_pair {e : d.Edge .pair} : d.Feature e ↔ ∃ b, e = Sum.inr b := by
  cases e <;> simp [Feature]

lemma feature_kind {e : d.Edge k} (h : d.Feature e) : k = .pair := by
  cases k <;> first | rfl | cases h

lemma linear_stripe {s t : d.Stripe} {p q : d.Part}
    (ne : p ≠ q)
    (h : d.atStripe s p = d.atStripe t p) (h' : d.atStripe s q = d.atStripe t q) :
    s = t := by
  rcases s with ⟨_ | _, _⟩ <;> rcases t with ⟨_ | _, _⟩ <;>
    simp [atStripe] at h h' ⊢
  · exact h
  · exact ne (sub_left_injective (h.2.trans h'.2.symm))
  · exact ne (sub_left_injective (h.1.trans h'.1.symm))
  · exact h

lemma linear {e e' : d.Edge k} {p q : d.Part}
    (ne : p ≠ q)
    (h : d.hit e p = d.hit e' p) (h' : d.hit e q = d.hit e' q) :
    e = e' := by
  cases k
  · exact congrArg Prod.fst h
  · cases e; cases e'; rfl
  · simp [hit] at h h'
    exact Prod.ext h.1 (d.linear_stripe ne h.2 h'.2)
  · cases e <;> cases e' <;> simp [hit, glued] at *
    · exact Prod.ext h.1 (d.linear_stripe ne h.2 h'.2)
    · exact ne (congrArg Prod.snd (h.1.symm.trans h'.1))
    · exact ne (congrArg Prod.snd (h.1.trans h'.1.symm))
    · exact h
  · exact d.linear_stripe ne h h'

lemma separated : Function.Injective (d.On (k := k)) := by
  intro e e' he
  have same (p) : d.hit e p = d.hit e' p := by
    have := d.on_hit e' p
    rwa [← he, On, part_hit] at this
  exact d.linear d.mate_ne (same _) (same _)

/-! ## Incidence -/

variable {R : Type} [AddCommMonoid R]

def bill (x : d.Leg k → R) (e : d.Edge k) : R := ∑ p, x (d.hit e p)

def load (y : d.Edge k → R) (i : d.Leg k) : R := ∑ e, if d.On e i then y e else 0

lemma bill_eq (x : d.Leg k → R) (e : d.Edge k) :
    d.bill x e = ∑ i, if d.On e i then x i else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun p _ => d.hit e p) (fun i _ => d.part i)
    (by simp [on_hit]) (by simp) (fun p _ => d.part_hit ..)
    (fun i hi => (Finset.mem_filter.mp hi).2) (by intros; rfl)

lemma load_eq (y : d.Edge k → R) (i : d.Leg k) :
    d.load y i = ∑ e, ∑ p, if d.hit e p = i then y e else 0 := by
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_eq_single (d.part i)]
  · rfl
  · intro p _ hne
    exact ite_eq_right (fun h => hne ((d.part_hit e p).symm.trans (congrArg _ h)))
  · simp

/-- Conditions for being in the image. -/
def Balanced (y : d.Edge k → R) : Prop :=
  ∀ f : d.Fiber k, (∑ i, y (d.stitch f (false, i))) = ∑ i, y (d.stitch f (true, i))

lemma bill_row (x : d.Leg k → R) (f : d.Fiber k) (i : d.Part) :
    d.bill x (d.stitch f (false, i)) = ∑ j, x (d.patch f (i, j)) := by
  simp only [bill, hit_stitch]
  exact (Equiv.subRight i).sum_comp (fun j => x (d.patch f (i, j)))

lemma bill_col (x : d.Leg k → R) (f : d.Fiber k) (j : d.Part) :
    d.bill x (d.stitch f (true, j)) = ∑ i, x (d.patch f (i, j)) := by
  simp only [bill, hit_stitch]
  exact (Equiv.subRight j).sum_comp (fun i => x (d.patch f (i, j)))

lemma balanced_bill (x : d.Leg k → R) : d.Balanced (d.bill x) := by
  intro f
  simp_rw [bill_row, bill_col]
  rw [Finset.sum_comm]

/-- The ID bits needed e.g. in F.D6 can use incidence indicators instead of
arbitrary words; these are compatible with the cloth dependencies. -/
lemma balanced_bit (i : d.Leg k) (r : R) :
    d.Balanced (fun e => if d.On e i then r else 0) := by
  have eq : (fun e => if d.On e i then r else 0) = d.bill (fun j => if j = i then r else 0) := by
    funext e
    rw [bill_eq, Finset.sum_eq_single i] <;> simp +contextual
  rw [eq]
  exact d.balanced_bill _

lemma balanced_const (r : R) : d.Balanced (k := k) (fun _ => r) := fun _ => rfl

lemma balanced_of_feature (y : d.Edge k → R) (h : ∀ e, ¬ d.Feature e → y e = 0) :
    d.Balanced y := by
  intro f
  simp_rw [fun s => h _ (d.not_feature_stitch f s)]

variable {d}

lemma Balanced.add {y z : d.Edge k → R} (hy : d.Balanced y) (hz : d.Balanced z) :
    d.Balanced (fun e => y e + z e) := by
  intro f
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hy, hz]

lemma Balanced.map {y : d.Edge k → R} (hy : d.Balanced y)
    {S F : Type} [AddCommMonoid S] [FunLike F R S] [AddMonoidHomClass F R S] (g : F) :
    d.Balanced (g ∘ y) := by
  intro f
  simp only [Function.comp_apply, ← map_sum, hy f]

variable (d)

def skip (f : d.Fiber k) := d.stitch f (true, 0)

/-- Members of a canonical row basis of the incidence matrix. -/
def Keep (e : d.Edge k) : Prop := ∀ f, e ≠ d.skip f

instance : DecidablePred (d.Keep (k := k)) := by unfold Keep; infer_instance

lemma keep_stitch (f : d.Fiber k) (s : d.Stripe) : d.Keep (d.stitch f s) ↔ s ≠ (true, 0) := by
  simp [Keep, skip, stitch_inj]

lemma not_keep (e : d.Edge k) : ¬ d.Keep e ↔ ∃ f, e = d.skip f := by simp [Keep]

abbrev Seat (k : Kind) := {e : d.Edge k // d.Keep e}

variable {S : Type} [AddCommGroup S]

open Finset in
def saved (y : d.Edge k → S) (f : d.Fiber k) : S :=
  (∑ i, y (d.stitch f (false, i))) -
  ∑ j ∈ univ.erase 0, y (d.stitch f (true, j))

open Finset in
lemma balanced_iff (y : d.Edge k → S) :
    d.Balanced y ↔ ∀ f, y (d.skip f) = d.saved y f := by
  apply forall_congr'
  intro f
  rw [saved, eq_sub_iff_add_eq, skip, add_sum_erase _ (fun j => y (d.stitch f (true, j))) (mem_univ _)]
  exact eq_comm

lemma saved_congr {y z : d.Edge k → S} (h : ∀ e, d.Keep e → y e = z e) :
    d.saved y = d.saved z := by
  funext f
  unfold saved
  exact congrArg₂ (· - ·)
    (Finset.sum_congr rfl (by intros; exact h _ (by simp [keep_stitch])))
    (Finset.sum_congr rfl (fun j hj => h _ (by simp [keep_stitch, (Finset.mem_erase.mp hj).1])))

lemma Balanced.eq {d : Dim} {y z : d.Edge k → S} (hy : d.Balanced y) (hz : d.Balanced z)
    (h : ∀ e, d.Keep e → y e = z e) : y = z := by
  funext e
  by_cases he : d.Keep e
  · exact h _ he
  obtain ⟨f, rfl⟩ := (d.not_keep e).mp he
  rw [(d.balanced_iff y).mp hy, (d.balanced_iff z).mp hz, d.saved_congr h]

def settle (y : d.Edge k → S) (e : d.Edge k) : S :=
  if h : d.Keep e then y e else d.saved y (((d.not_keep e).mp h).choose)

lemma settle_keep (y : d.Edge k → S) {e : d.Edge k} (he : d.Keep e) :
    d.settle y e = y e := by simp [settle, he]

lemma balanced_settle (y : d.Edge k → S) : d.Balanced (d.settle y) := by
  rw [d.balanced_iff]
  intro f
  have h := (d.not_keep (d.skip f)).mpr ⟨f, rfl⟩
  rw [d.saved_congr (fun _ => d.settle_keep y), settle, dite_eq_right h]
  rw [(d.stitch_inj.mp ((d.not_keep _).mp h).choose_spec).1.symm]

end Dim

/-! ## Forest of packets -/

variable [Request] [Design]

def dims : Dim where
  freq := Rung.freq
  order := Rung.order
  lanes := c 15
  big := by
    exact_mod_cast (show (40000 : ℝ) ≤ Rung.order by eprice [])
  lanes_pos := by
    exact_mod_cast (show (0 : ℝ) < c 15 by eprice [])

abbrev Part := dims.Part
abbrev Tag := dims.Tag
abbrev Leg := dims.Leg
abbrev Edge := dims.Edge

variable [Forecast] (m : Menu)

abbrev Date := Fin (Rung.steps m + 1)

abbrev Target := G.Hue m × (Σ p : G.Pool m, ↥(G.Head.vertexSet p))

abbrev points : ℕ := m.v 243

/-- Index along a grid sampling optical directions. -/
abbrev Pixel := Fin (points m + 1) × Fin (points m + 1)

inductive Job
  | cut (t : Target m)
  | star (d : Date m) (v : Pixel m)
  | loom (d : Date m)
  deriving Fintype

variable {m}

instance : DecidableEq (Job m) := Classical.decEq _
instance : Nonempty (Job m) := ⟨.loom 0⟩

def Job.kind : Job m → Kind
  | .cut .. => .cut
  | .star .. => .star
  | .loom .. => .loom

def Job.date : Job m → Date m
  | .cut .. => 0
  | .star d _ | .loom d => d

variable (m)

set_option genInjectivity false in
/-- Packet address within one tree. -/
inductive Route (j : Job m) : Kind → Date m → Type
  | nil : Route j j.kind j.date
  | step {k d} (prev : Route j k d) (leg : Leg k) (arm : Bool)
      (d' : Date m) (later : d < d') : Route j .pair d'

set_option genInjectivity false in
/-- A node (packet) of the forest. -/
structure Node where
  job : Job m
  kind : Kind
  date : Date m
  route : Route m job kind date

/-- Leg of a packet, qualified by address. -/
structure Ray where
  node : Node m
  leg : Leg node.kind

/-- Edge of a packet, qualified by address. -/
structure Ask where
  node : Node m
  edge : Edge node.kind

variable {m}

abbrev Node.root (j : Job m) : Node m :=
  ⟨j, j.kind, j.date, .nil⟩

abbrev Node.kid (r : Ray m) (arm : Bool) (d' : Date m) (later : r.node.date < d') :
    Node m :=
  ⟨r.node.job, .pair, d', .step r.node.route r.leg arm d' later⟩

def Node.prev? : Node m → Option (Ray m × Bool)
  | ⟨_, _, _, .nil⟩ => none
  | ⟨j, _, _, .step prev l a _ _⟩ => some (⟨⟨j, _, _, prev⟩, l⟩, a)

namespace Node

@[elab_as_elim]
def inductionOn {P : Node m → Sort*} (n : Node m)
    (root : ∀ j, P (Node.root j))
    (kid : ∀ (r : Ray m) (arm d h), P r.node → P (Node.kid r arm d h)) :
    P n :=
  (Route.rec (motive := fun k d s => P ⟨n.job, k, d, s⟩) (root _)
    (fun p l a d h => kid ⟨⟨_, _, _, p⟩, l⟩ a d h) n.route)

@[elab_as_elim]
theorem cases {P : Node m → Prop} (n : Node m)
    (root : ∀ j, P (Node.root j))
    (kid : ∀ (r : Ray m) (arm d h), P (Node.kid r arm d h)) :
    P n :=
  n.inductionOn root (fun r a d h _ => kid r a d h)

/- Use cases (resp. induction) with these recursors. -/

@[simp] lemma prev_root (j : Job m) : (root j).prev? = none := rfl
@[simp] lemma prev_kid (r : Ray m) (a d h) : (kid r a d h).prev? = some (r, a) := rfl

lemma birth (n : Node m) : n.job.date ≤ n.date := by
  induction n using Node.inductionOn with
  | root _ => exact le_rfl
  | kid r a d h ih => exact ih.trans h.le

lemma prior_lt {n : Node m} {p : Ray m × Bool} (h : n.prev? = some p) :
    p.1.node.date < n.date := by
  cases n using Node.cases with
  | root _ => cases h
  | kid _ _ _ hlt => cases h; exact hlt

instance : Nonempty (Node m) := ⟨root (.loom 0)⟩
instance : DecidableEq (Node m) := Classical.decEq _

lemma ext {n n' : Node m} (hj : n.job = n'.job) (hd : n.date = n'.date) (hp : n.prev? = n'.prev?) :
    n = n' := by
  cases n using Node.cases <;> cases n' using Node.cases <;> simp only [prev_root, prev_kid,
    reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hp
  · cases hj; rfl
  · rcases hp with ⟨rfl, rfl⟩; cases hd; rfl

@[no_expose]
instance : Fintype (Node m) := by
  have H (i : ℕ) : Finite {n : Node m // n.date.val < i} := by
    induction i with
    | zero => exact Finite.of_injective (fun _ => ()) (fun a => (a.property.not_ge (Nat.zero_le _)).elim)
    | succ i ih =>
      let A := (Σ n : {n : Node m // n.date.val < i}, Leg n.val.kind) × Bool
      let f (n : Node m) (h : n.date.val < i + 1) : Option A :=
        match he : n.prev? with
        | none => none
        | some p => some (⟨⟨_, lt_of_lt_of_le (prior_lt he) (Nat.lt_succ_iff.mp h)⟩, p.1.leg⟩, p.2)
      let g (y : A) : Ray m × Bool := (⟨y.1.1.1, y.1.2⟩, y.2)
      have sinv n h : (f n h).map g = n.prev? := by
        unfold f; split <;> rename_i he <;> exact he.symm
      apply Finite.of_injective (fun ⟨n, h⟩ => (n.job, n.date, f n h))
      rintro ⟨n, h⟩ ⟨n', h'⟩ he
      simp only [Prod.mk.injEq] at he
      exact Subtype.ext (ext he.1 he.2.1 (by rw [← sinv n h, ← sinv n' h', he.2.2]))

  haveI := H (Rung.steps m + 1)
  haveI : Finite (Node m) := Finite.of_surjective
    (Subtype.val (p := fun n => n.date.val < (Rung.steps m + 1))) (fun n => ⟨⟨n, n.date.isLt⟩, rfl⟩)
  exact Fintype.ofFinite _

abbrev ray (n : Node m) (i : Leg n.kind) : Ray m := ⟨n, i⟩
abbrev ask (n : Node m) (e : Edge n.kind) : Ask m := ⟨n, e⟩

end Node

namespace Ray

def equiv : (Σ n : Node m, Leg n.kind) ≃ Ray m where
  toFun p := ⟨p.1, p.2⟩
  invFun r := ⟨r.node, r.leg⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Nonempty (Ray m) := ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩
instance : DecidableEq (Ray m) := Classical.decEq _

@[no_expose]
instance : Fintype (Ray m) := Fintype.ofEquiv _ equiv

lemma sum_node {A : Type} [AddCommMonoid A] (F : Ray m → A) :
    ∑ r, F r = ∑ n : Node m, ∑ i, F ⟨n, i⟩ := by
  rw [← equiv.sum_comp F, Fintype.sum_sigma]
  rfl

end Ray

namespace Ask

def equiv : (Σ n : Node m, Edge n.kind) ≃ Ask m where
  toFun p := ⟨p.1, p.2⟩
  invFun r := ⟨r.node, r.edge⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Nonempty (Ask m) := ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩
instance : DecidableEq (Ask m) := Classical.decEq _

@[no_expose]
instance : Fintype (Ask m) := Fintype.ofEquiv _ equiv

lemma sum_node {A : Type} [AddCommMonoid A] (F : Ask m → A) :
    ∑ r, F r = ∑ n : Node m, ∑ i, F ⟨n, i⟩ := by
  rw [← equiv.sum_comp F, Fintype.sum_sigma]
  rfl

end Ask

/-! ## Digits -/

inductive Dot
  | head
  | cash
  | knot
  | tick
  | echo
  | foil (t : Tag)
  deriving Fintype, DecidableEq

variable (m)

/-- A digit index is dated; each ray actually uses a subset of them. -/
abbrev Index := Date m × Dot

/-- Digit vector. -/
abbrev Chit (R : Type) := Index m → R

abbrev Slate (R : Type) := Ray m → Chit m R

abbrev Tally (R : Type) := Ask m → Chit m R

/-- The E hard key space, with a second block for lane identification. -/
abbrev Code (R : Type) := Slate m R × Slate m R

variable {m}

/-- The tag assigned to this digit when it is read in a packet on day `d`. -/
def tagAt (d : Date m) : Index m → Option Tag
  | (d', .foil t) => if d' = d then some t else none
  | _ => none

def Ray.part (r : Ray m) : Part := dims.part r.leg

def held (p : Part) : Option Tag → Prop
  | none => True
  | some t => dims.sees p t

instance : DecidableRel held := by
  intro p t
  cases t <;> unfold held <;> infer_instance

def Node.Live (n : Node m) (i : Index m) : Prop := i.1 ≤ n.date

instance : DecidableRel (Node.Live (m := m)) := fun _ _ => inferInstanceAs (Decidable (_ ≤ _))

def Ray.Sees (r : Ray m) (i : Index m) : Prop :=
  r.node.Live i ∧ held r.part (tagAt r.node.date i)

instance : DecidableRel (Ray.Sees (m := m)) := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

lemma tagAt_ne {d : Date m} {i : Index m} (h : i.1 ≠ d) : tagAt d i = none := by
  rcases i with ⟨_, _|_|_|_|_|_⟩ <;> first | rfl | exact ite_eq_right h

lemma tagAt_foil (d : Date m) (t : Tag) : tagAt d (d, .foil t) = some t := by simp [tagAt]

lemma tagAt_some {d : Date m} {i : Index m} {t : Tag} :
    tagAt d i = some t ↔ i = (d, .foil t) := by
  rcases i with ⟨_, _|_|_|_|_|_⟩ <;> simp [tagAt]

lemma Ray.sees_earlier {i : Index m} {r : Ray m} (hi : i.1 < r.node.date) :
    r.Sees i := ⟨hi.le, by rw [tagAt_ne hi.ne]; trivial⟩

lemma Ray.sees_foil (r : Ray m) (t : Tag) :
    r.Sees (r.node.date, .foil t) ↔ dims.sees r.part t := by
  simp [Sees, tagAt_foil, Node.Live, held]

section
variable {R : Type} [AddCommMonoid R]

def Node.Dated (n : Node m) (x : Chit m R) : Prop :=
  ∀ i, ¬ n.Live i → x i = 0

def Node.dateCap (n : Node m) (x : Chit m R) : Chit m R :=
  fun i => if n.Live i then x i else 0

def Ray.Visible (r : Ray m) (x : Chit m R) : Prop :=
  ∀ i, ¬ r.Sees i → x i = 0

def Ray.cap (r : Ray m) : Chit m R →+ Chit m R where
  toFun x i := if r.Sees i then x i else 0
  map_zero' := by ext; simp
  map_add' := by intros; funext i; by_cases h : r.Sees i <;> simp [h]

lemma Node.dated (n : Node m) (x : Chit m R) : n.Dated (n.dateCap x) :=
  fun _ h => ite_eq_right h

lemma Node.Dated.eq {n : Node m} {x : Chit m R} (h : n.Dated x) : n.dateCap x = x := by
  funext i
  by_cases hi : n.Live i
  · exact ite_eq_left hi
  · simp [dateCap, h i hi]

namespace Ray

lemma cap_at (r : Ray m) (x : Chit m R) (i : Index m) :
    r.cap x i = if r.Sees i then x i else 0 := rfl

lemma cap_smul {S : Type} [SMulZeroClass S R] (r : Ray m) (a : S) (x : Chit m R) :
    r.cap (a • x) = a • r.cap x := by
  funext i
  by_cases h : r.Sees i <;> simp [cap_at, h]

lemma visible (r : Ray m) (x : Chit m R) : r.Visible (r.cap x) :=
  fun _ h => ite_eq_right h

lemma cap_dateCap (r : Ray m) (x : Chit m R) : r.cap (r.node.dateCap x) = r.cap x := by
  funext i
  rw [cap_at, cap_at]
  split
  · rename_i h; exact ite_eq_left h.1
  · rfl

variable {r : Ray m} {x : Chit m R}

lemma Visible.eq (h : r.Visible x) : r.cap x = x := by
  funext i
  rw [cap_at]
  split
  · rfl
  · exact (h _ ‹_›).symm

lemma Visible.dated (h : r.Visible x) : r.node.Dated x := fun i hi => h i (fun v => hi v.1)

end Ray

/-! ## Edge payments -/

def Slate.Visible (y : Slate m R) : Prop := ∀ r : Ray m, r.Visible (y r)

def Ray.put (r : Ray m) : Chit m R →+ Slate m R :=
  (AddMonoidHom.single _ r).comp r.cap

def Ask.hit (a : Ask m) (p : Part) := a.node.ray (dims.hit a.edge p)

def Ask.copy? (a : Ask m) : Option (Ray m) :=
  if dims.Feature a.edge then a.node.prev?.map Prod.fst else none

lemma Ray.put_apply (r : Ray m) (x : Chit m R) (s : Ray m) :
    r.put x s = if s = r then r.cap x else 0 := Pi.single_apply ..

lemma Ray.visible_put (r : Ray m) (x : Chit m R) : Slate.Visible (r.put x) := by
  intro s; rw [put_apply]
  split
  · subst s; exact visible r x
  · intro i _; rfl

lemma Ray.put_smul {S : Type} [SMulZeroClass S R] (r : Ray m) (a : S) (x : Chit m R) :
    r.put (a • x) = a • r.put x := by
  funext s
  simp only [Pi.smul_apply, put_apply, cap_smul]
  split
  · rfl
  · exact (smul_zero _).symm

lemma Slate.Visible.expand {y : Slate m R} (h : y.Visible) :
    ∑ r : Ray m, r.put (y r) = y := by
  funext s
  simp [Finset.sum_apply, Ray.put_apply, (h s).eq]

lemma Slate.Visible.sum {ι : Type} (v : ι → Slate m R) (s : Finset ι)
    (h : ∀ i ∈ s, (v i).Visible) : Slate.Visible (∑ i ∈ s, v i) := by
  intro r j hj; rw [Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi r j hj

end

section
variable {R : Type} [AddCommGroup R]

lemma Slate.Visible.sub {x y : Slate m R} (h : x.Visible) (h' : y.Visible) : Slate.Visible (x - y) :=
  fun r i hi => sub_eq_zero.mpr ((h r i hi).trans (h' r i hi).symm)

def Ask.carry (a : Ask m) : Chit m R →+ Slate m R :=
  a.copy?.elim 0 (fun s => s.put)

/-- The relation on the leg generators coming from one payment. -/
def Ask.invoice (a : Ask m) : Chit m R →+ Slate m R where
  toFun x := (∑ p, (a.hit p).put x) - a.carry x
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib]; abel

lemma Ask.invoice_eq (a : Ask m) (x : Chit m R) :
    a.invoice x = (∑ p, (a.hit p).put x) - a.carry x := rfl

lemma Ask.visible (a : Ask m) (x : Chit m R) : Slate.Visible (a.invoice x) := by
  rw [invoice_eq]
  refine Slate.Visible.sub (Slate.Visible.sum _ _ (fun _ _ => Ray.visible_put _ _)) ?_
  unfold carry
  cases a.copy? with
  | none => intro r i _; rfl
  | some s => exact s.visible_put x

def pay : Tally m R →+ Slate m R where
  toFun y := ∑ a : Ask m, a.invoice (y a)
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib]

lemma pay_eq (y : Tally m R) : pay y = ∑ a : Ask m, a.invoice (y a) := rfl

lemma visible_pay (y : Tally m R) : Slate.Visible (pay y) :=
  Slate.Visible.sum _ _ fun a _ => a.visible _

lemma pay_single (a : Ask m) (x : Chit m R) : pay (Pi.single a x) = a.invoice x := by
  simp [pay_eq, Pi.single_apply, apply_ite]

/-- Edges kept in the reduced bill payments. -/
def Tally.Reduced (z : Tally m R) : Prop :=
  ∀ a, a.node.Dated (z a) ∧ (¬ dims.Keep a.edge → z a = 0)

end

/-! ## Numbering the extra clocks -/

abbrev Bit (m : Menu) := Bool × Ray m × Index m

class Socket [E.Size] where
  addr (m : Menu) : Fin (E.Size.bits m) ≃ Bit m

@[instance_reducible]
def makeSize : E.Size := ⟨fun m => Fintype.card (Bit m)⟩

@[instance_reducible]
def makeSocket : @Socket _ _ _ makeSize :=
  letI := makeSize
  ⟨fun _ => (Fintype.equivFin _).symm⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.E.Place.makeSize SmoothBranching.ADS.Ext.D.E.Place.makeSocket

variable {R : Type}

def Code.bit (x : Code m R) : Bit m → R
  | (false, r, i) => x.1 r i
  | (true, r, i) => x.2 r i

variable [E.Size] [Socket]

def Code.pack : Code m R ≃ (Fin (E.Size.bits m) → R) where
  toFun x := fun i => x.bit (Socket.addr m i)
  invFun f :=
    (fun r i => f ((Socket.addr m).symm (false, r, i)),
     fun r i => f ((Socket.addr m).symm (true, r, i)))
  left_inv x := by
    ext <;> simp
    all_goals rfl
  right_inv f := by
    funext i
    obtain ⟨⟨_ | _, _, _⟩, rfl⟩ := (Socket.addr m).symm.surjective i <;> simp [bit]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
