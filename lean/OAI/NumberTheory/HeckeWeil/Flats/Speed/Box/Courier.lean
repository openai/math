module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Sparse

/-!
# Masked bit transport

Per slot, pack live bits into chunks. Calls required:
live bit mass / hop plus an additive constant. We specialize
to our link families.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

namespace Data
open Mail

variable {c : Scale} (g : Data c) (f : Focus c)

@[oom_inline] abbrev Bit := g.Track × Fin (spool f)

@[oom_inline] abbrev Packet := (g.Bit f → Prop) × (g.Bit f → Bool)

@[oom_inline] abbrev Bundle := Slot f → g.Packet f

def Agree (x y : g.Packet f) : Prop := ∀ i, x.1 i → x.2 i = y.2 i

@[wire_rule] def masked (x : g.Packet f) (i) := if x.1 i then x.2 i else false

@[wire_rule] def activeBundle (X : g.Bundle f) (p : Address f) :=
  active (pop (X p.2).1) f.w p.1

variable [PairAPI]

/-- Each side compacts the mask into a prefix; chunk the result.
Batch index before packing addresses: chunk's position within slot. -/
def chunks (x : g.Packet f) : Batch c → Bits f.w :=
  let packed := pack x.1 (fun i => g.masked f x i)
  fun j b =>
    if h : (finProdFinEquiv (j, b)).val < Nat.card (g.Bit f) then
      packed ⟨_, h⟩
    else false

@[wire_rule] lemma chunks_gates :
    Gates (g.chunks f) (f.w * c.S ^ ⌜10000⌝) := by
  unfold chunks; wire; oom

lemma chunks_off (x : g.Packet f) (j : Batch c) (h : ¬ active (pop x.1) f.w j) :
    g.chunks f x j = fun _ => false := by
  funext b
  simp only [chunks, pack]
  split
  · rw [masked, ite_eq_right]
    rw [compact_symm x.1]
    exact fun lt => h (lt_of_le_of_lt (Nat.le_add_left ..) lt)
  · rfl

lemma chunks_eq (x y : g.Packet f) (h : x.1 = y.1) :
    (∀ j, g.chunks f x j = g.chunks f y j) ↔ g.Agree f x y := by
  rcases x with ⟨m, a⟩
  rcases y with ⟨m', b⟩
  dsimp at h; subst m'
  constructor
  · intro e i p
    let q := compact m i
    have le : Nat.card (g.Bit f) ≤ count c * f.w := by oom
    obtain ⟨⟨j, w⟩, lin⟩ := finProdFinEquiv.surjective (q.castLE le)
    have eq := congrFun (e j) w
    simp only [chunks, lin, Fin.val_castLE, dite_eq_left q.isLt, Fin.eta, pack] at eq
    change m i at p
    simpa [masked, q, p] using eq
  · intro e
    have : g.masked f (m, a) = g.masked f (m, b) := by
      funext i
      simp only [masked]
      split
      · exact e _ ‹_›
      · rfl
    simp [chunks, this]

@[wire_rule] def words (X : g.Bundle f) (p : Address f) := g.chunks f (X p.2) p.1

def courier (tag : Slot f → Slot f) (S R : g.Bundle f) (a : Map f) :=
  sparse f (g.activeBundle f S) tag (g.words f S) (g.words f R) a

@[wire_rule] lemma courier_gates :
    Gates (fun p : _ × _ × _ × _ => g.courier f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (f.hop * c.S ^ ⌜50000⌝) := by
  unfold courier
  wire
  oom

omit [PairAPI] in
lemma pop_bundle (S : g.Bundle f) :
    f.w * pop (g.activeBundle f S) ≤ (∑ i, pop (S i).1) + f.hop := by
  rw [pop_eq, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ i, (pop (S i).1 + f.w) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [activeBundle, pop_eq] using pop_active (count c) (pop (S i).1) f.w
    _ = _ := by simp [Focus.hop, Slot, Finset.sum_add_distrib]

lemma uses_courier (tag) (S R : g.Bundle f) (a) :
    f.hop * uses (g.courier f tag S R a) ≤ 3 * f.hop + ∑ i, pop (S i).1 := by
  have sp := uses_sparse f (g.activeBundle f S) tag (g.words f S) (g.words f R) a
  have pop := g.pop_bundle f S
  unfold courier Focus.hop at *
  linear_combination f.w * sp + pop

variable (tag : Perm f) (S R : g.Bundle f)

def guide : Map f := destination f (g.activeBundle f S) tag

/-- Transport agrees on live bits; packing-address witness is forced.
Masks agree by assumption; tag maps receiving slot to sending slot. -/
lemma pass_courier (masks : ∀ i, (S (tag i)).1 = (R i).1) (a) :
    Pass (g.courier f tag S R a) ↔
      a = g.guide f tag S ∧ ∀ i, g.Agree f (S (tag i)) (R i) := by
  rw [courier, pass_sparse]
  · apply and_congr Iff.rfl
    rw [Prod.forall, forall_comm]
    apply forall_congr'
    intro i
    exact g.chunks_eq f _ _ (masks i)
  · rintro ⟨j, i⟩ h
    change g.chunks f (S (tag i)) j = g.chunks f (R i) j
    rw [g.chunks_off f (S (tag i)) j h, g.chunks_off]
    rw [← masks]
    exact h

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
