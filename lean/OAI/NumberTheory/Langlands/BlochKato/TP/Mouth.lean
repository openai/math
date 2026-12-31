module

import Mathlib.Tactic.Abel

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Pop
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Push

/-!
# Catalyst generators from the mouth slot

A PP recurrence rewrites the broad generator, after taking the chip residue,
as a sum of pencil generators. We do all this before the final row projection
(since axes/chips may vary there).
-/

@[expose] public section

noncomputable section

/-!
## Operators and pushforward

A singleton-slot operator extending to twice the thickness commutes with PP pushforward.
On cohomology. Includes change of source fabric.

Method: `Studio.Fabric.Push`.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G : Fabric R D} {a b d e f g r s : D}

/-- Operator extends to twice its cut. -/
def Op.Padded (w : F.Op G {b} r) : Prop :=
  ∃ v, ∃ h : G.Covers {b+b} {b}, Op.restrict v h = w

lemma Op.Padded.mk {w : F.Op G {b} r} {c : D} (hc : c = b + b)
    {v : F.Op G {c} r} {h : G.Covers {c} {b}} (eq : v.restrict h = w) :
    w.Padded := by
  subst c
  exact ⟨_,_,eq⟩

namespace Div
variable {K L M : Set D}
variable (p : F.Div K L M a b) (q : G.Div K L M a b)

lemma every_H (w : F.Op G ∅ 0) (de : d + (b - a) ≤ e)
    (i : ℤ) (x : (F.slot L d).H i) :
    (q.map de).H i ((w.every L d).H i x) = (w.every M e).H i ((p.map de).H i x) := by
  apply square_H
  have h := p.op_base q (w.cut (Set.empty_subset K)) de de (add_zero d).le (add_zero e).le
  rw [Op.cut_cut, Op.cut_cut] at h
  exact h

include q in
lemma coversL : G.Covers {b} L := .singleton q.guard

include q in
lemma inM : {b} ⊆ M := Set.singleton_subset_iff.mpr q.pb.mem

lemma padded_H {w : F.Op G {b} r} (pad : w.Padded)
    (de : d+(b-a) ≤ e) (fg : f+(b-a) ≤ g) (df : d+r ≤ f) (eg : e+r ≤ g)
    (i : ℤ) (x : (F.slot L d).H i) :
    (q.map fg).H i (((w.restrict q.coversL).map df).H i x) =
      ((w.cut q.inM).map eg).H i ((p.map de).H i x) := by
  obtain ⟨v,h,rfl⟩ := pad
  unfold Op.cut
  rw [Op.restrict_restrict, Op.restrict_restrict]
  apply square_H
  have s : {b+b} ⊆ insert (b+b) K := Set.singleton_subset_iff.mpr (Set.mem_insert ..)
  simpa only [Op.restrict_restrict] using
    p.op q (v.restrict (G.covers_subset s)) de fg df eg

lemma padded_delta {w : F.Op G {b} r} (pad : w.Padded)
    (de : d+(b-a) ≤ e) {t : D} (dt : d+r ≤ t+a) (et : e+r ≤ t+b)
    {i j : ℤ} (ij : i+1 = j) (x : (F.slot L d).H i) :
    G.delta K L t (t+a) i j (((w.restrict q.coversL).map dt).H i x) =
      G.delta K M t (t+b) i j (((w.cut q.inM).map et).H i ((p.map de).H i x)) := by
  have h : (t+a)+(b-a) ≤ t+b := le_of_eq (by abel)
  rw [← p.padded_H q pad de h dt et]
  exact (q.delta_push ij _).symm

lemma cast_price (t a b : D) (rs : r ≤ s) :
    t - s + a + (b-a) ≤ t - r + b := by
  rw [show t-s+a+(b-a) = t-s+b by abel]
  exact add_le_add_left (sub_le_sub_left rs t) _

/-- Through change of coefficients and increase of budget.
This presents back in terms of the operator `w` with its nominal fee;
`s` the larger common fee budget. -/
lemma cast {w : G.Op G {b} r} (pad : w.Padded) (rs : r ≤ s)
    (v : F.Op G ∅ 0) {t : D}
    {i j : ℤ} (ij : i+1 = j) (x : (F.slot L (t-s+a)).H i) :
    G.delta K L t (t+a) i j
      ((((w.restrict q.coversL).pay rs).map (Op.bill t a s)).H i
        ((v.every L _).H i x)) =
    G.delta K M t (t+b) i j (((w.cut q.inM).map (Op.bill t b r)).H i
      ((v.every M _).H i ((p.map (cast_price t a b rs)).H i x))) := by
  rw [← p.every_H q, Op.pay_map]
  exact q.padded_delta q pad _ _ _ ij _

end Div
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

/-!
## Scalar PP recurrence return
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Studio Studio.Fabric DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G : Fabric R D} {a r s : D} {K L : Set D}
variable {κ : Type} [Fintype κ]
variable {M : κ → Set D}

/-- A pair of coefficients for the recurrence, lifting through change of fiber. -/
def Tether (v : F.Op G ∅ 0) (z : F.Op F ∅ 0) (z' : G.Op G ∅ 0) : Prop :=
  ∀ K d i x, (v.every K d).H i ((z.every K d).H i x) =
    (z'.every K d).H i ((v.every K d).H i x)

private lemma sum_H {X Y : DC R} (f : κ → (X ⟶d Y)) (i : ℤ) (x) :
    (∑ k, f k).H i x = ∑ k, (f k).H i x := by
  let h : (X ⟶d Y) →+ (X.H i →ₗ[R] Y.H i) :=
    ⟨⟨fun g => g.H i, Hom.zero_H i⟩, fun _ _ => Hom.add_H ..⟩
  change (h _ : X.H i →ₗ[R] Y.H i) x = _
  rw [map_sum, LinearMap.sum_apply]
  rfl

variable {z : F.Op F ∅ 0} {z' : G.Op G ∅ 0} {v : F.Op G ∅ 0}
variable {y : κ → F.Op F ∅ 0} {y' : κ → G.Op G ∅ 0}

lemma tethered {o : G.Op G L s} {w : κ → G.Op G L s}
    (hz : Tether v z z') (hy : ∀ k, Tether v (y k) (y' k))
    (eqn : o.comp (z'.cut (Set.empty_subset L)) =
      ∑ k, (w k).comp ((y' k).cut (Set.empty_subset L)))
    {d e : D} (h : d + s ≤ e) (i : ℤ) (x) :
    (o.map h).H i ((v.every L d).H i ((z.every L d).H i x)) =
      ∑ k, ((w k).map h).H i ((v.every L d).H i (((y k).every L d).H i x)) := by
  have h' : d + (0+s) ≤ e := by simpa using h
  have insert
      {o : G.Op G L s} {z : F.Op F ∅ 0} {z' : G.Op G ∅ 0}
      (hz : Tether v z z') :
      (o.map h).H i ((v.every L d).H i ((z.every L d).H i x)) =
        ((o.comp (z'.cut (Set.empty_subset L))).map h').H i ((v.every L d).H i x) := by
    rw [hz, o.comp_map _ (add_zero d).le h, Hom.comp_H]
    rfl
  rw [insert hz, eqn, Op.sum_map, sum_H]
  exact Finset.sum_congr rfl fun k _ => (insert (hy k)).symm

/-- Coefficient then PP push. -/
def payout {C : Set D} {b : D}
    (p : F.Div K L C a b) (rs : r ≤ s) (y : F.Op F ∅ 0) (t : D) (i : ℤ) :=
  LinearMap.comp ((p.map (Fabric.Div.cast_price t a b rs)).H i)
    ((y.every L _).H i)

open Fabric.Div

/-- PP recurrence return. -/
lemma tether_cast {b : κ → D} {o : G.Op G L s} {w : ∀ k, G.Op G {b k} r}
    (p : ∀ k, F.Div K L (M k) a (b k)) (q : ∀ k, G.Div K L (M k) a (b k))
    (rs : r ≤ s)
    (hz : Tether v z z') (hy : ∀ k, Tether v (y k) (y' k))
    (pad : ∀ k, (w k).Padded)
    (eqn : o.comp (z'.cut (Set.empty_subset L)) =
      ∑ k, (((w k).restrict (q k).coversL).pay rs).comp
        ((y' k).cut (Set.empty_subset L)))
    (t : D) {i j : ℤ} (ij : i+1 = j) (x) :
    G.delta K L t (t+a) i j
      ((o.map (Op.bill t a s)).H i
        ((v.every L _).H i ((z.every L _).H i x))) =
    ∑ k, G.delta K (M k) t (t+b k) i j
      ((((w k).cut (q k).inM).map (Op.bill t (b k) r)).H i
        ((v.every (M k) _).H i (payout (p k) rs (y k) t i x))) := by
  rw [tethered hz hy eqn, map_sum]
  exact Finset.sum_congr rfl fun k _ => (p k).cast (q k) (pad k) rs v ij _

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen

/-! ## Through a pair of residues -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Studio Studio.Fabric DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G : Fabric R D} {a b r s : D} {K : Set D}

structure Cross (F : Fabric R D) (K : Set D) (a b : D) : Prop where
  left : F.Monic K a
  right : F.Monic K b
  west : F.Monic (insert b K) a
  east : F.Monic (insert a K) b

abbrev mouth (F : Fabric R D) (K : Set D) (a b t s : D) :=
  F.delta (insert b K) (insert b (insert a K)) (t-s+b) (t+a-s+b) 0 1

lemma Cross.row (h : Cross F K a b) (t s) :
    F.Row (insert b K) (insert b (insert a K)) (t-s+b) (t+a-s+b) := by
  rw [Set.insert_comm b a]
  exact h.west.pierce.row (by abel)

variable {κ : Type} [Fintype κ]
variable {v : F.Op G ∅ 0}

lemma pop_mouth (cf : Cross F K a b) (cg : Cross G K a b)
    (o : G.Op G {b} s) (v : F.Op G ∅ 0) (t) (x) :
    o.pop K t 2 ((v.every _ _).H (2-1) (mouth F K a b t s x)) =
      -(G.delta K (insert a K) t (t+a) 1 2
        (o.pop (insert a K) (t+a) 1 ((v.every _ _).H (1-1) x))) := by
  have sq : (v.every _ _).H (2-1) (mouth F K a b t s x) =
      mouth G K a b t s ((v.every _ _).H (1-1) x) :=
    v.every_delta (cf.row t s) (cg.row t s) (show (0:ℤ)+1=1 from rfl) x
  rw [sq, o.pop_delta rfl cg.right cg.east cg.left.pierce cg.west cg.west
    (show (1:ℤ)+1=2 from rfl)]
  exact (neg_neg _).symm

variable {c : κ → D}

/-- Extension of a crossing to a family of crossings covering it at a. -/
structure Passage (F : Fabric R D) (K : Set D) (a b : D) {κ : Type} (c : κ → D) :
    Prop where
  first : Cross F K a b
  next : ∀ i, Cross F K a (c i)
  guard : ∀ i, F.Guard (insert b (insert a K)) (c i)

omit [Fintype κ] in
lemma Passage.divide (p : Passage F K a b c) (i : κ) :
    F.Div (insert a K) (insert b (insert a K)) (insert (c i) (insert a K)) b (c i) :=
  ⟨p.first.east.pierce, (p.next i).east.pierce, p.guard i⟩

abbrev feed (p : Passage F K a b c) (rs : r ≤ s) (y : κ → F.Op F ∅ 0) (t : D) (i : κ)
    (x : (F.slot (insert b (insert a K)) (t+a-s+b)).H 0) :=
  mouth F K a (c i) t r (payout (p.divide i) rs (y i) (t+a) 0 x)

abbrev sample (z : F.Op F ∅ 0) (K : Set D) (a b t s : D)
    (x : (F.slot (insert b (insert a K)) (t+a-s+b)).H 0) :=
  mouth F K a b t s ((z.every _ _).H 0 x)

variable {z : F.Op F ∅ 0} {z' : G.Op G ∅ 0}
variable {y : κ → F.Op F ∅ 0} {y' : κ → G.Op G ∅ 0}

def Refills (q : Passage G K a b c) (rs : r ≤ s)
    (z : G.Op G ∅ 0) (y : κ → G.Op G ∅ 0)
    (o : G.Op G {b} s) (w : ∀ i, G.Op G {c i} r) : Prop :=
  (o.cut (Op.layer b (insert a K))).comp (z.cut (Set.empty_subset _)) =
    ∑ i, (((w i).restrict (q.divide i).coversL).pay rs).comp
      ((y i).cut (Set.empty_subset _))

lemma pop_sample {o : G.Op G {b} s} {w : ∀ i, G.Op G {c i} r}
    (p : Passage F K a b c) (q : Passage G K a b c)
    (rs : r ≤ s) (hz : Tether v z z') (hy : ∀ i, Tether v (y i) (y' i))
    (pad : ∀ i, (w i).Padded) (eqn : Refills q rs z' y' o w)
    (t) (x) :
    o.pop K t 2 ((v.every _ _).H (2-1) (sample z K a b t s x)) =
      ∑ i, (w i).pop K t 2 ((v.every _ _).H (2-1) (feed p rs y t i x)) := by
  have eq : o.pop (insert a K) (t+a) 1 ((v.every _ _).H (1-1) ((z.every _ _).H 0 x)) =
      ∑ i, (w i).pop (insert a K) (t+a) 1 ((v.every _ _).H (1-1)
        (payout (p.divide i) rs (y i) (t+a) 0 x)) :=
    tether_cast p.divide q.divide rs hz hy pad eqn _ (show (0:ℤ)+1=1 from rfl) x

  unfold sample
  rw [pop_mouth p.first q.first, eq, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold feed
  exact (pop_mouth (p.next i) (q.next i) _ _ _ _).symm

lemma mpop_sample {ι J : Type} [Fintype ι]
    {o : Matrix J ι (G.Op G {b} s)}
    {w : ∀ i, Matrix J ι (G.Op G {c i} r)}
    (p : Passage F K a b c) (q : Passage G K a b c)
    (rs : r ≤ s) (hz : Tether v z z') (hy : ∀ i, Tether v (y i) (y' i))
    (pad : ∀ i j l, (w i j l).Padded)
    (eqn : ∀ j l, Refills q rs z' y' (o j l) (fun i => w i j l))
    (t) (x : ι → _) :
    Op.mpop o K t 2 (fun l => (v.every _ _).H (2-1) (sample z K a b t s (x l))) =
      ∑ i, Op.mpop (w i) K t 2 (fun l => (v.every _ _).H (2-1) (feed p rs y t i (x l))) := by
  funext j
  simp only [Finset.sum_apply, Op.mpop_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ =>
    pop_sample p q rs hz hy (fun i => pad i j l) (eqn j l) t (x l)

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
