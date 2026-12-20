module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Ticket
public import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Stamp
public import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Landing

/-!
# Flight trimming for tickets

Use an unbounded `AirTicket` for each arithmetic ticket. This file
replaces the trim-limit mixed contraction cost by the device price
of the corresponding (unbounded) mixed contraction.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.RankCircuits ScoreSector OAI.NumberTheory.HeckeWeil.T Filter Topology
open scoped Classical

namespace OAI.NumberTheory.BSD.RADCOM

namespace Flight

variable {S S' K R : Type}

/-- Expose row at a site as a record. -/
abbrev expose (x : Flight S (R → K)) [Finite R] (o : S) : Flight S K :=
  (atom o (fun _ => 0) (id : R → R)).join x (fun r u => u r)

lemma push_expose (f : S → S') (d : ℝ) (x : Flight S (R → K)) [Finite R] (o : S) :
    (x.expose o).push f d = (x.push f d).expose (f o) := by
  simp only [expose, push_join, push_atom, mul_zero]

variable [Field K] {C : Tariff K}

lemma quote_expose (P : Price Site C) (dir : Plane) (H : ℝ)
    (x : Flight Plane (R → K)) [Finite R] (k : ℕ) :
    ((x.move (· - H • dir)).expose 0).quote P k = (x.gene k).exposed P dir H := by
  exact congrArg (fun w => P.score (((OAI.NumberTheory.ExtendedRiemannHypothesis.View.atom 0 R).prod
    ((x.gene k).view.map (· - H • dir))).map (cloud 1)) w (x.gene k).tensor)
    (funext fun _ => zero_add _)

variable {P : Price Site C} {f : Plane → S} {d : ℝ}
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} {Q : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v}

abbrev air (f : Plane → S) (d : ℝ) (Q : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v) (x : Flight Plane K) : EReal :=
  (x.push f d).device.price Q

lemma Lands.real (h : Lands P f d Q) (x : Flight Plane K)
    (hx : air f d Q x ≠ ⊤ ∧ air f d Q x ≠ ⊥) :
    Tendsto (fun k => (x.quote P k).unbotD 0 * d) atTop (𝓝 (air f d Q x).toReal) := by
  refine ((EReal.tendsto_toReal hx.1 hx.2).comp (h x)).congr fun k => ?_
  rw [Function.comp_apply, EReal.toReal_mul, EReal.toReal_coe]
  cases x.quote P k <;> rfl

end Flight

namespace Stamp

variable {τ K : Type} {D : Decor τ} {I : Type 1}

/-- Ticket in the air (single thermal index). -/
structure AirTicket (D : Decor τ) (K : Type) where
  L : Layout τ
  R : Type
  [fin : Fintype R]
  [ne : Nonempty R]
  H : ℝ
  x : Flight Plane (R → K)
  y : Flight Plane (R × D.Let L → K)

attribute [instance] AirTicket.fin AirTicket.ne

namespace AirTicket

abbrev left (t : AirTicket D K) : Flight Plane (t.R → K) :=
  t.x.move (· - t.H • D.dir)

/-- Base Flight. -/
abbrev base (t : AirTicket D K) : Flight Plane K :=
  t.left.expose 0

abbrev layout (m : List (AirTicket D K)) := Layout.fold AirTicket.L m

variable [Field K]

abbrev card (t : AirTicket D K) : D.Air Plane K t.L :=
  t.left.fuse t.y

abbrev board (m : List (AirTicket D K)) : D.Air Plane K (layout m) :=
  D.airList 0 L card m

/-- Mixed contraction. -/
abbrev blend (a : ℝ) (m : List (AirTicket D K)) : Flight Plane K :=
  D.airOpen D.site (D.airMark a (board m))

structure Models (i : I) (k : ℕ) (t : AirTicket D K) (u : Ticket D K I) : Prop where
  card : (⟨t.L, t.card.gene k⟩ : Sigma (Card K D)) = ⟨u.L, u.card i⟩
  base {C : Tariff K} (P : Price Site C) :
    (t.base.quote P k).unbotD 0 = u.base i P

lemma models_mk (i : I) (k : ℕ) {l : Layout τ} {r : Rows I} {h : ℝ}
    {x : Flight Plane (r i → K)} {y : Flight Plane (r i × D.Let l → K)}
    {x' : ∀ j, Gen K (r j)} {y' : ∀ j, Gen K (r j × D.Let l)}
    (hx : x.gene k = x' i) (hy : y.gene k = y' i) :
    Models i k ⟨l, r i, h, x, y⟩ ⟨l, r, h, x', y'⟩ where
  card := congrArg (Sigma.mk l) (congr (congrArg (Gen.contract D.dir h) hx) hy)
  base P := congrArg (WithBot.unbotD 0)
    ((Flight.quote_expose P D.dir h x k).trans (congrArg (Gen.exposed P D.dir h) hx))

variable (a : ℝ) {m : List (AirTicket D K)} {l : List (Ticket D K I)} {i : I} {k : ℕ}

lemma card_list (h : List.Forall₂ (Models i k) m l) :
    (⟨layout m, (board m).gene k⟩ : Sigma (Card K D)) =
      ⟨Ticket.layout l, D.prodList Ticket.L (fun t => t.card i) l⟩ := by
  induction h with
  | nil => rfl
  | cons hm _ ih =>
    let f : Sigma (Card K D) → Sigma (Card K D) → Sigma (Card K D) :=
      fun x y => ⟨_, D.prod x.2 y.2⟩
    exact congr (congrArg f hm.card) ih

lemma quote_blend {C : Tariff K} (P : Price Site C)
    (h : List.Forall₂ (Models i k) m l) :
    (blend a m).quote P k = D.quote P (Ticket.marked a l i) := by
  rw [blend, Decor.quote_airOpen, Decor.gene_airMark]
  exact congrArg (fun p : Sigma (Card K D) => D.quote P (D.mark a p.2)) (card_list h)

lemma sum_base {C : Tariff K} (P : Price Site C) (d : ℝ)
    (h : List.Forall₂ (Models i k) m l) :
    (m.map fun t => (t.base.quote P k).unbotD 0 * d).sum = (l.map fun t => t.base i P).sum * d := by
  induction h with
  | nil => simp
  | cons hm _ ih => simp only [List.map_cons, List.sum_cons, add_mul, hm.base, ih]

variable {C : Tariff K} {P : Price Site C}
  {S : Type} {f : Plane → S} {d : ℝ} {W : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} {Q : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v}

open Flight

lemma tendsto_sum (hp : Lands P f d Q)
    (hb : ∀ t ∈ m, air f d Q t.base ≠ ⊤ ∧ air f d Q t.base ≠ ⊥) :
    Tendsto (fun k => (m.map fun t => (t.base.quote P k).unbotD 0 * d).sum) atTop
      (𝓝 (m.map fun t => (air f d Q t.base).toReal).sum) := by
  induction m with
  | nil => exact tendsto_const_nhds
  | cons t m ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hp.real _ (hb _ (.head ..))).add (ih fun _ ht => hb _ (.tail _ ht))

/-- Replace a mixed list at a fixed thermal index. -/
lemma lands_mixed (hp : Lands P f d Q)
    (hb : ∀ t ∈ m, air f d Q t.base ≠ ⊤ ∧ air f d Q t.base ≠ ⊥)
    (hm : air f d Q (blend a m) ≠ ⊤ ∧ air f d Q (blend a m) ≠ ⊥)
    (j : ℕ → I) (h : ∀ k, List.Forall₂ (Models (j k) k) m l) :
    Tendsto (fun k => Ticket.mixed a l (j k) P * d) atTop
      (𝓝 ((air f d Q (blend a m)).toReal - rent a (layout m) * d -
        (m.map fun t => (air f d Q t.base).toReal).sum)) := by
  refine (((hp.real _ hm).sub_const _).sub (tendsto_sum hp hb)).congr fun k => ?_
  have hl : layout m = Ticket.layout l := congrArg Sigma.fst (card_list (h k))
  rw [hl, sum_base P d (h k), quote_blend a P (h k), Ticket.mixed, sub_mul, sub_mul]
  rfl

end AirTicket
end Stamp
end OAI.NumberTheory.BSD.RADCOM
