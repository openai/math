module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Flow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.HCompose

/-!
# Transpose-delivery on wide packets

To use the altered (block-retiled) workers we will put blocks on
lanes, each block needing certain packets from *every* lane. There will
be a packet type `U`, size (#groups of H blocks) × (#within-block positions).
Each lane needs from each other lane this many packets, where for each packet
we know the worker address at the source lane. We have to do it SIMD-style.
This handles both a transpose and an unknown permutation.

Solution: store short control words in each lane; do one wide lookup, then
fixed shifts, then another wide lookup.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Delivery

open Fintype (card)

abbrev Addr (n : ℕ) := Fin (2^n)

abbrev Payload (n : ℕ) (B : Type) := Addr n → B → Bool

abbrev Table (n : ℕ) := Addr n → Addr n

/-- Send table and receive table, local. -/
abbrev Control (n : ℕ) := Table n × Table n

variable {L U : Type} [AddCommGroup L] {n : ℕ}

/-- Links indexed by addresses; routing in terms of difference (source−destination).
Controls to allow destination d to receive from each s : L the packets for d at s. -/
def configure (e : L × U ≃ Addr n) (worker : L × U → Addr n) (l : L) :
    Control n :=
  ((fun link ↦ worker (l - (e.symm link).1, (e.symm link).2)),
    fun output ↦ e ((e.symm output).1 - l, (e.symm output).2))

lemma configure_wire (e : L × U ≃ Addr n) :
    Wired (fun w ↦ configure e w) :=
  Wired.pi fun _ ↦ (Wired.pi fun _ ↦ Wired.id.app _).pair (Wired.const _)

variable {B : Type}

def lookup (p : Payload n B) (q : Table n) : Payload n B :=
  fun i ↦ p (q i)

/-- Delivery of payloads via links. -/
def deliver (e : L × U ≃ Addr n) (p : L → Payload n B) (q : L → Control n)
    (d : L) : Payload n B :=
  let receive : Payload n B := fun link ↦
    let s := d + (e.symm link).1
    lookup (p s) (q s).1 link
  lookup receive (q d).2

lemma correct (e : L × U ≃ Addr n) (p : L → Payload n B)
    (worker : L × U → Addr n) (d s : L) (u : U) :
    deliver e p (configure e worker) d (e (s,u)) =
      p s (worker (d,u)) := by
  simp [deliver,configure,lookup]

def ctlWidth (n : ℕ) := 2^n * n * 2

lemma boxCtl (n : ℕ) : Box (ctlWidth n) (Control n) := by
  have h : Box (2^n * n) (Table n) := by
    simpa [Addr] using (Box.fin n).fun_type (Addr n)
  rw [ctlWidth,mul_two]
  exact h.prod h

variable [Fintype B]

lemma boxPayload : Box (2^n * card B) (Payload n B) := by
  simpa [Addr] using (Box.bool.fun_type B).fun_type (Addr n)

def fee (n width : ℕ) :=
  65536 * (n+2)^2 * (n+width+1) * (2^n+2^n)

private lemma lookup_runs {α : Type} [View α]
    {p : α → Payload n B} {q : α → Table n} (hp : Wired p) (hq : Wired q) :
    Runs (fee n (card B)) (fun a ↦ lookup (p a) (q a)) := by
  have h : Thin (n + card B) (B → Bool) :=
    (Box.bool.fun_type B).thin.mono (by omega)
  have k : card (Addr n) = 2^n := Fintype.card_fin _
  have t := (Honors.pre id (hp.pair hq)
    (Honors.lookup ((Box.fin n).thin.mono (Nat.le_add_right n (card B)))
      (h.fits _) q k.le k.le)).reads
  rw [k] at t
  exact t

def overhead (n width vol : ℕ) :=
  2 * vol + 3 * (2^n * width) + 2 * fee n width

lemma sim [Fintype L] [Masks L] {α : Type} [View α] [Fintype α]
    {vol c : ℕ} (full : Box vol α) (e : L × U ≃ Addr n)
    {p : α → Payload n B} {q : α → Control n} (hp : Wired p) (hq : Wired q)
    {x : (L → α × Payload n B) → ℚ} (h : Sim c x) :
    Sim (c + overhead n (card B) vol) (fun a ↦
      x (fun d ↦ (a d, deliver e (p ∘ a) (q ∘ a) d))) := by
  classical
  have r : Runs (fee n (card B))
      (fun z : (α × Payload n B) × Payload n B ↦ (z.1.1, lookup z.2 (q z.1.1).2)) :=
    ((Reads.wired id Wired.id.fst.fst).pair
      (lookup_runs Wired.id.snd (hq.snd.comp Wired.id.fst.fst))).mono (by omega)
  have g := (h.localize ((full.prod boxPayload).prod boxPayload) r).send
    Wired.id.snd (fun i ↦ (e.symm i).1)
  refine (g.localize full (Reads.both (lookup_runs hp hq.fst))).mono ?_
  rw [Fintype.card_fin,overhead]
  omega

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Delivery
