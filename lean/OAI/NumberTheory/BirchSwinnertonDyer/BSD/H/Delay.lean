module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.PState.Stack

/-!
# Independence of delays

The price through an input stack, even when moved, is independent
of the chosen delays before the cut. The reason: subtracting the
(separate) linear corrections of the inputs makes the price limit
into an infimum over all choices of their scales.

Hence final potential is independent of delays too.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

open Scales Set PState

/-! ## Single input stack -/
namespace Stock
variable (X : Stock F A) {b k : ℕ} {d : Coeff Base}

def send (k : ℕ) (d : Coeff Base) : PState F X.Label :=
  (X.state.delay k).shift d

lemma delay_supp (e : k + X.bound ≤ b) : (X.state.delay k).Supp (Iio b) :=
  X.supp.delay _ (fun _ hi => lt_of_lt_of_le (Nat.add_lt_add_left hi _) e)

lemma send_face (e : k + X.bound ≤ b) (g : d.Supp (Ici b)) :
    (X.send k d).face b = X.state.delay k := by
  rw [send, face_shift, (X.delay_supp e).face, g.face_eq_zero, shift_zero]

lemma cut_send (e : k + X.bound ≤ b) (g : d.Supp (Ici b)) :
    (X.send k d).Cut b X.sym where
  front := (front_shift ..).mpr (X.delay_supp e).front
  holds s := by rw [X.send_face e g, eval_delay]; exact X.holds _

lemma send_splice (e : k + X.bound ≤ b) (g : d.Supp (Ici b)) (s t) :
    (X.send k d).eval (splice b s t) = (X.state.eval (drop k s)).shift (d.eval t) := by
  rw [send, eval_shift, splice_left (X.delay_supp e).dep, splice_right g.dep, eval_delay]

lemma send_delay (r k) (d) : (X.send k d).delay r = X.send (r+k) (d.delay r) := by
  simp [send,delay_shift]

lemma send_shift (k d v) : (X.send k d).shift v = X.send k (d+v) :=
  (shift_add ..).symm

@[simp] lemma send_zero (k) : X.send k 0 = X.state.delay k := by simp [send]

end Stock

namespace PState

variable [Finite Λ] [Nonempty Λ] (S : PState F Λ)

lemma tends_corrected (c k) :
    Tendsto (fun s => price c (S.eval (drop k s)) - S.lin (drop k s))
      stream (𝓝 (-S.loss c)) :=
  ((S.short.map₂ S.correction.short (fun W x => price c W - x)).tendsto_drop k).mpr (S.tends_lin c)

lemma tends_tail (x k) :
    Tendsto (fun s =>
        price none (S.eval (drop k s - x)) - (S.lin (drop k s) - S.lin x))
      stream (𝓝 0) := by
  have short : Short (fun s => S.eval (s-x)) := by simpa using S.short.shift x 0
  apply ((short.map₂ S.correction.short
      (fun W y => price none W - (y - S.lin x))).tendsto_drop k).mpr
  refine (S.correction.tends_sub x).congr' ?_
  filter_upwards [S.correction.short.cancel' x] with s g
  rw [← g,map_add,add_sub_cancel_left]

omit [Finite Λ] [Nonempty Λ] in
lemma drop_cancel (x k) :
    ∀ᶠ s in stream, S.eval (x + (drop k s - x)) = S.eval (drop k s) := by
  obtain ⟨b,h⟩ := S.exists_supp

  refine (eventual_drop (p := fun s => S.eval (x+(s-x)) = S.eval s) (b := b) ?_ k).mpr
    (S.short.cancel' x)
  intro s t e
  have e' : ∀ i ∈ Iio b, (x+(s-x)) i = (x+(t-x)) i := fun i hi => by simp [e i hi]
  dsimp only
  rw [h.dep e,h.dep e']

end PState

namespace HeightGame.Inputs
variable (u : Inputs F Λ I)

abbrev stock (i : I) := (u.box i).X

@[instance_reducible]
def rack : Rack Λ (fun i => (u.stock i).Label) := ⟨u.lab,u.bij⟩

variable {u} {k : I → ℕ} {d : I → Coeff Base} {R : PState F Λ} {b : ℕ}

lemma Valid.later (h : u.Valid k d R b) : R.Later b u.tuple := ⟨h.supp,h.seen⟩

lemma valid (ends : ∀ i, k i + (u.stock i).bound ≤ b)
    (shift : ∀ i, (d i).Supp (Ici b)) (r : R.Later b u.tuple) : u.Valid k d R b :=
  ⟨ends,shift,r.supp,r.access⟩

lemma Valid.delay (h : u.Valid k d R b) (r : ℕ) :
    u.Valid (fun i => r + k i) (fun i => (d i).delay r) (R.delay r) (r+b) :=
  valid (fun i => by rw [add_assoc]; exact Nat.add_le_add_left (h.ends i) r)
    (fun i => (h.shift i).delay _ (fun _ h => Nat.add_le_add_left h r))
    (h.later.delay r)

lemma Valid.move (h : u.Valid k d R b) {v : Coeff Base} (g : v.Supp (Ici b)) :
    u.Valid k (fun i => d i + v) (R.shift v) b :=
  valid h.ends (fun i => (h.shift i).add g) (h.later.shift g)

lemma Valid.add (h : u.Valid k d R b) {S : PState F Λ} (g : S.Later b u.tuple) :
    u.Valid k d (R+S) b :=
  valid h.ends h.shift (h.later.add g)

lemma Valid.retime (h : u.Valid k d R b) {k' : I → ℕ}
    (g : ∀ i, k' i + (u.stock i).bound ≤ b) : u.Valid k' d R b :=
  valid g h.shift h.later

variable [Fintype I]

section
variable (u k d R)

def deck := u.rack.pile fun i => (u.stock i).send (k i) (d i)

lemma batch_eq : u.batch k d R = u.deck k d + R := rfl

lemma batch_delay (r) :
    (u.batch k d R).delay r =
      u.batch (fun i => r+k i) (fun i => (d i).delay r) (R.delay r) := by
  simp [batch_eq, deck, Rack.delay_pile, Stock.send_delay]

lemma batch_shift (v) :
    (u.batch k d R).shift v =
      u.batch k (fun i => d i + v) (R.shift v) := by
  simp [batch_eq, deck, Rack.shift_pile, Stock.send_shift]

def base (x : I → Scales) : Config F Λ :=
  u.rack.stack fun i => (u.stock i).state.eval (x i)

def load (t : Scales) (W : Config F Λ) (x : I → Scales) : Config F Λ :=
  (u.rack.stack fun i => ((u.stock i).state.eval (x i)).shift ((d i).eval t)) + W

lemma held (x) : (u.base x).Holds 0 u.tuple :=
  u.rack.held fun i => (u.stock i).holds _

lemma join_load (t W x y) :
    Config.Join (u.load d t W x) (u.base y + W.dilate 0) (u.load d t W (x+y)) :=
  .add (u.rack.stack_join fun i => by
    simpa using ((u.stock i).state.join (x i) (y i)).shift ((d i).eval t) 0)
    (.self W)

def sync (k : I → ℕ) (s : Scales) (i : I) := drop (k i) s

def loss (c : Channel F) := ∑ i, (u.stock i).state.loss c

def lin (x : I → Scales) := ∑ i, (u.stock i).state.lin (x i)

end

namespace Valid
variable (h : u.Valid k d R b)
include h

lemma cut : (u.deck k d).Cut b u.tuple :=
  u.rack.cut (fun i => (u.stock i).cut_send (h.ends i) (h.shift i))

lemma face_deck : (u.deck k d).face b =
    u.rack.pile fun i => (u.stock i).state.delay (k i) := by
  simp [deck, Rack.face_pile, fun i => (u.stock i).send_face (h.ends i) (h.shift i)]

lemma eval_deck (s) : ((u.deck k d).face b).eval s = u.base (sync k s) := by
  simp [h.face_deck, Rack.eval_pile,base,sync]

lemma shop_deck (t W s) : (u.deck k d).shop b t W s = u.load d t W (sync k s) := by
  simp [shop,deck,Rack.eval_pile,
    fun i => (u.stock i).send_splice (h.ends i) (h.shift i), load,sync]

variable [Finite Λ] [Nonempty Λ]

lemma charge_deck :
    ((u.deck k d).face b).charge = ∑ i, (u.stock i).state.charge := by
  simp [h.face_deck, Rack.charge_pile, charge_delay]

lemma gap_deck (q) :
    ((u.deck k d).face b).gap q = ∑ i, (u.stock i).state.gap q := by
  simp [h.face_deck,Rack.gap_pile,gap_delay]

variable {W : Config F Λ}

lemma tends (t c) (a : W.Access u.tuple) :
    Tendsto (fun s => price c (u.load d t W (sync k s)) - u.lin (sync k s))
      stream (𝓝 ((u.deck k d).pay b t c W - u.loss c)) := by
  have old : Tendsto (fun s => price c (u.base (sync k s)) - u.lin (sync k s))
      stream (𝓝 (-u.loss c)) := by
    simpa [base,Rack.price_stack,sync,lin,loss,Finset.sum_sub_distrib] using
      tendsto_finsetSum Finset.univ (fun i _ => (u.stock i).state.tends_corrected c (k i))
  rw [sub_eq_add_neg _ (u.loss c)]
  simpa only [h.shop_deck,h.eval_deck,sub_add_sub_cancel] using (h.cut.tends t c a).add old

lemma minimal (t c) (a : W.Access u.tuple) (x : I → Scales) :
    (u.deck k d).pay b t c W - u.loss c ≤ price c (u.load d t W x) - u.lin x := by
  have tail : Tendsto (fun s =>
      price none (u.base (sync k s - x)) - (u.lin (sync k s) - u.lin x)) stream (𝓝 0) := by
    simpa [base,Rack.price_stack,lin,sync,Finset.sum_sub_distrib] using
      tendsto_finsetSum Finset.univ (fun i _ => (u.stock i).state.tends_tail (x i) (k i))
  have eventual : ∀ᶠ s in stream, ∀ i,
      (u.stock i).state.eval ((x + (sync k s - x)) i) = (u.stock i).state.eval (sync k s i) :=
    eventually_all.mpr fun i => (u.stock i).state.drop_cancel (x i) (k i)
  rw [← add_zero (_ - u.lin x)]
  refine le_of_tendsto_of_tendsto (h.tends t c a) (tail.const_add _) ?_
  filter_upwards [eventual] with s hs
  have g := (u.join_load d t W x (sync k s - x)).recession c
  have eq : u.load d t W (x + (sync k s - x)) = u.load d t W (sync k s) := by
    simp only [load,hs]
  rw [eq,(a.spare (u.held _)).price_eq] at g
  linarith

variable {k' : I → ℕ}

private lemma pay_le (h' : u.Valid k' d R b) (t c) (a : W.Access u.tuple) :
    (u.deck k d).pay b t c W ≤ (u.deck k' d).pay b t c W :=
  (sub_le_sub_iff_right (u.loss c)).mp <|
    ge_of_tendsto (h'.tends t c a) (.of_forall fun _ => h.minimal _ _ a _)

lemma pay_eq (h' : u.Valid k' d R b) (t c) (a : W.Access u.tuple) :
    (u.deck k d).pay b t c W = (u.deck k' d).pay b t c W :=
  (h.pay_le h' _ _ a).antisymm (h'.pay_le h _ _ a)

lemma potential_eq (h' : u.Valid k' d R b) :
    (u.batch k d R).potential = (u.batch k' d R).potential := by
  rw [batch_eq,batch_eq]
  exact h.cut.settle h'.cut h.later
    (by rw [h.charge_deck,h'.charge_deck])
    (by ext; rw [h.gap_deck,h'.gap_deck])
    (fun _ => 0) (fun _ _ _ a => by rw [add_zero,h.pay_eq h' _ _ a])

end Valid
end HeightGame.Inputs
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
