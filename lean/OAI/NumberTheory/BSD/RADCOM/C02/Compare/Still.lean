module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Production

/-!
# Still acts

Records, cash, duo and matrix hit protocols.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Fan Rostrum Dusk

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes} {c : Camp F M A}
variable {D : Deck} {p : Nat.Primes} {Ω α β ξ : Type}

namespace Sketch

variable {I : Type} [Fintype I] (n : I → Note (α × ξ))

def notes (F : NF) (n : I → Note (α × ξ)) : Sketch F α ξ :=
  ⟨Empty, I, Empty.elim, n⟩

lemma notes_submit (P : Package D F α) (v t) :
    (notes F n).submit P v t = ∑ i, record P v t (n i) := by
  simp [submit, notes]

lemma notes_charge : (notes F n).charge = 0 := by
  simp [charge, notes]

def letter (b : Base) (x : ξ → β) : Note (α × ξ) :=
  ⟨b, β, x ∘ Prod.snd⟩

lemma letter_record (P : Package D F α) (v t) (b : Base) (x : ξ → β) :
    record P v t (letter b x) = badge D v.1 (t • b) (x ∘ Prod.snd) := rfl

lemma letter_eq {a b} (h : (notes F n).Blurs a b)
    (p : Base) (x : ξ → β) (i) (hi : n i = letter p x) : x a = x b := by
  have j : ¬ (n i).Apart a b := h i
  rw [hi] at j
  exact of_not_not (fun h' => j (fun _ _ => h'))

def one (z : Hit F ξ) : Sketch F α ξ :=
  ⟨Unit, Empty, fun _ => z, Empty.elim⟩

lemma one_submit (P : Package D F α) (z : Hit F ξ) (v t) :
    (one z).submit P v t = strike P v t z := by
  simp [submit, one]

lemma one_charge (z : Hit F ξ) : (one (α:=α) z).charge = z.card.budget := by
  simp [charge, one]

end Sketch

variable [Fintype (Tape.Local F A)] {G : Gala c} {s r : ℝ}

lemma Wins.still [Finite ξ] (P : Package c.deck F α)
    {x : Play c ξ} {R b} (q : Sketch F α ξ) (t : ℝ)
    (y : Bool → ∀ v : Tape.Local F A, Pouch c.deck v.val.1 ξ)
    (fee : q.charge / c.rhythm.mass ≤ b)
    (sep : ∀ i j, q.Blurs i j → R i j)
    (short : ∀ v j, Discount (G.day v j) (y false v) (Play.glance false v x))
    (long : ∀ v, Play.glance true v x = y true v)
    (bill : ∀ l v, grab Prod.snd (y l v) =
      q.submit P v.val (factor s l) + cash (factor s l * t)) :
    Wins P G s r x R (fun _ _ => True) b := by
  refine ⟨⟨q,⟨Empty,Empty.elim⟩,-t,t,0,0⟩, ?_, ?_, ?_, ?_⟩
  · exact fun k => sep _ _ k
  · exact fun _ => trivial
  · simpa [Act.fee]
  intro v
  rw [long]
  refine ⟨y false v,short v,?_,?_,?_,?_,?_⟩
  · simp [Wind.xs]
  · apply Deal.simple
    rw [bill]
    simp [factor, add_assoc, ← map_add]
  · apply Deal.simple
    rw [bill]
    simp [factor, Wind.mixes]
  · apply Deal.simple
    simp [Wind.ys]
  · apply Deal.simple
    simp [Wind.launch, Wind.ys]

omit [Fintype (Tape.Local F A)] in
lemma Play.glance_bonus (b) (l v) :
    Play.glance l v (Play.bonus c s b : Play c α) = cash (factor s l*b) :=
  rfl

omit [Fintype (Tape.Local F A)] in
lemma Play.glance_tell (p' : Base) (x : α → β) (l v) :
    Play.glance l v (Play.tell c s p' x) = badge _ _ (factor s l • p') x :=
  rfl

namespace Rehearsed
open Sketch

lemma bonus (b : ℝ) :
    Rehearsed G s r (Play.bonus c s b : Play c α) (fun _ _ => True) 0 := by
  apply simple
  intro _ _ _ _
  apply Feasible.simple
  intro _ P
  refine Wins.still P (notes F Empty.elim) b (fun l v => Play.glance l v _)
    (by simp [notes_charge]) (fun _ _ _ => trivial)
    (fun _ _ => .refl _) (fun _ => rfl) ?_
  intro l v
  simp [Play.glance_bonus, notes_submit]

lemma tell [Finite α] (p' : Base) (x : α → β) :
    Rehearsed G s r (Play.tell c s p' x) (fun i j => x i = x j) 0 := by
  apply simple
  intro _ _ _ f
  apply Feasible.simple
  intro _ P
  refine Wins.still P (notes F (fun _ : Unit => letter p' (x ∘ f))) 0
    (fun l v => Play.glance l v _) (by simp [notes_charge]) ?_
    (fun _ _ => .refl _) (fun _ => rfl) ?_
  · intro i j h
    exact letter_eq _ h p' (x ∘ f) () rfl
  · intro l v
    simp [Play.glance_tell, notes_submit, letter_record]

variable [WardAPI]

lemma duo [Finite α] [Nonempty α]
    {k} (hk : k ∈ Set.Ioc (0:ℝ) 1) (o d e : Base) :
    Rehearsed G s r (Play.duo c s k o d e : Play c α) Eq 0 := by
  apply simple
  intro _ _ _ f
  apply Feasible.simple
  intro _ P
  refine Wins.still P (notes F (fun i : Bool => letter (o + cond i d e) f))
    (-Play.bias α d e) (fun l _ => double _ _ o d e f (factor s l) 1)
    (by simp [notes_charge]) (fun _ _ h => letter_eq _ h (o+d) f true rfl) ?_ ?_ ?_
  · intro v j
    rw [Play.glance_pull, Play.glance_duo, grab_double]
    exact (WardAPI.day G v j).double_cut o d e f hk
  · intro v
    rw [Play.glance_pull, Play.glance_duo, grab_double]
    rfl
  · intro l v
    rw [grab_double, notes_submit, Fintype.sum_bool]
    simp [letter_record,double]

lemma hit {k} (hk : k ∈ Set.Ioc (0:ℝ) 1)
    (o d : Base) {q : Charge.Card F} (hq : q.Good)
    (hd : ‖d‖ = q.H) (x : α → q.X) :
    Rehearsed G s r (Play.hit c s k o d q x)
      (fun _ _ => True) (q.budget / c.rhythm.mass) := by
  apply simple
  intro _ _ _ f
  apply Feasible.simple
  intro _ P
  have col : dist (o + d) o = q.H := by simpa using hd
  refine Wins.still P (one ⟨q,hq,x ∘ f,o+d,o,col⟩) 0
    (fun l v => thump c.deck v.val q (x ∘ f) o d (factor s l) 1)
    (by simp [one_charge]) (fun _ _ _ => trivial) ?_ ?_ ?_
  · intro v j
    rw [Play.glance_pull, Play.glance_hit, grab_thump]
    exact (WardAPI.day G v j).thump_cut hq _ o d hd hk
  · intro v
    rw [Play.glance_pull, Play.glance_hit, grab_thump]
    rfl
  · intro l v
    rw [grab_thump, one_submit]
    simp [thump,strike]

end Rehearsed
end OAI.NumberTheory.BSD.RADCOM.CT
