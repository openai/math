module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Act

/-!
# Protocol grammar

* Add acts solving partial problems at the same package,
  same fresh alphabet.
* Let producer reserve a package; must then solve at any
  extension, covering the letters of the reserved package.
  Now independent reservations can combine.
* Repetitions: works for any lane count divisible by some
  fixed positive number, and pullings to any common alphabet.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Fan Rostrum Dusk

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes} {c : Camp F M A}
variable {D : Deck} {p : Nat.Primes} {Ω α β ξ : Type}

variable {N : Type} [Fintype N]

section concat

namespace Sketch

variable (q : N → Sketch F α ξ)

def concat : Sketch F α ξ where
  I := Σ i, (q i).I
  J := Σ i, (q i).J
  hit i := (q i.1).hit i.2
  note j := (q j.1).note j.2

lemma concat_blurs {s t} (h : (concat q).Blurs s t) (i) :
    (q i).Blurs s t := fun j => h ⟨i,j⟩

lemma concat_charge : (concat q).charge = ∑ i, (q i).charge := by
  unfold concat charge
  exact Fintype.sum_sigma _

lemma concat_submit (P : Package D F α) (v t) :
    (concat q).submit P v t = ∑ i, (q i).submit P v t := by
  simp only [concat, submit, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (Fintype.sum_sigma _) (Fintype.sum_sigma _)

end Sketch

namespace Wind

variable (w : N → Wind Ω ξ)

def concat : Wind Ω ξ where
  I := Σ i, (w i).I
  gust i := (w i.1).gust i.2

lemma concat_matches {s t} (h : (concat w).Matches s t) (i) :
    (w i).Matches s t := fun j => h ⟨i,j⟩

lemma concat_xs (t) : (concat w).xs D p t = ∑ i, (w i).xs D p t := by
  simp only [concat, xs]
  exact Fintype.sum_sigma _

lemma concat_ys (t) : (concat w).ys D p t = ∑ i, (w i).ys D p t := by
  simp only [concat, ys]
  exact Fintype.sum_sigma _

lemma concat_mixes (t) : (concat w).mixes D p t = ∑ i, (w i).mixes D p t := by
  simp only [concat, mixes]
  exact Fintype.sum_sigma _

lemma concat_launch (t) : (concat w).launch D p t = ∑ i, (w i).launch D p t := by
  simp only [concat, launch]
  exact Fintype.sum_sigma _

end Wind

namespace Act

def concat (a : N → Act F α Ω ξ) : Act F α Ω ξ where
  q := .concat fun i => (a i).q
  w := .concat fun i => (a i).w
  short := ∑ i, (a i).short
  long := ∑ i, (a i).long
  back := ∑ i, (a i).back
  fwd := ∑ i, (a i).fwd

lemma concat_fee (a : N → Act F α Ω ξ) (W) :
    (concat a).fee W = ∑ i, (a i).fee W := by
  simp only [concat, fee, Sketch.concat_charge, Finset.sum_div, Finset.mul_sum,
    Finset.sum_add_distrib]

variable [Finite ξ] {G : Gala c} {s r : ℝ} {P : Package c.deck F α}
variable {a : N → Act F α P.Ω ξ}

lemma Deals.concat {v : Tape.Local F A} {S L Z : N → Pouch c.deck v.val.1 ξ}
    (h : ∀ i, (a i).Deals P G s r v (S i) (L i) (Z i)) :
    (Act.concat a).Deals P G s r v (∑ i, S i) (∑ i, L i) (∑ i, Z i) where
  discount j := Discount.sum (fun i => (h i).discount j)
  hold := by
    simp only [Act.concat, Wind.concat_xs, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (h i).hold
  short := by
    simp only [Act.concat, Sketch.concat_submit, map_sum]
    exact Deal.sum (fun i => (h i).short)
  long := by
    simp only [Act.concat, Wind.concat_mixes, map_sum, ← Finset.sum_add_distrib,
      Sketch.concat_submit, Finset.mul_sum]
    exact Deal.sum (fun i => (h i).long)
  back := by
    simp only [Act.concat, Wind.concat_ys, Finset.mul_sum]
    simpa only [Finset.sum_const_zero] using Deal.sum (fun i => (h i).back)
  fwd := by
    simp only [Act.concat, Wind.concat_ys, Wind.concat_launch, Finset.mul_sum]
    exact Deal.sum (fun i => (h i).fwd)

end Act

end concat

variable {G : Gala c} {s r : ℝ}

namespace Wins

variable [Fintype (Tape.Local F A)] [Finite ξ] {P : Package c.deck F α}

lemma mono {x : Play c ξ} {R Q b R' Q' b'} (w : Wins P G s r x R Q b)
    (hr : ∀ i j, R i j → R' i j) (hq : ∀ i j, Q i j → Q' i j) (hb : b ≤ b') :
    Wins P G s r x R' Q' b' := by
  obtain ⟨a,h⟩ := w
  exact ⟨a,fun k => hr _ _ (h.separate k),fun k => hq _ _ (h.cover k),h.fee.trans hb,h.deals⟩

lemma sum {x : N → Play c ξ} {R : N → ξ → ξ → Prop}
    {Q : N → P.Ω → P.Ω → Prop} {b : N → ℝ}
    (w : ∀ i, Wins P G s r (x i) (R i) (Q i) (b i)) :
    Wins P G s r (∑ i, x i) (fun j k => ∀ i, R i j k) (fun j k => ∀ i, Q i j k) (∑ i, b i) := by
  choose a h using w
  exact ⟨Act.concat a,{
    separate := fun k i => (h i).separate (Sketch.concat_blurs _ k i)
    cover := fun k i => (h i).cover (Wind.concat_matches _ k i)
    fee := (Act.concat_fee ..).trans_le (Finset.sum_le_sum fun i _ => (h i).fee)
    deals := fun v => by
      choose z hz using fun i => (h i).deals v
      rw [map_sum, map_sum]
      exact ⟨_,Act.Deals.concat hz⟩
  }⟩

end Wins

/-- `P` reserves `Q`: amid P, one can use all packet availability from Q.
A projection on readings is specified. -/
inductive Reserves (P : Package D F α) (Q : Package D F β) (f : α → β) : Prop
  | byProjection (g : P.Ω → Q.Ω)
    (read : Q.read ∘ g = f ∘ P.read)
    (extra : ∀ v j, ∃ z, P.state v j = pre g (Q.state v j) + z)

lemma Reserves.refl (P : Package D F α) : Reserves P P id := by
  refine .byProjection id rfl fun v j => ⟨0, ?_⟩
  rw [pre_id, add_zero]

lemma Reserves.point {P : Package D F α} {B : N → Type}
    {Q : ∀ i, Package D F (B i)}
    {f : α → ∀ i, B i} (h : Reserves P (Package.pi Q) f) (i) :
    Reserves P (Q i) (fun x => f x i) := by
  classical
  obtain ⟨g,read,extra⟩ := h
  refine .byProjection (fun x => g x i)
    (funext fun x => congrFun (congrFun read x) i) fun v j => ?_
  have state : (Package.pi Q).state v j =
      ∑ i, pre (fun x => x i) ((Q i).state v j) := rfl
  obtain ⟨z,hz⟩ := extra v j
  rw [hz, state, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), map_add, pre_pre, add_assoc]
  exact ⟨_,rfl⟩

lemma fee_pi {B : N → Type} (Q : ∀ i, Package D F (B i)) (W r) :
    packageFee (Package.pi Q) W r = ∑ i, packageFee (Q i) W r := by
  simp [packageFee, Package.pi, Finset.sum_div, Finset.mul_sum]

variable [Fintype (Tape.Local F A)]

/-- A package reservation. -/
structure Reservation (G : Gala c) where
  β : Type
  [fin : Finite β]
  [inh : Nonempty β]
  pkg : Package c.deck F β
  ok : G.prizes.ok pkg

attribute [instance] Reservation.fin Reservation.inh

/-- Protocol feasible. Reserve a package; win on any package with that
reservation. The required coverage and priced package fee are just
for the reservation. -/
def Feasible [Finite ξ] (G : Gala c) (s r : ℝ) (x : Play c ξ) (R : ξ → ξ → Prop) (b : ℝ) : Prop :=
  ∃ Q : Reservation G, ∀ {α : Type} (P : Package c.deck F α) (f : α → Q.β),
    Reserves P Q.pkg f →
    Wins P G s r x R (fun i j => f (P.read i) = f (P.read j))
      (b - packageFee Q.pkg c.rhythm.mass r)

namespace Feasible
variable [Finite ξ]

lemma victory {x : Play c ξ} {b} (h : Feasible G s r x Eq b) : Victory G s r x b := by
  obtain ⟨Q,h⟩ := h
  exact .mk Q.pkg Q.ok (h _ _ (.refl _))

lemma mono {x : Play c ξ} {R b R' b'} (h : Feasible G s r x R b)
    (hr : ∀ i j, R i j → R' i j) (hb : b ≤ b') :
    Feasible G s r x R' b' := by
  obtain ⟨Q,h⟩ := h
  exact ⟨Q,fun P f e => (h P f e).mono hr (fun _ _ => id) (by gcongr)⟩

lemma sum {x : N → Play c ξ} {R : N → ξ → ξ → Prop} {b : N → ℝ}
    (h : ∀ i, Feasible G s r (x i) (R i) (b i)) :
    Feasible G s r (∑ i, x i) (fun j k => ∀ i, R i j k) (∑ i, b i) := by
  choose Q h using h
  refine ⟨⟨_, Package.pi (fun i => (Q i).pkg), G.prizes.pi fun i => (Q i).ok⟩, ?_⟩
  intro _ P f e
  refine (Wins.sum (fun i => h i P _ (e.point i))).mono (fun _ _ => id)
    (fun _ _ k => funext k) ?_
  rw [Finset.sum_sub_distrib, ← fee_pi]

lemma add {x y : Play c ξ} {R b R' b'}
    (h : Feasible G s r x R b) (h' : Feasible G s r y R' b') :
    Feasible G s r (x+y) (fun i j => R i j ∧ R' i j) (b+b') := by
  have two (i : Bool) : Feasible G s r (cond i x y) (cond i R R') (cond i b b') := by
    cases i <;> assumption
  have m := sum two
  rw [Fintype.sum_bool, Fintype.sum_bool] at m
  exact m.mono (fun _ _ k => ⟨k true,k false⟩) le_rfl

lemma simple {x : Play c ξ} {R b}
    (w : ∀ {α : Type} (P : Package c.deck F α), Wins P G s r x R (fun _ _ => True) b) :
    Feasible G s r x R b := by
  let Q : Empty → Package c.deck F Unit := Empty.elim
  have h : G.prizes.ok (Package.pi Q) := G.prizes.pi fun i => i.elim
  refine ⟨⟨_,_,h⟩,?_⟩
  intro _ P f _
  refine (w P).mono (fun _ _ => id) (fun _ _ _ => funext fun i => i.elim) ?_
  change b ≤ b - packageFee (Package.pi Q) c.rhythm.mass r
  simp [fee_pi]

end Feasible

/-- Repeatable feasibility for any pulled assembly. -/
def Rehearsed (G : Gala c) (s r : ℝ) (x : Play c α) (R : α → α → Prop) (b : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧
    ∀ (k : ℕ) (_ : 0 < k) (_ : m ∣ k)
      {ξ : Type} [Finite ξ] [Nonempty ξ] (f : Fin k → ξ → α),
      Feasible G s r (∑ i, Play.pull (f i) x)
        (fun j l => ∀ i, R (f i j) (f i l)) (k*b)

namespace Rehearsed
variable {x : Play c α} {R : α → α → Prop} {b : ℝ}

lemma mono {R' b'} (h : Rehearsed G s r x R b)
    (hr : ∀ i j, R i j → R' i j) (hb : b ≤ b') :
    Rehearsed G s r x R' b' := by
  obtain ⟨m,hm,h⟩ := h
  refine ⟨m,hm,?_⟩
  intro k hk hd _ _ _ f
  exact (h k hk hd f).mono (fun _ _ g i => hr _ _ (g i)) (by gcongr)

lemma add {y : Play c α} {R' b'}
    (h : Rehearsed G s r x R b) (g : Rehearsed G s r y R' b') :
    Rehearsed G s r (x+y) (fun i j => R i j ∧ R' i j) (b+b') := by
  obtain ⟨m,hm,h⟩ := h
  obtain ⟨n,hn,g⟩ := g
  refine ⟨m*n,mul_pos hm hn,?_⟩
  intro k hk hd _ _ _ f
  simp only [map_add, Finset.sum_add_distrib, mul_add]
  have h₁ := h k hk ((dvd_mul_right ..).trans hd) f
  have h₂ := g k hk ((dvd_mul_left ..).trans hd) f
  exact (h₁.add h₂).mono (fun _ _ h i => ⟨h.1 i,h.2 i⟩) le_rfl

lemma pull (h : Rehearsed G s r x R b) (g : β → α) :
    Rehearsed G s r (Play.pull g x) (fun i j => R (g i) (g j)) b := by
  obtain ⟨m,hm,h⟩ := h
  refine ⟨m,hm,?_⟩
  intro k hk hd _ _ _ f
  simp only [Play.pull_pull]
  exact h k hk hd (fun i => g ∘ f i)

lemma simple (h : ∀ {ξ : Type} [Finite ξ] [Nonempty ξ] (f : ξ → α),
    Feasible G s r (Play.pull f x) (fun i j => R (f i) (f j)) b) :
    Rehearsed G s r x R b := by
  refine ⟨1,zero_lt_one,?_⟩
  intro k _ _ _ _ _ f
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Feasible.sum (fun i => h (f i))

lemma victory [Finite α] [Nonempty α] (h : Rehearsed G s r x Eq b) :
    ∃ k : ℕ, 0 < k ∧ Victory G s r
      (∑ i : Fin k, Play.pull (fun f : Fin k → α => f i) x) (k*b) := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨k,hk,((h k hk dvd_rfl (fun i (f : Fin k → α) => f i)).mono
    (fun _ _ => funext) le_rfl).victory⟩

end Rehearsed
end OAI.NumberTheory.BSD.RADCOM.CT
