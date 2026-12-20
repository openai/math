module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Form
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Repeat

/-! # Repeated plays. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.CT
open OAI.NumberTheory.RankCircuits Dusk Fan Rostrum

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes}
variable {c : Camp F M A} {α β : Type}

namespace Play

variable (I : Type) [Fintype I]

/-- Independent repetition, one copy per i. -/
def roll : Play c α →+ Play c (I → α) where
  toFun x := ∑ i, pull (· i) x
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

lemma roll_eq (x : Play c α) :
    roll I x = ∑ i, pull (· i) x := rfl

lemma roll_pull (f : β → α) (x : Play c α) :
    roll I (pull f x) = pull (fun g => f ∘ g) (roll I x) := by
  simp only [roll_eq, map_sum, pull_pull]; rfl

lemma get_roll (x : Play c α) (l v) :
    get l v (roll I x) = repeatBy I (get l v x) := by
  simp only [roll_eq, repeatBy_apply, map_sum, get_pull]

lemma roll_twice (J : Type) [Fintype J] (x : Play c α) (l v) :
    get l v (roll I (roll J x)) =
      ∑ i, ∑ j, pre (fun g => g i j) (get l v x) := by
  rw [roll_eq]
  simp only [roll_eq, map_sum, pull_pull, get_pull]
  rfl

lemma get_xray (c : Camp F M A) (s : ℝ) (K : NF) (σ : K →+* F) (a : Slide) (l v) :
    get l v (xray c s K σ a) =
      a.leg c.deck (v.val.2.comp σ) (factor s l) (cut a.κ l) OAI.NumberTheory.HeckeWeil.Tile.read := rfl

end Play

lemma leg_rule (a : Slide) {K : Type} [Field K] [NumberField K] (D : Deck) {p : Nat.Primes}
    (σ : K →+* Cp p) (s t : ℝ) (x : α → NumberField.RingOfIntegers K) :
    a.leg D σ s t x =
      branch D.frm σ (s • a.site t) x a.m (a.depth s t) + cash (-(s*t*a.bias K)) := rfl

lemma cut_pos_slide (a : Slide) (l) : 0 < cut a.κ l :=
  cut_pos (div_pos (sq_pos_of_pos a.ap.eps_pos) (by norm_num)) l

lemma Play.pre_xray [BranchAPI] [SlideAPI] [Finite α] [Nonempty α]
    (c : Camp F M A) {s} (hs : 0 < s)
    (K : NF) (hK : Tape.FieldOK K) (σ : K →+* F) {a : Slide} (ha : a.Valid)
    (f : α → OAI.NumberTheory.HeckeWeil.Tile.Box K a.side) (l v) :
    pre f (get l v (xray c s K σ a)) =
      a.leg c.deck (v.val.2.comp σ) (factor s l) (cut a.κ l) (OAI.NumberTheory.HeckeWeil.Tile.read ∘ f) := by
  have := hK.gal
  have h := SlideAPI.licit a ha (factor_pos hs l) (cut_pos_slide a l)
  rw [get_xray, leg_rule, leg_rule, map_add, pre_cash]
  exact congrArg (· + _) ((branchLaw c.deck.frm (v.val.2.comp σ)).pre f _ _ _ h)

variable [Fintype (Tape.Local F A)]
variable [Finite α] [Nonempty α]

/-- Traded and isolated. -/
structure Outright (G : Gala c) (s u : ℝ) (x : Play c α) (b : ℝ) : Prop where
  trade : Trade G s u x Eq b
  cost (l v d) : Dusk.cost (G.day v d) (Play.get l v x +
    stamp _ _ (c.deck.a.site (factor s l • harbor u)) id) = 0

namespace Outright

variable {G : Gala c} {s u : ℝ}

private lemma roll_price (I : Type) [Fintype I]
    {S : Scene} {p : Nat.Primes} {d : Day S p} {a : S.Site} {x : Ledger S p α}
    (hx : Dusk.cost d (x + stamp S p a id) = 0) :
    Dusk.cost d (repeatBy I x + stamp S p a id) = 0 := by
  have e : repeatBy I (stamp S p a (@id α)) = stamp S p a id := repeatBy_stamp ..
  rw [← e, ← map_add, cost_repeatBy, hx, smul_zero]

lemma roll {x : Play c α} {b : ℝ} (hx : Outright G s u x b) (I : Type) [Fintype I] :
    Outright G s u (Play.roll I x) (Fintype.card I * b) where
  trade := by
    rw [Play.roll_eq]
    exact (Trade.sum_univ (fun i : I => hx.trade.pull (fun y : I → α => y i))).mono
      (fun _ _ h => funext h) (by simp)
  cost l v d := by
    rw [Play.get_roll]
    exact roll_price I (hx.cost l v d)

lemma xray [SlideAPI] (hs : 0 < s)
    (K : NF) (hK : Tape.FieldOK K) (σ : K →+* F)
    (a : Slide) (ha : a.Valid) (dvd : ∀ p ∈ A, p.val ^ a.m ∣ a.side)
    (o : Offer) (offer : Available G.prizes σ a.m a.cone a.zone a.wide o) :
    Outright G s a.u (Play.xray c s K σ a) (a.fee K c.rhythm.mass o) where
  trade := Trade.xray K hK σ a ha rfl dvd o offer
  cost l v d := by
    have := hK.gal
    rw [Play.get_xray]
    exact SlideAPI.price ha c.deck (v.val.2.comp σ) (dvd _ v.property) (G.day v d)
      (factor_pos hs l) (cut_pos_slide a l)

end Outright

end OAI.NumberTheory.BSD.RADCOM.CT
