module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Slide

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits
open scoped Classical

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Dusk Fan Rostrum

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes} {α β : Type}

/-- Market lift and prize system for the camp. -/
structure Gala (c : Camp F M A) where
  lift : Lift c.board ut
  good : lift.Good
  prizes : Prizes c.deck F (means c.table lift)

variable {c : Camp F M A}

abbrev Gala.day (G : Gala c) (v : Tape.Local F A) : c.Sample v → Day c.deck.S v.val.1 :=
  G.lift v.val

/-- The two scenarios in a comparison. Long (true): all geometry
and scores scaled. Short (false): allowing shortening some elements.
Each a family of ledgers. -/
def Play (c : Camp F M A) (α : Type) :=
  Bool → ∀ v : Tape.Local F A, Ledger c.deck.S v.val.1 α

instance : AddCommMonoid (Play c α) := by unfold Play; infer_instance

namespace Play

def get (l : Bool) (v : Tape.Local F A) :
    Play c α →+ Ledger c.deck.S v.val.1 α where
  toFun x := x l v
  map_zero' := rfl
  map_add' _ _ := rfl

lemma ext {x y : Play c α}
    (h : ∀ l v, get l v x = get l v y) : x = y :=
  funext fun _ => funext fun _ => h ..

def pull (f : β → α) : Play c α →+ Play c β where
  toFun x l v := pre f (get l v x)
  map_zero' := funext fun _ => funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _

@[simp] lemma get_pull (f : β → α) (x : Play c α) (l v) :
    get l v (pull f x) = pre f (get l v x) :=
  rfl

lemma pull_pull {γ : Type} (f : β → α) (g : γ → β) (x : Play c α) :
    pull g (pull f x) = pull (f ∘ g) x :=
  ext fun _ _ => pre_pre ..

@[simp] lemma pull_id (x : Play c α) : pull id x = x :=
  ext fun _ _ => pre_id ..

end Play

/-- Scale on the two sides. -/
def factor (s : ℝ) : Bool → ℝ
  | false => 1
  | true => s

/-- Shortening fraction on the two sides. -/
def cut (k : ℝ) : Bool → ℝ
  | false => k
  | true => 1

lemma factor_pos {s : ℝ} (h : 0 < s) (l : Bool) : 0 < factor s l := by
  cases l <;> simp [factor,h]

lemma cut_pos {k : ℝ} (h : 0 < k) (l : Bool) : 0 < cut k l := by
  cases l <;> simp [cut,h]

namespace Play

variable (c : Camp F M A) (s : ℝ)

/-- Scaled cash on both sides. -/
def bonus (b : ℝ) : Play c α :=
  fun l _ => cash (factor s l * b)

/-- Scaled stamp on both sides. -/
def tell (b : Base) (x : α → β) : Play c α :=
  fun l _ => stamp _ _ (c.deck.a.site (factor s l • b)) x

/-- Matrix hit with row at o, column displacement d. -/
def hit (k : ℝ) (o d : Base) (q : Charge.Card F) (x : α → q.X) : Play c α :=
  fun l v => q.dusk v.val x
    (c.deck.a.site (factor s l • (o + cut k l • d)))
    (c.deck.a.site (factor s l • o))
    (factor s l * cut k l) (factor s l)

/-- Unit-scale bias for a pair of stamps on alphabet β with displacements d,e. -/
def bias (β : Type) (d e : Base) : ℝ :=
  OAI.NumberTheory.HeckeWeil.T.width {0,d,e} * Real.log (Nat.card β)

/-- Two stamps, center o and displacements d,e. -/
def duo (k : ℝ) (o d e : Base) : Play c α :=
  fun l _ =>
    stamp _ _ (c.deck.a.site (factor s l • (o + cut k l • d))) id +
    stamp _ _ (c.deck.a.site (factor s l • (o + cut k l • e))) id +
    cash (-(factor s l * cut k l * bias α d e))

/-- Box slide. -/
def xray (K : NF) (σ : K →+* F) (a : Slide) : Play c (OAI.NumberTheory.HeckeWeil.Tile.Box K a.side) :=
  fun l v => a.leg c.deck (v.val.2.comp σ) (factor s l) (cut a.κ l) OAI.NumberTheory.HeckeWeil.Tile.read

end Play

def Slide.fee (a : Slide) (K : NF) (W : ℝ) (o : Offer) : ℝ :=
  o.h / W + 2 * runup a.u * (a.quota K - o.e) + 2 * a.loss

variable [Fintype (Tape.Local F A)]

/-- Generated trade judgment. Relation tracks potential confusion of
two fresh letters (for separation in `Rostrum.Show`). -/
inductive Trade (G : Gala c) (s u : ℝ) :
    ∀ {α : Type} [Finite α] [Nonempty α], Play c α → (α → α → Prop) → ℝ → Prop where
  | bonus {α : Type} [Finite α] [Nonempty α] (b : ℝ) :
      Trade G s u (Play.bonus c s b : Play c α) (fun _ _ => True) 0
  | tell {α β : Type} [Finite α] [Nonempty α] (b : Base) (x : α → β) :
      Trade G s u (Play.tell c s b x) (fun i j => x i = x j) 0
  | hit {α : Type} [Finite α] [Nonempty α] {k : ℝ} (hk : k ∈ Set.Ioc (0:ℝ) 1)
      (o d : Base) {q : Charge.Card F} (hq : q.Good)
      (hd : ‖d‖ = q.H) (x : α → q.X) :
      Trade G s u (Play.hit c s k o d q x) (fun _ _ => True) (q.budget / c.rhythm.mass)
  | duo {α : Type} [Finite α] [Nonempty α] {k : ℝ} (hk : k ∈ Set.Ioc (0:ℝ) 1)
      (o d e : Base) :
      Trade G s u (Play.duo c s k o d e : Play c α) Eq 0
  | xray (K : NF) (hK : Tape.FieldOK K) (σ : K →+* F)
      (a : Slide) (ha : a.Valid) (hu : a.u = u)
      (dvd : ∀ p ∈ A, p.val ^ a.m ∣ a.side) (o : Offer)
      (offer : Available G.prizes σ a.m a.cone a.zone a.wide o) :
      Trade G s u (Play.xray c s K σ a) Eq (a.fee K c.rhythm.mass o)
  | add {α : Type} [Finite α] [Nonempty α] {x y : Play c α} {r z a b} :
      Trade G s u x r a → Trade G s u y z b →
      Trade G s u (x+y) (fun i j => r i j ∧ z i j) (a+b)
  | mono {α : Type} [Finite α] [Nonempty α] {x : Play c α} {r z a b} :
      Trade G s u x r a → (∀ i j, r i j → z i j) → a ≤ b →
      Trade G s u x z b
  | pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β] (f : β → α)
      {x : Play c α} {r a} :
      Trade G s u x r a → Trade G s u (Play.pull f x) (fun i j => r (f i) (f j)) a

/-- Average over places and TPM samples. -/
def Camp.pool (c : Camp F M A) (z : ∀ v, c.Sample v → ℝ) : ℝ :=
  (∑ v, Tape.localWeight F A v * (c.table.mean (.fin v.val)).avg (z v)) / c.rhythm.mass

class TradeAPI : Prop where
  sound {F : NF} {M A} [Fintype (Tape.Local F A)] (_hA : A.Nonempty)
    {c : Camp F M A} {G : Gala c}
    {α : Type} [Finite α] [Nonempty α]
    {s u b : ℝ} (hs : 0 < s) (hu : 0 < u) {x : Play c α}
    (_trade : Trade G s u x Eq b)
    (z : Bool → ∀ v, c.Sample v → ℝ)
    (_bounded : ∀ l v, Mean.Bounded (z l v))
    (_price : ∀ l v d, cost (G.day v d) (Play.get l v x) = ↑(factor s l * z l v d))
    (v : Tape.Local F A) :
      (c.table.mean (.fin v.val)).avg (fun d => (z true v d - (c.pool (z false) + b))⁺) ≤ 0
  duo_cost {F : NF} {M A} {c : Camp F M A} (G : Gala c)
    (α : Type) [Finite α] [Nonempty α]
    {s k : ℝ} (hs : 0 < s) (hk : 0 < k) (o d e : Base)
    (l : Bool) (v : Tape.Local F A) (j : c.Sample v) :
      cost (G.day v j) (Play.get l v (Play.duo c s k o d e : Play c α) +
        stamp _ _ (c.deck.a.site (factor s l • o)) id) = 0

end OAI.NumberTheory.BSD.RADCOM.CT
