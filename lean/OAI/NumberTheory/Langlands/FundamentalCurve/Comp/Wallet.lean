module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Tuck
public import OAI.NumberTheory.Langlands.Shutter.Persist
public import OAI.NumberTheory.Langlands.Shutter.Glimpse

/-!
# Fee localization

We estimate the degree gain uniformly on a cut by point tests, localized
with respect to shutters that both persist and preserve the cut. To establish
the hypotheses of the point test (at a single place), one can further localize
using **any** compatible persistent shutters.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Shutter Filter
variable {B : Base} {G : Type} [Fintype G]
  {A T : B.R.Bundle} {S : SectorRay B G} [∀ i, (S.v i).canSpec.Good]
  {f : Mor A.gen T.gen}
  {X Y : A.Cut}

omit [Fintype G] in
def Stays (S : SectorRay B G) [∀ i, (S.v i).canSpec.Good] (b : Shutter A.gen) : Prop :=
  ∀ i x y, x < y → b.Persists ((S.v i).canSpec.spMono x y A)

def Aware (c : Set (Shutter A.gen)) (Z : A.Cut) : Prop :=
  ∀ b ∈ c, b.Keeps Z

namespace Tuck

variable (u : Tuck S A T f)

structure Wallet (X : A.Cut) (k : ℝ) where
  ι : Type
  [fin : Fintype ι]
  m : ι → ℝ
  nn (j) : 0 ≤ m j
  sum : ∑ j, m j = rk X
  score : G → ι → ℝ
  amount (j) : k * Nat.card G ≤ ∑ i, score i j
  pay (i t) : ∃ Z ≤ X, u.Pays i Z t ∧ ∑ j with t ≤ score i j, m j ≤ rk Z

attribute [instance] Wallet.fin

def Earns (X : A.Cut) (k : ℝ) := Nonempty (u.Wallet X k)

variable {u} {k : ℝ}

lemma Earns.degree [Excess B.R] [Nonempty G]
    (e : u.Earns X k) (g : S.Good) (hf : f.Monic) (hx : A.Rational X) :
    (A.d X).toReal + k * rk X ≤ (T.d (f.push X)).toReal := by
  obtain ⟨w⟩ := e
  apply le_trans _ (u.gain g hf hx Finset.univ w.m (fun j _ => w.nn j) w.sum w.score
    (fun i b _ => w.pay i b))
  rw [add_le_add_iff_left]
  rw [one_div,le_inv_mul_iff₀ (by rw [Nat.card_eq_fintype_card]; positivity),Finset.sum_comm,
    ←mul_assoc,mul_comm _ k,←w.sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (w.amount j) (w.nn j)

lemma pays_bot (i t) : u.Pays i ⊥ t :=
  Specialization.scores_bot

lemma earns_one (d : G → ℝ) (h : k * Nat.card G ≤ ∑ i, d i)
    (p : ∀ i, u.Pays i X (d i)) : u.Earns X k := by
  exact ⟨{
    ι := Unit
    m := fun _ => rk X
    nn := fun _ => (len _).nonneg X.obj
    sum := by simp
    score := fun i _ => d i
    amount := fun _ => h
    pay := fun i t => by
      by_cases b : t ≤ d i
      · exact ⟨_,le_rfl,(p i).less b,by simp [b]⟩
      · exact ⟨_,bot_le,pays_bot ..,by simp [b,Sb.rk_bot]⟩
  }⟩

lemma earns_bot : u.Earns ⊥ k :=
  earns_one (fun _ => k) (by simp [Nat.card_eq_fintype_card,mul_comm])
    (fun _ => pays_bot ..)

variable {b : Shutter A.gen}

lemma joint_rank (x : X ≤ b.lit) (y : Y ≤ b.dim) :
    rk (X ⊔ Y) = rk X + rk Y := by
  rw [←rk_sup_add_rk_inf, (b.split.disjoint.mono x y).eq_bot,Sb.rk_bot,add_zero]

lemma joint_pay (r : Stays S b) (x : X ≤ b.lit) (y : Y ≤ b.dim)
    {i} {t} (p : u.Pays i X t) (q : u.Pays i Y t) :
    u.Pays i (X ⊔ Y) t := by
  intro a b m n
  have e := (r i _ _ m).map_pieces x y
  rw [Specialization.coe_spMono] at e
  rw [e]
  exact sup_le (p m n) (q m n)

lemma joint (r : Stays S b) (x : X ≤ b.lit) (y : Y ≤ b.dim)
    (p : u.Earns X k) (q : u.Earns Y k) : u.Earns (X ⊔ Y) k := by
  obtain ⟨s⟩ := p
  obtain ⟨t⟩ := q
  exact ⟨{
    ι := s.ι ⊕ t.ι
    m := Sum.elim s.m t.m
    nn := by rintro (j | j); exact s.nn j; exact t.nn j
    sum := by rw [Fintype.sum_sum_type, joint_rank x y]; simpa using congrArg₂ (·+·) s.sum t.sum
    score := fun i => Sum.elim (s.score i) (t.score i)
    amount := by rintro (j | j); exact s.amount j; exact t.amount j
    pay := fun i z => by
      obtain ⟨_,l,p,a⟩ := s.pay i z
      obtain ⟨_,m,q,c⟩ := t.pay i z
      refine ⟨_,sup_le_sup l m, joint_pay r (l.trans x) (m.trans y) p q, ?_⟩
      rw [joint_rank (l.trans x) (m.trans y), Finset.sum_filter,Fintype.sum_sum_type]
      rw [Finset.sum_filter] at a c
      exact add_le_add a c
  }⟩

variable {c d : Set (Shutter A.gen)}

/-- A failure at the chosen place can be tested on finer monomial/frequency boxes. -/
lemma pays_eventually
    (comm : ∀ b ∈ c, ∀ a ∈ c, a.Compat b) (stay : ∀ b ∈ c, Stays S b)
    (g : Glimpse A.gen) (e : ∀ᶠ V in g.f, Aware c V)
    (i t)
    (h : ∀ l ≤ g, (∀ b ∈ c, l.Reads b) → ∀ᶠ V in l.f, u.Pays i V t) :
    ∀ᶠ V in g.f, u.Pays i V t := by
  by_contra k
  let P U := Aware c U ∧ ¬ u.Pays i U t
  have pk : ∀ᶠ U in g.f, P U := e.and (Ultrafilter.eventually_not.mpr k)
  have z := Glimpse.refine_reads c P (fun v => v.2 (pays_bot ..)) ?_ pk
  · obtain ⟨l,r,q,s⟩ := z
    obtain ⟨_,a,p⟩ := (q.and (h l r s)).exists
    exact a.2 p
  · intro V ok b m
    have x : Aware c (b.lit ⊓ V) := fun _ n => (comm _ m _ n).1.inf (ok.1 _ n)
    have y : Aware c (b.dim ⊓ V) := fun _ n => (comm _ m _ n).2.inf (ok.1 _ n)
    by_contra k
    simp only [P,x,y,true_and,not_or,not_not] at k
    apply ok.2
    rw [←(ok.1 b m).split]
    exact joint_pay (stay _ m) inf_le_left inf_le_left k.1 k.2

/-- Local test. First localize respecting the cut and decide weight.
Then localize further to monomial cells when verifying the fee at a place. -/
lemma earns_local
    (comm : ∀ b ∈ c, ∀ a ∈ c, a.Compat b) (stay : ∀ b ∈ c, Stays S b)
    (sub : d ⊆ c) (aware : Aware d X)
    (h : ∀ g : Glimpse A.gen, (∀ b ∈ d, g.Reads b) →
      ∃ z : G → ℝ, k * Nat.card G ≤ ∑ i, z i ∧
        ∀ i, ∀ l ≤ g, (∀ b ∈ c, l.Reads b) → ∀ᶠ V in l.f, u.Pays i V (z i)) :
    u.Earns X k := by
  by_contra bad
  let P U := Aware c U ∧ ¬ u.Earns (X ⊓ U) k
  have n : ¬ P ⊥ := fun b => b.2 (by rw [inf_bot_eq]; exact earns_bot)
  have t : P ⊤ := ⟨fun _ _ => keeps_top _,by rwa [inf_top_eq]⟩
  have get := Glimpse.start_reads d P n ?_ t
  · obtain ⟨g,j,s⟩ := get
    obtain ⟨z,m,e⟩ := h g s
    have p : ∀ᶠ V in g.f, ∀ i, u.Pays i V (z i) := eventually_all.mpr fun i =>
      pays_eventually comm stay g (j.mono fun _ w => w.1) _ _ (e i)
    obtain ⟨_,r,q⟩ := (j.and p).exists
    exact r.2 (earns_one z m (fun i => (q i).sub inf_le_right))
  · intro V ok b r
    have m := sub r
    have x : Aware c (b.lit ⊓ V) := fun _ n => (comm _ m _ n).1.inf (ok.1 _ n)
    have y : Aware c (b.dim ⊓ V) := fun _ n => (comm _ m _ n).2.inf (ok.1 _ n)
    by_contra w
    simp only [P,x,y,true_and,not_or,not_not] at w
    apply ok.2
    rw [inf_left_comm X b.lit, inf_left_comm X b.dim] at w
    rw [← ((aware b r).inf (ok.1 b m)).split]
    exact joint (stay _ m) inf_le_left inf_le_left w.1 w.2

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Tuck
