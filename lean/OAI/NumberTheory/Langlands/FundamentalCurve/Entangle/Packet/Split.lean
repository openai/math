module

public import Mathlib.Algebra.Module.BigOperators
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Packet
public import OAI.NumberTheory.Langlands.FlagChain
public import OAI.Combinatorics.Langlands.Pi

/-!
# Splitting rectangle data at a chain

Split a packet on the graded lattice and simultaneously translate
the degree in each cell by a rank multiple in Lorentz space.
The total Euler value includes the corresponding quadratic correction.
A charge supported in a single cell of the split lattice lifts to
the corresponding charge in the ambient lattice, provided we also
adjust the translation on all preceding cells.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Packet

open Combinatorics.Langlands

open Lor

variable {α L : Type*} [Fintype α] [CompleteLattice L] [Ranked L] [CutOK L]

lemma one_bot_m {P : Packet L α} (h : P.m ⊥ = 0) (x) (p) :
    (P.one x p).m ⊥ = 0 := by simp [one,h]

lemma Reach.bot {P R : Packet L α} {A} (h : P.Reach A R) (hP : P.m ⊥ = 0) :
    R.m ⊥ = 0 := by
  induction h with
  | refl => exact hP
  | one _ _ ih => exact one_bot_m ih ..

lemma one_bot {P : Packet L α} (h : P.m ⊥ = 0) (p) :
    P.one ⊥ p = P := by simp [one,dot,h]

variable (P : Packet L α) {n} (G : FlagChain L n) (v : Fin n → Lor α)

def localM (i : Fin n) (x : G.Cell i) :=
  P.m x.val - P.m (G.lo i) + rk x • v i

def cost (i : Fin n) :=
  pair (v i) (P.m (G.hi i) - P.m (G.lo i)) + G.mass i * Q (v i)

def split : Packet (∀ i, G.Cell i) α where
  m u := ∑ i, P.localM G v i (u i)
  e := P.e + ∑ i, P.cost G v i

omit [Fintype α] in
@[simp] lemma localM_bot (i) : P.localM G v i ⊥ = 0 := by simp [localM]

@[simp] lemma split_bot : (P.split G v).m ⊥ = 0 := by simp [split]

section
variable (p : Lor α) (x : L) (u : ∀ i, G.Cell i) (w : Fin n → Lor α)

private def delta (y : L) :=
  pair p (P.m (y ⊓ x)) + rk (y ⊓ x) * Q p

/-- Three possible positions of the lifted cut relative to a cell. -/
def Position (i : Fin n) : Prop :=
  G.hi i ≤ x ∧ u i = ⊥ ∧ w i = v i - p ∨
  x ≤ G.lo i ∧ u i = ⊥ ∧ w i = v i ∨
  x = (u i).val ∧ w i = v i

private lemma delta_m (i) (h : Position G v p x u w i) (z : G.Cell i) :
    (P.one x p).localM G w i z =
      P.localM G v i z + rk (z ⊓ u i) • p := by
  simp only [localM, one]
  rcases h with ⟨hx,hu,hw⟩|⟨hx,hu,hw⟩|⟨rfl,hw⟩
  · rw [inf_eq_left.mpr (z.upper.trans hx),
      inf_eq_left.mpr ((G.le i).trans hx), hw,hu,inf_bot_eq, rk_bot, zero_smul,
      RankIcc.rk_eq z]
    module
  · rw [inf_eq_right.mpr (hx.trans z.lower), inf_eq_right.mpr hx, hw,hu,
      inf_bot_eq, rk_bot, zero_smul]
    abel
  · rw [inf_eq_left.mpr (u i).lower, hw, RankIcc.rk_eq (z ⊓ u i), RankIcc.val_inf]
    module

private lemma delta_cost (i) (h : Position G v p x u w i) :
    (P.delta p x (G.hi i) - P.delta p x (G.lo i)) +
      (P.one x p).cost G w i =
      P.cost G v i + pair p (P.localM G v i (u i)) + rk (u i) * Q p := by
  simp only [delta, cost, one, FlagChain.mass]
  rcases h with ⟨hx,hu,hw⟩|⟨hx,hu,hw⟩|⟨rfl,hw⟩
  · rw [inf_eq_left.mpr hx, inf_eq_left.mpr ((G.le i).trans hx),
      hw, hu, localM_bot, Q_sub]
    simp [Q]
    ring
  · rw [inf_eq_right.mpr (hx.trans (G.le i)), inf_eq_right.mpr hx,
      hw, hu, localM_bot]
    simp
  · rw [inf_eq_right.mpr (u i).upper, inf_eq_left.mpr (u i).lower,
      hw, localM, RankIcc.rk_eq (u i)]
    simp only [pair_add,pair_sub,pair_smul]
    rw [Lor.sym p (v i)]
    ring

lemma split_lift (hb : P.m ⊥ = 0) (h : ∀ i, Position G v p x u w i) :
    (P.split G v).one u p = (P.one x p).split G w := by
  apply Packet.ext
  · funext z
    change (∑ i, _) + rk (z ⊓ u) • p = ∑ i, (P.one x p).localM G w i (z i)
    simp_rw [P.delta_m G v p x u w _ (h _)]
    rw [Finset.sum_add_distrib,rk_pi,Finset.sum_smul]; rfl
  · have ht := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
      P.delta_cost G v p x u w i (h i)
    simp only [Finset.sum_add_distrib] at ht
    rw [G.sum_sub] at ht
    simp [delta,hb] at ht
    change P.e + (∑ i, P.cost G v i) +
      pair p (∑ i, P.localM G v i (u i)) + rk u * Q p =
      P.e + pair p (P.m x) + rk x * Q p + ∑ i, (P.one x p).cost G w i
    rw [pair_sum, rk_pi, Finset.sum_mul]
    linear_combination -ht
end

def lower (k : Fin (n+1)) (p : Lor α) (i : Fin n) :=
  if i.castSucc < k then v i - p else v i

lemma split_lower (hb : P.m ⊥ = 0) (k : Fin (n+1)) (p) :
    P.split G v = (P.one (G.cut k) p).split G (lower v k p) := by
  rw [←one_bot (P.split_bot G v) p]
  apply split_lift _ _ _ _ _ _ _ hb
  intro i
  by_cases hi : i.castSucc < k
  · exact Or.inl ⟨G.mono hi, rfl, ite_eq_left hi⟩
  · exact Or.inr (Or.inl ⟨G.mono (not_lt.mp hi), rfl, ite_eq_right hi⟩)

lemma split_local (hb : P.m ⊥ = 0) (p) (i) (u : ∀ i, G.Cell i)
    (hu : ∀ j, j ≠ i → u j = ⊥) :
    (P.split G v).one u p =
      (P.one (u i).val p).split G (lower v i.castSucc p) := by
  apply split_lift _ _ _ _ _ _ _ hb
  intro j
  rcases lt_trichotomy j i with h|rfl|h
  · exact Or.inl ⟨(G.hi_le_lo h).trans (u i).lower,
      hu j h.ne, ite_eq_left h⟩
  · exact Or.inr (Or.inr ⟨rfl, ite_eq_right (lt_irrefl _)⟩)
  · exact Or.inr (Or.inl ⟨(u i).upper.trans (G.hi_le_lo h),
      hu j h.ne', ite_eq_right h.not_gt⟩)

lemma split_disjoint (x y z : ∀ i, G.Cell i)
    (h : ∀ i, x i = z i ∧ y i = ⊥ ∨ x i = ⊥ ∧ y i = z i)
    (p : Lor α) :
    (P.split G v).one z p = ((P.split G v).one x p).one y p := by
  have hr (u : ∀ i, G.Cell i) : rk (u ⊓ z) = rk (u ⊓ x) + rk (u ⊓ y) := by
    rw [rk_pi, rk_pi (u ⊓ x), rk_pi (u ⊓ y), ←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h i with ⟨hx,hy⟩|⟨hx,hy⟩ <;> simp [hx,hy]
  have hd : y ⊓ x = ⊥ := by
    funext i
    rcases h i with ⟨hx,hy⟩|⟨hx,hy⟩ <;> simp [hx,hy]
  have hm : (P.split G v).m z = (P.split G v).m x + (P.split G v).m y := by
    simp only [split,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h i with ⟨hx,hy⟩|⟨hx,hy⟩ <;> simp [hx,hy]
  apply Packet.ext
  · funext u; simp [one,hr,add_smul,add_assoc]
  · have ht : rk z = rk x + rk y := by simpa using hr ⊤
    simp [one,dot,hd,hm,ht]; ring

variable (reg : L → Prop) (A : Lor α → Prop) (S : (α → ℝ) → Prop)

def Allow (reg : L → Prop) (A : Lor α → Prop) (x : L) (p : Lor α) : Prop :=
  reg x ∧ A p

def GradeDomain (u : ∀ i, G.Cell i) : Prop :=
  ∀ i, reg (u i).val

structure Lifting : Prop where
  bot : P.m ⊥ = 0
  chain : ∀ i, reg (G.cut i)
  sub : ∀ {a p}, S a → A p → S (a - p.2.2)
  cover : ∀ a, S a → ∃ s t, A (s,t,a)

def Liftable (R : Packet (∀ i, G.Cell i) α) : Prop :=
  ∃ Q w, P.Reach (Allow reg A) Q ∧ (∀ i, S (w i).2.2) ∧ R = Q.split G w

variable {P G reg A S}

namespace Lifting

variable (h : Lifting P G reg A S)
include h

omit [Fintype α] [Ranked L] [CutOK L] in
lemma lower_support (hv : ∀ i, S (v i).2.2) (k) {p} (hp : A p) (i) :
    S (lower v k p i).2.2 := by
  unfold lower
  split
  · exact h.sub (hv i) hp
  · exact hv i

lemma lift_one {R} (hR : Liftable P G reg A S R)
    {u} (hu : GradeDomain G reg u) {p} (hp : A p) :
    Liftable P G reg A S (R.one u p) := by
  let proj (s : Finset (Fin n)) (i) := if i ∈ s then u i else ⊥
  suffices ∀ s, Liftable P G reg A S (R.one (proj s) p) by
    simpa [proj] using this Finset.univ
  obtain ⟨Q,w,hQ,hw,rfl⟩ := hR
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [show proj ∅ = ⊥ by funext i; simp [proj], one_bot (split_bot ..)]
    exact ⟨Q,w,hQ,hw,rfl⟩
  | insert i s hi ih =>
    rw [split_disjoint _ _ _ (proj s) (proj {i}) _ (by
      intro j
      by_cases hj : j = i
      · subst j; right; simp [proj,hi]
      · left; simp [proj,hj])]
    obtain ⟨Q',w',hQ',hw',he⟩ := ih
    rw [he, split_local _ _ _ (hQ'.bot h.bot) p i _ (by
      intro j hj; simp [proj,hj])]
    have hreg : reg (proj {i} i).val := by simpa [proj] using hu i
    exact ⟨_,_,hQ'.one ⟨hreg,hp⟩, h.lower_support _ hw' _ hp,rfl⟩

lemma lift (hv : ∀ i, S (v i).2.2) {R}
    (hr : (P.split G v).Reach (Allow (GradeDomain G reg) A) R) :
    Liftable P G reg A S R := by
  induction hr with
  | refl => exact ⟨P,v,.refl,hv,rfl⟩
  | one _ hx ih => exact h.lift_one ih hx.1 hx.2

lemma axial {R} (hR : Liftable P G reg A S R) :
    ∃ Q, ∃ w : Fin n → Lor α, P.Reach (Allow reg A) Q ∧
      (∀ i, (w i).2.2 = 0) ∧ R = Q.split G w := by
  suffices ∀ k : Fin (n+1), ∃ Q, ∃ w : Fin n → Lor α,
      P.Reach (Allow reg A) Q ∧ (∀ i, S (w i).2.2) ∧ R = Q.split G w ∧
      ∀ i : Fin n, k ≤ i.castSucc → (w i).2.2 = 0 by
    obtain ⟨Q,w,hQ,-,rfl,he⟩ := this 0
    exact ⟨Q,w,hQ,fun i => he i (Fin.zero_le _),rfl⟩
  intro k
  induction k using Fin.reverseInduction with
  | last =>
    obtain ⟨Q,w,hQ,hw,he⟩ := hR
    exact ⟨Q,w,hQ,hw,he,fun i hi => ((Fin.castSucc_lt_last i).not_ge hi).elim⟩
  | cast i ih =>
    obtain ⟨Q,w,hQ,hw,he,hj⟩ := ih
    obtain ⟨s,t,hp⟩ := h.cover _ (hw i)
    refine ⟨_,_,hQ.one ⟨h.chain i.succ,hp⟩,h.lower_support _ hw i.succ hp,
      he.trans (split_lower _ _ _ (hQ.bot h.bot) i.succ _), ?_⟩
    intro j hij
    rcases (show i ≤ j from hij).eq_or_lt with rfl|hlt
    · rw [lower, ite_eq_left (by simp)]; exact sub_self _
    · have hj' : i.succ ≤ j.castSucc := hlt
      rw [lower, ite_eq_right hj'.not_gt]
      exact hj _ hj'
