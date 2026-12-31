module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Badge
import Mathlib.Tactic.Module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic

/-!
# Drop propagation by short chord

The earlier scales are frozen bigger than all later scales. Suppose we
already have the drop bound with all later scales zero. Then we can
release the later scales from fastest to slowest: at fixed new scale
pull back a small fraction from new scale zero, with the controls set
to average to the desired control. The other endpoint, at zero control,
is treated by **sublinearity**; the error can be made arbitrarily
small even after freezing this new scale.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Literal

variable {lens : Unit} [Observer lens]

open Thin Desk Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L]

def Drops (A : Stack V L) (r : ℝ) (u : Filter Scale) :=
  ∀ D, 0 < D → Reaches u (fun σ => (A σ 0).rate - (A σ (-D)).rate) (D*r)

def Same (n : ℕ) (x y : Scale) := ∀ i < n, x i = y i

def Taut (n : ℕ) (A : Stack V L) :=
  ∀ (t : ℝ) (x y : Scale), Same n x y → ∀ a b : ℝ,
    Pad.Arc t (A ((1-t) • x + t • y) ((1-t)*a + t*b)) (A x a) (A y b)

namespace Taut
variable {n : ℕ} {A B : Stack V L}

lemma sup (h : Taut n A) (k : Taut n B) : Taut n (A ⊔ B) :=
  fun _ _ _ e _ _ => (h _ _ _ e _ _).sup (k _ _ _ e _ _)

lemma bot : Taut n (⊥ : Stack V L) := fun _ _ _ _ _ _ => Pad.arc_const _ _

lemma pull (h : Taut n A) {M : Type} [Finite M] (f : M → L) :
    Taut n (fun x d => (A x d).pull f) :=
  fun _ _ _ e _ _ => (h _ _ _ e _ _).pull _


lemma lift (h : Taut n A) (d : Clock) : Taut n (liftBy d A) :=
  fun _ _ _ e _ _ => (h _ _ _ e _ _).vert (by simp [Clock.read])

lemma fixed (h : Stable A) (u : Scale.Uses n A) : Taut n A := by
  intro t x y e a b
  have eq : A ((1-t) • x + t • y) = A y :=
    u (fun i hi => by simp [e i hi]; ring)
  rw [eq,u e]
  exact h.arc _ _ _ _

lemma of_shape {a : Scale → Pad V L} (h : Desk.Shape a) :
    Taut n (fun σ _ => a σ) :=
  fun _ _ _ _ _ _ => h.arc _ _ _

end Taut

variable {A : Stack V L} {n : ℕ}

private def p (A : Stack V L) (σ : Scale) := (A σ 0).rate
private def d (A : Stack V L) (σ : Scale) (D : ℝ) := p A σ - (A σ (-D)).rate

private lemma chord (h : Sound A) (τ : Taut n A)
    (x : Scale) {v} (hv : Same n v 0)
    {t D : ℝ} (ht : 0 < t) (ht' : t < 1) (hD : 0 < D) :
    t * d A x (D/t) - t * (p A v + p A (-v)) ≤ d A (x+v) D := by
  let s := t / (1-t)
  have e := sub_pos.mpr ht'
  have hs : 0 < s := div_pos ht e
  have eq : (1-t) * s = t := mul_div_cancel₀ _ e.ne'
  have x' : Same n (x+v+s•v) x := fun i hi => by simp [hv i hi]
  have arc := τ t _ _ x' 0 (-(D/t))

  rw [mul_zero,zero_add,mul_neg,mul_div_cancel₀ _ ht.ne',
    smul_add,smul_smul,eq,
    show (1-t) • (x+v) + t • v + t • x = x+v by module] at arc
  have a := arc.rate_bound ⟨ht.le,ht'.le⟩ (h.nice _ _ (neg_nonpos.mpr hD.le)) (h.base _)
    (h.nice _ _ (neg_nonpos.mpr (by positivity)))
  have hi := h.shape.rate_add h.base (x+v) (s•v)
  have lo := h.shape.rate_add h.base (x+v) (-v)
  rw [h.shape.rate_scale h.base _ hs.le] at hi
  rw [add_neg_cancel_right] at lo
  unfold d p
  linear_combination a + (1-t)*hi + t*lo + (A v 0).rate*eq


omit [VerticalSystem] in
private lemma small {ε : ℝ} (he : 0 < ε) (C : ℝ) :
    ∃ t, 0 < t ∧ t < 1 ∧ t*C < ε := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 ∧ t*C < ε :=
    (gt_mem_nhds one_pos).and ((continuous_id'.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (show (0 : ℝ)*C < ε by simpa)))
  exact ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists


lemma Drops.release {r} (a : Drops A r (Scale.level n)) (h : Sound A)
    (τ : Taut n A) : Drops A r through := by
  have run (m) (hm : n ≤ m) : Drops A r (Scale.level m) := by
    induction m, hm using Nat.le_induction with
    | base => exact a
    | succ m hm ih =>
      intro D hD ε he
      rw [Scale.level]
      change ∀ᶠ k : ℕ in (Scale.free : Filter ℕ), ∀ᶠ x in (Scale.level m : Filter Scale),
        D*r-ε ≤ d A (x + (k:ℝ) • Scale.axis m) D
      refine Eventually.of_forall fun k => ?_
      let v := (k:ℝ) • Scale.axis m
      have hv : Same n v 0 := fun i hi => by simp [v,Scale.axis,(hi.trans_le hm).ne]
      obtain ⟨t,h1,h2,h3⟩ := small he (p A v + p A (-v) + 1)
      filter_upwards [ih (D/t) (by positivity) 1 one_pos] with x hx

      change _ ≤ d A x (D/t) at hx
      apply le_trans _ (chord h τ x hv h1 h2 hD)
      linear_combination t*hx + h3.le - r*(mul_div_cancel₀ D h1.ne')
  intro D hD ε he
  exact Scale.free_le_atTop ((eventually_ge_atTop n).mono fun _ hm => run _ hm D hD ε he)

lemma Drops.to_level {r} (a : Drops A r through) (u : Scale.Uses n A) :
    Drops A r (Scale.level n) := by
  intro D hD ε he
  exact (Scale.eventually_lex (n := n) (by intro x y e; dsimp; rw [u e])).mp (a D hD ε he)


def Compared (A : Stack V L) (c : ℝ) : Prop :=
  ∀ᶠ E in atTop, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ σ in through, V.M.Compare E (fun t => (A σ t).pack) (A σ 0).pack (c+ε)

namespace Compared
variable {B : Stack V L} {c d : ℝ}

lemma plain (h : ∀ E σ, V.M.Compare E (fun t => (A σ t).pack) (A σ 0).pack c) :
    Compared A c :=
  Eventually.of_forall fun E _ he => Eventually.of_forall fun σ => (h E σ).cost (by linarith)

lemma bot : Compared (⊥ : Stack V L) 0 :=
  plain fun _ _ => V.M.compare_one _

lemma sup (h : Compared A c) (k : Compared B d) : Compared (A ⊔ B) (c+d) := by
  filter_upwards [h,k] with E a b ε he
  filter_upwards [a _ (half_pos he),b _ (half_pos he)] with σ x y
  exact (x.mul y).cost (by linarith)

lemma lift (h : Compared A c) (y : Clock) : Compared (liftBy y A) c := by
  filter_upwards [h] with _ k ε he
  filter_upwards [k ε he] with σ a
  exact a.vert _

lemma pull (h : Compared A c) {M : Type} [Finite M] (f : M → L) :
    Compared (fun σ d => (A σ d).pull f) c := by
  filter_upwards [h] with _ k ε he
  filter_upwards [k ε he] with σ a
  exact a.pull f


lemma many {I : Type} [Fintype I] {X : I → Stack V L} {c : I → ℝ}
    (h : ∀ i, Compared (X i) (c i)) : Compared (⨆ i, X i) (∑ i, c i) := by
  classical
  have k (s : Finset I) : Compared (s.sup X) (∑ i ∈ s, c i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (@bot lens _ _ V L _)
    | insert i s hi ih => simpa [hi] using (h i).sup ih
  simpa [Finset.sup_eq_iSup] using k Finset.univ

lemma badge {c r} (h : Compared A (c+r)) (s : Sound A) (g : Drops A r through) :
    Badge A r c c := by
  refine ⟨s,g,h,?_⟩
  rw [sub_self]
  exact Eventually.of_forall fun E => Reaches.of_ge (Eventually.of_forall fun σ =>
    Finset.sum_nonneg fun _ _ => (s.base σ).loss_nonneg _)

end Compared

omit [VerticalSystem] in
lemma combine {X : Type*} {I : Type} [CompleteLattice X] [Finite I]
    (P : X → Prop) (bot : P ⊥) (sup : ∀ {x y}, P x → P y → P (x ⊔ y))
    {a : I → X} (h : ∀ i, P (a i)) : P (⨆ i, a i) := by
  classical
  cases nonempty_fintype I
  have k (s : Finset I) : P (s.sup a) := by
    induction s using Finset.induction_on with
    | empty => exact bot
    | insert i s _ ih => rw [Finset.sup_insert]; exact sup (h i) ih
  simpa [Finset.sup_eq_iSup] using k Finset.univ

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
