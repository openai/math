module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Wallet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stencil
public import Mathlib.Algebra.Module.Prod

/-!
# Stock construction bookkeeping

Cost coordinates: box, degree (driver count), debt (minus-release).
Most costs have debt component zero.

`Shop.Earn` is a two-phase program specification:
* Spend `r` driver slots. Given any suitably primed wallet, arrive at a
  suitably finishing wallet descending to the input with a fixed degree
  penalty (proportional to `r`).
* Once that has been done, work from any paying wallet, possibly with new
  instructions (e.g., negative debt component promised to the customer).
  Now no degree penalty allowed but an extra debt penalty.

This packages running a substitution table in ordinary mode, then running
it again in extraction mode after having already obtained ordinary tokens.
Programs compose.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock

abbrev Cost (ι : Type) := Box ι × ℝ × ℝ
abbrev Purse (ι R : Type) [CommSemiring R] := Wallet (Cost ι) R

variable {ι R : Type}

/-- Extra degree. -/
def count (r : ℝ) : Cost ι := (0,r,0)
/-- Extra debt. -/
def debt (r : ℝ) : Cost ι := (0,0,r)

lemma count_mono : Monotone (count (ι := ι)) := fun _ _ h => ⟨le_rfl, h, le_rfl⟩
lemma debt_mono : Monotone (debt (ι := ι)) := fun _ _ h => ⟨le_rfl, le_rfl, h⟩

lemma count_zero : count (ι := ι) 0 = 0 := rfl
lemma debt_zero : debt (ι := ι) 0 = 0 := rfl

lemma count_add (x y : ℝ) :
    count (ι := ι) (x+y) = count x + count y := by simp [count]
lemma debt_add (x y : ℝ) :
    debt (ι := ι) (x+y) = debt x + debt y := by simp [debt]
lemma count_nsmul (n : ℕ) (x : ℝ) :
    count (ι := ι) (n * x) = n • count x := by simp [count, nsmul_eq_mul]
lemma debt_nsmul (n : ℕ) (x : ℝ) :
    debt (ι := ι) (n * x) = n • debt x := by simp [debt, nsmul_eq_mul]

/-- A condition across both phases. -/
structure Goal (ι R : Type) [CommSemiring R] where
  atPhase : Bool → Purse ι R → Prop
  keep {b W W'} : atPhase b W → W ≤ W' → atPhase b W'

namespace Goal

variable [CommSemiring R]

instance : CoeFun (Goal ι R) (fun _ => Bool → Purse ι R → Prop) := ⟨atPhase⟩

instance : Top (Goal ι R) := ⟨⟨fun _ _ => True, fun _ _ => trivial⟩⟩

instance : Min (Goal ι R) :=
  ⟨fun P Q => ⟨fun b W => P b W ∧ Q b W, fun h k => ⟨P.keep h.1 k,Q.keep h.2 k⟩⟩⟩

def buy (x : R) (c : Bool → Cost ι) : Goal ι R :=
  ⟨fun b W => W.has x (c b), fun h k => k h⟩

/-- Forgetting second phase. -/
def plain (P : Goal ι R) : Goal ι R :=
  ⟨fun _ => P false, fun h k => P.keep h k⟩

end Goal

/-- Base wallet includes the free monomials.
Cap guards actual supports of every operation in ordinary phase. -/
structure Shop (ι R : Type) [CommSemiring R] where
  base : Purse ι R
  cap : Purse ι R
  small : R → Prop
  penalty : ℝ
  leak : ℝ
  penalty_nonneg : 0 ≤ penalty
  leak_nonneg : 0 ≤ leak

namespace Shop

variable [CommSemiring R] (s : Shop ι R)

/-- Achieve Q from P spending r. -/
def Earn (r : ℝ) (P Q : Goal ι R) : Prop :=
  ∃ g : Finset R, g.card ≤ r ∧ (∀ x ∈ g, s.small x) ∧
    ∀ W : Purse ι R, s.base ≤ W → W ≤ s.cap →
      (∀ x ∈ g, W.has x (count 1)) → P false W →
      ∃ W', W.Step W' (count (r * s.penalty)) ∧ W' ≤ s.cap ∧ Q false W' ∧
        ∀ U, W' ≤ U → P true U →
          ∃ U', U.Step U' (debt (r * s.leak)) ∧ Q true U'

variable {s} {r r' : ℝ} {P Q P' Q' : Goal ι R}

lemma Earn.nonneg (h : s.Earn r P Q) : 0 ≤ r := by
  obtain ⟨g,hg,_⟩ := h
  exact (Nat.cast_nonneg _).trans hg

lemma Earn.mono (h : s.Earn r P Q) (hr : r ≤ r') : s.Earn r' P Q := by
  obtain ⟨g,hg,hgs,h⟩ := h
  refine ⟨g,hg.trans hr,hgs,?_⟩
  intro W hb hc hi hp
  obtain ⟨W',he,hc',hq,h⟩ := h W hb hc hi hp
  refine ⟨W',he.mono (count_mono (mul_le_mul_of_nonneg_right hr s.penalty_nonneg)),hc',hq,?_⟩
  intro U hU hP
  obtain ⟨U',he',hQ⟩ := h U hU hP
  exact ⟨U',he'.mono (debt_mono (mul_le_mul_of_nonneg_right hr s.leak_nonneg)),hQ⟩

lemma Earn.trans (h : s.Earn r P Q) (k : s.Earn r' Q Q') :
    s.Earn (r+r') P Q' := by
  classical
  obtain ⟨g,hg,hgs,h⟩ := h
  obtain ⟨g',hg',hgs',k⟩ := k
  have c : ((g ∪ g').card : ℝ) ≤ g.card + (g'.card : ℝ) := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (Finset.card_union_le ..)
  refine ⟨g ∪ g', c.trans (add_le_add hg hg'), ?_, ?_⟩
  · intro x hx
    exact (Finset.mem_union.mp hx).elim (hgs x) (hgs' x)
  intro W hb hc hi hp
  obtain ⟨Y,he,hcy,hq,h⟩ := h W hb hc (fun x hx => hi x (Finset.mem_union_left _ hx)) hp
  obtain ⟨W',he',hc',hq',k⟩ := k Y (hb.trans he.inc) hcy
    (fun x hx => he.inc (hi x (Finset.mem_union_right _ hx))) hq
  simp only [add_mul, count_add, debt_add]
  refine ⟨W',he.trans he',hc',hq',?_⟩
  intro U hU hP
  obtain ⟨V,hev,hQ⟩ := h U (he'.inc.trans hU) hP
  obtain ⟨U',heu,hQ'⟩ := k V (hU.trans hev.inc) hQ
  exact ⟨U',hev.trans heu,hQ'⟩

lemma earn_drivers (g : Finset R) (hr : g.card ≤ r) (hgs : ∀ x ∈ g, s.small x)
    (h : ∀ b W, s.base ≤ W → (∀ x ∈ g, W.has x (count 1)) → P b W → Q b W) :
    s.Earn r P Q := by
  have hr' : 0 ≤ r := (Nat.cast_nonneg _).trans hr
  refine ⟨g,hr,hgs,?_⟩
  intro W hb hc hi hp
  refine ⟨W, (Wallet.Step.refl W).mono
    (count_mono (mul_nonneg hr' s.penalty_nonneg)), hc, h false W hb hi hp, ?_⟩
  intro U hU hP
  exact ⟨U, (Wallet.Step.refl U).mono
    (debt_mono (mul_nonneg hr' s.leak_nonneg)),
    h true U (hb.trans hU) (fun x hx => hU (hi x hx)) hP⟩

lemma earn_driver {x : R} (hx : s.small x) :
    s.Earn 1 ⊤ (.buy x fun _ => count 1) := by
  refine earn_drivers {x} (by simp) (by simpa) ?_
  exact fun _ _ _ hi _ => hi x (Finset.mem_singleton_self x)

lemma earn_free (h : ∀ b W, s.base ≤ W → P b W → Q b W) : s.Earn 0 P Q :=
  earn_drivers ∅ (by simp) (by simp) fun b W hb _ => h b W hb

lemma Earn.imp (h : s.Earn r P Q)
    (k : ∀ b W, s.base ≤ W → Q b W → Q' b W) : s.Earn r P Q' := by
  simpa only [add_zero] using h.trans (earn_free k)

lemma Earn.of (h : s.Earn r P Q)
    (k : ∀ b W, s.base ≤ W → P' b W → P b W) : s.Earn r P' Q := by
  simpa only [zero_add] using (earn_free k).trans h

lemma Earn.of_top (h : s.Earn r ⊤ Q) : s.Earn r P Q :=
  h.of (fun _ _ _ _ => trivial)

lemma Earn.remember (h : s.Earn r P Q) : s.Earn r P (P ⊓ Q) := by
  obtain ⟨g,hg,hgs,h⟩ := h
  refine ⟨g,hg,hgs,?_⟩
  intro W hb hc hi hp
  obtain ⟨W',he,hc',hq,h⟩ := h W hb hc hi hp
  refine ⟨W',he,hc',⟨P.keep hp he.inc,hq⟩,?_⟩
  intro U hU hP
  obtain ⟨U',he',hQ⟩ := h U hU hP
  exact ⟨U',he',⟨P.keep hP he'.inc,hQ⟩⟩

lemma Earn.combine (h : s.Earn r P Q) (k : s.Earn r' P Q') :
    s.Earn (r+r') P (Q ⊓ Q') :=
  (h.remember.trans ((k.of (P' := P ⊓ Q) fun _ _ _ hp => hp.1).remember)).imp
    fun _ _ _ h => ⟨h.1.2,h.2⟩

lemma Earn.plain (h : s.Earn r P Q) : s.Earn r P.plain Q.plain := by
  have hr := mul_nonneg h.nonneg s.leak_nonneg
  obtain ⟨g,hg,hgs,h⟩ := h
  refine ⟨g,hg,hgs,?_⟩
  intro W hb hc hi hp
  obtain ⟨W',he,hc',hq,_⟩ := h W hb hc hi hp
  exact ⟨W',he,hc',hq,
    fun U hU _ => ⟨U, (Wallet.Step.refl U).mono (debt_mono hr), Q.keep hq hU⟩⟩

/-- Buy a row token. Provision its pivot via the precondition.
Its bonus controls how much debt we can pre-credit in extraction mode. -/
lemma earn_pivot {x : R} (c : Bool → Cost ι) {m : ℕ} (hm : 0 < m)
    {g : ℝ} (hg : 0 ≤ g)
    (h0 : 0 ≤ c false)
    (h1 : c false ≤ c true + debt g)
    (hr : 1 ≤ r)
    (hdeg : m ≤ r * s.penalty)
    (hleak : m * g ≤ r * s.leak)
    (hx : s.small x) (hcap : s.cap.has x (c false))
    (pivot : ∀ b W, s.base ≤ W → P b W → W.has (x^m) (m • c b)) :
    s.Earn r P (.buy x c) := by
  refine ⟨{x},by simpa,by simpa,?_⟩
  intro W hb hc hi hp
  have hi' := hi x (Finset.mem_singleton_self x)
  have he := Wallet.step_adjoin hm (count_mono zero_le_one)
    (W.mono hi' (le_add_of_nonneg_left h0)) (pivot false W hb hp)
  rw [← count_nsmul, mul_one] at he
  refine ⟨_, he.mono (count_mono hdeg),Wallet.adjoin_le hc hcap,Wallet.in_adjoin,?_⟩
  intro U hU hP
  have he' := Wallet.step_adjoin hm (debt_mono hg)
    (U.mono (hU Wallet.in_adjoin) h1)
    (pivot true U (hb.trans (he.inc.trans hU)) hP)
  rw [← debt_nsmul] at he'
  exact ⟨_,he'.mono (debt_mono hleak),Wallet.in_adjoin⟩

end Shop

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
