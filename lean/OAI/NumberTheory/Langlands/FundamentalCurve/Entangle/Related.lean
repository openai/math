module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Bundle
import OAI.NumberTheory.Langlands.Degree.CompatEnergy
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Lovasz

/-! Compatibility accounting, especially with bonuses. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal
open scoped NNReal

universe u

/-- Scalar input to joining: symmetry of compatibility. -/
class CompatSymmetry : Prop where
  flip {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
    {D E : Degree L} {c : ℝ} :
    D.Compat E c → D.hn.L2 → E.hn.L2 → E.Compat D c

namespace Join

variable {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Compatible pair at finite energy. -/
structure Related (D E : Degree L) (c : ℝ) : Prop where
  compat : D.Compat E c
  first : D.hn.L2
  second : E.hn.L2

variable {D E F : Degree L} {c c' : ℝ}

lemma finite_zero : (0 : Degree L).hn.L2 := by
  rw [Degree.hn_zero]
  exact Score.bounded_zero.l2

lemma finite_add (hd : D.hn.L2) (he : E.hn.L2) : (D+E).hn.L2 :=
  D.hn_l2_add hd he

lemma finite_smul (hd : D.hn.L2) (s : ℝ≥0) : (s • D).hn.L2 :=
  D.hn_l2_smul hd s

lemma finite_cut (x : L) : (Degree.cut x).hn.L2 := by
  rw [Degree.hn_cut]
  exact (Score.bounded_ind x).l2

lemma finite_sum {I : Type} [Fintype I] {F : I → Degree L}
    (h : ∀ i, (F i).hn.L2) : (∑ i, F i).hn.L2 := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact finite_zero
  | @insert i S hi ih => rw [Finset.sum_insert hi]; exact finite_add (h _) ih

variable {K : Type} [Fintype K]

lemma finite_bonus (u : K → L) (s : K → ℝ≥0) : (bonusDeg u s).hn.L2 :=
  finite_sum fun i => finite_smul (finite_cut (u i)) _

namespace Related

lemma zero (hd : D.hn.L2) : Related D 0 0 := ⟨D.compat_zero_right,hd,finite_zero⟩

lemma cut {x : L} (hd : D.hn.L2) (hc : D x = (c:EReal)) :
    Related D (Degree.cut x) c := by
  refine ⟨?_,hd,finite_cut _⟩
  rw [← Score.degree_ind]
  apply D.compat_pairing hd ⟨_,(Score.bounded_ind x).l2⟩
  change ↑c ≤ D.lovasz (Score.ind x)
  rw [D.lovasz_ind, hc]

lemma mono (h : Related D E c) (hc : c' ≤ c) :
    Related D E c' := ⟨h.compat.mono hc,h.first,h.second⟩

lemma add (h : Related D E c) (h' : Related D F c') :
    Related D (E+F) (c+c') :=
  ⟨h.compat.add_right h'.compat h.second h'.second,
    h.first,finite_add h.second h'.second⟩

lemma smul (h : Related D E c) (s : ℝ≥0) :
    Related D (s • E) (s*c) :=
  ⟨h.compat.smul_right s,h.first,finite_smul h.second s⟩

lemma sum (hd : D.hn.L2) {F : K → Degree L} {f : K → ℝ}
    (h : ∀ i, Related D (F i) (f i)) :
    Related D (∑ i, F i) (∑ i, f i) := by
  classical
  induction (Finset.univ : Finset K) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero hd
  | @insert i S hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma bonus (hd : D.hn.L2) {u : K → L} {d : L → ℝ}
    (h : ∀ i, D (u i) = d (u i)) (s : K → ℝ≥0) :
    Related D (bonusDeg u s) (∑ i, s i * d (u i)) :=
  sum hd fun i => (cut hd (h i)).smul _

lemma rectangle (h : Related D E c) (t : ℝ≥0) :
    D.energy.toReal + 2*t*c ≤ (D + t • E).energy.toReal := by
  have ht := h.smul t
  have hp : 0 ≤ (t • E).energy.toReal := ENNReal.toReal_nonneg
  linear_combination ht.compat.energy_add ht.first ht.second + hp

variable [CompatSymmetry.{u}]

lemma sym (h : Related D E c) : Related E D c :=
  ⟨CompatSymmetry.flip h.compat h.first h.second,h.second,h.first⟩

lemma both {I J : Type} [Fintype I] [Fintype J]
    {F : I → Degree L} {G : J → Degree L} {c : I → J → ℝ}
    (hf : ∀ i, (F i).hn.L2) (hg : ∀ j, (G j).hn.L2)
    (h : ∀ i j, Related (F i) (G j) (c i j)) :
    Related (∑ i, F i) (∑ j, G j) (∑ i, ∑ j, c i j) :=
  (sum (finite_sum hg) (fun i => (sum (hf i) (h i)).sym)).sym

lemma charge (h : Related D E c)
    {u : K → L} {d e : L → ℝ} (hd : ∀ i, D (u i) = d (u i)) (he : ∀ i, E (u i) = e (u i))
    (s t : K → ℝ≥0) :
    Related (D + bonusDeg u s) (E + bonusDeg u t)
      (c + sideCost u d (fun i => s i) e (fun i => t i)) := by
  have h' := h.add (bonus h.first hd t)
  have he' (i) : (E + bonusDeg u t) (u i) =
      (e + Chart.bill u (fun j => t j)) (u i) := by
    rw [Degree.add_apply,he,bonusDeg_apply,Pi.add_apply,EReal.coe_add]
  convert (h'.sym.add (bonus h'.second he' s)).sym using 1
  simp only [sideCost,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  abel

end Related

/-- Compatibility at some rate. -/
def Compatible (D E : Degree L) := ∃ c, Related D E c

namespace Compatible

lemma second (h : Compatible D E) : E.hn.L2 := h.choose_spec.second
lemma first (h : Compatible D E) : D.hn.L2 := h.choose_spec.first

lemma add (h : Compatible D E) (g : Compatible D F) : Compatible D (E+F) :=
  ⟨_,h.choose_spec.add g.choose_spec⟩

lemma smul (h : Compatible D E) (s : ℝ≥0) : Compatible D (s • E) :=
  ⟨_,h.choose_spec.smul s⟩

lemma sum (hd : D.hn.L2) {F : K → Degree L} (h : ∀ i, Compatible D (F i)) :
    Compatible D (∑ i, F i) :=
  ⟨_,Related.sum hd (fun i => (h i).choose_spec)⟩

lemma sym [CompatSymmetry.{u}] (h : Compatible D E) : Compatible E D :=
  ⟨_,h.choose_spec.sym⟩
