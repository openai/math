module
public import OAI.NumberTheory.RankCircuits.Leaf.Mismatch
public import OAI.NumberTheory.RankCircuits.Leaf.Shunt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.AEP
open Equiv
open scoped Classical
open Leaf

variable {P A B C D : Type} [Finite P] [Nonempty P]

/-- Fraction mismatch. -/
def miss (x y : P → A) := (unif P).event (fun p => x p ≠ y p)

/-- x is approximately a function of y. -/
def Costs (x : P → A) (y : P → B) (ε : ℝ) :=
  ∃ f : B → A, miss x (f ∘ y) ≤ ε

section
variable (x y z : P → A)

lemma miss_triangle : miss x z ≤ miss x y + miss y z := by
  unfold miss Prob.event
  rw [← Prob.avg_add]
  apply Prob.avg_mono; intro p
  by_cases a : x p = y p
  · by_cases b : y p = z p <;> simp [a,b]
  rw [ite_eq_left a]
  split_ifs <;> norm_num

lemma miss_map (f : A → B) : miss (f ∘ x) (f ∘ y) ≤ miss x y :=
  Prob.event_mono _ fun _ h e => h (congrArg f e)

lemma miss_symm : miss x y = miss y x := by simp only [miss]; simp [ne_comm]

lemma miss_self : miss x x = 0 := by simp [miss,Prob.event]

lemma tv_le_miss : (law x).tv (law y) ≤ miss x y := by
  apply Prob.tv_le; intro s
  unfold law miss Prob.event
  rw [Prob.avg_map,Prob.avg_map,← Prob.avg_sub]
  apply Prob.avg_mono; intro p
  by_cases e : x p = y p
  · simp [e]
  rw [ite_eq_left e]
  split_ifs <;> norm_num

lemma miss_pull [Finite B] [Nonempty B] {f : B → P} (u : Uniform f) :
    miss (x ∘ f) (y ∘ f) = miss x y :=
  congrArg (fun p => p.event (fun i => x i ≠ y i)) u
end

namespace Costs
variable {x : P → A} {y : P → B} {z : P → C} {ε δ : ℝ}

lemma mono (h : Costs x y ε) (le : ε ≤ δ) : Costs x y δ :=
  h.imp fun _ e => e.trans le

lemma of (h : Factors x y) : Costs x y 0 := by
  obtain ⟨f,rfl⟩ := h.extract
  exact ⟨f,(miss_self _).le⟩

lemma trans (h : Costs x y ε) (k : Costs y z δ) : Costs x z (ε+δ) := by
  obtain ⟨f,h⟩ := h; obtain ⟨g,k⟩ := k
  exact ⟨f ∘ g, (miss_triangle x (f ∘ y) _).trans (add_le_add h ((miss_map y (g ∘ z) f).trans k))⟩

lemma pull [Finite D] [Nonempty D] (h : Costs x y ε) {f : D → P} (u : Uniform f) :
    Costs (x ∘ f) (y ∘ f) ε := by
  obtain ⟨g,h⟩ := h
  exact ⟨g,(miss_pull x (g ∘ y) u).le.trans h⟩

end Costs

/-- Couple by permutation; mismatch at most twice TV. -/
lemma couple [Finite A] (x y : P → A) :
    ∃ e : Perm P, miss x (y ∘ e) ≤ 2 * (law x).tv (law y) := by
  let := Fintype.ofFinite P
  let := Fintype.ofFinite A
  obtain ⟨e,h⟩ := couple_perm x y
  refine ⟨e,?_⟩
  rw [miss,Prob.event_eq,avg_unif]
  apply h.trans
  suffices hi : ∀ p q : Prob A, ∑ a, |p.mass a - q.mass a| ≤ 2 * p.tv q from hi _ _
  intro p q
  set s := fun a => p.mass a ≥ q.mass a
  have eq : (∑ a, |p.mass a - q.mass a|) =
      2*(p.event s - q.event s) - ((∑ a, p.mass a) - ∑ a, q.mass a) := by
    rw [Prob.event_eq,Prob.event_eq, Prob.avg_eq_sum, Prob.avg_eq_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split
    · rename_i h
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rename_i h
      rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]
      ring
  rw [eq,p.sum_mass,q.sum_mass,sub_self,sub_zero]
  exact le_rfl

/-- Exact coupling moving only mismatches. -/
lemma minimal_move (x y : P → A) (h : law x = law y) :
    ∃ e : Perm P, x ∘ e = y ∧ miss (e : P → P) id ≤ miss x y := by
  let mark p := if x p = y p then some p else none
  have k : law (fun p => (x p,mark p)) = law (fun p => (y p,mark p)) := by
    apply Prob.ext; intro f; apply sub_eq_zero.mp
    let g a := f (a, none)
    have eq : (law x).avg g - (law y).avg g = 0 := by rw [h,sub_self]
    refine Eq.trans ?_ eq
    simp only [law,Prob.avg_map,← Prob.avg_sub]
    apply Prob.avg_congr
    intro p
    by_cases b : x p = y p <;> simp [g,mark,b]
  obtain ⟨e,t⟩ := perm_of_law k
  refine ⟨e,funext fun p => (Prod.mk.inj (t p)).1, Prob.event_mono _ fun p ne eq => ne ?_⟩
  have u := (Prod.mk.inj (t p)).2
  by_cases b : x (e p) = y (e p) <;> simp [mark,b,eq] at u
  exact u

variable [Finite A] [Nonempty A]

lemma has_unif (dvd : Nat.card A ∣ Nat.card P) : ∃ f : P → A, Uniform f := by
  obtain ⟨n,h⟩ := dvd
  obtain ⟨e⟩ : Nonempty (P ≃ A × Fin n) := Finite.card_eq.mp (by simp [h])
  let : Nonempty (Fin n) := ⟨(e (Classical.arbitrary _)).2⟩
  exact ⟨_, (Uniform.equiv e).comp Uniform.fst⟩

/-- For approximately nested balanced readings, repair by precomposition
with a permutation of small support. -/
lemma Costs.repair [Finite B] [Nonempty B]
    {x : P → A} {y : P → B} {ε}
    (h : Costs x y ε)
    (ux : Uniform x) (uy : Uniform y) (dvd : Nat.card A ∣ Nat.card B) :
    ∃ e : Perm P, Factors (x ∘ e) y ∧ miss (e : P → P) id ≤ 3*ε := by
  obtain ⟨f,c⟩ := h
  obtain ⟨g,ug⟩ := has_unif dvd
  obtain ⟨a,m⟩ := couple f g
  have b : (law f).tv (law g) ≤ ε := by
    rw [show law g = law x from ug.trans ux.symm, ← uy.map f, Prob.tv_comm]
    exact (tv_le_miss x (f ∘ y)).trans c
  have u := uy.comp ((Uniform.equiv a).comp ug)
  obtain ⟨e,t,s⟩ := minimal_move x ((g ∘ a) ∘ y) (ux.trans u.symm)
  refine ⟨e,?_,s.trans ?_⟩
  · rw [t]
    exact fun _ _ => congrArg (g ∘ a)
  · apply (miss_triangle x (f ∘ y) _).trans
    rw [miss_pull f (g ∘ a) uy]
    linarith
