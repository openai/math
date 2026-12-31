module

public import Mathlib.Analysis.Complex.Circle
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Interpolating between real weights and the weight circle -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open Multiplicative Complex

abbrev Grain := ℂ × Multiplicative ℤ

def evalGrain (s : ℂ) : Grain →* ℂ where
  toFun a := exp (a.2.toAdd * s) * a.1
  map_one' := by simp
  map_mul' a b := by simp [add_mul, exp_add]; ring

/-- Two multisets of eigenvalues (varying over real times and over the
circle respectively) related by analytic continuation of the weight powers. -/
def Mirrored (x : ℝ → Multiset ℂ) (y : Circle → Multiset ℂ) : Prop :=
  ∃ u : Multiset Grain, (∀ t : ℝ, x t = u.map (evalGrain (t/2))) ∧
    ∀ t : ℝ, y (Circle.exp t) = u.map (evalGrain (t * I))

namespace Mirrored

open Extensions

variable {x x' : ℝ → Multiset ℂ} {y y' : Circle → Multiset ℂ}

lemma origin (h : Mirrored x y) : x 0 = y 1 := by
  obtain ⟨u,hx,hy⟩ := h
  simpa [hx] using (hy 0).symm

lemma pure (w : ℤ) (r : Multiset ℂ)
    (hx : ∀ t, x t = r.map (exp (-((w : ℂ)/2) * t) * ·))
    (hy : ∀ z, y z = r.map ((z : ℂ) ^ (-w) * ·)) : Mirrored x y := by
  refine ⟨r.map (·, ofAdd (-w)), fun t => ?_, fun t => ?_⟩
  · rw [hx]
    have he : -((w : ℂ)/2) * t = ((-w : ℤ) : ℂ) * (t/2) := by push_cast; ring
    rw [he, Multiset.map_map]
    rfl
  · rw [hy, Circle.coe_exp, ← exp_int_mul, Multiset.map_map]
    rfl

lemma constant (r : Multiset ℂ) : Mirrored (fun _ => r) (fun _ => r) :=
  pure 0 r (by simp) (by simp)

lemma add (h : Mirrored x y) (h' : Mirrored x' y') :
    Mirrored (fun t => x t + x' t) (fun z => y z + y' z) := by
  obtain ⟨u,hx,hy⟩ := h
  obtain ⟨v,hx',hy'⟩ := h'
  exact ⟨u+v, by simp [hx, hx'], by simp [hy, hy']⟩

lemma tensor (h : Mirrored x y) (h' : Mirrored x' y') :
    Mirrored (fun t => (x t).tensor (x' t)) (fun z => (y z).tensor (y' z)) := by
  obtain ⟨u,hx,hy⟩ := h
  obtain ⟨v,hx',hy'⟩ := h'
  refine ⟨u.tensor v, fun t => ?_, fun t => ?_⟩ <;> dsimp only
  · rw [hx, hx', Multiset.map_tensor _ _ _ (map_mul _)]
  · rw [hy, hy', Multiset.map_tensor _ _ _ (map_mul _)]

lemma inv (h : Mirrored x y) :
    Mirrored (fun t => (x t).map (·⁻¹)) (fun z => (y z).map (·⁻¹)) := by
  obtain ⟨u,hx,hy⟩ := h
  have he (s : ℂ) (a : Grain) : evalGrain s a⁻¹ = (evalGrain s a)⁻¹ := by
    simp [evalGrain, exp_neg, mul_comm]
  exact ⟨u.map (·⁻¹), by simp [hx, he], by simp [hy, he]⟩

lemma exterior_map {A B : Type*} [CommMonoid A] [CommMonoid B]
    (n : ℕ) (u : Multiset A) (f : A →* B) :
    ((u.map f).powersetCard n).map Multiset.prod =
      ((u.powersetCard n).map Multiset.prod).map f := by
  simp [Multiset.powersetCard_map, map_multiset_prod]

lemma exterior (h : Mirrored x y) (n : ℕ) :
    Mirrored (fun t => ((x t).powersetCard n).map Multiset.prod)
      (fun z => ((y z).powersetCard n).map Multiset.prod) := by
  obtain ⟨u,hx,hy⟩ := h
  exact ⟨(u.powersetCard n).map Multiset.prod,
    fun _ => by simp only [hx, exterior_map],
    fun _ => by simp only [hy, exterior_map]⟩

open Topology Filter

private def total (u : Multiset Grain) (s : ℂ) := (u.map (evalGrain s)).sum

private lemma entire (u : Multiset Grain) : AnalyticOnNhd ℂ (total u) Set.univ := by
  intro z _
  unfold total
  induction u using Multiset.induction with
  | empty => simpa using analyticAt_const
  | cons a u ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine AnalyticAt.add ?_ ih
    exact (analyticAt_const.mul analyticAt_id).cexp.mul analyticAt_const

private lemma extend {u v : Multiset Grain} (b : ℝ → ℂ) (hb : Continuous b)
    (hi : Function.Injective b) (h : ∀ t, total u (b t) = total v (b t)) :
    total u = total v := by
  have ht : Tendsto b (𝓝[≠] 0) (𝓝[≠] (b 0)) :=
    hb.continuousWithinAt.tendsto_nhdsWithin (fun _ hx => hi.ne hx)
  exact (entire u).eq_of_frequently_eq (entire v) (ht.frequently (.of_forall h))

lemma transfer (h : Mirrored x y) (h' : Mirrored x' y') :
    (∀ t, (x t).sum = (x' t).sum) ↔ (∀ z, (y z).sum = (y' z).sum) := by
  obtain ⟨u,hx,hy⟩ := h
  obtain ⟨v,hx',hy'⟩ := h'
  rw [Circle.exp_surjective.forall]
  simp only [hx, hx', hy, hy']
  change (∀ t : ℝ, total u (t/2) = total v (t/2)) ↔
    (∀ t : ℝ, total u (t*I) = total v (t*I))
  constructor
  · exact fun he _ => congrFun (extend (fun t => t/2) (by fun_prop)
      (fun _ _ he => by simpa using he) he) _
  · exact fun he _ => congrFun (extend (fun t => t*I) (by fun_prop)
      (fun _ _ he => by simpa using he) he) _

end Mirrored

end OAI.NumberTheory.Langlands.BlochKato.GCC
