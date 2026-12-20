module

public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot

open Filter Topology

/-- Logarithmic billing on a monoid, with fixed floor on increments. -/
structure Invoice {M : Type*} [CommMonoid M] (l : M → ℝ) where
  cost : M → ℝ
  subadd (x y : M) : cost (x * y) ≤ cost x + cost y
  power (x : M) (n : ℕ) : cost (x ^ n) = n * cost x
  lower (x y : M) : cost x + l y ≤ cost (x * y)

namespace Invoice

variable {M : Type*} [CommMonoid M] {l : M → ℝ}

lemma one (f : Invoice l) : f.cost 1 = 0 := by simpa using f.power 1 0

lemma floor_le (f : Invoice l) (x : M) : l x ≤ f.cost x := by simpa [one] using f.lower 1 x

/-- Factor already billed additively. -/
def Additive (f : Invoice l) (x : M) := ∀ y, f.cost (x*y) = f.cost x + f.cost y

lemma add_one (f : Invoice l) : f.Additive 1 :=
  fun _ => by rw [one_mul, one, zero_add]

lemma Additive.mul {f : Invoice l} {x y : M} (hx : f.Additive x) (hy : f.Additive y) :
    f.Additive (x*y) := by
  intro z
  rw [mul_assoc, hx, hy, hx, add_assoc]

lemma Additive.pow {f : Invoice l} {x : M} (hx : f.Additive x) (n : ℕ) :
    f.Additive (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact add_one _
  | succ n ih => rw [pow_succ]; exact ih.mul hx

/-- Refinement preorder. -/
structure Step (f g : Invoice l) : Prop where
  le (x : M) : g.cost x ≤ f.cost x
  keep (x : M) : f.Additive x → g.Additive x ∧ g.cost x = f.cost x
  reservoir (s : Finset M) (ε : ℝ) (he : 0 < ε) :
    ∃ a : M, g.Additive a ∧ ∀ x ∈ s, f.cost (a*x) ≤ g.cost a + g.cost x + ε

lemma Step.refl (f : Invoice l) : Step f f where
  le _ := le_rfl
  keep _ h := ⟨h, rfl⟩
  reservoir _ _ he := ⟨1, add_one _, fun _ _ => by simpa [one] using he.le⟩

lemma Step.trans {f g h : Invoice l} (hfg : Step f g) (hgh : Step g h) : Step f h where
  le x := (hgh.le x).trans (hfg.le x)
  keep x hx := by
    obtain ⟨hy,e⟩ := hfg.keep x hx
    obtain ⟨hz,d⟩ := hgh.keep x hy
    exact ⟨hz,d.trans e⟩
  reservoir s ε he := by
    classical
    obtain ⟨b,hb,rb⟩ := hgh.reservoir s _ (half_pos he)
    obtain ⟨a,ha,ra⟩ := hfg.reservoir (s.image (b * ·)) _ (half_pos he)
    obtain ⟨hc,e⟩ := hgh.keep _ ha
    refine ⟨a*b,hc.mul hb,fun x hx => ?_⟩
    rw [mul_assoc, hc, e]
    linarith only [ra (b*x) (Finset.mem_image_of_mem _ hx), rb x hx]

instance : Preorder (Invoice l) where
  le := Step
  le_refl := Step.refl
  le_trans _ _ _ := Step.trans

/-- Stabilize the bill of a factor. -/
lemma stabilize (f : Invoice l) (z : M) :
    ∃ g : Invoice l, Step f g ∧ g.Additive z ∧ g.cost z = f.cost z := by
  let u x (n : ℕ) := f.cost (z^n*x) - f.cost (z^n)
  have anti x : Antitone (u x) := by
    refine antitone_nat_of_succ_le (fun n => ?_)
    have h := f.subadd z (z^n*x)
    rw [← mul_assoc, ← pow_succ'] at h
    dsimp only [u]
    rw [f.power z, f.power z, Nat.cast_succ]
    linarith only [h]
  have bd x : BddBelow (Set.range (u x)) :=
    ⟨l x, Set.forall_mem_range.mpr (fun n => by
      dsimp only [u]
      linarith only [f.lower (z^n) x])⟩
  let v x := ⨅ n, u x n
  have le x n : v x ≤ u x n := ciInf_le (bd _) n
  have lim x : Tendsto (u x) atTop (𝓝 (v x)) := tendsto_atTop_ciInf (anti x) (bd x)
  have one : v 1 = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (lim 1) tendsto_const_nhds
      (Eventually.of_forall fun n => by simp [u])
  let g : Invoice l := {
    cost := v
    subadd x y := by
      refine ge_of_tendsto ((lim x).add (lim y)) (Eventually.of_forall fun n => ?_)
      change v (x*y) ≤ u x n + u y n
      apply (le (x*y) (n+n)).trans
      have h := f.subadd (z^n*x) (z^n*y)
      rw [mul_mul_mul_comm, ← pow_add] at h
      simp only [u, f.power z, Nat.cast_add]
      linarith only [h]
    lower x y := by
      apply le_of_tendsto_of_tendsto ((lim x).add tendsto_const_nhds) (lim (x*y))
      refine Eventually.of_forall fun n => ?_
      simp only [u, ← mul_assoc]
      linarith only [f.lower (z^n*x) y]
    power x k := by
      rcases k.eq_zero_or_pos with e | hk
      · simp [e, one]
      have td : Tendsto (fun n : ℕ => n*k) atTop atTop :=
        tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hk) tendsto_id
      refine tendsto_nhds_unique_of_eventuallyEq ((lim (x^k)).comp td)
        (tendsto_const_nhds.mul (lim x)) (Eventually.of_forall fun n => ?_)
      change u (x^k) (n*k) = (k : ℝ) * u x n
      dsimp only [u]
      rw [pow_mul, ← mul_pow, f.power, f.power (z^n) k, mul_sub]
  }
  have make_add x (h : ∀ y, v (x*y) = f.cost x + v y) :
      g.Additive x ∧ g.cost x = f.cost x := by
    have e : v x = f.cost x := by simpa only [mul_one, one, add_zero] using h 1
    exact ⟨fun y => (h y).trans (congrArg (· + v y) e.symm), e⟩
  have hz : g.Additive z ∧ g.cost z = f.cost z := by
    refine make_add _ fun y => tendsto_nhds_unique_of_eventuallyEq (lim (z*y))
      (tendsto_const_nhds.add ((lim y).comp (tendsto_add_atTop_nat 1)))
      (Eventually.of_forall fun n => ?_)
    change u (z*y) n = f.cost z + u y (n+1)
    dsimp only [u]
    rw [← mul_assoc, ← pow_succ, f.power z, f.power z, Nat.cast_succ]
    ring
  refine ⟨g,⟨fun x => ?_, fun x hx => ?_, fun s ε he => ?_⟩,hz⟩
  · simpa only [u, pow_zero, one_mul, f.one, sub_zero] using le x 0
  · refine make_add _ fun y => tendsto_nhds_unique_of_eventuallyEq (lim (x*y))
      (tendsto_const_nhds.add (lim y)) (Eventually.of_forall fun n => ?_)
    simp only [u, mul_left_comm (z^n) x, hx _, add_sub_assoc]
  · have : ∀ᶠ n in atTop, ∀ x ∈ s, u x n < g.cost x + ε :=
      (eventually_all_finite s.finite_toSet).mpr fun x _ =>
        (lim x).eventually (gt_mem_nhds (lt_add_of_pos_right _ he))
    obtain ⟨n,hn⟩ := this.exists
    refine ⟨z^n,hz.1.pow n,fun x hx => ?_⟩
    have h := (hn x hx).le
    dsimp only [u] at h
    rw [g.power, hz.2, ← f.power]
    linarith only [h]

private lemma bddAbove_chain (c : Set (Invoice l)) (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) : BddAbove c := by
  have : Nonempty c := hne.coe_sort
  have : IsDirectedOrder c := by
    constructor
    intro x y
    obtain ⟨z,hz,h⟩ := hc.directedOn x x.property y y.property
    exact ⟨⟨z,hz⟩,h⟩
  let v x := ⨅ i : c, i.val.cost x
  have bd x : BddBelow (Set.range fun i : c => i.val.cost x) :=
    ⟨l x, Set.forall_mem_range.mpr (fun i => i.val.floor_le x)⟩
  have lim x : Tendsto (fun i : c => i.val.cost x) atTop (𝓝 (v x)) :=
    tendsto_atTop_ciInf (fun _ _ h => Step.le h x) (bd x)
  let g : Invoice l := {
    cost := v
    subadd x y := le_of_tendsto_of_tendsto (lim _) ((lim x).add (lim y))
      (Eventually.of_forall fun i => i.val.subadd ..)
    lower x y := le_of_tendsto_of_tendsto ((lim x).add tendsto_const_nhds) (lim _)
      (Eventually.of_forall fun i => i.val.lower ..)
    power x n := tendsto_nhds_unique_of_eventuallyEq (lim _) (tendsto_const_nhds.mul (lim _))
      (Eventually.of_forall fun i => i.val.power ..)
  }
  have keep (i : c) (x : M) (hx : i.val.Additive x) :
      g.Additive x ∧ g.cost x = i.val.cost x := by
    constructor
    · intro y
      exact tendsto_nhds_unique_of_eventuallyEq (lim _) ((lim x).add (lim y))
        ((eventually_ge_atTop i).mono fun _ h => (Step.keep h _ hx).1 y)
    · exact tendsto_nhds_unique_of_eventuallyEq (lim _) tendsto_const_nhds
        ((eventually_ge_atTop i).mono fun _ h => (Step.keep h _ hx).2)
  refine ⟨g, ?_⟩
  suffices ∀ i : c, Step i.val g from fun _ hx => this ⟨_,hx⟩
  intro i
  refine ⟨(fun x => ciInf_le (bd x) i), keep i, fun s ε he => ?_⟩
  have : ∀ᶠ j : c in atTop, ∀ x ∈ s, j.val.cost x < g.cost x + ε/2 :=
    (eventually_all_finite s.finite_toSet).mpr fun x _ =>
      (lim x).eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos he)))
  obtain ⟨j,hij,hj⟩ := ((eventually_ge_atTop i).and this).exists
  obtain ⟨a,ha,ra⟩ := Step.reservoir hij s _ (half_pos he)
  obtain ⟨hb,e⟩ := keep j a ha
  exact ⟨a,hb,fun x hx => by rw [e]; linarith only [ra x hx, hj x hx]⟩

/-- Addification. -/
theorem addify (f : Invoice l) (z : M) :
    ∃ g : Invoice l, Step f g ∧ g.cost z = f.cost z ∧ ∀ x, g.Additive x := by
  obtain ⟨i,hfi,hi,ei⟩ := f.stabilize z
  have c (s : Set (Invoice l)) (_ : s ⊆ Set.univ) (hc : IsChain (· ≤ ·) s) (y) (hy : y ∈ s) :
      ∃ g ∈ Set.univ, ∀ j ∈ s, j ≤ g := by
    obtain ⟨g,hg⟩ := bddAbove_chain s hc ⟨y,hy⟩
    exact ⟨g, trivial, fun _ hj => hg hj⟩
  obtain ⟨g,hig,hg⟩ := zorn_le_nonempty₀ Set.univ c i trivial
  refine ⟨g,hfi.trans hig,((Step.keep hig _ hi).2).trans ei,fun x => ?_⟩
  obtain ⟨j,hj,hx,_⟩ := g.stabilize x
  exact (Step.keep (hg.2 trivial hj) x hx).1

end Invoice
end OAI.NumberTheory.BSD.C02.Rot
