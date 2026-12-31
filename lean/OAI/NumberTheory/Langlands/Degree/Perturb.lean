module

public import OAI.NumberTheory.Langlands.Degree.DegreeProfit
public import OAI.Analysis.Langlands.PerturbEstimate
import Mathlib.Tactic.Linarith

/-!
# Sequential perturbation estimate

Paper 1, §23 (`transfer:finite`, perturbation paragraph), also for
the ambient category tilt argument.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Degree

open Analysis.Langlands

open Finset
variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- A perturbation of the degree, Lipschitz and small on an optimal chain. -/
def Perturbs (D E : Degree L) (ε c : ℝ) : Prop :=
  0 ≤ c ∧ ∃ g : L → ℝ,
    (∀ x, E x = D x + ↑(g x)) ∧
    (∀ x y, g x ≤ g y + c * rdist x y) ∧
    ∀ t, ∃ x, D.net t x = ↑(D.profit t) ∧ |g x| ≤ ε

variable [CutOK L]

/-- Diameter estimate for nearly-optimal cuts. (Useful with small positive `c`.) -/
theorem diameter (D : Degree L) {x y : L} {a b t : ℝ}
    (hx : ↑a ≤ D.net t x) (hy : ↑b ≤ D.net t y) (c : ℝ) :
    c * rdist x y ≤ D.profit (t-c) + D.profit (t+c) - (a+b) := by
  have z := (add_le_add hx hy).trans (D.net_supermod t x y)
  rw [← EReal.coe_add, D.net_shift t (t-c) (x ⊔ y), D.net_shift t (t+c) (x ⊓ y)] at z
  have p := z.trans (add_le_add (add_le_add (D.net_le_profit ..) le_rfl)
    (add_le_add (D.net_le_profit ..) le_rfl))
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at p
  rw [rdist_eq]
  linarith only [p]

namespace Perturbs

variable {D E : Degree L} {ε c : ℝ}

theorem lower (h : D.Perturbs E ε c) (t : ℝ) :
    -ε ≤ E.profit t - D.profit t := by
  obtain ⟨_, g, hE, _, sm⟩ := h
  obtain ⟨x, hx, hg⟩ := sm t
  have z : E.net t x = D.net t x + ↑(g x) := by
    simp only [net, sub_eq_add_neg, hE]
    exact add_right_comm ..
  have p := E.net_le_profit t x
  rw [z, hx, ← EReal.coe_add, EReal.coe_le_coe_iff] at p
  linarith only [p, (abs_le.mp hg).1]

theorem upper (h : D.Perturbs E ε c) (t : ℝ) :
    E.profit t - D.profit t ≤
      ε + (D.profit (t-c) + D.profit (t+c) - 2 * D.profit t) := by
  obtain ⟨_, g, hE, lip, sm⟩ := h
  obtain ⟨y, hy, hg⟩ := sm t
  rw [sub_le_iff_le_add]
  apply E.profit_le
  intro x
  have z : E.net t x = D.net t x + ↑(g x) := by
    simp only [net, sub_eq_add_neg, hE]
    exact add_right_comm ..
  rw [z]
  by_cases hx : D.net t x = ⊥
  · rw [hx, EReal.bot_add]
    exact bot_le
  have hx' := EReal.coe_toReal (D.net_ne_top t x) hx
  rw [← hx', ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith only [D.diameter hx'.le hy.ge c, lip x y, (abs_le.mp hg).2]

end Perturbs

/-- Integrated bound, composable along a chain of perturbations.
`ε` is the total tolerance, `S` the total squares of Lipschitz constants. -/
structure PerturbBound (D E : Degree L) (ε S : ℝ) : Prop where
  lower (t : ℝ) : -ε ≤ E.profit t - D.profit t
  bound : PerturbEstimate.Bound D.profit E.profit (rk (⊤ : L)) ε S

variable {D E F : Degree L} {ε ε' S S' c : ℝ}

private theorem sub_le (D : Degree L) (t s : ℝ) (h : t ≤ s) :
    D.profit t - D.profit s ≤ rk (⊤ : L) * (s-t) := by
  rw [mul_comm]
  exact D.profit_sub_le h

theorem Perturbs.bound (h : D.Perturbs E ε c) : D.PerturbBound E ε (c^2) :=
  ⟨h.lower, .single D.profit_antitone E.profit_antitone (sub_le D) h.1 h.upper⟩

namespace PerturbBound

omit [CutOK L] in
theorem refl (D : Degree L) : D.PerturbBound D 0 0 :=
  ⟨fun _ => by simp, .refl⟩

omit [CutOK L] in
theorem trans (h : D.PerturbBound E ε S) (h' : E.PerturbBound F ε' S') :
    D.PerturbBound F (ε+ε') (S+S') :=
  ⟨fun t => by linarith only [h.lower t, h'.lower t], h.bound.trans h'.bound⟩

theorem mono (h : D.PerturbBound E ε S) (he : ε ≤ ε') (hs : S ≤ S') :
    D.PerturbBound E ε' S' :=
  ⟨fun _ => (neg_le_neg he).trans (h.lower _), h.bound.mono (rk_nonneg _) he hs⟩

theorem upper (h : D.PerturbBound E ε S) (t : ℝ) :
    E.profit t - D.profit t ≤ ε + rk (⊤ : L) * √S :=
  h.bound.estimate (rk_nonneg _) D.profit_antitone E.profit_antitone (sub_le D) (sub_le E) t

theorem abs_le (h : D.PerturbBound E ε S) (t : ℝ) :
    |E.profit t - D.profit t| ≤ ε + rk (⊤ : L) * √S := by
  refine _root_.abs_le.mpr ⟨?_, h.upper t⟩
  exact (neg_le_neg (le_add_of_nonneg_right
    (mul_nonneg (rk_nonneg _) (Real.sqrt_nonneg _)))).trans (h.lower t)

end PerturbBound

/-- Sequential perturbation estimate. -/
theorem Perturbs.chain (D : ℕ → Degree L) (ε c : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, (D i).Perturbs (D (i+1)) (ε i) (c i)) (t : ℝ) :
    |(D n).profit t - (D 0).profit t| ≤
      ∑ i ∈ range n, ε i + rk (⊤ : L) * √(∑ i ∈ range n, c i ^ 2) := by
  apply PerturbBound.abs_le
  induction n with
  | zero => simpa using PerturbBound.refl (D 0)
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    exact (ih fun _ hi => h _ (Nat.lt_succ_of_lt hi)).trans (h n (Nat.lt_succ_self _)).bound

private theorem finite_net (X : ℝ → L) (hX : Antitone X) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : Finset L, (∀ x ∈ s, x ∈ Set.range X) ∧
      ∀ t, ∃ x ∈ s, rdist (X t) x ≤ δ := by
  let r t := rk (X t)
  have h : TotallyBounded (Set.range r) :=
    (totallyBounded_Icc 0 (rk (⊤ : L))).subset (by
      rintro _ ⟨_, rfl⟩
      exact ⟨rk_nonneg _, rk_mono le_top⟩)
  obtain ⟨s, hs, fin, cov⟩ := Metric.finite_approx_of_totallyBounded h δ hδ
  let Y a := X (Function.invFun r a)
  obtain ⟨u, hu⟩ := (fin.image Y).exists_finset_coe
  refine ⟨u, ?_, fun t => ?_⟩
  · intro x hx
    have hx' : x ∈ Y '' s := hu ▸ (show x ∈ (u : Set L) from hx)
    obtain ⟨_, _, rfl⟩ := hx'
    exact Set.mem_range_self _
  · obtain ⟨a, ha, hb⟩ := Set.mem_iUnion₂.mp (cov (Set.mem_range_self t))
    refine ⟨Y a, ?_, ?_⟩
    · change Y a ∈ (u : Set L)
      rw [hu]
      exact ⟨_, ha, rfl⟩
    · rw [Metric.mem_ball, Real.dist_eq] at hb
      have e : rk (Y a) = a := Function.invFun_eq (hs ha)
      rcases le_total (Function.invFun r a) t with ht | ht
      · rw [rdist_of_le (hX ht), e]
        exact (abs_sub_le_iff.mp hb.le).2
      · rw [rdist_comm, rdist_of_le (hX ht), e]
        exact (abs_sub_le_iff.mp hb.le).1

/-- A finite set on which to test smallness of the perturbation.
Take `X` to be the HN chain. -/
theorem exists_perturb_tests (D : Degree L) (X : ℝ → L) (hX : Antitone X)
    (opt : ∀ t, D.net t (X t) = ↑(D.profit t))
    (hε : 0 < ε) (hc : 0 ≤ c) :
    ∃ s : Finset L, (∀ x ∈ s, D x ≠ ⊥) ∧
    ∀ (E : Degree L) (g : L → ℝ),
      (∀ x, E x = D x + ↑(g x)) →
      (∀ x y, g x ≤ g y + c * rdist x y) →
      (∀ x ∈ s, |g x| ≤ ε/2) →
      D.Perturbs E ε c := by
  have cp : 0 < c+1 := add_pos_of_nonneg_of_pos hc one_pos
  obtain ⟨s, hs, cov⟩ := finite_net X hX (ε/2/(c+1)) (div_pos (half_pos hε) cp)
  refine ⟨s, ?_, fun _ g he lip test => ⟨hc, g, he, lip, fun t => ⟨X t, opt t, ?_⟩⟩⟩
  · intro x hx
    obtain ⟨t, rfl⟩ := hs x hx
    rw [← D.net_ne_bot t, opt]
    exact EReal.coe_ne_bot _
  · obtain ⟨x, hx, d⟩ := cov t
    have b := lip x (X t)
    rw [rdist_comm] at b
    rw [le_div_iff₀ cp] at d
    rcases abs_le.mp (test x hx) with ⟨l,u⟩
    rw [abs_le]
    constructor <;> linarith only [lip (X t) x, b, d, rdist_nonneg (X t) x, l, u]

end OAI.NumberTheory.Langlands.Degree
