module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.Instances.Sign
public import Mathlib.Analysis.Polynomial.Basic

/-!
# Univariate elimination via signs

For any commutative ring `R` and finitely many polynomials over `R`,
there are finitely many elements of `R` whose signs after mapping to ℝ
determine the attainable sign patterns of those polynomials over ℝ.

We induct on the degree, then the finite set (allowing any number of
extra lower-degree polynomials). Add one polynomial of degree ≤ n + 1.

* Enlarge the old family by the derivative of the new polynomial and close
  it under derivatives. (Cost: degree ≤ n.)
* Include coefficient tests to ensure sign patterns at infinity are stable.
* On each wall (root of a nonzero polynomial in this enlarged family), the
  new polynomial agrees with a polynomial of degree ≤ n up to scaling. So
  by induction we can arrange to stabilize sign patterns of the enlarged
  family, plus the new polynomial if on a wall.
* Apply the one-polynomial criterion in `across`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

/-!
## One more polynomial: transfer a sign pattern via the walls

Real quantifier elimination. This part is the analysis half: a finite
family `f` of univariate polynomials, and another such family `g`. Say every
sign pattern of `f` occurs also for `g`. We give a criterion for when this
persists after adding one extra polynomial to each family.

Informally, after some stabilization (derivatives, data at infinity), one
only has to ensure the enlarged pattern can be matched at the walls
(zeros of the nonzero members of `f`).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Numeric.ZX

open Polynomial Filter SignType Set Topology

variable {ι : Type*}

def pattern (f : ι → ℝ[X]) (x : ℝ) (i : ι) : SignType :=
  sign ((f i).eval x)

/-- Not on a wall. -/
def Clear (f : ι → ℝ[X]) (x : ℝ) : Prop :=
  ∀ i, f i ≠ 0 → (f i).eval x ≠ 0

lemma sign_eventually {x : ℝ} (hne : x ≠ 0) : ∀ᶠ y in 𝓝 x, sign y = sign x :=
  (continuousAt_sign_of_ne_zero hne).tendsto.eventually
    (p := (· = sign x)) (by simp [nhds_discrete])

lemma Clear.eventually [Finite ι] {f : ι → ℝ[X]} {x : ℝ} (h : Clear f x) :
    ∀ᶠ y in 𝓝 x, pattern f y = pattern f x := by
  simp_rw [funext_iff]
  rw [eventually_all]
  intro i
  by_cases hi : f i = 0
  · exact Eventually.of_forall fun y ↦ by simp [pattern, hi]
  · exact (f i).differentiable.continuous.continuousAt.tendsto.eventually
      (sign_eventually (h i hi))

private def Weak (p q : ι → SignType) : Prop :=
  ∀ i, 0 ≤ p i * q i

private lemma weak_iff {f : ι → ℝ[X]} {x z : ℝ} :
    Weak (pattern f x) (pattern f z) ↔
    ∀ i, 0 ≤ (f i).eval x * (f i).eval z := by
  simp only [Weak, pattern, ← sign_mul, sign_nonneg_iff]

private lemma weak_rfl (f : ι → ℝ[X]) (x : ℝ) : Weak (pattern f x) (pattern f x) :=
  weak_iff.mpr fun _ ↦ mul_self_nonneg _

private lemma strict_between {x y z : ℝ} {F : ℝ → ℝ} (hz : z ∈ uIoo x y)
    (mono : StrictMonoOn F (uIcc x y) ∨ StrictAntiOn F (uIcc x y)) :
    F x < F z ∧ F z < F y ∨ F y < F z ∧ F z < F x := by
  have hm := uIoo_subset_uIcc_self hz
  rw [uIoo_eq_union] at hz
  rcases mono with h | h <;> rcases hz with hz | hz
  · exact .inl ⟨h left_mem_uIcc hm hz.1, h hm right_mem_uIcc hz.2⟩
  · exact .inr ⟨h right_mem_uIcc hm hz.1, h hm left_mem_uIcc hz.2⟩
  · exact .inr ⟨h hm right_mem_uIcc hz.2, h left_mem_uIcc hm hz.1⟩
  · exact .inl ⟨h hm left_mem_uIcc hz.2, h right_mem_uIcc hm hz.1⟩

private lemma sign_between {x y z : ℝ} (hx : x ≠ 0) (h : 0 ≤ x * y)
    (hz : x < z ∧ z < y ∨ y < z ∧ z < x) :
    sign z = sign x := by
  rcases hx.lt_or_gt with hx | hx
  · rw [sign_neg hx, sign_eq_neg_one_iff]
    exact hz.elim (fun a ↦ a.2.trans_le (nonpos_of_mul_nonneg_right h hx)) fun a ↦ a.2.trans hx
  · rw [sign_pos hx, sign_eq_one_iff]
    exact hz.elim (fun a ↦ hx.trans a.1) fun a ↦ (nonneg_of_mul_nonneg_right h hx).trans_lt a.1

/-- Thom lemma up to the boundary. -/
private lemma thom {f : ι → ℝ[X]} {x y z : ℝ}
    (D : ∀ i, ∃ j, derivative (f i) = f j)
    (hx : Clear f x) (hy : Weak (pattern f x) (pattern f y))
    (hz : z ∈ uIoo x y) : pattern f z = pattern f x := by
  unfold pattern
  funext i
  induction hn : (f i).natDegree using Nat.strong_induction_on generalizing i z with
  | h n ih =>
    by_cases h : (f i).natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero h, eval_C, eval_C]
    have hi : f i ≠ 0 := fun e ↦ h (by simp [e])
    obtain ⟨j, hj⟩ := D i
    have hj' : (f j).natDegree < n := by
      rw [← hj, ← hn]
      exact natDegree_derivative_lt h
    have ind (w : ℝ) (hw : w ∈ interior (uIcc x y)) :
        sign (deriv (fun t ↦ (f i).eval t) w) = sign ((f j).eval x) := by
      rw [Polynomial.deriv, hj]
      rw [uIcc, interior_Icc] at hw
      exact ih _ hj' hw j rfl
    apply sign_between (hx i hi) (weak_iff.mp hy i)
    refine strict_between (F := fun t ↦ (f i).eval t) hz ?_
    have cv := (f i).differentiable.continuous
    rcases (hx j (hj ▸ derivative_eq_zero.not.mpr h)).lt_or_gt with hjx | hjx
    · right
      apply strictAntiOn_of_deriv_neg (convex_uIcc ..) cv.continuousOn
      intro w hw
      rwa [← sign_eq_neg_one_iff, ind w hw, sign_eq_neg_one_iff]
    · left
      apply strictMonoOn_of_deriv_pos (convex_uIcc ..) cv.continuousOn
      intro w hw
      rwa [← sign_eq_one_iff, ind w hw, sign_eq_one_iff]

variable [Finite ι]

/-- Find a boundary witness of positivity. -/
private lemma boundary {f : ι → ℝ[X]} {x : ℝ} (hx : Clear f x)
    (F : ℝ → ℝ) (cv : Continuous F)
    (hF : ∀ z, IsLocalMax F z → ¬Clear f z)
    (hxF : 0 ≤ F x)
    {l u : ℝ} (hl : l < x) (hu : x < u) :
    ∃ z, Weak (pattern f x) (pattern f z) ∧ 0 < F z ∧
      (z = l ∨ z = u ∨ ¬Clear f z) := by
  let W := {z | Weak (pattern f x) (pattern f z)}
  have closed : IsClosed W := by
    simp only [W, weak_iff, _root_.Set.ofPred_forall]
    exact isClosed_iInter fun i ↦
      isClosed_le continuous_const (continuous_const.mul (f i).differentiable.continuous)
  have wall {z : ℝ} (hz : z ∈ W) (hz₁ : l < z) (hz₂ : z < u)
      (max : IsMaxOn F (Icc l u ∩ W) z) : ¬Clear f z := by
    intro h
    apply hF z _ h
    apply max.isLocalMax
    refine inter_mem (Icc_mem_nhds hz₁ hz₂) ?_
    exact h.eventually.mono fun t ht ↦ show Weak _ (pattern f t) from ht.symm ▸ hz
  have hxW : x ∈ W := weak_rfl _ _
  obtain ⟨z, ⟨⟨hz₁, hz₂⟩, hz⟩, max⟩ :=
    (isCompact_Icc.inter_right closed).exists_isMaxOn ⟨x, ⟨hl.le, hu.le⟩, hxW⟩ cv.continuousOn
  refine ⟨z, hz, ?_, ?_⟩
  · by_contra! hn
    apply wall hxW hl hu _ hx
    exact fun _ hw ↦ (max hw).trans (hn.trans hxF)
  · apply or_iff_not_imp_left.mpr
    intro he
    apply or_iff_not_imp_left.mpr
    intro he'
    exact wall hz (hz₁.lt_of_ne (Ne.symm he)) (hz₂.lt_of_ne he') max

theorem across {f g : ι → ℝ[X]} {p q : ℝ[X]}
    (zero : ∀ i, f i = 0 → g i = 0)
    (D : ∀ i, ∃ j, derivative (g i) = g j)
    (der : ∃ i, derivative p = f i)
    (deg : p.natDegree ≠ 0)
    (top : ∀ᶠ z in atTop,
      pattern f z = pattern g z ∧ sign (p.eval z) = sign (q.eval z))
    (bot : ∀ᶠ z in atBot,
      pattern f z = pattern g z ∧ sign (p.eval z) = sign (q.eval z))
    (wall : ∀ x, ∃ y, pattern f x = pattern g y ∧
      (¬Clear f x → sign (p.eval x) = sign (q.eval y)))
    (x : ℝ) :
    ∃ y, pattern f x = pattern g y ∧ sign (p.eval x) = sign (q.eval y) := by
  obtain ⟨y, hy, hy'⟩ := wall x
  by_cases hx : ¬Clear f x
  · exact ⟨_, hy, hy' hx⟩
  replace hx := of_not_not hx
  have clear {y} (hy : pattern f x = pattern g y) : Clear g y := by
    intro i hi
    rw [← sign_ne_zero, show sign _ = pattern f x i from congrFun hy.symm i]
    exact sign_ne_zero.mpr (hx i (mt (zero i) hi))

  -- Signed witness for ± p
  have claim (c : ℝ) (hc : c ≠ 0) (hxF : 0 ≤ c * p.eval x) :
      ∃ t, pattern f x = pattern g t ∧ 0 < c * q.eval t := by
    obtain ⟨i, hi⟩ := der
    have hn : f i ≠ 0 := by rwa [← hi, Ne, derivative_eq_zero]
    obtain ⟨l, hl, hl'⟩ := ((eventually_lt_atBot x).and bot).exists
    obtain ⟨u, hu, hu'⟩ := ((eventually_gt_atTop x).and top).exists
    have hF (z : ℝ) (hz : IsLocalMax (fun t ↦ c * p.eval t) z) : ¬Clear f z := by
      intro h
      have h' := hz.hasDerivAt_eq_zero ((p.hasDerivAt z).const_mul c)
      rw [hi] at h'
      exact mul_ne_zero hc (h i hn) h'
    obtain ⟨z, hz, hzF, hz'⟩ := boundary hx (fun t ↦ c * p.eval t)
      (continuous_const.mul p.differentiable.continuous) hF hxF hl hu
    obtain ⟨w, hw, he⟩ : ∃ w, pattern f z = pattern g w ∧ sign (p.eval z) = sign (q.eval w) := by
      rcases hz' with rfl | rfl | h
      · exact ⟨_, hl'⟩
      · exact ⟨_, hu'⟩
      · obtain ⟨w, hw, he⟩ := wall z
        exact ⟨_, hw, he h⟩
    have hwF : 0 < c * q.eval w := by
      rwa [← sign_eq_one_iff, sign_mul, ← he, ← sign_mul, sign_eq_one_iff]
    by_cases hyw : y = w
    · exact ⟨_, hyw ▸ hy, hwF⟩
    have hwc : w ∈ closure (uIoo y w) := by
      rw [closure_uIoo hyw]
      exact right_mem_uIcc
    have ev : ∀ᶠ t in 𝓝 w, 0 < c * q.eval t :=
      (continuous_const.mul q.differentiable.continuous).continuousAt.tendsto
        (Ioi_mem_nhds hwF)
    obtain ⟨t, ht, pos⟩ := ((mem_closure_iff_frequently.mp hwc).and_eventually ev).exists
    rw [hy, hw] at hz
    exact ⟨_, hy.trans (thom D (clear hy) hz ht).symm, pos⟩

  have pos (h : 0 ≤ p.eval x) : ∃ t, pattern f x = pattern g t ∧ 0 < q.eval t := by
    simpa using (claim 1 one_ne_zero (by simpa))
  have neg (h : p.eval x ≤ 0) : ∃ t, pattern f x = pattern g t ∧ q.eval t < 0 := by
    simpa using (claim (-1) (by simp) (by simpa))
  rcases lt_trichotomy (p.eval x) 0 with h | h | h
  · obtain ⟨t, ht, ht'⟩ := neg h.le
    exact ⟨_, ht, by rw [sign_neg h, sign_neg ht']⟩
  · obtain ⟨l, hl, hl'⟩ := neg h.le
    obtain ⟨u, hu, hu'⟩ := pos h.ge
    obtain ⟨t, ht, he⟩ := intermediate_value_uIcc q.differentiable.continuous.continuousOn
      (mem_uIcc_of_le hl'.le hu'.le)
    change q.eval t = 0 at he
    have htl : t ≠ l := by rintro rfl; exact hl'.ne he
    have htu : t ≠ u := by rintro rfl; exact hu'.ne' he
    have ht' : t ∈ uIoo l u := by
      rw [mem_uIcc] at ht
      rw [uIoo_eq_union, mem_union, mem_Ioo, mem_Ioo]
      rcases ht with ⟨a, b⟩ | ⟨a, b⟩
      · exact .inl ⟨a.lt_of_ne (Ne.symm htl), b.lt_of_ne htu⟩
      · exact .inr ⟨a.lt_of_ne (Ne.symm htu), b.lt_of_ne htl⟩
    have we : Weak (pattern g l) (pattern g u) := by
      rw [← hl, ← hu]
      exact weak_rfl _ _
    exact ⟨_, hl.trans (thom D (clear hl) we ht').symm, by rw [h, he]⟩
  · obtain ⟨t, ht, ht'⟩ := pos h.le
    exact ⟨_, ht, by rw [sign_pos h, sign_pos ht']⟩

end BSD.Numeric.ZX

/-! ## Second half -/

namespace BSD.Numeric.ZX

open Polynomial Filter SignType Set Topology

variable {R : Type*} [CommRing R]

def Projects (s : Finset R[X]) : Prop :=
  ∃ t : Finset R, ∀ f g : R →+* ℝ, (∀ r ∈ t, sign (f r) = sign (g r)) →
    ∀ x, ∃ y, ∀ p ∈ s, sign ((p.map f).eval x) = sign ((p.map g).eval y)

private lemma Projects.subset {s t : Finset R[X]} (h : Projects t) (sub : s ⊆ t) : Projects s := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u, fun f g h x ↦ ?_⟩
  obtain ⟨y, hy⟩ := hu f g h x
  exact ⟨y, fun p hp ↦ hy p (sub hp)⟩

/-! ### Coefficient tests -/

private def Sync (p q : ℝ[X]) : Prop :=
  ∀ i, sign (p.coeff i) = sign (q.coeff i)

private lemma sync (s : Finset R[X]) :
    ∃ t : Finset R, ∀ f g : R →+* ℝ, (∀ r ∈ t, sign (f r) = sign (g r)) →
      ∀ p ∈ s, Sync (p.map f) (p.map g) := by
  classical
  refine ⟨s.biUnion fun p ↦ p.support.image p.coeff, fun f g h p hp i ↦ ?_⟩
  rw [coeff_map, coeff_map]
  by_cases e : p.coeff i = 0
  · simp [e]
  · exact h _ (Finset.mem_biUnion.mpr
      ⟨p, hp, Finset.mem_image_of_mem _ (mem_support_iff.mpr e)⟩)

namespace Sync

variable {p q : ℝ[X]}

private lemma degree (h : Sync p q) : p.natDegree = q.natDegree := by
  have e (i) : p.coeff i = 0 ↔ q.coeff i = 0 := by
    rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]
  apply le_antisymm <;> rw [natDegree_le_iff_coeff_eq_zero]
  · intro i hi; exact (e i).mpr (coeff_eq_zero_of_natDegree_lt hi)
  · intro i hi; exact (e i).mp (coeff_eq_zero_of_natDegree_lt hi)

private lemma lead (h : Sync p q) : sign p.leadingCoeff = sign q.leadingCoeff := by
  rw [leadingCoeff, leadingCoeff, h.degree, h]

private lemma zero (h : Sync p q) (hp : p = 0) : q = 0 := by
  rw [← leadingCoeff_eq_zero, ← sign_eq_zero_iff, ← h.lead]
  simp [hp]

private lemma const (h : Sync p q) (hp : p.natDegree = 0) (x y : ℝ) :
    sign (p.eval x) = sign (q.eval y) := by
  have hq := h.degree.symm.trans hp
  rw [eq_C_of_natDegree_eq_zero hp, eq_C_of_natDegree_eq_zero hq, eval_C, eval_C, h]

private lemma infinity (h : Sync p q) (l : Filter ℝ) (hl : l = atTop ∨ l = atBot) :
    ∀ᶠ x in l, sign (p.eval x) = sign (q.eval x) := by
  have aux (r : ℝ[X]) :
      ∀ᶠ x in l, sign (r.eval x) = sign r.leadingCoeff * sign (x ^ r.natDegree) := by
    have e : Asymptotics.IsEquivalent l (fun x ↦ r.eval x)
        (fun x ↦ r.leadingCoeff * x ^ r.natDegree) := by
      rcases hl with rfl | rfl
      · exact r.isEquivalent_atTop_lead
      · exact r.isEquivalent_atBot_lead
    obtain ⟨φ, hφ, he⟩ := e.exists_eq_mul
    filter_upwards [he, hφ.eventually (sign_eventually one_ne_zero)] with x hx hx'
    simp only [Pi.mul_apply] at hx
    rw [hx, sign_mul, hx', sign_one, one_mul, sign_mul]
  filter_upwards [aux p, aux q] with x h₁ h₂
  rw [h₁, h₂, h.lead, h.degree]

end Sync

/-! ### Rudimentary pseudo-remainder, just cancelling one degree -/

private lemma remainder {n : ℕ} {p : R[X]} (hp : p.natDegree ≤ n + 1) (q : R[X]) (k : ℕ) :
    ∃ r : R[X], r.natDegree ≤ n ∧
      ∀ f : R →+* ℝ, k ≤ n + 1 → (q.map f).natDegree = k →
        ∀ x, (q.map f).eval x = 0 →
          (r.map f).eval x = (q.map f).leadingCoeff * (p.map f).eval x := by
  let a := C (q.coeff k) * p - C (p.coeff (n + 1)) * (q * X ^ (n + 1 - k))
  let r := ∑ i ∈ Finset.range (n + 1), monomial i (a.coeff i)
  have coeff (i) : r.coeff i = if i < n + 1 then a.coeff i else 0 := by
    simp [r, coeff_monomial]
  refine ⟨r, ?_, ?_⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff, _root_.ite_eq_right (by omega)]
  intro f hn hk x hx
  have amap : a.map f =
      C (q.map f).leadingCoeff * (p.map f) -
      C ((p.map f).coeff (n + 1)) * (q.map f * X ^ (n + 1 - k)) := by
    simp [a, leadingCoeff, hk]
  have eq : r.map f = a.map f := by
    ext i
    by_cases hi : i < n + 1
    · rw [coeff_map, coeff_map, coeff, _root_.ite_eq_left hi]
    rw [coeff_map, coeff, _root_.ite_eq_right hi, map_zero, amap,
      coeff_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow', _root_.ite_eq_left (by omega)]
    by_cases e : i = n + 1
    · rw [leadingCoeff, hk, show i - (n + 1 - k) = k by omega, e, mul_comm, sub_self]
    have h₁ : (p.map f).natDegree < i := natDegree_map_le.trans_lt (by omega)
    have h₂ : (q.map f).natDegree < i - (n + 1 - k) := by omega
    rw [coeff_eq_zero_of_natDegree_lt h₁, coeff_eq_zero_of_natDegree_lt h₂,
      mul_zero, mul_zero, sub_zero]
  rw [eq, amap]
  simp [hx]

/-! ### Add one polynomial, over derivative-stable base -/

open scoped Classical

private lemma insert_closed {n : ℕ} {p : R[X]} {s : Finset R[X]}
    (hp : p.natDegree ≤ n + 1)
    (hs : ∀ q ∈ s, q.natDegree ≤ n + 1)
    (D : ∀ q ∈ insert p s, derivative q ∈ s)
    (ih : ∀ u : Finset R[X], (∀ q ∈ u, q ∈ s ∨ q.natDegree ≤ n) → Projects u) :
    Projects (insert p s) := by
  choose r low cut using remainder hp
  let t := s.biUnion fun q ↦ (Finset.range (n + 2)).image (r q)
  have ht : ∀ q ∈ s ∪ t, q ∈ s ∨ q.natDegree ≤ n := by
    simp only [Finset.mem_union]
    rintro q (h | h)
    · exact .inl h
    obtain ⟨q', -, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
    exact .inr (low _ _)
  obtain ⟨u, hu⟩ := ih (s ∪ t) ht
  obtain ⟨v, hv⟩ := sync (insert p s)
  refine ⟨u ∪ v, fun f g h x ↦ ?_⟩
  specialize hu f g (fun a ha ↦ h a (Finset.mem_union_left _ ha))
  specialize hv f g (fun a ha ↦ h a (Finset.mem_union_right _ ha))
  let F (q : s) := q.val.map f
  let G (q : s) := q.val.map g
  have sync' (q : s) : Sync (F q) (G q) :=
    hv q (Finset.mem_insert_of_mem q.property)
  have syncP := hv p (Finset.mem_insert_self ..)
  have wall (x : ℝ) : ∃ y, pattern F x = pattern G y ∧
      (¬Clear F x → sign ((p.map f).eval x) = sign ((p.map g).eval y)) := by
    obtain ⟨y, hy⟩ := hu x
    have he : pattern F x = pattern G y :=
      funext fun q ↦ hy q (Finset.mem_union_left _ q.property)
    refine ⟨y, he, fun hx ↦ ?_⟩
    unfold Clear at hx
    push Not at hx
    obtain ⟨q, hq, hf⟩ := hx
    have hg : (G q).eval y = 0 := by
      rw [← sign_eq_zero_iff, show sign _ = pattern F x q from congrFun he.symm q]
      exact sign_eq_zero_iff.mpr hf
    let k := (F q).natDegree
    have hk : k ≤ n + 1 := natDegree_map_le.trans (hs q q.property)
    have ht' : r q k ∈ t := Finset.mem_biUnion.mpr
      ⟨q, q.property, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))⟩
    have hit := hy (r q k) (Finset.mem_union_right _ ht')
    rw [cut q k f hk rfl x hf, cut q k g hk (sync' q).degree.symm y hg, sign_mul, sign_mul] at hit
    apply mul_left_cancel₀ (sign_ne_zero.mpr (leadingCoeff_ne_zero.mpr hq))
    exact hit.trans (congrArg (· * _) (sync' q).lead.symm)

  suffices ∃ y, pattern F x = pattern G y ∧
      sign ((p.map f).eval x) = sign ((p.map g).eval y) by
    obtain ⟨y, he, he'⟩ := this
    refine ⟨y, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact he'
    · exact congrFun he ⟨q, hq⟩
  by_cases hz : (p.map f).natDegree = 0
  · obtain ⟨y, he, -⟩ := wall x
    exact ⟨y, he, syncP.const hz _ _⟩
  have tails (l : Filter ℝ) (hl : l = atTop ∨ l = atBot) :
      ∀ᶠ z in l, pattern F z = pattern G z ∧
        sign ((p.map f).eval z) = sign ((p.map g).eval z) := by
    refine Eventually.and ?_ (syncP.infinity l hl)
    simp_rw [funext_iff]
    exact eventually_all.mpr fun q ↦ (sync' q).infinity l hl
  refine across (fun q ↦ (sync' q).zero) ?_ ?_ hz
    (tails _ (.inl rfl)) (tails _ (.inr rfl)) wall x
  · intro q
    exact ⟨⟨_, D q (Finset.mem_insert_of_mem q.property)⟩, derivative_map q.val g⟩
  · exact ⟨⟨_, D p (Finset.mem_insert_self ..)⟩, derivative_map p f⟩

/-! ### Stabilize and induct -/

private lemma insert_any {n : ℕ} {p : R[X]} {s : Finset R[X]}
    (hs : ∀ q ∈ insert p s, q.natDegree ≤ n + 1)
    (ih : ∀ u : Finset R[X], (∀ q ∈ u, q ∈ s ∨ q.natDegree ≤ n) → Projects u) :
    Projects (insert p s) := by
  let t := (insert p s).biUnion fun q ↦
    (Finset.range (n + 2)).image fun k ↦ derivative^[k + 1] q
  have low {r} (hr : r ∈ t) : r.natDegree ≤ n := by
    obtain ⟨q, hq, hr⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
    have := hs q hq
    exact (natDegree_iterate_derivative q _).trans (by omega)
  have mem {q} (hq : q ∈ insert p s) (k : ℕ) : derivative^[k + 1] q ∈ t := by
    refine Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image.mpr ?_⟩
    by_cases hk : k < n + 2
    · exact ⟨k, Finset.mem_range.mpr hk, rfl⟩
    · refine ⟨n + 1, Finset.mem_range.mpr (by omega), ?_⟩
      have := hs q hq
      rw [iterate_derivative_eq_zero (by omega), iterate_derivative_eq_zero (by omega)]
  suffices Projects (insert p (s ∪ t)) from
    this.subset (Finset.insert_subset_insert _ Finset.subset_union_left)
  apply insert_closed (hs p (Finset.mem_insert_self ..))
  · intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · exact hs q (Finset.mem_insert_of_mem h)
    · exact Nat.le_succ_of_le (low h)
  · intro r hr
    apply Finset.mem_union_right
    rw [← Finset.insert_union, Finset.mem_union] at hr
    rcases hr with h | h
    · exact mem h 0
    obtain ⟨q, hq, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
    simpa only [Function.iterate_succ_apply' _ (k + 1)] using mem hq (k + 1)
  · intro u hu
    apply ih
    intro q hq
    rcases hu q hq with h | h
    · exact (Finset.mem_union.mp h).imp_right low
    · exact .inr h

private lemma bounded (n : ℕ) (s : Finset R[X])
    (hs : ∀ q ∈ s, q.natDegree ≤ n) : Projects s := by
  induction n generalizing s with
  | zero =>
    obtain ⟨t, ht⟩ := sync s
    refine ⟨t, fun f g h x ↦ ⟨x, fun q hq ↦ (ht f g h q hq).const ?_ _ _⟩⟩
    exact Nat.eq_zero_of_le_zero (natDegree_map_le.trans (hs q hq))
  | succ n ih =>
    suffices ∀ u : Finset R[X], (∀ q ∈ u, q ∈ s ∨ q.natDegree ≤ n) → Projects u from
      this s (fun _ h ↦ .inl h)
    induction s using Finset.induction_on with
    | empty =>
      intro u hu
      apply ih
      simpa using hu
    | @insert p s _ ih' =>
      specialize ih' (fun q hq ↦ hs q (Finset.mem_insert_of_mem hq))
      intro u hu
      have low {q} (hq : q ∈ u.erase p) : q ∈ s ∨ q.natDegree ≤ n := by
        obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
        exact (hu q hq).imp_left fun h ↦ (Finset.mem_insert.mp h).resolve_left hne
      suffices Projects (insert p (u.erase p)) by
        apply this.subset
        intro q hq
        by_cases e : q = p
        · exact Finset.mem_insert.mpr (.inl e)
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e, hq⟩)
      apply insert_any (n := n)
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | h
        · exact hs _ (Finset.mem_insert_self ..)
        rcases low h with h | h
        · exact hs q (Finset.mem_insert_of_mem h)
        · exact Nat.le_succ_of_le h
      · intro v hv
        exact ih' v (fun q hq ↦ (hv q hq).elim low Or.inr)

theorem projects (s : Finset R[X]) : Projects s :=
  bounded (s.sup natDegree) s fun _ h ↦ Finset.le_sup h

end BSD.Numeric.ZX

end OAI.NumberTheory.BirchSwinnertonDyer
