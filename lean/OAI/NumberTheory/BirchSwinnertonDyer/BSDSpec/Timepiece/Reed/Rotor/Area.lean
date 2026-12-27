module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Ring.Basic

/-! # Equivalence of equal-area rectangles

From two commuting frequency strips (projections onto initial segments of
intervals of lengths `L`, `S`), with shift symmetries and with arbitrarily
small prefixes dying out in rank. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSDSpec.Timepiece.Reed

namespace Rotor

/-! Telescoping equivalences of projections in a complete topological ring. -/
section

variable {R : Type*} [Ring R]

/-- Witnesses for Murray-von Neumann equivalence, supported on the indicated projections.
(Multiplication here and throughout is composition, right factor acts first.) -/
structure Cross (a b x y : R) : Prop where
  xy : x * y = a
  yx : y * x = b
  ax : a * x = x
  by' : b * y = y

def Trade (a b : R) := ∃ x y, Cross a b x y

variable {a b c x y : R}

lemma Cross.symm (h : Cross a b x y) : Cross b a y x := ⟨h.yx, h.xy, h.by', h.ax⟩
lemma Cross.xb (h : Cross a b x y) : x * b = x := by rw [← h.yx, ← mul_assoc, h.xy, h.ax]

lemma Trade.symm (h : Trade a b) : Trade b a := let ⟨_, _, e⟩ := h; ⟨_, _, e.symm⟩

lemma Trade.trans (h : Trade a b) (k : Trade b c) : Trade a c := by
  obtain ⟨x, y, h⟩ := h
  obtain ⟨z, w, k⟩ := k
  refine ⟨x*z, w*y, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc z, k.xy, h.by', h.xy]
  · rw [mul_assoc, ← mul_assoc y, h.yx, k.ax, k.yx]
  · rw [← mul_assoc, h.ax]
  · rw [← mul_assoc, k.by']

lemma Cross.right (h : Cross a b x y) (hc : c*c = c) (hx : Commute c x)
    (hy : Commute c y) : Trade (a * c) (b * c) := by
  have ex : c * (x * c) = x * c := by rw [hx.left_comm, hc]
  have ey : c * (y * c) = y * c := by rw [hy.left_comm, hc]
  refine ⟨x*c, y*c, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, ey, ← mul_assoc, h.xy]
  · rw [mul_assoc, ex, ← mul_assoc, h.yx]
  · rw [mul_assoc, ex, ← mul_assoc, h.ax]
  · rw [mul_assoc, ey, ← mul_assoc, h.by']

variable [UniformSpace R]

def Fades (f : ℕ → R) : Prop :=
  ∀ U ∈ 𝓝 (0 : R), ∀ᶠ n in atTop, ∀ t, f n * t ∈ U

lemma Fades.right {f : ℕ → R} (h : Fades f) (g : ℕ → R) :
    Fades (fun n => f n * g n) := by
  intro U hU
  filter_upwards [h U hU] with i hi t
  rw [mul_assoc]
  exact hi _

structure Wick (f : ℕ → R) : Prop where
  fades : Fades f
  nested {m n} (h : m ≤ n) : f m * f n = f n ∧ f n * f m = f n

namespace Wick

def edge (f : ℕ → R) (m) := f m - f (m+1)

variable {f g u v : ℕ → R} {m n : ℕ}

lemma holds (h : Wick f) (e : m ≤ n) : f m * edge f n = edge f n := by
  rw [edge, mul_sub, (h.nested e).1, (h.nested (Nat.le_succ_of_le e)).1]

lemma holds' (h : Wick f) (e : m ≤ n) : edge f n * f m = edge f n := by
  rw [edge, sub_mul, (h.nested e).2, (h.nested (Nat.le_succ_of_le e)).2]

lemma orth (h : Wick f) (e : m ≠ n) : edge f m * edge f n = 0 := by
  rcases lt_or_gt_of_ne e with e|e
  · rw [edge, sub_mul, h.holds e.le, h.holds e, sub_self]
  · rw [show edge f n = _ from (edge.eq_def _ _), mul_sub, h.holds' e.le, h.holds' e, sub_self]

variable [IsUniformAddGroup R] [CompleteSpace R]

lemma summable (h : Wick f) (hu : ∀ i, edge f i * u i = u i) : Summable u := by
  refine summable_iff_vanishing.mpr fun U hU => ?_
  obtain ⟨m, hm⟩ := (h.fades U hU).exists
  refine ⟨Finset.range m, fun s hs => ?_⟩
  have e : f m * (∑ i ∈ s, u i) = ∑ i ∈ s, u i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have em : m ≤ i := le_of_not_gt
      fun hlt => Finset.disjoint_left.mp hs hi (Finset.mem_range.mpr hlt)
    rw [← hu, ← mul_assoc, h.holds em]
  rw [← e]
  exact hm _

variable [T2Space R] [IsTopologicalRing R]

private lemma one_side (hf : Wick f) (hg : Wick g)
    (h : ∀ i, Cross (edge f i) (edge g i) (u i) (v i)) :
    (∑' i, u i) * (∑' i, v i) = f 0 ∧ f 0 * (∑' i, u i) = ∑' i, u i := by
  have hu := (hf.summable fun i => (h i).ax).hasSum.tendsto_sum_nat
  have hv := (hg.summable fun i => (h i).by').hasSum.tendsto_sum_nat
  constructor
  · apply tendsto_nhds_unique (hu.mul hv)
    have hf' : Tendsto f atTop (𝓝 0) := by
      intro U hU
      change ∀ᶠ i in atTop, f i ∈ U
      filter_upwards [hf.fades U hU] with i hi using mul_one (f i) ▸ hi 1
    rw [← sub_zero (f 0)]
    apply (tendsto_const_nhds.sub hf').congr'
    filter_upwards with n
    rw [← Finset.sum_range_sub', Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi, (h i).xy]
    · rfl
    · intro j _ ne
      rw [← (h i).xb, ← (h j).by', mul_assoc, ← mul_assoc (edge g i),
          hg.orth ne.symm, zero_mul, mul_zero]
  · apply tendsto_nhds_unique (tendsto_const_nhds.mul hu)
    apply hu.congr'
    filter_upwards with n
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← (h i).ax, ← mul_assoc, hf.holds (Nat.zero_le i)]

theorem telescope (hf : Wick f) (hg : Wick g)
    (e : ∀ i, Trade (f i - f (i+1)) (g i - g (i+1))) : Trade (f 0) (g 0) := by
  choose x y h using e
  obtain ⟨xy, hx⟩ := one_side hf hg h
  obtain ⟨yx, hy⟩ := one_side hg hf (fun i => (h i).symm)
  exact ⟨_, _, xy, yx, hx, hy⟩

end Wick
end

/-- Subtraction (Euclid's algorithm) run on reals. -/
private lemma subtract {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ u v : ℕ → ℝ, u 0 = x ∧ v 0 = y ∧ Antitone u ∧ Antitone v ∧
      (∀ i, 0 ≤ u i ∧ 0 ≤ v i ∧
        ((u i ≤ v i ∧ u (i+1) = u i ∧ v (i+1) = v i - u i) ∨
         (v i ≤ u i ∧ v (i+1) = v i ∧ u (i+1) = u i - v i))) ∧
      (Tendsto u atTop (𝓝 0) ∨ Tendsto v atTop (𝓝 0)) := by
  let next : ℝ × ℝ → ℝ × ℝ := fun (a, b) =>
    if a ≤ b then (a, b-a) else (a-b, b)
  let w : ℕ → ℝ × ℝ := Nat.rec (x, y) (fun _ => next)
  let u i := (w i).1
  let v i := (w i).2
  have step i :
      (u i ≤ v i ∧ u (i+1) = u i ∧ v (i+1) = v i - u i) ∨
      (v i ≤ u i ∧ v (i+1) = v i ∧ u (i+1) = u i - v i) := by
    have e : (u (i+1), v (i+1)) =
        if u i ≤ v i then (u i, v i - u i) else (u i - v i, v i) := rfl
    split_ifs at e with h
    · exact .inl ⟨h, Prod.mk.inj e⟩
    · exact .inr ⟨le_of_not_ge h, (Prod.mk.inj e).symm⟩
  have nn (i) : 0 ≤ u i ∧ 0 ≤ v i := by
    induction i with
    | zero => exact ⟨hx, hy⟩
    | succ i ih =>
      rcases step i with ⟨h, hu, hv⟩|⟨h, hv, hu⟩
      · rw [hu, hv]
        exact ⟨ih.1, sub_nonneg.mpr h⟩
      · rw [hu, hv]
        exact ⟨sub_nonneg.mpr h, ih.2⟩
  have au : Antitone u := antitone_nat_of_succ_le (fun i => by
    rcases step i with h|h
    · exact h.2.1.le
    · exact h.2.2.le.trans (sub_le_self _ (nn i).2))
  have av : Antitone v := antitone_nat_of_succ_le (fun i => by
    rcases step i with h|h
    · exact h.2.2.le.trans (sub_le_self _ (nn i).1)
    · exact h.2.1.le)
  refine ⟨u, v, rfl, rfl, au, av, fun i => ⟨(nn i).1, (nn i).2, step i⟩, ?_⟩
  have lu := tendsto_atTop_ciInf au ⟨0, by rintro _ ⟨i, rfl⟩; exact (nn i).1⟩
  have lv := tendsto_atTop_ciInf av ⟨0, by rintro _ ⟨i, rfl⟩; exact (nn i).2⟩
  have e : max (iInf u) (iInf v) = iInf u + iInf v := by
    apply tendsto_nhds_unique (lu.max lv)
    apply ((lu.add lv).comp (tendsto_add_atTop_nat 1)).congr'
    filter_upwards with i
    change u (i+1) + v (i+1) = _
    rcases step i with ⟨h, hu, hv⟩|⟨h, hv, hu⟩
    · rw [hu, hv, max_eq_right h, add_sub_cancel]
    · rw [hu, hv, max_eq_left h, sub_add_cancel]
  rcases le_total (iInf u) (iInf v) with h|h
  · rw [max_eq_right h] at e
    exact .inl ((show iInf u = 0 from by linarith) ▸ lu)
  · rw [max_eq_left h] at e
    exact .inr ((show iInf v = 0 from by linarith) ▸ lv)

variable {R : Type*} [Ring R] [UniformSpace R]
variable {p q : ℝ → R} {L S : ℝ}

/-- One strip `p` of width `L`, commuting with projections `q` of another. -/
structure Strip (L : ℝ) (p q : ℝ → R) : Prop where
  top : p L = 1
  nested {x y} (h : x ≤ y) : p y * p x = p x ∧ p x * p y = p x
  comm (x y) : Commute (p x) (q y)
  shift {x y} (hx : 0 ≤ x) (hy : x ≤ y) (hL : y ≤ L) :
    ∃ a b, Cross (p x) (p y - p (y-x)) a b ∧ ∀ z, Commute (q z) a ∧ Commute (q z) b
  fades {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) : Fades (fun i => p (u i))

namespace Strip
variable (hp : Strip L p q) (hq : Strip S q p)
include hp hq

private lemma slide {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (hy' : y ≤ L) (z : ℝ) :
    Trade (p x * q z) (p y * q z - p (y-x) * q z) := by
  rw [← sub_mul]
  obtain ⟨_, _, e, h⟩ := hp.shift hx hy hy'
  exact e.right (hq.nested le_rfl).1 (h z).1 (h z).2

private lemma strip_out {x y k : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x)
    (hy : x ≤ y) (hy' : y ≤ L) (hy'' : k*y ≤ S) :
    Trade (p x * q (k*y) - p x * q (k*(y-x)))
      (p y * q (k*x) - p (y-x) * q (k*x)) := by
  refine Trade.trans ?_ (hp.slide hq hx hy hy' _)
  apply Trade.symm
  rw [mul_sub, (hp.comm x _).eq, (hp.comm x _).eq, (hp.comm x _).eq]
  exact hq.slide hp (mul_nonneg hk hx) (mul_le_mul_of_nonneg_left hy hk) hy'' _

private lemma wick {u v : ℕ → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (au : Antitone u) (av : Antitone v)
    (h : Tendsto u atTop (𝓝 0) ∨ Tendsto v atTop (𝓝 0)) :
    Wick (fun i => p (u i) * q (k*v i)) where
  fades := by
    rcases h with h|h
    · exact (hp.fades h).right _
    · have h' : Tendsto (fun i => k*v i) atTop (𝓝 0) :=
        (mul_zero k) ▸ h.const_mul k
      simp_rw [fun x y => (hp.comm x y).eq]
      exact (hq.fades h').right _
  nested h := by
    obtain ⟨h1, h2⟩ := hp.nested (au h)
    obtain ⟨h3, h4⟩ := hq.nested (mul_le_mul_of_nonneg_left (av h) hk)
    constructor
    · rw [(hq.comm _ _).mul_mul_mul_comm, h1, h3]
    · rw [(hq.comm _ _).mul_mul_mul_comm, h2, h4]

variable [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] [IsTopologicalRing R]

theorem equal_area {x y k : ℝ} (hk : 0 ≤ k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ L) (hy' : y ≤ L)
    (hx'' : k*x ≤ S) (hy'' : k*y ≤ S) :
    Trade (p x * q (k*y)) (p y * q (k*x)) := by
  obtain ⟨u, v, rfl, rfl, au, av, step, h⟩ := subtract hx hy
  refine (hp.wick hq hk au av h).telescope (hp.wick hq hk av au h.symm) (fun i => ?_)
  rcases step i with ⟨hu, hv, h⟩
  rcases h with ⟨h, eu, ev⟩|⟨h, ev, eu⟩
  · rw [eu, ev]
    exact hp.strip_out hq hk hu h ((av (Nat.zero_le i)).trans hy')
      ((mul_le_mul_of_nonneg_left (av (Nat.zero_le i)) hk).trans hy'')
  · rw [eu, ev]
    apply Trade.symm
    exact hp.strip_out hq hk hv h ((au (Nat.zero_le i)).trans hx')
      ((mul_le_mul_of_nonneg_left (au (Nat.zero_le i)) hk).trans hx'')

/-- An arbitrary prefix rectangle of half-area is equivalent to either half
of the whole space (cut by the midline of the first coordinate). -/
theorem two_halves {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hx' : x ≤ L) (hy' : y ≤ S) (he : x*y = L/2*S) :
    Trade (p x * q y) (p (L/2)) ∧ Trade (p x * q y) (1 - p (L/2)) := by
  have hL : 0 ≤ L := hx.le.trans hx'
  have hS : 0 ≤ S := hy.le.trans hy'
  let k := S/x
  have hi : 0 ≤ L/2 := by positivity
  have hj : L/2 ≤ L := by linarith
  have e : k * x = S := div_mul_cancel₀ _ hx.ne'
  have f : k * (L/2) = y :=
    mul_left_cancel₀ hx.ne' (by rw [← mul_assoc, mul_comm x k, e, he, mul_comm])
  have h := hp.equal_area hq (div_nonneg hS hx.le) hx.le hi hx' hj e.le (f.le.trans hy')
  rw [f, e, hq.top, mul_one] at h
  refine ⟨h, h.trans ?_⟩
  obtain ⟨a, b, g, _⟩ := hp.shift hi hj le_rfl
  rw [hp.top, show L-L/2=L/2 from by linarith] at g
  exact ⟨_, _, g⟩

end Strip
end Rotor
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
