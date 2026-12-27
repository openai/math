module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeType.TimeHaar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Slice

/-!
# Measurable phase representatives and deck integration
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BSD.P3
open P2 WeilGroup

variable {p : Nat.Primes}

namespace Phase

theorem exists_rep (p : Nat.Primes) :
    ∃ f : Phase p → TimeAxis, Measurable f ∧
      (∀ q, of p (f q) = q) ∧ (∀ q, (f q).t = q.time) := by
  let I := (ratPlace p).inertia
  have : IsClosed (I : Set GQ) :=
    ((inertia_closed (p := p)).isCompact.image (ratPlace p).loc.continuous).isClosed
  obtain ⟨s,-,hs⟩ := Common.exists_quot_section I
  let snap (x : TimeAxis) : TimeAxis := ⟨x.t, s x.g⟩
  have hc : Continuous snap := TimeType.continuous_mk TimeType.continuous_t
      (s.continuous.comp (QuotientGroup.continuous_mk.comp TimeType.continuous_g))
  let n (x : TimeAxis) := toIcoDiv (period_pos p) 0 x.t
  let k (x : TimeAxis) := x * deck (frob p ^ (-n x))
  have hm : Measurable k := by
    have hn : Measurable n := by
      unfold n; simp only [toIcoDiv_eq_floor]
      exact Int.floor_mono.measurable.comp
        ((TimeType.continuous_t.measurable.sub_const _).div_const _)
    exact measurable_id.mul ((measurable_of_countable (fun i : ℤ => deck (frob p ^ (-i)))).comp hn)
  have hr (x) : (k x).t ∈ Ico 0 (0 + period p) := by
    simp only [k, TimeType.mul_t, deck_t, deg_frob_zpow, Int.cast_neg, neg_mul, ← sub_eq_add_neg]
    simpa [n] using sub_toIcoDiv_zsmul_mem_Ico (period_pos p) 0 x.t
  have hk (x) : of p (k x) = of p x := of_mul_deck ..
  have hinv (x) (w : WeilGroup p) : snap (k (x * deck w)) = snap (k x) := by
    obtain ⟨ht,hg⟩ := (of_eq_on (hr (x * deck w)) (hr x)).mp (by simp only [hk, of_mul_deck])
    exact TimeType.ext ht (congrArg s (QuotientGroup.eq.mpr hg))
  refine ⟨lift _ hinv, measurable_iff.mpr (hc.measurable.comp hm), ?_, ?_⟩
  · intro q; obtain ⟨x,rfl⟩ := of_surjective q
    refine Eq.trans ?_ (hk x)
    change of p (snap (k x)) = _
    rw [of_eq_on _ (hr x)]
    · exact ⟨rfl, QuotientGroup.eq.mp (hs _)⟩
    · exact hr _
  · intro q; obtain ⟨x,rfl⟩ := of_surjective q
    simpa only [time, hk, lift_of] using (timeFrom_of_eq (hr x)).symm

def rep : Phase p → TimeAxis := (exists_rep p).choose

@[fun_prop] theorem measurable_rep : Measurable (rep (p := p)) :=
  (exists_rep p).choose_spec.1

@[simp] theorem of_rep (q : Phase p) : of p q.rep = q :=
  (exists_rep p).choose_spec.2.1 q

@[simp] theorem rep_t (q : Phase p) : q.rep.t = q.time :=
  (exists_rep p).choose_spec.2.2 q

end Phase

namespace WeilGroup

instance : Measure.Regular (volume : Measure (WeilGroup p)) :=
  inferInstanceAs (Measure.Regular (Measure.haarMeasure (unitFiber p)))

instance : Measure.IsMulRightInvariant (volume : Measure (WeilGroup p)) where
  map_mul_right_eq_self g := by
    let μ := volume.map (· * g)
    have : μ.Regular := Measure.Regular.map (Homeomorph.mulRight g)
    have eq := Measure.isMulLeftInvariant_eq_smul_of_regular μ volume
    have : μ {w | w.deg = 0} = 1 := by
      rw [show μ = _ from rfl, Measure.map_apply (measurable_mul_const g)
        (isOpen_deg 0).measurableSet]
      convert volume_deg (p := p) (-g.deg) using 2
      ext; simp [eq_neg_iff_add_eq_zero]
    rw [eq, Measure.smul_apply, volume_deg] at this
    change μ = volume
    rw [eq, show μ.haarScalarFactor volume = 1 by simpa using this, one_smul]

end WeilGroup

namespace Phase

/-- Periodized value of an axis function, centered at phase `r` and evaluated at phase
`q`. Normalized so that integration gives the full axis integral. -/
def foldAt (f : TimeAxis → ℝ) (r q : Phase p) : ℝ :=
  period p * ∫ w : WeilGroup p, f (q.rep * deck w / r.rep)

def fold (f : TimeAxis → ℝ) (q : Phase p) : ℝ :=
  period p * ∫ w : WeilGroup p, f (q.rep * deck w)

lemma fold_of (f : TimeAxis → ℝ) (x) :
    fold f (of p x) = period p * ∫ w : WeilGroup p, f (x * deck w) := by
  obtain ⟨g,h⟩ := of_eq.mp (of_rep (of p x)).symm
  rw [fold, h]
  conv => rhs; rw [← integral_mul_left_eq_self _ g]
  simp_rw [map_mul, mul_assoc]

lemma foldAt_of (f : TimeAxis → ℝ) (y q) :
    foldAt f (of p y) q = fold (fun x => f (x / y)) q := by
  obtain ⟨g,h⟩ := of_eq.mp (of_rep (of p y)).symm
  rw [foldAt, h, fold]
  conv => rhs; rw [← integral_mul_right_eq_self _ g⁻¹]
  simp_rw [map_mul, map_inv, div_eq_mul_inv, mul_inv_rev, mul_assoc]

@[simp] lemma foldAt_one (f : TimeAxis → ℝ) (q : Phase p) :
    foldAt f (of p 1) q = fold f q := by simp [foldAt_of]

lemma fold_nonneg {f : TimeAxis → ℝ} (h : ∀ x, 0 ≤ f x) (q : Phase p) :
    0 ≤ fold f q := mul_nonneg (period_pos p).le (integral_nonneg fun _ => h _)

lemma foldAt_nonneg {f : TimeAxis → ℝ} (h : ∀ x, 0 ≤ f x) (r q : Phase p) :
    0 ≤ foldAt f r q := mul_nonneg (period_pos p).le (integral_nonneg fun _ => h _)

lemma fold_mul_pull (f : TimeAxis → ℝ) (h : Phase p → ℝ) (q) :
    fold (fun x => f x * h (of p x)) q = fold f q * h q := by
  simp [fold, integral_mul_const, mul_assoc]

lemma fold_eq_zero {f : TimeAxis → ℝ} {q : Phase p}
    (h : ∀ x, of p x = q → f x = 0) : fold f q = 0 := by
  have hx (w : WeilGroup p) := h (q.rep * deck w) (by simp)
  simp [fold, hx]

lemma foldAt_eq_zero {f : TimeAxis → ℝ} {r q : Phase p}
    (h : ∀ x : TimeAxis, x • r = q → f x = 0) : foldAt f r q = 0 := by
  obtain ⟨y,rfl⟩ := of_surjective r
  rw [foldAt_of]
  exact fold_eq_zero fun _ hx => h _ (by simpa)

end Phase
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
