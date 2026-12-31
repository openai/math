module

public import OAI.NumberTheory.Langlands.Heart
public import OAI.NumberTheory.Langlands.IsCharge
public import OAI.NumberTheory.Langlands.TriCat.TriShift
import OAI.NumberTheory.Langlands.Cuts.CohExact
import OAI.NumberTheory.Langlands.PriceRay
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Extending a length on a bounded heart to an Euler charge

Along the long exact sequence supplied by a triangle, in computing
partial Euler characteristics we need one boundary term (here: length of
the kernel on cohomology). We induct in a form implying independence of this
term even from the choice of arrows realizing the triangle.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Cuts

open CategoryTheory Limits

variable {C : TriCat.{0}} (Q : Cuts C) {X Y Z : C} {p : ℝ}

public lemma high_shift_int (k : ℤ) :
    Q.High (p+k) (C.shift X k) ↔ Q.High p X := by
  refine TriCat.shift_ind (p := fun k => Q.High (p+k) (C.shift X k) ↔ Q.High p X)
    (by simp) (fun k => ?_) k
  rw [Int.cast_add, Int.cast_one, ← add_assoc, Q.high_susp (C.susp_shift X k)]

public lemma low_shift_int (k : ℤ) :
    Q.Low (p+k) (C.shift X k) ↔ Q.Low p X := by
  refine TriCat.shift_ind (p := fun k => Q.Low (p+k) (C.shift X k) ↔ Q.Low p X)
    (by simp) (fun k => ?_) k
  rw [Int.cast_add, Int.cast_one, ← add_assoc, Q.low_susp (C.susp_shift X k)]

variable (L : Length (Q.heart p) ℝ)

def wt (X : C) : ℂ := L (Q.H p X)

def rt (f : X ⟶ Y) : ℂ := L.rk (Q.Hmap p f)

lemma rt_add {f : X ⟶ Y} {g : Y ⟶ Z} (t : C.tri f g) :
    Q.rt L f + Q.rt L g = Q.wt L Y := by
  unfold rt wt; exact_mod_cast L.rk_add (Q.Hmap_exact p t)

lemma rt_zero (h : Q.wt L X = 0) (f : X ⟶ Y) : Q.rt L f = 0 := by
  unfold rt
  rw [wt, Complex.ofReal_eq_zero] at h
  exact_mod_cast ((L.rk_le_src (Q.Hmap p f)).trans_eq h).antisymm (L.rk_nonneg _)

lemma wt_left {a : ℝ} (ha : Q.High a X) (k : ℤ) (hk : p+1+k ≤ a) :
    Q.wt L (C.shift X (-k)) = 0 := by
  rw [wt, Complex.ofReal_eq_zero]
  exact L.isZero (Q.H_zero_high p (Q.high_mono ((Q.high_shift_int _).mpr ha)
    (by push_cast; linarith)))

lemma wt_right {b : ℝ} (hb : Q.Low b X) (k : ℤ) (hk : b ≤ p+k) :
    Q.wt L (C.shift X (-k)) = 0 := by
  rw [wt, Complex.ofReal_eq_zero]
  exact L.isZero (Q.H_zero_low p (Q.low_mono ((Q.low_shift_int _).mpr hb)
    (by push_cast; linarith)))

def eulerTerm (X : C) (k : ℤ) := ray k * Q.wt L (C.shift X (-k))
def euler (X : C) := ∑ᶠ k, Q.eulerTerm L X k
def between (m n : ℤ) (X : C) := ∑ k ∈ Finset.Ioc m n, Q.eulerTerm L X k

lemma via_between {m n : ℤ} (x : Q.Ioc (p+1+m) (p+n) X) :
    Q.euler L X = Q.between L m n X := by
  refine finsum_eq_sum_of_support_subset _ (fun k hk => Finset.mem_Ioc.mpr ⟨?_,?_⟩)
  · by_contra! e
    apply hk
    rw [eulerTerm, Q.wt_left L x.1 k (by gcongr), mul_zero]
  · by_contra! e
    apply hk
    rw [eulerTerm, Q.wt_right L x.2 k (by gcongr), mul_zero]

lemma step {m n : ℤ} (mn : m ≤ n) (X : C) :
    Q.between L m (n+1) X =
      -ray n * Q.wt L (C.shift X (-(n+1))) + Q.between L m n X := by
  have e : Finset.Ioc m (n+1) = insert (n+1) (Finset.Ioc m n) := by
    ext; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [between, e,
    Finset.sum_insert (by simp), eulerTerm, Int.cast_add, Int.cast_one, ray_add_one]
  rfl

lemma boundary {m : ℤ} (baseX : Q.wt L (C.shift X (-m)) = 0)
    (n : ℤ) (mn : m ≤ n) :
    ∀ (f : C.shift X (-n) ⟶ C.shift Y (-n)) (g : C.shift Y (-n) ⟶ C.shift Z (-n)),
      C.tri f g →
      Q.between L m n X + Q.between L m n Z - Q.between L m n Y =
        ray n * (Q.wt L (C.shift X (-n)) - Q.rt L f) := by
  induction n, mn using Int.leInduction with
  | base =>
    intro f g _
    simp [between,baseX,Q.rt_zero L baseX]
  | succ n mn ih =>
    intro f g t
    have s (X : C) : C.susp (C.shift X (-(n+1))) (C.shift X (-n)) := by
      rw [show -(n+1) = -n-1 by omega]
      exact C.susp_shift' _ _
    obtain ⟨_,u⟩ := t.rot (s _)
    obtain ⟨_,v⟩ := u.rot (s _)
    obtain ⟨_,w⟩ := v.rot (s _)
    rw [Q.step L mn, Q.step L mn, Q.step L mn, Int.cast_add, Int.cast_one, ray_add_one]
    linear_combination ih _ _ w - ray n * Q.rt_add L t + ray n * Q.rt_add L u -
      ray n * Q.rt_add L v

lemma euler_add (t : C.ext X Y Z) :
    Q.euler L Y = Q.euler L X + Q.euler L Z := by
  obtain ⟨a,b,lt,x⟩ := Q.bounded_lt X
  obtain ⟨c,d,z₁,z₂⟩ := Q.bounded Z
  obtain ⟨m,hm⟩ := exists_int_lt (min a c - (p+1))
  obtain ⟨n,hn⟩ := exists_int_gt (max b d - p)
  obtain ⟨a',c'⟩ := le_min_iff.mp (by linarith : p+1+m ≤ min a c)
  obtain ⟨b',d'⟩ := max_le_iff.mp (by linarith : max b d ≤ p+n)
  have mn : m ≤ n := by exact_mod_cast (by linarith : (m:ℝ) ≤ n)
  have x' : Q.Ioc _ _ X := ⟨Q.high_mono x.1 a', Q.low_mono x.2 b'⟩
  have z' : Q.Ioc _ _ Z := ⟨Q.high_mono z₁ c', Q.low_mono z₂ d'⟩
  have y' : Q.Ioc _ _ Y := ⟨Q.high_ext t x'.1 z'.1, Q.low_ext t x'.2 z'.2⟩
  obtain ⟨f,g,u⟩ := t.shift (-n)
  rw [Q.via_between L x', Q.via_between L z', Q.via_between L y']
  symm
  rw [← sub_eq_zero, Q.boundary L (Q.wt_left L x.1 m a') n mn f g u]
  have last := Q.wt_right L x.2 n b'
  rw [last, Q.rt_zero L last, sub_zero, mul_zero]

/-- Extend heart length by signed summation. -/
public theorem exists_charge :
    ∃ W : C → ℂ, IsCharge W ∧ ∀ X : Q.heart p, W X.1 = L X := by
  refine ⟨Q.euler L, fun _ _ _ => Q.euler_add L, fun X => ?_⟩
  rw [euler, finsum_eq_single _ 0]
  · rw [eulerTerm, Int.cast_zero, ray_zero, one_mul, neg_zero, TriCat.shift_zero,
      wt, ← L.iso (Q.Hiso _ X)]
  · intro k hk
    rw [eulerTerm]
    rcases lt_or_gt_of_ne hk with h|h
    · have : (k:ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      rw [Q.wt_left L X.2.1 k (by linarith), mul_zero]
    · have : 1 ≤ (k:ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      rw [Q.wt_right L X.2.2 k (by linarith), mul_zero]

end OAI.NumberTheory.Langlands.Cuts
