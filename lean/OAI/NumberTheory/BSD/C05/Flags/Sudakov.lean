module

public import OAI.NumberTheory.BSD.C05.Gauss.Centered
public import OAI.NumberTheory.BSD.C05.Flags.Width

noncomputable section

open MeasureTheory ProbabilityTheory OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.Sudakov

attribute [local instance] isGaussian_map_lm

variable {ι : Type*} [Fintype ι]

structure Law (ι : Type*) [Fintype ι] where
  μ : Measure (ι → ℝ)
  [gaussian : IsGaussian μ]
  [centered : Centered μ]

attribute [instance] Law.gaussian Law.centered

def D (X : Law ι) (i j : ι) := av X.μ fun x => (x i - x j)^2

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsGaussian μ] [Centered μ]

def image (L : E →ₗ[ℝ] (ι → ℝ)) : Law ι := ⟨μ.map L⟩

lemma av_image (L : E →ₗ[ℝ] (ι → ℝ)) (f : (ι → ℝ) → ℝ) (hf : Slow f := by fun_prop) :
    av (image μ L).μ f = av μ fun x => f (L x) :=
  (av_comp (show MeasurePreserving L μ (image μ L).μ from ⟨(Slow.lm L).measurable, rfl⟩) f hf).symm

end

instance : Add (Law ι) := ⟨fun X Y =>
  image (X.μ.prod Y.μ) (LinearMap.fst .. + LinearMap.snd ..)⟩

def scale (r : ℝ) (X : Law ι) : Law ι := image X.μ (r • LinearMap.id)

lemma av_addLaw (X Y : Law ι) (f : (ι → ℝ) → ℝ) (hf : Slow f := by fun_prop) :
    av (X + Y).μ f = av X.μ fun x => av Y.μ fun y => f (x + y) := by
  have h : av (X + Y).μ f = av (X.μ.prod Y.μ) fun z => f (z.1 + z.2) :=
    av_image _ (LinearMap.fst .. + LinearMap.snd ..) f hf
  rw [h, av_fubini _]

lemma av_scale (X : Law ι) (r : ℝ) (f : (ι → ℝ) → ℝ) (hf : Slow f := by fun_prop) :
    av (scale r X).μ f = av X.μ fun x => f (r • x) :=
  av_image _ (r • LinearMap.id) f hf

def diff (i j : ι) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x i - x j
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp [mul_sub]

lemma D_comm (X : Law ι) (i j) : D X i j = D X j i := by simp [D, sub_sq_comm]

lemma D_self (X : Law ι) (i) : D X i i = 0 := by simp [D]

@[simp] lemma D_scale (X : Law ι) (r : ℝ) (i j : ι) :
    D (scale r X) i j = r^2 * D X i j := by
  rw [D, av_scale _ _ _, D]
  simp [← mul_sub, mul_pow]

@[simp] lemma D_add (X Y : Law ι) (i j : ι) :
    D (X + Y) i j = D X i j + D Y i j := by
  have m : av Y.μ (fun y => y i - y j) = 0 :=
    Centered.linear Y.μ (diff i j)
  rw [D, av_addLaw _ _ _, D, D]
  simp only [Pi.add_apply, add_sub_add_comm _ _ _ _, add_sq,
    av_add, av_const_mul, av_const, m]
  simp

lemma prod_moment (X : Law ι) (i j k) :
    av X.μ (fun x => (x i - x k) * (x j - x k)) = (D X i k + D X j k - D X i j) / 2 := by
  have h (x : ι → ℝ) : (x i - x k) * (x j - x k) =
      ((x i - x k)^2 + (x j - x k)^2 - (x i - x j)^2) / 2 := by ring
  simp [h, D]

def anchor (k : ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi fun i => diff i k

lemma anchored (X Y : Law ι) (k : ι) (h : ∀ i j, D X i j = D Y i j) :
    IdentDistrib (anchor k) (anchor k) X.μ Y.μ := by
  classical
  refine gaussian_identDistrib _ _ fun l => ?_
  let c (i) := l (Pi.single i 1)
  have e (x : ι → ℝ) :
      l (anchor k x) ^ 2 =
      ∑ i, ∑ j, (c i * c j) * ((x i - x k) * (x j - x k)) := by
    have e' : anchor k x = ∑ i, (x i - x k) • Pi.single i 1 := by
      ext i
      simp [anchor, diff, Pi.single_apply]
    rw [e', map_sum, sq, Finset.sum_mul_sum]
    simp only [map_smul, smul_eq_mul, c]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [e, av_sum, av_const_mul, prod_moment, h]

structure Gauge (ι : Type*) [Fintype ι] where
  w : (ι → ℝ) → ℝ
  slow : Slow w
  const_add (x) (c : ℝ) : w (x + fun _ => c) = w x
  submod (x y) : w (x ⊓ y) + w (x ⊔ y) ≤ w x + w y
  add_le (x y) : w (x + y) ≤ w x + w y
  smul (r : ℝ) (x) : w (r • x) = |r| * w x

namespace Gauge

attribute [local fun_prop] slow

variable (g : Gauge ι)

def price (X : Law ι) := av X.μ g.w

lemma price_eq (X Y : Law ι) (h : ∀ i j, D X i j = D Y i j) : g.price X = g.price Y := by
  cases isEmpty_or_nonempty ι
  · have e : g.w = (fun _ => g.w 0) := funext fun _ => congrArg g.w (Subsingleton.elim ..)
    rw [price, price, e, av_const, av_const]
  · obtain ⟨k⟩ := ‹Nonempty ι›
    have e (x) : g.w (anchor k x) = g.w x := by
      simpa [show x + (fun _ => -(x k)) = anchor k x from rfl] using g.const_add x (-(x k))
    simpa only [e, price] using av_identDistrib (anchored X Y k h) g.w

lemma price_scale (X : Law ι) (r : ℝ) : g.price (scale r X) = |r| * g.price X := by
  rw [price, av_scale _ _ _]
  simp [g.smul, price]

lemma price_add_le (X Y : Law ι) : g.price (X + Y) ≤ g.price X + g.price Y := by
  rw [price, av_addLaw _ _ _]
  apply le_trans (b := av X.μ fun x => av Y.μ fun y => g.w x + g.w y)
  · exact av_mono fun x => av_mono fun y => g.add_le x y
  · simp [price]

lemma price_le_add (X Y : Law ι) : g.price X ≤ g.price (X + Y) + g.price Y := by
  have h := av_mono' X.μ (fun x => av Y.μ fun _ => g.w x)
    (fun x => av Y.μ fun y => g.w (x + y) + g.w y) fun x => av_mono fun y => by
      have e : g.w (-y) = g.w y := by simpa using g.smul (-1) y
      simpa only [add_neg_cancel_right, e] using g.add_le (x + y) (-y)
  rw [price, price, price, av_addLaw _ _ _]
  simpa using h

/-- Can realize an increment-variance change with an ordered pair of noises. -/
def Can (d : ι → ι → ℝ) : Prop :=
  ∃ P N : Law ι, (∀ i j, D N i j - D P i j = d i j) ∧
    ∀ Z : Law ι, g.price (Z + P) ≤ g.price (Z + N)

lemma can_zero : g.Can 0 := ⟨⟨white ι⟩, ⟨white ι⟩, by simp, fun _ => le_rfl⟩

lemma Can.add {g : Gauge ι} {d e} (hd : g.Can d) (he : g.Can e) : g.Can (d + e) := by
  obtain ⟨P, N, h, k⟩ := hd
  obtain ⟨P', N', h', k'⟩ := he
  refine ⟨P + P', N + N', fun i j => by
    simp only [D_add, Pi.add_apply, ← h, ← h']; ring, fun Z => ?_⟩
  calc
    g.price (Z + (P + P')) = g.price (Z + P + P') :=
      g.price_eq _ _ (by simp [add_assoc])
    _ ≤ g.price (Z + P + N') := k' _
    _ = g.price (Z + N' + P) :=
      g.price_eq _ _ (by intros; simp only [D_add]; ring)
    _ ≤ g.price (Z + N' + N) := k _
    _ = g.price (Z + (N + N')) :=
      g.price_eq _ _ (by intros; simp only [D_add]; ring)

lemma can_sum {α : Type*} (s : Finset α) (f : α → ι → ι → ℝ) (h : ∀ i, g.Can (f i)) :
    g.Can (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using g.can_zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

/-- Cancel a catalyst by repeating the comparison n times. -/
lemma compare_can (X Y : Law ι) (h : g.Can (fun i j => D Y i j - D X i j)) :
    g.price X ≤ g.price Y := by
  obtain ⟨P, N, hd, h⟩ := h
  have rep (n : ℕ) :
      g.price (scale (Real.sqrt n) X + P) ≤ g.price (scale (Real.sqrt n) Y + P) := by
    let Z (k : ℕ) := scale (Real.sqrt (n - k : ℝ)) X + scale (Real.sqrt k) Y
    have dz (k : ℕ) (hk : k ≤ n) (i j) :
        D (Z k) i j = (n - k : ℝ) * D X i j + k * D Y i j := by
      simp [Z, Real.sq_sqrt (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hk))]
    have start : g.price (scale (Real.sqrt n) X + P) = g.price (Z 0 + P) :=
      g.price_eq _ _ (by simp [dz 0 (Nat.zero_le _)])
    have finish : g.price (Z n + P) = g.price (scale (Real.sqrt n) Y + P) :=
      g.price_eq _ _ (by simp [dz n le_rfl])
    rw [start, ← finish]
    suffices ∀ k ≤ n, g.price (Z 0 + P) ≤ g.price (Z k + P) from this n le_rfl
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hk' : k ≤ n := (Nat.le_succ _).trans hk
      refine ((ih hk').trans (h (Z k))).trans_eq (g.price_eq _ _ fun i j => ?_)
      rw [D_add, D_add _ P, dz k hk', dz _ hk, Nat.cast_succ]
      linarith only [hd i j]
  have big (n : ℕ) : (n : ℝ) * (g.price X - g.price Y) ≤ 2 * g.price P := by
    have h' := rep (n^2)
    rw [Nat.cast_pow, Real.sqrt_sq (by positivity)] at h'
    have lo := g.price_le_add (scale n X) P
    have hi := g.price_add_le (scale n Y) P
    rw [price_scale, abs_of_nonneg (by positivity)] at lo hi
    linarith only [lo, hi, h']
  by_contra! hxy
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * g.price P / (g.price X - g.price Y))
  exact (big n).not_gt ((div_lt_iff₀ (sub_pos.mpr hxy)).mp hn)

end Gauge

def ray (v : ι → ℝ) : Law ι :=
  image (gaussianReal 0 1) ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v)

lemma av_ray (v : ι → ℝ) (f : (ι → ℝ) → ℝ) (hf : Slow f := by fun_prop) :
    av (ray v).μ f = av (gaussianReal 0 1) fun t : ℝ => f (t • v) :=
  av_image _ ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v) _ hf

public lemma av_std_sq : av (gaussianReal 0 1) (fun t => t^2) = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  rw [(Slow.id.pow 2).av_eq]
  simpa using h

@[simp] lemma D_ray (v : ι → ℝ) (i j) : D (ray v) i j = (v i - v j)^2 := by
  rw [D, av_ray _ _]
  simp [← mul_sub, mul_pow, av_std_sq]

lemma std_mono (f g : ℝ → ℝ) (h : ∀ t, 0 ≤ t → f t + f (-t) ≤ g t + g (-t))
    (hf : Slow f := by fun_prop) (hg : Slow g := by fun_prop) :
    av (gaussianReal 0 1) f ≤ av (gaussianReal 0 1) g := by
  have a : av (gaussianReal 0 1) (fun t => f t + f (-t)) ≤
      av (gaussianReal 0 1) (fun t => g t + g (-t)) := av_mono fun t => by
        rcases le_total 0 t with ht|ht
        · exact h t ht
        · rw [add_comm, add_comm (g _)]
          simpa using h (-t) (neg_nonneg.mpr ht)
  have p : MeasurePreserving (fun t => -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  rw [av_add, av_add, av_comp p f, av_comp p g] at a
  linarith only [a]

namespace Gauge

attribute [local fun_prop] slow
variable (g : Gauge ι)

lemma compare_flip (X : Law ι) (u v : ι → ℝ) (h : ∀ i, |v i| = u i) :
    g.price (X + ray u) ≤ g.price (X + ray v) := by
  rw [price, price, av_addLaw _ _ _, av_addLaw _ _ _]
  refine av_mono fun x => ?_
  rw [av_ray _ _, av_ray _ _]
  refine std_mono _ _ fun t ht => ?_
  have hi : (x + t • v) ⊓ (x + -t • v) = x + -t • u := by
    ext i
    change min (x i + t * v i) (x i + -t * v i) = x i + -t * u i
    have e : t * u i = |t * v i| := by rw [abs_mul, abs_of_nonneg ht, h]
    rw [neg_mul, neg_mul, e, ← add_min, abs_eq_max_neg, show -(max (t * v i) (-(t * v i))) =
      min (t * v i) (-(t * v i)) by simpa [inf_comm] using neg_sup (t * v i) (-(t * v i))]
  have hs : (x + t • v) ⊔ (x + -t • v) = x + t • u := by
    ext i
    change max (x i + t * v i) (x i + -t * v i) = x i + t * u i
    have e : t * u i = |t * v i| := by rw [abs_mul, abs_of_nonneg ht, h]
    rw [neg_mul, e, ← add_max]
    rfl
  rw [add_comm, ← hi, ← hs]
  exact g.submod _ _

variable [DecidableEq ι]

lemma can_edge (a b : ι) (d : ℝ) (hd : 0 ≤ d) (hd0 : a = b → d = 0) :
    g.Can (fun i j => (if i = a ∧ j = b then d / 2 else 0) +
      (if i = b ∧ j = a then d / 2 else 0)) := by
  by_cases h : a = b
  · simp [hd0 h]; exact g.can_zero
  let r := Real.sqrt (d / 8)
  have hr : r^2 = d / 8 := Real.sq_sqrt (by positivity)
  let u (i) := if i = a then r else if i = b then r else 0
  let v (i) := if i = a then r else if i = b then -r else 0
  have habs (i) : |v i| = u i := by
    unfold v u; split_ifs <;> simp [show 0 ≤ r from Real.sqrt_nonneg _]
  refine ⟨ray u, ray v, fun i j => ?_, fun Z => g.compare_flip Z _ _ habs⟩
  rw [D_ray, D_ray]
  rcases eq_or_ne i a with rfl|hia
  · by_cases hbj : j = b
    · simp [u, v, hbj, h, Ne.symm h]
      linarith only [hr]
    · simp [u, v, hbj, h]
  rcases eq_or_ne j a with rfl|hja
  · by_cases hbi : i = b
    · simp [u, v, hbi, h, Ne.symm h]
      linarith only [hr]
    · simp [u, v, hbi, hia]
  by_cases hi : i = b <;> by_cases hj : j = b <;> simp [u, v, hia, hja, hi, hj, Ne.symm h]

omit [DecidableEq ι] in
lemma compare (X Y : Law ι) (h : ∀ i j, D X i j ≤ D Y i j) : g.price X ≤ g.price Y := by
  classical
  let d a b := D Y a b - D X a b
  let p a b i j := (if i = a ∧ j = b then d a b / 2 else 0) +
      (if i = b ∧ j = a then d a b / 2 else 0)
  have hs a b : d a b = d b a := by unfold d; rw [D_comm, D_comm X]
  have e : d = ∑ a, ∑ b, p a b := by
    ext i j
    simp [p, Finset.sum_add_distrib, ite_and, Finset.sum_ite_irrel]
    rw [hs]
    ring
  apply g.compare_can
  change g.Can d
  rw [e]
  exact g.can_sum _ _ fun a => g.can_sum _ _ fun b =>
    g.can_edge a b _ (sub_nonneg.mpr (h a b)) (by rintro rfl; simp [d, D_self])

end Gauge
end OAI.NumberTheory.BSD.Sudakov

namespace OAI.NumberTheory.ShaFiniteness.Blocks

open HeckeWeil.AR
open BSD.Sudakov

variable {L : Type*} [RankLat L] {ι : Type} [Fintype ι] (b : Blocks L ι) (x : F L)

@[fun_prop] public lemma slow_size_flag_charge : Slow (fun c => size (b.flag c)) := by
  have e (c) : size (b.flag c) = √(∑ i, len (b.block i) * c i ^ 2) := by
    rw [← size_flag_sq, Real.sqrt_sq (size_nonneg _)]
  simp_rw [e]
  fun_prop

@[fun_prop] public lemma slow_width_right : Slow (b.width x) := by
  refine Slow.of_continuous (g := fun c => 2 * size x * size (b.flag c))
    (b.continuous_width_right x) (by fun_prop) fun c => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (b.width_nonneg ..)]
  exact b.width_le ..

def gauge : Gauge ι where
  w := b.width x
  slow := b.slow_width_right x
  const_add := b.width_add_const x
  submod := b.width_submod x
  add_le := b.width_add_le x
  smul r c := b.width_smul x c r

variable (μ ν : Measure (ι → ℝ)) [IsGaussian μ] [Centered μ] [IsGaussian ν] [Centered ν]

public lemma width_gaussian_av_le (h : ∀ i j : ι,
    av μ (fun z => (z i - z j)^2) ≤ av ν (fun z => (z i - z j)^2)) :
    av μ (b.width x) ≤ av ν (b.width x) :=
  (b.gauge x).compare ⟨μ⟩ ⟨ν⟩ h

public lemma width_gaussian_le (h : ∀ i j : ι,
    (∫ z, (z i - z j)^2 ∂μ) ≤ ∫ z, (z i - z j)^2 ∂ν) :
    (∫ z, b.width x z ∂μ) ≤ ∫ z, b.width x z ∂ν := by
  rw [← (b.slow_width_right x).av_eq, ← (b.slow_width_right x).av_eq]
  refine b.width_gaussian_av_le x μ ν fun i j => ?_
  have hw : Slow (fun z : ι → ℝ => (z i - z j)^2) := by fun_prop
  rw [hw.av_eq, hw.av_eq]
  exact h i j

public lemma width_compare_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure E) [IsGaussian P] [Centered P]
    (c : ι → ℝ) (V : E →ₗ[ℝ] (ι → ℝ))
    (h : ∀ i j, (c i - c j)^2 ≤ av P (fun z => (V z i - V z j)^2)) :
    av (gaussianReal 0 1) (fun t => |t|) * b.width x c ≤ av P (fun z => b.width x (V z)) := by
  have hd : ∀ i j, D (ray c) i j ≤ D (image P V) i j := by
    intro i j
    rw [D_ray, D, av_image _ _ _]
    exact h i j
  have a := b.width_gaussian_av_le x (ray c).μ (image P V).μ hd
  rw [av_image _ _ _, av_ray _ _] at a
  simpa [width_smul] using a

end OAI.NumberTheory.ShaFiniteness.Blocks
