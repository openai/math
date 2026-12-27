module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AbsoluteDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.H.Mat

open P2

universe u

structure Rate where
  dim : ℕ → ℕ
  pos : ∀ n, 0 < dim n
  poly : ∃ C k : ℕ, ∀ n, dim n ≤ C * (n+1)^k

def Rate.ofLinear (d : ℕ → ℕ) (pos : ∀ n, 0 < d n)
    (linear : ∃ C, ∀ n, d n ≤ C * (n+1)) : Rate :=
  ⟨d,pos,let ⟨C,h⟩ := linear; ⟨C,1,by simpa using h⟩⟩

instance : One Rate := ⟨⟨fun _ => 1, by simp, 1, 0, by simp⟩⟩

abbrev Box (r : Rate) :=
  ∀ n, Matrix (Fin (r.dim n)) (Fin (r.dim n)) Qbar

/-- Cofinal scale (ℕ-indexed with arithmetic scale `n+1`). -/
structure Speed where
  u : Ultrafilter ℕ
  cofinal : u.toFilter ≤ atTop

lemma Speed.top (σ : Speed) : Tendsto (fun n : ℕ => n+1) σ.u atTop :=
  (tendsto_add_atTop_nat _).mono_left σ.cofinal

abbrev Family (F : Level) (r : Rate) :=
  ∀ n, Matrix (Fin (r.dim n)) (Fin (r.dim n)) F

variable {F : Level} {r : Rate}

def times (r : Rate) : (ℕ → F) →+* Family F r where
  toFun a n := Matrix.scalar _ (a n)
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

def tr (M : Family F r) : Family F r := fun n => (M n).transpose

def radial (n : ℕ) (h : ℝ) : ℝ := Real.exp (↑(n+1:ℕ) * h)

/-- The labels are the integral matrix families of bounded logarithmic size. -/
def Eligible (σ : Speed) (M : Family F r) : Prop :=
  ∃ h : ℝ, ∀ᶠ n in σ.u.toFilter, ∀ i j, IsIntegral ℤ (M n i j) ∧
    ∀ v : NumberField.InfinitePlace F, v (M n i j) ≤ radial n h

abbrev Tag (σ : Speed) (a : ℕ → F) := Eligible σ (times 1 a)

/-- Pointwise dominance and height bound, used as a hypothesis of the charge
test giving row-graph degree bound. -/
def Lead (σ : Speed) (a : ℕ → F) (M : Family F r) (h : ℝ) : Prop :=
  ∀ᶠ n in σ.u.toFilter, (∃ k : ℕ, a n = 2^k) ∧ ∀ v : NumberField.InfinitePlace F,
    1 ≤ v (a n) ∧ v (a n) ≤ radial n h ∧ ∀ i j, v (M n i j) ≤ v (a n)

/-- Exact rather than limiting bound; calibration at depths strictly below. -/
def Deep (σ : Speed) (a : ℕ → F) (v : FPlace F) (h : ℝ) : Prop :=
  ∀ᶠ n in σ.u.toFilter, ‖algebraMap F v.Completion (a n)‖ ≤ radial n (-h)

@[simp] lemma radial_zero (n) : radial n 0 = 1 := by simp [radial]

lemma radial_pos (n) (h) : 0 < radial n h := Real.exp_pos _

lemma radial_mono (n) : Monotone (radial n) := by
  intro a b ha
  unfold radial
  gcongr

lemma radial_add (n) (a b) : radial n (a+b) = radial n a * radial n b := by
  simp [radial, mul_add, Real.exp_add]

variable {σ : Speed} {M N : Family F r}

lemma Eligible.zero : Eligible σ (0 : Family F r) :=
  ⟨0,Eventually.of_forall (by simp [isIntegral_zero])⟩

lemma Eligible.one : Eligible σ (1 : Family F r) := by
  use 0
  filter_upwards with n i j
  by_cases h : i = j
  · subst j; simp [isIntegral_one]
  · simp [Matrix.one_apply_ne h,isIntegral_zero]

lemma Eligible.congr (h : Eligible σ M) (k : ∀ᶠ n in σ.u.toFilter, M n = N n) :
    Eligible σ N := by
  obtain ⟨t,h⟩ := h
  use t
  filter_upwards [h,k] with n hn he
  rwa [← he]

lemma Eligible.neg (h : Eligible σ M) : Eligible σ (-M) := by
  obtain ⟨t,h⟩ := h
  use t
  filter_upwards [h] with n hn i j
  refine ⟨(hn i j).1.neg, fun v => ?_⟩
  exact le_trans (v.val.map_neg _).le ((hn i j).2 v)

lemma Eligible.add (h : Eligible σ M) (k : Eligible σ N) :
    Eligible σ (M+N) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,k⟩ := k
  use 1 + max s t
  filter_upwards [h,k] with n hn kn i j
  refine ⟨(hn i j).1.add (kn i j).1, fun v => ?_⟩
  calc
    _ ≤ v (M n i j) + v (N n i j) := v.val.add_le ..
    _ ≤ radial n (max s t) + radial n (max s t) := add_le_add
      (((hn i j).2 v).trans (radial_mono _ (le_max_left ..)))
      (((kn i j).2 v).trans (radial_mono _ (le_max_right ..)))
    _ ≤ _ := by
      rw [← two_mul, radial_add]
      refine mul_le_mul_of_nonneg_right ?_ (radial_pos ..).le
      unfold radial
      push_cast
      rw [mul_one]
      linarith [Real.add_one_le_exp (↑n + 1:ℝ), Nat.cast_nonneg (α := ℝ) n]

lemma Rate.exists_radial (r : Rate) : ∃ t, ∀ n, r.dim n ≤ radial n t := by
  obtain ⟨C,k,h⟩ := r.poly
  refine ⟨C+k, fun n => (Nat.cast_le (α := ℝ) |>.mpr (h n)).trans ?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,radial_add]
  unfold radial
  rw [mul_comm _ (k:ℝ),Real.exp_nat_mul _ k]
  gcongr
  · push_cast
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) C]
  · exact le_trans (by linarith) (Real.add_one_le_exp _)

lemma Eligible.mul (h : Eligible σ M) (k : Eligible σ N) :
    Eligible σ (M*N) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,k⟩ := k
  obtain ⟨C,hC⟩ := r.exists_radial
  use C + (s+t)
  filter_upwards [h,k] with n hn kn i j
  rw [Pi.mul_apply, Matrix.mul_apply]
  refine ⟨IsIntegral.sum _ (fun l _ => (hn i l).1.mul (kn l j).1), fun v => ?_⟩
  calc
    _ ≤ ∑ l, v (M n i l * N n l j) := by
      simp_rw [← v.norm_embedding_eq]
      rw [map_sum]
      exact norm_sum_le ..
    _ ≤ ∑ _ : Fin (r.dim n), radial n (s+t) := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [map_mul, radial_add]
      exact mul_le_mul ((hn i l).2 v) ((kn l j).2 v) (v.val.nonneg _) (radial_pos ..).le
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,radial_add n C]
      exact mul_le_mul_of_nonneg_right (hC n) (radial_pos ..).le

lemma Eligible.tr (h : Eligible σ M) : Eligible σ (tr M) := by
  obtain ⟨t,h⟩ := h
  use t
  filter_upwards [h] with n hn i j using hn j i

@[simp] lemma times_apply (a : ℕ → F) (n i j) :
    times r a n i j = if i = j then a n else 0 := by
  change Matrix.scalar _ (a n) i j = _
  rw [Matrix.scalar_apply, Matrix.diagonal_apply]

lemma times_label_iff (a : ℕ → F) : Eligible σ (times r a) ↔
    ∃ h : ℝ, ∀ᶠ n in σ.u.toFilter, IsIntegral ℤ (a n) ∧
      ∀ v : NumberField.InfinitePlace F, v (a n) ≤ radial n h := by
  refine exists_congr fun h => eventually_congr <| Eventually.of_forall fun n => ?_
  simp only [times_apply]
  constructor
  · intro H
    simpa using H ⟨0,r.pos n⟩ ⟨0,r.pos n⟩
  · intro H i j
    split
    · exact H
    · simp [isIntegral_zero,(radial_pos _ _).le]

variable {a : ℕ → F}

lemma Tag.times (h : Tag σ a) (r : Rate) : Eligible σ (times r a) :=
  (times_label_iff _).mpr ((times_label_iff _).mp h)

lemma Eligible.exists_lead (h : Eligible σ M) :
    ∃ a t, Tag σ a ∧ 0 < t ∧ Lead σ a M t := by
  obtain ⟨t,h⟩ := h
  let g := max t 0
  have lower (n) : 1 ≤ radial n g := by
    simpa using radial_mono n (show 0 ≤ g from le_max_right ..)
  choose k k₁ k₂ using fun n => exists_nat_pow_near (lower n) (show (1:ℝ)<2 by norm_num)
  let a (n : ℕ) : F := 2 ^ (k n + 1)
  have ha (n : ℕ) (v : NumberField.InfinitePlace F) :
      radial n g ≤ v (a n) ∧ v (a n) ≤ radial n (1+g) := by
    rw [← v.norm_embedding_eq]
    simp only [a,map_pow,map_ofNat,norm_pow,Complex.norm_ofNat]
    constructor
    · exact (k₂ n).le
    · rw [radial_add, pow_succ', mul_comm 2]
      have b : 2 ≤ radial n 1 := by
        unfold radial
        push_cast
        rw [mul_one]
        linarith [Real.add_one_le_exp (↑n + 1:ℝ), Nat.cast_nonneg (α := ℝ) n]
      nlinarith [k₁ n, lower n]
  refine ⟨a,1+g,(times_label_iff _).mpr ⟨1+g,Eventually.of_forall fun n =>
    ⟨(show IsIntegral ℤ (2 : F) by rw [show (2 : F) = 1 + 1 by norm_num]; exact isIntegral_one.add isIntegral_one).pow _,fun v => (ha n v).2⟩⟩,by unfold g; positivity,?_⟩
  filter_upwards [h] with n hn
  refine ⟨⟨_,rfl⟩,fun v => ?_⟩
  refine ⟨?_,(ha n v).2,fun i j => (((hn i j).2 v).trans (radial_mono _ (le_max_left ..))).trans (ha n v).1⟩
  rw [← radial_zero n]
  exact (radial_mono _ (le_max_right ..)).trans (ha n v).1

lemma Lead.tr {h} (k : Lead σ a M h) : Lead σ a (tr M) h := by
  filter_upwards [k] with n hn using ⟨hn.1,fun v => ⟨(hn.2 v).1,(hn.2 v).2.1,fun i j => (hn.2 v).2.2 j i⟩⟩

variable {ι : Type*} {u : Ultrafilter ι} {s : ι → Speed}

def Speed.limit (u : Ultrafilter ι) (s : ι → Speed) : Speed where
  u := u.bind fun i => (s i).u
  cofinal := by
    intro t h
    change ∀ᶠ i in u.toFilter, t ∈ (s i).u.toFilter
    exact Eventually.of_forall fun i => (s i).cofinal h

lemma Eligible.eventually_of_limit (h : Eligible (Speed.limit u s) M) :
    ∀ᶠ i in u.toFilter, Eligible (s i) M := by
  obtain ⟨t,h⟩ := h
  exact mem_of_superset (f := u.toFilter) h (fun i hi => ⟨t,hi⟩)

lemma Lead.limit_iff {h} :
    Lead (Speed.limit u s) a M h ↔ ∀ᶠ i in u.toFilter, Lead (s i) a M h := .rfl

lemma Deep.limit_iff {h v} :
    Deep (Speed.limit u s) a v h ↔ ∀ᶠ i in u.toFilter, Deep (s i) a v h := .rfl

end BSD.H.Mat

end OAI.NumberTheory.BirchSwinnertonDyer
