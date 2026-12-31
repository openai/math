module

public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Ranks on regions

Auxiliary for continuity of clocks in Paper 2.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

/-- Rank-like function. -/
@[ext] structure Gauge (A : Type) [CommRing A] where
  toFun : A → ℝ
  zero : toFun 0 = 0
  add (x y) : toFun (x+y) ≤ toFun x + toFun y
  mul (x y) : toFun (x*y) ≤ toFun y

variable {A B : Type} [CommRing A] [CommRing B]

namespace Gauge

instance : CoeFun (Gauge A) (fun _ => A → ℝ) := ⟨toFun⟩

variable (r : Gauge A)

lemma nonneg (x) : 0 ≤ r x := by simpa [r.zero] using r.mul 0 x

lemma of_dvd {x y} (h : x ∣ y) : r y ≤ r x := by
  obtain ⟨z, rfl⟩ := h
  rw [mul_comm]
  exact r.mul ..

lemma le_mass (x) : r x ≤ r 1 := r.of_dvd (one_dvd _)

lemma neg (x) : r (-x) = r x :=
  le_antisymm (r.of_dvd (dvd_neg.mpr (dvd_refl _)))
    (r.of_dvd (neg_dvd.mpr (dvd_refl _)))

lemma sub (x y) : r (x-y) ≤ r x + r y := by
  rw [sub_eq_add_neg, ← r.neg y]
  exact r.add ..

/-- Kernel monotonicity under restriction to a smaller image. -/
def Strong : Prop := ∀ x y z : A, r (x*y) + r (z*x) ≤ r (z*x*y) + r x

open Filter Topology

section

variable (S : Submonoid A)

local instance : Preorder S where
  le x y := (x : A) ∣ y
  le_refl _ := dvd_refl _
  le_trans _ _ _ := dvd_trans

local instance : IsDirectedOrder S := by
  constructor
  intro x y
  exact ⟨x*y, dvd_mul_right _ _, dvd_mul_left _ _⟩

def regionFilter : Filter S := atTop

instance : (regionFilter S).NeBot := inferInstanceAs (NeBot (atTop : Filter S))

lemma tendsto_inf (x : A) :
    Tendsto (fun t : S => r (t*x)) (regionFilter S) (𝓝 (⨅ t : S, r (t*x))) :=
  tendsto_atTop_ciInf (fun _ _ h => r.of_dvd (mul_dvd_mul h (dvd_refl _)))
    (by exact ⟨0, by rintro _ ⟨_, rfl⟩; exact r.nonneg _⟩)

end

variable (S : Submonoid A)

/-- Restrict rank to a region of the patch space. -/
def region : Gauge A where
  toFun x := ⨅ t : S, r (t*x)
  zero := by simp [r.zero]
  add x y := le_of_tendsto_of_tendsto' (r.tendsto_inf S _)
    ((r.tendsto_inf S _).add (r.tendsto_inf S _)) fun t => by
      rw [mul_add]; exact r.add ..
  mul x y := le_of_tendsto_of_tendsto' (r.tendsto_inf S _) (r.tendsto_inf S _) fun t => by
    rw [mul_left_comm]
    exact r.mul ..

lemma tendsto_region (x) :
    Tendsto (fun t : S => r (t*x)) (regionFilter S) (𝓝 (r.region S x)) :=
  r.tendsto_inf S x

lemma tendsto_mass :
    Tendsto (fun t : S => r t) (regionFilter S) (𝓝 (r.region S 1)) := by
  simpa only [mul_one] using r.tendsto_region S 1

lemma le_region {b x} (h : ∀ t ∈ S, b ≤ r (t*x)) : b ≤ r.region S x :=
  le_ciInf (fun t => h t t.prop)

variable {S}

lemma region_le_mul {t} (ht : t ∈ S) (x) : r.region S x ≤ r (t*x) :=
  ciInf_le (f := fun t : S => r (t*x))
    ⟨0, by rintro _ ⟨_, rfl⟩; exact r.nonneg _⟩ ⟨t, ht⟩

lemma region_le (S : Submonoid A) (x) : r.region S x ≤ r x := by
  simpa using r.region_le_mul S.one_mem x

lemma region_anti {T : Submonoid A} (h : S ≤ T) (x) : r.region T x ≤ r.region S x :=
  r.le_region S fun _ ht => r.region_le_mul (h ht) x

lemma region_mul {t} (ht : t ∈ S) (x) : r.region S (t*x) = r.region S x := by
  apply le_antisymm ((r.region S).mul ..)
  apply r.le_region
  intro u hu
  rw [← mul_assoc]
  exact r.region_le_mul (S.mul_mem hu ht) x

lemma region_sup (S T : Submonoid A) (x) :
    r.region (S ⊔ T) x = (r.region S).region T x := by
  apply le_antisymm
  · apply (r.region S).le_region
    intro t ht
    rw [← r.region_mul ((le_sup_right (a := S)) ht)]
    exact r.region_anti le_sup_left _
  · apply r.le_region
    intro t ht
    obtain ⟨s, hs, t', ht', rfl⟩ := Submonoid.mem_sup.mp ht
    rw [mul_assoc]
    exact ((r.region S).region_le_mul ht' _).trans (r.region_le_mul hs _)

variable {r}

lemma Strong.uniform (h : r.Strong) {t} (ht : t ∈ S) (x) :
    r (t*x) ≤ r.region S x + (r t - r.region S 1) := by
  suffices h : r (t*x) + r.region S t ≤ r.region S (t*x) + r t by
    rw [r.region_mul ht, show r.region S t = _ from
      (by simpa using r.region_mul ht 1 : r.region S t = r.region S 1)] at h
    linarith
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.add (r.tendsto_region S _))
    ((r.tendsto_region S _).add tendsto_const_nhds) fun z => by
      simpa only [← mul_assoc] using h t x z

variable (r)

lemma sum {ι : Type*} (s : Finset ι) (x : ι → A) :
    r (∑ i ∈ s, x i) ≤ ∑ i ∈ s, r (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [r.zero]
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (r.add ..).trans (by gcongr)

lemma tendsto_powers (u x : A) :
    Tendsto (fun n : ℕ => r (u^n*x)) atTop (𝓝 (r.region (Submonoid.powers u) x)) := by
  have hb : BddBelow (Set.range (fun n : ℕ => r (u^n*x))) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact r.nonneg _⟩
  have he : r.region (Submonoid.powers u) x = ⨅ n : ℕ, r (u^n*x) :=
    le_antisymm (le_ciInf fun n => r.region_le_mul (show u^n ∈ Submonoid.powers u from ⟨_, rfl⟩) _)
      (r.le_region _ (by rintro _ ⟨n, rfl⟩; exact ciInf_le hb n))
  rw [he]
  exact tendsto_atTop_ciInf
    (fun _ _ h => r.of_dvd (mul_dvd_mul (pow_dvd_pow _ h) (dvd_refl _))) hb

variable {ι : Type*} [Fintype ι] {u : ι → A}

lemma cover_aux (x : A)
    (h : ∀ n : ℕ, ∃ y ∈ Ideal.span (Set.range fun i => u i ^ n), r x ≤ r (y*x)) :
    r x ≤ ∑ i, r.region (Submonoid.powers (u i)) x := by
  refine ge_of_tendsto' (tendsto_finsetSum _ fun i _ => r.tendsto_powers (u i) x) fun n => ?_
  obtain ⟨y, hy, hry⟩ := h n
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hy
  apply hry.trans
  rw [Finset.sum_mul]
  refine (r.sum ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_assoc]
  exact r.mul ..

lemma cover (hu : Ideal.span (Set.range u) = ⊤) (x) :
    r x ≤ ∑ i, r.region (Submonoid.powers (u i)) x := by
  refine r.cover_aux x (fun n => ⟨1, ?_, by rw [one_mul]⟩)
  have h := Ideal.span_pow_eq_top _ hu n
  rw [← Set.range_comp] at h
  simp only [Function.comp_def] at h
  rw [h]
  trivial

lemma cover_local {z : A} (hz : z ∈ S) (hu : z ∈ Ideal.span (Set.range u)) (x) :
    r.region S x ≤ ∑ i, r.region (S ⊔ Submonoid.powers (u i)) x := by
  simp only [region_sup]
  apply (r.region S).cover_aux
  intro n
  have hr : z ∈ (Ideal.span (Set.range fun i => u i ^ n)).radical := by
    refine Ideal.span_le.mpr ?_ hu
    rintro _ ⟨i, rfl⟩
    exact ⟨n, Ideal.subset_span ⟨i, rfl⟩⟩
  obtain ⟨k, hk⟩ := hr
  exact ⟨z^k, hk, (r.region_mul (S.pow_mem hz k) x).ge⟩

section Extend

variable [Algebra A B] (U : Submonoid A) [IsLocalization U B]
  (S : Submonoid A)

def extVal (x : B) : ℝ :=
  r.region S (IsLocalization.sec U x).1

lemma extVal_spec (hU : U ≤ S) {x : B} {a b : A} (hb : b ∈ S)
    (he : x * algebraMap A B b = algebraMap A B a) : r.extVal U S x = r.region S a := by
  obtain ⟨⟨c, d⟩, hcd⟩ : ∃ y, y = IsLocalization.sec U x := exists_eq
  have hd := IsLocalization.sec_spec U x
  rw [← hcd] at hd
  change _ = algebraMap A B c at hd
  have : algebraMap A B (b*c) = algebraMap A B (d*a) := by
    rw [map_mul, map_mul, ← he, ← hd]; ring
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists U B).mp this
  have hm := congrArg (r.region S) ht
  rw [r.region_mul (hU t.prop), r.region_mul (hU t.prop),
    r.region_mul hb, r.region_mul (hU d.prop)] at hm
  unfold extVal
  rw [← hcd]
  exact hm

variable (B)

/-- Gauge on localization of a region. -/
def localize (hU : U ≤ S) : Gauge B where
  toFun := r.extVal U S
  zero := by rw [r.extVal_spec U S hU (a := 0) S.one_mem (by simp), Gauge.zero]
  add x y := by
    obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj U x
    obtain ⟨⟨c, d⟩, hy⟩ := IsLocalization.surj U y
    rw [r.extVal_spec U S hU (hU b.prop) hx, r.extVal_spec U S hU (hU d.prop) hy]
    rw [r.extVal_spec U S hU (a := (d:A)*a + b*c) (hU (U.mul_mem b.prop d.prop))]
    · exact ((r.region S).add ..).trans (add_le_add ((r.region S).mul ..) ((r.region S).mul ..))
    · rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hy]
      ring
  mul x y := by
    obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj U x
    obtain ⟨⟨c, d⟩, hy⟩ := IsLocalization.surj U y
    rw [r.extVal_spec U S hU (hU d.prop) hy,
      r.extVal_spec U S hU (a := a*c) (hU (U.mul_mem b.prop d.prop))]
    · exact (r.region S).mul ..
    · rw [map_mul, map_mul, ← hx, ← hy]; ring



lemma localize_spec (hU : U ≤ S) {x : B} {a b : A} (hb : b ∈ S)
    (he : x * algebraMap A B b = algebraMap A B a) :
    r.localize B U S hU x = r.region S a :=
  r.extVal_spec U S hU hb he

lemma localize_algebraMap (hU : U ≤ S) (a) :
    r.localize B U S hU (algebraMap A B a) = r.region S a :=
  r.localize_spec B U S hU S.one_mem (by simp)

lemma localize_anti {T : Submonoid A} (hU : U ≤ S) (h : S ≤ T) (x : B) :
    r.localize B U T (hU.trans h) x ≤ r.localize B U S hU x :=
  r.region_anti h _

end Extend

end Gauge

open Filter Topology

/-- One readable gate. The window assumptions needed for clock continuity. -/
def Dawn (r : Gauge A) (u : A) : Prop :=
  ∃ q : ℕ → Gauge A, (∀ n x, q n x ≤ r x) ∧
    (∀ x, Tendsto (fun d => q d x) atTop (𝓝 (r x))) ∧
    ∀ d, ∃ N : ℕ, q d (u^N) = 0
