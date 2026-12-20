module

public import OAI.Analysis.Nonarchimedean.BoundedSeries.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import OAI.Analysis.Nonarchimedean.ContractiveHom.Metric
public import OAI.Analysis.Nonarchimedean.Ultrametric.Basic

/-!
# Two filtrations of bounded power series

Fix a real number `0 < r < 1`. The subring `jet` bounds the first `n`
positive-degree coefficients of integral series by `r`. The subring `tube`
consists of integral series within `r ^ (n + 1)` of a given subring `Q`.

In the jet filtration, the product of two series with zero constant term
belongs to the next subring. The same holds for the tube filtration after
intersecting with `jetLimit`. In positive characteristic this property,
called `FiltrationStep`, puts every `p`-th power in the next subring.

`ImprovesFiltration.dist_lt_one_and_mem` applies these filtrations successively
to a homomorphism `β` and a tuple of series. The jet filtration bounds the
distance from `β` to the coefficient embedding by `r`. The tubes shrink to
the closed Tate subring `Q`, forcing the tuple and the image under `β` of
the source Tate subring to lie in `Q`.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

/-- Going from `T` to the next subring `S`, all products of two elements
with zero constant term land in `S`. -/
structure FiltrationStep (T S : Subring (BoundedSeries L)) : Prop where
  le : S ≤ T
  norm {x} : x ∈ T → ‖x‖ ≤ 1
  const {x : L} : ‖x‖ ≤ 1 → C x ∈ S
  mul {x y} : x ∈ T → y ∈ T → constantCoeff x = 0 → constantCoeff y = 0 → x * y ∈ S

namespace FiltrationStep

variable {T S : Subring (BoundedSeries L)} (h : FiltrationStep T S)
variable (p : ℕ) [Fact p.Prime] [CharP L p]
include h

lemma pow_diff_mul_mem {x y} (hx : x ∈ T) (hy : y ∈ T) :
    (x ^ p - C (constantCoeff x) ^ p) * y ∈ S := by
  rw [← sub_pow_char]
  set t := x - C (constantCoeff x)
  have ht : t ∈ T :=
    T.sub_mem hx (h.le (h.const ((constantCoeff.norm_le _).trans (h.norm hx))))
  have ht0 : constantCoeff t = 0 := by simp [t]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).two_le
  rw [hn, pow_add, sq, mul_assoc, mul_assoc]
  exact h.mul ht (T.mul_mem ht (T.mul_mem (T.pow_mem ht n) hy)) ht0 (by rw [map_mul, ht0, zero_mul])

lemma pow_mem {x} (hx : x ∈ T) : x ^ p ∈ S := by
  rw [← sub_add_cancel (x ^ p) (C (constantCoeff x) ^ p)]
  exact S.add_mem (by simpa only [mul_one] using h.pow_diff_mul_mem p hx T.one_mem)
    (S.pow_mem (h.const ((constantCoeff.norm_le _).trans (h.norm hx))) _)

lemma mem_of_pow_mul_mem {x y} (hx : x ∈ T) (hx0 : ‖constantCoeff x‖ = 1) (hy : y ∈ T)
    (hxy : x ^ p * y ∈ S) : y ∈ S := by
  have h1 := S.mul_mem (S.pow_mem (h.const (x := (constantCoeff x)⁻¹) (by simp [hx0])) p)
    (S.sub_mem hxy (h.pow_diff_mul_mem p hx hy))
  rw [sub_mul, sub_sub_cancel, ← mul_assoc, ← mul_pow, ← map_mul] at h1
  simpa only [inv_mul_cancel₀ (norm_ne_zero_iff.mp (hx0 ▸ one_ne_zero)), map_one, one_pow, one_mul]
    using h1

end FiltrationStep

section Bounds

variable {R : Type*} [NormedCommRing R] {a b : ℝ} {x y : R}

lemma norm_mul_le_of_left (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ b) : ‖x * y‖ ≤ b :=
  (Ultrametric.mul hx hy).trans (one_mul _).le

lemma norm_mul_le_of_right (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ a :=
  (Ultrametric.mul hx hy).trans (mul_one _).le

end Bounds

section Jet

variable {r : ℝ} (hr : 0 < r)

/-- Series with positive-degree coefficients bounded by `r` through degree `n`. -/
def jet (_hr : 0 < r) (n : ℕ) : Subring (BoundedSeries L) where
  carrier := {x | ‖x‖ ≤ 1 ∧ ∀ i, 0 < i → i ≤ n → ‖coeff i x‖ ≤ r}
  zero_mem' := ⟨by simp, by simp [_hr.le]⟩
  one_mem' := by
    refine ⟨by simp, fun i hi _ => ?_⟩
    rw [← map_one C, coeff_C, ite_eq_right hi.ne', norm_zero]
    exact _hr.le
  add_mem' hx hy := ⟨Ultrametric.add hx.1 hy.1, fun i hi h => by
    rw [map_add]
    exact Ultrametric.add (hx.2 i hi h) (hy.2 i hi h)⟩
  neg_mem' hx := ⟨(norm_neg _).trans_le hx.1, fun i hi h => by
    rw [map_neg, norm_neg]; exact hx.2 i hi h⟩
  mul_mem' hx hy := ⟨norm_mul_le_of_left hx.1 hy.1, fun i hi h => by
    rw [coeff_mul]
    apply Ultrametric.sum _hr.le
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hi' : 0 < p.1
    · exact norm_mul_le_of_right (hx.2 _ hi' (by omega)) ((norm_coeff_le ..).trans hy.1)
    · exact norm_mul_le_of_left ((norm_coeff_le ..).trans hx.1) (hy.2 _ (by omega) (by omega))⟩

lemma filtrationStep_jet (n : ℕ) : FiltrationStep (jet (L := L) hr n) (jet hr (n + 1)) where
  le _ hx := ⟨hx.1, fun i hi h => hx.2 i hi (Nat.le_succ_of_le h)⟩
  norm hx := hx.1
  const hx := ⟨(C.norm_le _).trans hx, fun i hi _ => by simp [coeff_C, hi.ne', hr.le]⟩
  mul hx hy hx0 hy0 := ⟨norm_mul_le_of_left hx.1 hy.1, fun i hi h => by
    rw [coeff_mul]
    apply Ultrametric.sum hr.le
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp₁ : p.1 = 0
    · rw [hp₁, coeff_zero_eq, hx0, zero_mul, norm_zero]; exact hr.le
    by_cases hp₂ : p.2 = 0
    · rw [hp₂, coeff_zero_eq, hy0, mul_zero, norm_zero]; exact hr.le
    exact norm_mul_le_of_left ((norm_coeff_le ..).trans hx.1) (hy.2 _ (by omega) (by omega))⟩

lemma mem_jet_zero {x : BoundedSeries L} (hx : ‖x‖ ≤ 1) : x ∈ jet hr 0 :=
  ⟨hx, fun _ _ _ => by omega⟩

lemma mem_jet_of_norm_le (hr' : r ≤ 1) (n : ℕ) {x : BoundedSeries L} (hx : ‖x‖ ≤ r) :
    x ∈ jet hr n :=
  ⟨hx.trans hr', fun _ _ _ => (norm_coeff_le ..).trans hx⟩

/-- Integral series `r`-close to constants. -/
def jetLimit (hr : 0 < r) : Subring (BoundedSeries L) :=
  ⨅ n, jet hr n

lemma const_mem_jetLimit {x : L} (hx : ‖x‖ ≤ 1) : C x ∈ jetLimit hr :=
  Subring.mem_iInf.mpr fun n => (filtrationStep_jet hr n).le ((filtrationStep_jet hr n).const hx)

lemma mem_jetLimit {x : BoundedSeries L} (hx : ∀ n, x ∈ jet hr n) : x ∈ jetLimit hr :=
  Subring.mem_iInf.mpr hx

variable {hr}

lemma norm_of_mem_jetLimit {x : BoundedSeries L} (hx : x ∈ jetLimit hr) : ‖x‖ ≤ 1 :=
  (Subring.mem_iInf.mp hx 0).1

lemma close_of_mem_jetLimit {x : BoundedSeries L} (hx : x ∈ jetLimit hr) :
    ‖x - C (constantCoeff x)‖ ≤ r := by
  rw [norm_le_iff]
  intro n
  rw [map_sub, coeff_C]
  split
  · subst n
    rw [coeff_zero_eq, sub_self, norm_zero]; exact hr.le
  · rw [sub_zero]
    exact (Subring.mem_iInf.mp hx n).2 n (by omega) le_rfl

end Jet

section Tube

variable (Q : Subring (BoundedSeries L)) {r : ℝ}

private lemma mul_error {x x' y y' : BoundedSeries L} {s t : ℝ} (hst : s ≤ t)
    (hx : ‖x‖ ≤ t) (hx' : ‖x'‖ ≤ t) (h : ‖x - y‖ ≤ s) (h' : ‖x' - y'‖ ≤ s) :
    ‖x * x' - y * y'‖ ≤ s * t := by
  apply Ultrametric.trans (y := y * x')
  · rw [← sub_mul]; exact Ultrametric.mul h hx'
  · rw [← mul_sub, mul_comm s]
    exact Ultrametric.mul (Ultrametric.norm_le ((norm_sub_rev y x).trans_le (h.trans hst)) hx) h'

/-- Integral series within `r^(n + 1)` of `Q`. -/
def tube (hr : r ∈ Set.Ioo 0 1) (n : ℕ) : Subring (BoundedSeries L) where
  carrier := {x | ‖x‖ ≤ 1 ∧ ∃ y ∈ Q, ‖x - y‖ ≤ r ^ (n + 1)}
  zero_mem' := ⟨by simp, 0, Q.zero_mem, by rw [sub_zero, norm_zero]; exact pow_nonneg hr.1.le _⟩
  one_mem' := ⟨by simp, 1, Q.one_mem, by rw [sub_self, norm_zero]; exact pow_nonneg hr.1.le _⟩
  add_mem' := by
    rintro x x' ⟨hx, y, hy, h⟩ ⟨hx', y', hy', h'⟩
    exact ⟨Ultrametric.add hx hx', _, Q.add_mem hy hy', by rw [add_sub_add_comm]; exact Ultrametric.add h h'⟩
  neg_mem' := by
    rintro x ⟨hx, y, hy, h⟩
    exact ⟨(norm_neg _).trans_le hx, _, Q.neg_mem hy, by simpa only [neg_sub_neg, norm_sub_rev y]⟩
  mul_mem' := by
    rintro x x' ⟨hx, y, hy, h⟩ ⟨hx', y', hy', h'⟩
    refine ⟨norm_mul_le_of_left hx hx', _, Q.mul_mem hy hy', ?_⟩
    simpa using mul_error (pow_le_one₀ hr.1.le hr.2.le) hx hx' h h'

variable {Q} (hr : r ∈ Set.Ioo 0 1)

lemma mem_tube {x : BoundedSeries L} (n : ℕ) (hx : x ∈ Q) (hx' : ‖x‖ ≤ 1) :
    x ∈ tube Q hr n :=
  ⟨hx', x, hx, by rw [sub_self, norm_zero]; exact pow_nonneg hr.1.le _⟩

lemma closed_tube (n : ℕ) : IsClosed (tube Q hr n : Set (BoundedSeries L)) := by
  let G := (tube Q hr n).toAddSubgroup
  apply G.isClosed_of_isOpen (G.isOpen_of_mem_nhds (g := 0) ?_)
  refine Metric.mem_nhds_iff.mpr ⟨_, pow_pos hr.1 (n + 1), ?_⟩
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact ⟨hx.le.trans (pow_le_one₀ hr.1.le hr.2.le), 0, Q.zero_mem, by rw [sub_zero]; exact hx.le⟩

lemma tube_succ_le (n : ℕ) : tube Q hr (n + 1) ≤ tube Q hr n := by
  rintro x ⟨hx, y, hy, h⟩
  exact ⟨hx, y, hy, h.trans (pow_lt_pow_right_of_lt_one₀ hr.1 hr.2 (Nat.lt_succ_self _)).le⟩

variable {hr}

lemma mem_of_mem_tubes (hQ : IsClosed (Q : Set (BoundedSeries L))) {x : BoundedSeries L}
    (hx : ∀ n, x ∈ tube Q hr n) : x ∈ Q := by
  apply show closure (Q : Set (BoundedSeries L)) ⊆ _ from hQ.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hr.2
  obtain ⟨y, hy, h⟩ := (hx n).2
  exact ⟨y, hy, by rw [dist_eq_norm_sub]; exact (h.trans_lt
    (pow_lt_pow_right_of_lt_one₀ hr.1 hr.2 (Nat.lt_succ_self _))).trans hn⟩

lemma tube_mul {n : ℕ} {x x' : BoundedSeries L} (hx : x ∈ tube Q hr n) (hx' : x' ∈ tube Q hr n)
    (hs : ‖x‖ ≤ r) (hs' : ‖x'‖ ≤ r) : x * x' ∈ tube Q hr (n + 1) := by
  obtain ⟨y, hy, h⟩ := hx.2
  obtain ⟨y', hy', h'⟩ := hx'.2
  refine ⟨norm_mul_le_of_left hx.1 hx'.1, _, Q.mul_mem hy hy', ?_⟩
  rw [pow_succ]
  exact mul_error (pow_le_of_le_one hr.1.le hr.2.le (Nat.succ_ne_zero _)) hs hs' h h'

lemma tube_mul_small {n : ℕ} {x c : BoundedSeries L} (hc : c ∈ Q) (hs : ‖c‖ ≤ r)
    (hx : x ∈ tube Q hr n) :
    c * x ∈ tube Q hr (n + 1) := by
  obtain ⟨y, hy, h⟩ := hx.2
  refine ⟨norm_mul_le_of_left (hs.trans hr.2.le) hx.1, _, Q.mul_mem hc hy, ?_⟩
  rw [← mul_sub, pow_succ']
  exact Ultrametric.mul hs h

lemma tube_pow (p : ℕ) [Fact p.Prime] [CharP L p] {n : ℕ} {x : BoundedSeries L}
    (hx : x ∈ tube Q hr n) : x ^ p ∈ tube Q hr (n + 1) := by
  obtain ⟨y, hy, h⟩ := hx.2
  refine ⟨((tube Q hr n).pow_mem hx p).1, _, Q.pow_mem hy p, ?_⟩
  rw [← sub_pow_char]
  calc
    _ ≤ ‖x - y‖ ^ p := norm_pow_le ..
    _ ≤ (r ^ (n + 1)) ^ p := pow_le_pow_left₀ (norm_nonneg _) h _
    _ ≤ _ := by
      rw [← pow_mul]
      apply pow_le_pow_of_le_one hr.1.le hr.2.le
      exact le_trans (show n + 1 + 1 ≤ (n + 1) * 2 by omega)
        (Nat.mul_le_mul_left _ (Fact.out : p.Prime).two_le)

lemma jetLimit_le_tube_zero (hQ : ∀ x, C x ∈ Q) : jetLimit hr.1 ≤ tube Q hr 0 := by
  intro x hx
  exact ⟨norm_of_mem_jetLimit hx, _, hQ (constantCoeff x), by simpa using close_of_mem_jetLimit hx⟩

lemma filtrationStep_tube (hQ : ∀ x, C x ∈ Q) (n : ℕ) :
    FiltrationStep (jetLimit hr.1 ⊓ tube Q hr n) (jetLimit hr.1 ⊓ tube Q hr (n + 1)) where
  le := inf_le_inf_left _ (tube_succ_le hr n)
  norm hx := hx.2.1
  const hx := ⟨const_mem_jetLimit hr.1 hx, mem_tube hr _ (hQ _) ((C.norm_le _).trans hx)⟩
  mul hx hy hx0 hy0 :=
    ⟨(jetLimit hr.1).mul_mem hx.1 hy.1, tube_mul hx.2 hy.2
      (by simpa [hx0] using close_of_mem_jetLimit hx.1)
      (by simpa [hy0] using close_of_mem_jetLimit hy.1)⟩

end Tube

/-- A closed subring containing constants and the variable, with unit
ball generated topologically by integral constants, `X` and `p`-th
powers from its unit ball. -/
structure IsTateSubring (p : ℕ) (Q : Subring (BoundedSeries L)) : Prop where
  closed : IsClosed (Q : Set (BoundedSeries L))
  const : ∀ x, C x ∈ Q
  var : X ∈ Q
  induction (T : Subring (BoundedSeries L)) :
    IsClosed (T : Set (BoundedSeries L)) → X ∈ T → (∀ x, ‖x‖ ≤ 1 → C x ∈ T) →
    (∀ x ∈ Q, ‖x‖ ≤ 1 → x ^ p ∈ T) → ∀ x ∈ Q, ‖x‖ ≤ 1 → x ∈ T

section Maps

variable {D : Type*} [NormedField D] [IsUltrametricDist D]

/-- Every positive norm occurs on a scalar whose image under `β` is constant. -/
def PreservesScales (β : BoundedSeries D →+*₁ BoundedSeries L) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ d : D, ‖d‖ = r ∧ ∃ l : L, β (C d) = C l

variable {P : Subring (BoundedSeries D)} {Q : Subring (BoundedSeries L)}
  {β : BoundedSeries D →+*₁ BoundedSeries L} {r : ℝ}

lemma PreservesScales.scale (hs : PreservesScales β) (hP : ∀ x, C x ∈ P) (hr : 0 < r)
    {x : BoundedSeries D} (hx : x ∈ P) (hxr : ‖x‖ ≤ r) :
    ∃ y ∈ P, ‖y‖ ≤ 1 ∧ ∃ l : L, ‖l‖ ≤ r ∧ β x = C l * β y := by
  obtain ⟨d, hd, l, hl⟩ := hs r hr
  refine ⟨_, P.mul_mem (hP d⁻¹) hx, ?_, l, ?_, ?_⟩
  · exact (Ultrametric.mul ((C.norm_le _).trans (by rw [norm_inv, hd])) hxr).trans
      (inv_mul_cancel₀ hr.ne').le
  · rw [← C.norm_map l, ← hl]
    exact (β.norm_le _).trans ((C.norm_le d).trans hd.le)
  · rw [← hl, ← map_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀
      (norm_pos_iff.mp (hd.symm ▸ hr)), map_one, one_mul]

lemma PreservesScales.dist_le (hs : PreservesScales β) {ι : D →+*₁ L}
    (hb : ∀ x, constantCoeff (β (C x)) = ι x)
    (hr : 0 < r) (h : ∀ x : D, ‖x‖ ≤ 1 → β (C x) ∈ jetLimit hr) :
    dist (β.comp C) (C.comp ι) ≤ r := by
  rw [ContractiveHom.dist_le_iff hr.le]
  intro x
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  obtain ⟨d, hd, l, hl⟩ := hs ‖x‖ (norm_pos_iff.mpr hx)
  have hd' : d ≠ 0 := norm_ne_zero_iff.mp (hd.symm ▸ norm_ne_zero_iff.mpr hx)
  have hd'' : (β.comp C) d = (C.comp ι) d := by
    simp [hl, ← hb]
  rw [← hd, ← div_mul_cancel₀ x hd', map_mul, map_mul, hd'', ← sub_mul]
  refine Ultrametric.mul ?_ ((C.comp ι).norm_le d)
  simpa only [hb, ContractiveHom.comp_apply] using close_of_mem_jetLimit
    (h (x / d) (by rw [norm_div, hd, div_self (norm_ne_zero_iff.mpr hx)]))

/-- The homomorphism `β` carries the unit ball of `P` into `S`. -/
def MapsIntegralInto (β : BoundedSeries D →+*₁ BoundedSeries L) (P : Subring (BoundedSeries D))
    (S : Subring (BoundedSeries L)) : Prop :=
  ∀ x ∈ P, ‖x‖ ≤ 1 → β x ∈ S

variable {hr : r ∈ Set.Ioo 0 1}

lemma mapsIntegralInto_zero {γ : BoundedSeries D →+*₁ BoundedSeries L} (h : ∀ x ∈ P, γ x ∈ Q)
    (hβ : dist β γ ≤ r) :
    MapsIntegralInto β P (tube Q hr 0) := by
  intro x hx hx'
  refine ⟨(β.norm_le _).trans hx', _, h x hx, ?_⟩
  rw [pow_one]
  exact ((β.norm_sub_le _ x).trans (mul_le_of_le_one_right dist_nonneg hx')).trans hβ

/-- Multiplication of anything in the current tube by the image of a
small error term. -/
lemma MapsIntegralInto.error {p n : ℕ} (h : MapsIntegralInto β P (tube Q hr n))
    (hP : IsTateSubring p P) (hQ : IsTateSubring p Q) (hs : PreservesScales β)
    {e : BoundedSeries D} (he : e ∈ P) (he' : ‖e‖ ≤ r)
    {x : BoundedSeries L} (hx : x ∈ tube Q hr n) :
    β e * x ∈ jetLimit hr.1 ⊓ tube Q hr (n + 1) := by
  constructor
  · exact mem_jetLimit _ fun _ => mem_jet_of_norm_le _ hr.2.le _
      (norm_mul_le_of_right ((β.norm_le _).trans he') hx.1)
  · obtain ⟨y, hy, hy', l, hl, heq⟩ := hs.scale hP.const hr.1 he he'
    rw [heq, mul_assoc]
    exact tube_mul_small (hQ.const _) ((C.norm_le _).trans hl)
      ((tube Q hr n).mul_mem (h y hy hy') hx)

lemma mapsIntegralInto_limit {p : ℕ} (hP : IsTateSubring p P) (hQ : IsTateSubring p Q)
    (hs : PreservesScales β) (h : ∀ n, MapsIntegralInto β P (tube Q hr n)) (x) (hx : x ∈ P) :
    β x ∈ Q := by
  obtain ⟨s, hs'⟩ := exists_gt ‖x‖
  obtain ⟨y, hy, hy', l, -, heq⟩ := hs.scale hP.const ((norm_nonneg _).trans_lt hs') hx hs'.le
  rw [heq]
  exact Q.mul_mem (hQ.const _) (mem_of_mem_tubes hQ.closed fun n => h n y hy hy')

lemma MapsIntegralInto.succ {p n : ℕ} [Fact p.Prime] [CharP L p]
    (h : MapsIntegralInto β P (tube Q hr n))
    (hP : IsTateSubring p P) (hQ : IsTateSubring p Q) (hx : β X = X)
    (hc : ∀ d : D, ‖d‖ ≤ 1 → β (C d) ∈ tube Q hr (n + 1)) :
    MapsIntegralInto β P (tube Q hr (n + 1)) := by
  apply hP.induction ((tube Q hr (n + 1)).comap β.toRingHom)
    ((closed_tube hr _).preimage β.continuous) _ hc
  · intro y hy hy'
    change β (y ^ p) ∈ tube Q hr (n + 1)
    rw [map_pow]
    exact tube_pow p (h y hy hy')
  · show β X ∈ tube Q hr _
    rw [hx]
    exact mem_tube _ _ hQ.var norm_X.le

lemma IsTateSubring.preserved {p : ℕ} [Fact p.Prime] [CharP L p]
    (hQ : IsTateSubring p Q) {f : BoundedSeries L →+*₁ BoundedSeries L}
    (hs : PreservesScales f) (hd : dist f (.id _) < 1) (hx : f X = X)
    (hc : ∀ c : L, f (C c) ∈ Q) (x) (hx' : x ∈ Q) :
    f x ∈ Q := by
  obtain ⟨s, h₁, h₂⟩ := exists_between hd
  have hs' : s ∈ Set.Ioo 0 1 := ⟨dist_nonneg.trans_lt h₁, h₂⟩
  refine mapsIntegralInto_limit (hr := hs') hQ hQ hs ?_ x hx'
  intro n
  induction n with
  | zero => exact mapsIntegralInto_zero (fun _ h => h) h₁.le
  | succ n ih =>
    exact ih.succ hQ hQ hx fun c h => mem_tube _ _ (hc c) ((f.comp C).norm_le c |>.trans h)

end Maps

/-- A strict perturbation preserving a closed subring also reflects
membership, by contraction on the quotient. -/
lemma mem_of_map_mem_of_dist_lt_one {R : Type*} [NormedRing R] {Q : Subring R}
    (hQ : IsClosed (Q : Set R))
    {f : R →+*₁ R} (hd : dist f (.id _) < 1) (hp : ∀ x ∈ Q, f x ∈ Q)
    (x) (hx : f x ∈ Q) : x ∈ Q := by
  obtain ⟨r, hr, hr'⟩ := exists_between hd
  have hr0 : 0 < r := dist_nonneg.trans_lt hr
  let d := Metric.infDist x Q
  have hn : (Q : Set R).Nonempty := ⟨0, Q.zero_mem⟩
  have h : d ≤ r * d := by
    apply (div_le_iff₀' hr0).mp
    apply (Metric.le_infDist hn).mpr
    intro y hy
    apply (div_le_iff₀' hr0).mpr
    have hy' : y + f (x - y) ∈ Q := Q.add_mem hy (by rw [map_sub]; exact Q.sub_mem hx (hp y hy))
    refine (Metric.infDist_le_dist_of_mem hy').trans ?_
    rw [dist_eq_norm_sub, ← sub_sub, norm_sub_rev, dist_eq_norm_sub]
    exact (ContractiveHom.dist_le_iff hr0.le).mp hr.le (x - y)
  apply hQ.closure_subset
  rw [Metric.mem_closure_iff_infDist_zero hn]
  by_contra hd'
  exact not_lt_of_ge h (mul_lt_of_lt_one_left (Metric.infDist_nonneg.lt_of_ne (Ne.symm hd')) hr')

variable {D : Type*} [NormedField D] [IsUltrametricDist D] {n : ℕ}

/-- The simultaneous improvement used for the two filtrations.
`P` will be the subring on the source over which our equations are
given. `Y` consists of certain integral series given on the target. -/
def ImprovesFiltration (P : Subring (BoundedSeries D)) (β : BoundedSeries D →+*₁ BoundedSeries L)
    (Y : Fin n → BoundedSeries L) (r : ℝ) : Prop :=
  ∀ (T S : Subring (BoundedSeries L)), FiltrationStep T S →
  (∀ e ∈ P, ‖e‖ ≤ r → ∀ t ∈ T, β e * t ∈ S) →
  (∀ x, ‖x‖ ≤ 1 → β (C x) ∈ T) → (∀ j, Y j ∈ T) →
  (∀ x, ‖x‖ ≤ 1 → β (C x) ∈ S) ∧ (∀ j, Y j ∈ S)

/-- If the images of integral constants and a tuple of integral series improve
at each filtration step, the coefficient embedding and `β` are strictly
less than one apart. Both the image of `P` and the tuple lie in `Q`, and
the tuple is strictly less than one away from its constant term. -/
theorem ImprovesFiltration.dist_lt_one_and_mem
    {P : Subring (BoundedSeries D)} {Q : Subring (BoundedSeries L)}
    {β : BoundedSeries D →+*₁ BoundedSeries L} {Y : Fin n → BoundedSeries L} {r : ℝ}
    (h : ImprovesFiltration P β Y r) (hY : ∀ j, ‖Y j‖ ≤ 1)
    {p} [Fact p.Prime] [CharP L p] (hP : IsTateSubring p P) (hQ : IsTateSubring p Q)
    {ι : D →+*₁ L} (hs : PreservesScales β) (hb : ∀ x, constantCoeff (β (C x)) = ι x)
    (hx : β X = X) (hi : ∀ x ∈ P, BoundedSeries.map ι x ∈ Q)
    (hd : dist β (BoundedSeries.map ι) ≤ dist (β.comp C) (C.comp ι))
    (hr : r ∈ Set.Ioo 0 1) :
    dist β (BoundedSeries.map ι) < 1 ∧
    (∀ x ∈ P, β x ∈ Q) ∧ (∀ j, Y j ∈ Q) ∧
    (∀ j, ‖Y j - C (constantCoeff (Y j))‖ < 1) := by
  -- First strictly close, by the jet filtration.
  let R := jetLimit (L := L) hr.1
  have hj (k) :
      (∀ x, ‖x‖ ≤ 1 → β (C x) ∈ jet hr.1 k) ∧ (∀ j, Y j ∈ jet hr.1 k) := by
    induction k with
    | zero =>
      exact ⟨fun x hx => mem_jet_zero _ (((β.comp C).norm_le _).trans hx),
        fun j => mem_jet_zero _ (hY j)⟩
    | succ k ih =>
      exact h _ _ (filtrationStep_jet hr.1 k) (fun _ _ he _ hx =>
        mem_jet_of_norm_le _ hr.2.le _ (norm_mul_le_of_right ((β.norm_le _).trans he) hx.1)) ih.1 ih.2
  have hβ0 x (hx : ‖x‖ ≤ 1) : β (C x) ∈ R := mem_jetLimit _ fun k => (hj k).1 x hx
  have hY0 j : Y j ∈ R := mem_jetLimit _ fun k => (hj k).2 j
  have hd' : dist β (BoundedSeries.map ι) ≤ r := hd.trans (hs.dist_le hb hr.1 hβ0)
  -- Then in the subring, by the tube filtration.
  have ht (k) : MapsIntegralInto β P (tube Q hr k) ∧ ∀ j, Y j ∈ tube Q hr k := by
    induction k with
    | zero => exact ⟨mapsIntegralInto_zero hi hd', fun j => jetLimit_le_tube_zero hQ.const (hY0 j)⟩
    | succ k ih =>
      have hh := h _ _ (filtrationStep_tube (hr := hr) hQ.const k)
        (fun _ he he' _ hx => ih.1.error hP hQ hs he he' hx.2)
        (fun x hx => ⟨hβ0 x hx, ih.1 _ (hP.const _) ((C.norm_le _).trans hx)⟩)
        (fun j => ⟨hY0 j, ih.2 j⟩)
      exact ⟨ih.1.succ hP hQ hx (fun x hx => (hh.1 x hx).2), fun j => (hh.2 j).2⟩
  exact ⟨hd'.trans_lt hr.2, mapsIntegralInto_limit hP hQ hs (fun k => (ht k).1),
    fun j => mem_of_mem_tubes hQ.closed fun k => (ht k).2 j,
    fun j => (close_of_mem_jetLimit (hY0 j)).trans_lt hr.2⟩

end OAI.Analysis.Nonarchimedean.BoundedSeries
