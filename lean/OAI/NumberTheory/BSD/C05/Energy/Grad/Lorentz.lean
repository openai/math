module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints.GradingLorentz

/-- Two requests (or coefficients), and a mixed one. -/
structure Trio (M : Type*) where
  a : M
  b : M
  z : M

/-- (0,1]. -/
structure Parameter where
  k : ℝ
  k_pos : 0 < k
  k_le : k ≤ 1

variable {M : Type*} [AddCommGroup M] [Module ℝ M]
variable (K : Parameter)

abbrev Form (M : Type*) [AddCommGroup M] [Module ℝ M] := M →ₗ[ℝ] M →ₗ[ℝ] ℝ

/-- Lorentz contraction. -/
def dot (p : Trio ℝ) (c : Trio M) : M :=
  p.a • c.b + p.b • c.a - (2 * K.k * p.z) • c.z

/-- Half Lorentz contraction against a (symmetric) pairing. -/
def val (B : Form M) (c : Trio M) : ℝ :=
  B c.a c.b - K.k * B c.z c.z

/-- Add a multiple of a request to the three requests. -/
def plus (c : Trio M) (p : Trio ℝ) (x : M) : Trio M where
  a := c.a + p.a • x
  b := c.b + p.b • x
  z := c.z + p.z • x

lemma dot_plus (q : Trio ℝ) (c : Trio M) (p : Trio ℝ) (x : M) :
    dot K q (plus c p x) = dot K q c + dot K q p • x := by
  simp only [dot, plus, smul_eq_mul]
  module

lemma val_plus {B : Form M} (h : ∀ x y, B x y = B y x)
    (c : Trio M) (p : Trio ℝ) (x : M) :
    val K B (plus c p x) =
      val K B c + B (dot K p c) x + dot K p p * B x x / 2 := by
  simp only [val, plus, dot, map_add, map_smul, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [h x c.b, h x c.z]
  ring

/-! ## Cone and directions

We only need directions in the **smaller** open cone, where the mixed
coefficient satisfies the determinant bound without a k factor.
-/

structure InCone (p : Trio ℝ) : Prop where
  a : 0 ≤ p.a
  b : 0 ≤ p.b
  det : p.z ^ 2 ≤ p.a * p.b

structure Direction (p : Trio ℝ) : Prop where
  a : 0 < p.a
  b : 0 < p.b
  det : p.z ^ 2 < p.a * p.b

def tilt (p : Trio ℝ) (t : ℝ) : Trio ℝ :=
  ⟨p.a + t, p.b + t, p.z⟩

def flat (t : ℝ) : Trio ℝ := ⟨t, 1, 0⟩

lemma direction_flat {t : ℝ} (ht : 0 < t) : Direction (flat t) :=
  ⟨ht, one_pos, by simpa [flat]⟩

lemma dot_flat (c : Trio M) (t : ℝ) :
    dot K (flat t) c = c.a + t • c.b := by
  simp [dot, flat, add_comm]

lemma dot_self_flat (t : ℝ) : dot K (flat t) (flat t) = 2 * t := by
  simp [dot, flat, two_mul]

variable {p q : Trio ℝ}

lemma Direction.inCone (hp : Direction p) : InCone p :=
  ⟨hp.a.le, hp.b.le, hp.det.le⟩

lemma InCone.tilt (hp : InCone p) {t : ℝ} (ht : 0 < t) :
    Direction (tilt p t) := by
  refine ⟨add_pos_of_nonneg_of_pos hp.a ht, add_pos_of_nonneg_of_pos hp.b ht, ?_⟩
  exact hp.det.trans_lt (mul_lt_mul_of_nonneg_of_pos
    (lt_add_of_pos_right _ ht) (lt_add_of_pos_right _ ht).le hp.a
    (add_pos_of_nonneg_of_pos hp.b ht))

lemma InCone.k_sq_le (hp : InCone p) : (K.k * p.z) ^ 2 ≤ p.a * p.b := by
  rw [mul_pow]
  exact le_trans (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ K.k_pos.le K.k_le)) hp.det

lemma dot_nonneg (hp : InCone p) (hq : InCone q) : 0 ≤ dot K p q := by
  rw [dot, smul_eq_mul, smul_eq_mul, smul_eq_mul, sub_nonneg]
  apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hp.a hq.b) (mul_nonneg hp.b hq.a))
  have h := mul_le_mul (hp.k_sq_le K) hq.det (sq_nonneg _) (mul_nonneg hp.a hp.b)
  linear_combination 4 * h + sq_nonneg (p.a * q.b - p.b * q.a)

lemma dot_pos (hp : Direction p) (hq : Direction q) : 0 < dot K p q := by
  rw [dot, smul_eq_mul, smul_eq_mul, smul_eq_mul, sub_pos]
  have h : (K.k * p.z) ^ 2 * q.z ^ 2 < (p.a * p.b) * (q.a * q.b) := calc
    _ ≤ (p.a * p.b) * q.z ^ 2 :=
      mul_le_mul_of_nonneg_right (hp.inCone.k_sq_le K) (sq_nonneg _)
    _ < _ := mul_lt_mul_of_pos_left hq.det (mul_pos hp.a hp.b)
  apply lt_of_pow_lt_pow_left₀ 2 (add_pos (mul_pos hp.a hq.b) (mul_pos hp.b hq.a)).le
  linear_combination 4 * h + sq_nonneg (p.a * q.b - p.b * q.a)


lemma val_nonpos {B : Form M} (h : ∀ x y, B x y = B y x) (hn : ∀ x, 0 ≤ B x x)
    (c : Trio M) (hp : Direction p) (ho : dot K p c = 0) :
    val K B c ≤ 0 := by
  have hd : 0 ≤ p.a * p.b - K.k * p.z ^ 2 := sub_nonneg.mpr
    ((mul_le_of_le_one_left (sq_nonneg _) K.k_le).trans hp.det.le)
  apply le_of_mul_le_mul_left _ (mul_pos hp.a hp.a)
  have he : B c.a (dot K p c) = 0 := by rw [ho, map_zero]
  have hw := mul_nonneg K.k_pos.le (hn (p.a • c.z - p.z • c.a))
  simp only [dot, map_sub, map_add, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at he hw
  rw [h c.z c.a] at hw
  unfold val
  linear_combination p.a * he + hw + (mul_nonneg hd (hn c.a))

lemma shift_bound {B : Form M} (h : ∀ x y, B x y = B y x) (hn : ∀ x, 0 ≤ B x x)
    (c : Trio M) (hp : Direction p) (hq : Direction q) :
    let t := dot K p p * (dot K q p)⁻¹
    dot K p p * val K B c ≤ t * B (dot K p c) (dot K q c) -
      t^2 * B (dot K q c) (dot K q c) / 2 := by
  let x := -((dot K q p)⁻¹ • dot K q c)
  have ho : dot K q (plus c p x) = 0 := by
    rw [dot_plus]
    unfold x
    rw [smul_neg, smul_inv_smul₀ (dot_pos K hq hp).ne', add_neg_cancel]
  have hh := mul_nonpos_of_nonneg_of_nonpos (dot_pos K hp hp).le
    (val_nonpos K h hn _ hq ho)
  rw [val_plus K h] at hh
  simp only [x, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul] at hh
  dsimp only
  linear_combination hh

/-! ## Abstract setting -/

open Filter
open scoped Topology

def centered (S : M → ℝ) (C : Form M) (x : M) : ℝ := S x - C x x / 2

/-- A family of centered energies and covariance forms admitting refinement
windows and charge increments. Centered energy plus half the diagonal covariance
is full energy. The increment refers to a fixed symmetric pay form, which
needn't be related to any particular covariance here. No topology on requests. -/
structure Arena (M : Type*) [AddCommGroup M] [Module ℝ M] (A : Type*) where
  Strong : M → Prop
  C : A → Form M
  S : A → M → ℝ
  symm (i x y) : C i x y = C i y x
  psd (i x) : 0 ≤ C i x x
  window (i) {y} (hy : Strong y) {ε : ℝ} (he : 0 < ε) :
    ∃ i', (∀ x, 0 ≤ (C i' - C i) x x) ∧
      S i y = S i' y ∧ centered (S i') (C i') y ≤ ε ∧
      ∀ x, Strong x → ∀ t : ℝ, 0 ≤ t →
        t * (C i' - C i) x y - t^2 * (C i' - C i) y y / 2 ≤ centered (S i) (C i) x
  P : Form M
  pay_symm (x y) : P x y = P y x
  Atom : M → Prop
  add_atom {x m} (hx : Strong x) (hm : Atom m) {r : ℝ} (hr : 0 ≤ r) :
    Strong (x + r • m)
  increment (i) {x m} (hx : Strong x) (hm : Atom m) {r : ℝ} (hr : 0 ≤ r) :
    S i x + r * P x m + r^2 * P m m / 2 ≤ S i (x + r • m)
  right_atom (i) {x m} (hx : Strong x) (hm : Atom m) :
    Tendsto (fun t : ℝ => S i (x + t • m)) (𝓝[>] 0) (𝓝 (S i x))

variable {A : Type*}

namespace Arena
variable (R : Arena M A)

/-- The invariant propagated from a bare triple. -/
structure Bound (c : Trio M) (e : ℝ) : Prop where
  strong : ∀ p : Trio ℝ, Direction p → R.Strong (dot K p c)
  le : ∀ p : Trio ℝ, Direction p → ∀ i,
    dot K p p * (e - val K (R.C i) c) ≤ centered (R.S i) (R.C i) (dot K p c)

/-- Change-of-direction argument: to prove the invariant, it's enough to
use one direction, even with scaling factor smaller than its Lorentz square. -/
lemma bound_of_one (c : Trio M) (e : ℝ)
    (strong : ∀ p, Direction p → R.Strong (dot K p c))
    (hq : Direction q) {r : ℝ} (hr : 0 < r)
    (bound : ∀ i, r * (e - val K (R.C i) c) ≤ centered (R.S i) (R.C i) (dot K q c)) :
    R.Bound K c e := by
  refine ⟨strong, fun p hp i => ?_⟩
  have hp' := dot_pos K hp hp
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨j, hD, -, hv, h⟩ := R.window i (strong q hq) (mul_pos hr (div_pos he hp'))
  have main : dot K p p * val K (R.C j - R.C i) c ≤
      centered (R.S i) (R.C i) (dot K p c) := by
    apply le_trans (shift_bound K _ hD c hp hq)
    · exact h _ (strong p hp) _ (mul_nonneg hp'.le (inv_nonneg.mpr (dot_pos K hq hp).le))
    · intro x y
      simp only [LinearMap.sub_apply]
      rw [R.symm _ x y, R.symm i x y]
  have hsmall := (le_div_iff₀ hp').mp (le_of_mul_le_mul_left ((bound j).trans hv) hr)
  simp only [val, LinearMap.sub_apply] at main hsmall ⊢
  linear_combination main + hsmall

lemma bound_of_flat (c : Trio M) (e : ℝ)
    (strong : ∀ p, Direction p → R.Strong (dot K p c))
    (bound : ∀ i, e - val K (R.C i) c ≤ centered (R.S i) (R.C i) (c.a + c.b)) :
    R.Bound K c e :=
  R.bound_of_one K c e strong (direction_flat one_pos) (show 0 < (1 : ℝ) by norm_num)
    (fun i => by rw [dot_flat, one_smul, one_mul]; exact bound i)

private lemma centered_add (i) {x m} (hx : R.Strong x) (hm : R.Atom m) {r : ℝ} (hr : 0 ≤ r) :
    centered (R.S i) (R.C i) x + r * (R.P x m - R.C i x m) +
      r^2 * (R.P m m - R.C i m m) / 2 ≤ centered (R.S i) (R.C i) (x + r • m) := by
  simp only [centered, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [R.symm i m x]
  linear_combination R.increment i hx hm hr

variable {K R} {c : Trio M} {e : ℝ} {m : M}

/-- Charge update, interior case. The pay contribution here is inside the
bound both before and after. -/
lemma Bound.add_direction (h : R.Bound K c (e + val K R.P c))
    (hp : Direction p) (hm : R.Atom m) :
    R.Bound K (plus c p m) (e + val K R.P (plus c p m)) := by
  have hpp := dot_pos K hp hp
  refine R.bound_of_one K _ _ (fun q hq => ?_) hp hpp (fun i => ?_)
  · rw [dot_plus]
    exact R.add_atom (h.strong q hq) hm (dot_pos K hq hp).le
  rw [val_plus _ R.pay_symm, val_plus _ (R.symm i), dot_plus]
  linear_combination (h.le p hp i) + centered_add R i (h.strong p hp) hm hpp.le

private lemma centered_atom (i) {x} (hx : R.Strong x) (hm : R.Atom m) :
    Tendsto (fun t : ℝ => centered (R.S i) (R.C i) (x + t • m)) (𝓝[>] 0)
      (𝓝 (centered (R.S i) (R.C i) x)) := by
  have hc : Continuous (fun t : ℝ => R.C i (x + t • m) (x + t • m)) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    fun_prop
  unfold centered
  refine (R.right_atom i hx hm).sub (Tendsto.div_const ?_ _)
  simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

private lemma tilt_val (B : Form M) (hB : ∀ x y, B x y = B y x) :
    Tendsto (fun t : ℝ => val K B (plus c (tilt p t) m)) (𝓝[>] 0)
      (𝓝 (val K B (plus c p m))) := by
  have hc : Continuous (fun t : ℝ => val K B (plus c (tilt p t) m)) := by
    simp only [val_plus K hB, dot, tilt, smul_eq_mul, map_sub, map_add, map_smul,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]
    fun_prop
  have he : tilt p 0 = p := by cases p; simp [tilt]
  simpa only [he] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

/-- Charge update up to the boundary by a limit along an atom increment. -/
lemma Bound.add (h : R.Bound K c (e + val K R.P c))
    (hp : InCone p) (hm : R.Atom m) :
    R.Bound K (plus c p m) (e + val K R.P (plus c p m)) := by
  have strong (q) (hq : Direction q) : R.Strong (dot K q (plus c p m)) := by
    rw [dot_plus]
    exact R.add_atom (h.strong q hq) hm (dot_nonneg K hq.inCone hp)
  refine ⟨strong, fun q hq i => ?_⟩
  have hqt : Tendsto (fun t : ℝ => (q.a + q.b) * t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using h0.const_mul (q.a + q.b)
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos (add_pos hq.a hq.b) ht
  refine le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul ((tendsto_const_nhds.add (tilt_val _ R.pay_symm)).sub
      (tilt_val _ (R.symm i))))
    ((centered_atom i (strong q hq) hm).comp hqt) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have he : dot K q (plus c p m) + ((q.a+q.b)*t) • m =
        dot K q (plus c (tilt p t) m) := by
      simp only [dot, plus, tilt]
      module
    simp only [Function.comp_apply, he]
    exact (h.add_direction (hp.tilt ht) hm).le q hq i


private lemma window_deriv (i j : A) (x y : M) (s : ℝ)
    (h : (R.C j - R.C i) (x + s • y) x - (R.C j - R.C i) x x / 2 ≤
      centered (R.S i) (R.C i) (x + s • y)) :
    R.C j x x / 2 + s * R.C j x y ≤ R.S i (x + s • y) := by
  simp only [LinearMap.sub_apply, centered, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
  rw [R.symm i y x, R.symm j y x] at h
  linear_combination h + (s^2 / 2) * (R.psd i y)

/-- Test at window flags for the directions (t,1,0). -/
lemma Bound.segment (h : R.Bound K c e) (i : A) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    R.S i (c.a + t • c.b) + (1 - t) * e ≤ R.S i (c.a + c.b) := by
  let x := c.a + t • c.b
  have hx : R.Strong x := by
    simpa only [dot_flat] using h.strong _ (direction_flat ht)
  have hy : R.Strong (c.a + c.b) := by
    simpa only [dot_flat, one_smul] using h.strong _ (direction_flat one_pos)
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨j, -, hs, hv, hw⟩ := R.window i hx (mul_pos ht he)
  have hb := h.le _ (direction_flat ht) j
  rw [dot_self_flat, dot_flat] at hb
  have hb' : e - val K (R.C j) c ≤ ε := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * t by positivity)
    exact (hb.trans hv).trans (by linarith [mul_pos ht he])
  have hc : val K (R.C j) c ≤ R.C j x c.b := by
    simp only [val, x, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    exact (sub_le_self _ (mul_nonneg K.k_pos.le (R.psd ..))).trans
      (le_add_of_nonneg_right (mul_nonneg ht.le (R.psd ..)))
  have ha : (1-t) * (e - ε) ≤ (1-t) * R.C j x c.b :=
    mul_le_mul_of_nonneg_left ((sub_le_comm.mp hb').trans hc) (sub_nonneg.mpr ht')
  have eq : x + (1 - t) • c.b = c.a + c.b := by unfold x; module
  have hd : R.C j x x / 2 + (1-t) * R.C j x c.b ≤ R.S i (c.a + c.b) := by
    rw [← eq]
    apply window_deriv
    rw [eq]
    simpa only [one_mul, one_pow] using hw _ hy 1 zero_le_one
  show R.S i x + _ ≤ _
  rw [hs]
  unfold centered at hv
  linear_combination hd + ha + hv


lemma Bound.finish (h : R.Bound K c e) (i : A)
    (hcont : Tendsto (fun t : ℝ => R.S i (c.a + t • c.b)) (𝓝[>] 0) (𝓝 (R.S i c.a))) :
    R.S i c.a + e ≤ R.S i (c.a + c.b) := by
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc : Tendsto (fun t : ℝ => (1 - t) * e) (𝓝[>] 0) (𝓝 e) := by
    simpa using (h0.const_sub 1).mul_const e
  apply le_of_tendsto (hcont.add hc)
  filter_upwards [self_mem_nhdsWithin, h0.eventually (ge_mem_nhds one_pos)] with t ht ht'
  exact h.segment i ht ht'

end Arena

variable {ι : Type*}

/-- Add a finite family of atom charges. -/
def plusMany (c : Trio M) (s : Finset ι) (p : ι → Trio ℝ) (f : ι → M) : Trio M where
  a := c.a + ∑ j ∈ s, (p j).a • f j
  b := c.b + ∑ j ∈ s, (p j).b • f j
  z := c.z + ∑ j ∈ s, (p j).z • f j

lemma Arena.Bound.addMany {K : Parameter} {R : Arena M A} {c : Trio M} {e : ℝ}
    (h : R.Bound K c (e + val K R.P c))
    {s : Finset ι} {p : ι → Trio ℝ} {f : ι → M}
    (hp : ∀ j ∈ s, InCone (p j)) (hf : ∀ j ∈ s, R.Atom (f j)) :
    R.Bound K (plusMany c s p f) (e + val K R.P (plusMany c s p f)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show plusMany c ∅ p f = c by cases c; simp [plusMany]]
    exact h
  | @insert j s hj ih =>
    simp only [Finset.forall_mem_insert] at hp hf
    have step : plusMany c (insert j s) p f = plus (plusMany c s p f) (p j) (f j) := by
      simp only [plusMany, plus, Finset.sum_insert hj]
      ac_rfl
    rw [step]
    exact (ih hp.2 hf.2).add hp.1 hf.1

end OAI.NumberTheory.BSD.Paints.GradingLorentz
