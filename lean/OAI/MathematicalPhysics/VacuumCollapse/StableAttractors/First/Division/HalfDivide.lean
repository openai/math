module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division.Cone.HalfJump -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division.HalfDivision

/-!
# Null form by boosts

Conclusion of angular division.
The principal quadratic contraction on kernel inputs must be free.

Idea: apply a boost adapted to **both** kernel annihilations.
If the directions agree and frequencies are on shell, boosted
tensors are unchanged while frequencies simply scale by r
(the boost parameter). Then the contraction both is unchanged
and scales by r²: thus is zero.
Here we need more: a second-order vanishing in the directions.
We refine the argument using parity.

* `Affine`: a subalgebra. Think: even part under r ↦ −r is
  independent of r mod free, and odd part has smallness of
  direction differences (their pairwise products are free).
* `boost`: Lorentz boost in slot 1 null direction.
  We show boosted tensors and boosted frequencies divided by r
  are affine.
* Thus so is the original contraction divided by r², finishing.

The final theorem `divide` then follows by `reduction`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division

set_option autoImplicit false

attribute [local instance] Run.curr

-- begin internal

namespace Cone
open scoped Dominance Est

open scoped Accelerate

variable [Run] {b : Board} (c : Cone b)

/-! ## A subalgebra of r-dependent expressions -/

abbrev Family := Desk → ℝ → ℝ

def second (f : ℝ → ℝ) := f 1 + f (-1) - (f 2 + f (-2))

/-- Tests we wish to use to detect interactions between different factors. -/
inductive Probe : (ℋ Family) → Prop where
  | one : Probe (fun _ _ => 1)
  | odd {g : ℝ → ℝ} (h : ∀ r, g (-r) = -g r) (i : Port) (k : D) :
    Probe (fun z r => g r * c.jump i z k)
  | harmless {f : ℋ Family} (hf : ∀ r, c.Free 0 (fun z => f z r)) :
    Probe f

/-- Tests the even-part cancellation against all probes. -/
def Valid (f : ℋ Family) :=
  ∀ g : ℋ Family, c.Probe @g →
    c.Free 0 (fun z => second (fun r => g z r * f z r))

/-- Algebra preserving validity; in particular, its members pass the test. -/
@[local estimate f]
def Affine (f : ℋ Family) :=
  ∀ g : ℋ Family, c.Valid g → c.Valid (fun z r => f z r * g z r)

lemma valid_one : c.Valid (fun _ _ => 1) := by
  intro g hg
  simp only [mul_one, second]
  cases hg with
  | one => simpa using (Free.zero (r := 0) (c := c))
  | odd h => simpa [h] using (Free.zero (r := 0) (c := c))
  | harmless hf => exact ((hf _).add (hf _)).sub ((hf _).add (hf _))

namespace Affine
variable {c} {f g : ℋ Family}

lemma finish {a : ℋ (Desk → ℝ)}
    (ha : c.Affine (fun z r => r⁻¹^2 * a z)) : c.Free 0 a := by
  apply ((ha _ c.valid_one _ .one).mul (fun _ _ => .fixed (2/3 : ℝ))).congr
  intro z _
  unfold second
  evt []
  ring

lemma congr (hf : c.Affine f)
    (he : ∀ z : ℋ Desk, Live z c.mask → Ev (∀ r : ℝ, r ≠ 0 → f z r = g z r)) :
    c.Affine g := by
  intro u hu v hv
  apply (hf u hu v hv).congr
  intro z hz
  evt [he z hz] with h
  simp [second, h]

lemma add (hf : c.Affine f) (hg : c.Affine g) :
    c.Affine (fun z r => f z r + g z r) := by
  intro u hu v hv
  apply ((hf u hu v hv).add (hg u hu v hv)).congr
  intro z _
  evt []
  unfold second
  ring

lemma mul (hf : c.Affine f) (hg : c.Affine g) :
    c.Affine (fun z r => f z r * g z r) := by
  intro u hu
  simp only [mul_assoc]
  exact hf _ (hg u hu)

lemma steady {a : ℋ (Desk → ℝ)} (ha : c.Paint a) :
    c.Affine (fun z _ => a z) := by
  intro u hu v hv
  apply ((hu v hv).mul ha).congr
  intro z _
  evt []
  unfold second
  ring

lemma fixed (x : ℝ) : c.Affine (fun _ _ => x) :=
  steady (fun _ _ => .fixed _)

lemma neg (hf : c.Affine f) : c.Affine (fun z r => -f z r) := by
  simpa using (fixed (-1)).mul hf

lemma sub (hf : c.Affine f) (hg : c.Affine g) :
    c.Affine (fun z r => f z r - g z r) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma sum {ι : Type} [Fintype ι] (a : ι → ℋ Family) (ha : ∀ i, c.Affine (a i)) :
    c.Affine (fun z r => ∑ i, a i z r) := by
  simpa only [Finset.sum_fn] using
    seq_sum_induction (s := Finset.univ) (f := fun i => a i)
      c.Affine add (fixed 0) (fun i _ => ha i)

lemma via (h : ∀ g : ℋ Family, c.Probe @g → c.Probe (fun z r => g z r * f z r)) :
    c.Affine f := by
  intro u hu v hv
  simpa only [mul_assoc] using hu _ (h v hv)

lemma harmless (hp : ∀ r, c.Paint (fun z => f z r)) (hf : ∀ r, c.Free 0 (fun z => f z r)) :
    c.Affine f := by
  apply via
  intro g hg
  refine .harmless (fun r => ?_)
  cases hg with
  | one => simpa using hf r
  | @odd d _ i k =>
    apply ((hf r).mul (fun z hz =>
      (Fresh.fixed (d r)).mul ((c.jump_f i z hz).apply k))).congr
    exact fun _ _ => Ev.all (mul_comm ..)
  | harmless hg => exact (hg r).mul (hp r)

lemma generator {d : ℝ → ℝ} (hd : ∀ r, d (-r) = -d r) (i : Port) (k : D) :
    c.Affine (fun z r => d r * c.jump i z k) := by
  apply via
  intro g hg
  cases hg with
  | one =>
    simp only [one_mul]
    exact .odd hd i k
  | @odd a _ j l =>
    refine .harmless (fun r => ?_)
    apply ((c.free_jump j i l k).mul (fun _ _ => .fixed (a r * d r))).congr
    intro z _
    evt []
    ring
  | harmless hg =>
    exact .harmless (fun r => (hg r).mul (fun z hz =>
      (Fresh.fixed _).mul ((c.jump_f i z hz).apply k)))

end Affine

attribute [local est] Affine.add Affine.mul Affine.neg Affine.sub Affine.sum Affine.fixed

/-! ## Lorentz boost adapted to the gauge -/

lemma metric_f : c.Paint b.metric := fun _ hz => (c.terrain hz).metric_f b

section
variable [Cur]

-- Intended on mask support; boost parameter nonzero.

def α (z : Desk) := (c.front 1 z ⬝ᵥ c.front 1 z)⁻¹
def β (z : Desk) := -((1/2) * c.α z ^ 2 * (b.metric z).bil (c.front 1 z) (c.front 1 z))

def partner (z : Desk) (x : X 4) := c.α z • x + c.β z • (b.metric z).inv.mv x

def L (z : Desk) := (b.metric z).inv.mv (c.front 1 z)
def R (z : Desk) := c.partner z (c.front 1 z)

/-- Null partner covector. -/
def back (z : Desk) := (b.metric z).mv (c.R z)

def column (z : Desk) (r : ℝ) (k : D) :=
  axis (X 4) k + ((r - 1) * c.front 1 z k) • c.R z +
    ((r⁻¹ - 1) * c.back z k) • c.L z

/-- Boost whose transpose has the front as eigenvector with eigenvalue r. -/
def boost (z : Desk) (r : ℝ) : Mat 4 := fun i k => c.column z r k i

lemma pull_eq (z : Desk) (r : ℝ) (h : Mat 4) (j k : D) :
    h.pull (c.boost z r) j k = h.bil (c.column z r j) (c.column z r k) := by
  rw [← Mat.bil_axis_axis (h.pull (c.boost z r)), Mat.pull_bil]
  have he (i) : (c.boost z r).mv (axis (X 4) i) = c.column z r i := by
    funext a
    rw [Mat.mv_axis_apply]
    rfl
  rw [he, he]

lemma boosted_cov (z : Desk) (r : ℝ) (x : X 4) (k : D) :
    (c.boost z r).tp.mv x k = x k +
      (r - 1) * c.front 1 z k * (c.R z ⬝ᵥ x) +
      (r⁻¹ - 1) * c.back z k * (c.L z ⬝ᵥ x) := by
  change c.column z r k ⬝ᵥ x = _
  simp [column, add_dotProduct, smul_dotProduct,
    show axis (X 4) k = Pi.single k 1 from rfl]

namespace Lit
variable {c} {z : Desk} (h : c.Lit z)
include h

lemma front_ne : c.front 1 z ≠ 0 := by
  intro he
  simpa [he] using h.front_peak 1

lemma α_eq : c.α z * (c.front 1 z ⬝ᵥ c.front 1 z) = 1 :=
  inv_mul_cancel₀ (by simpa using h.front_ne)

lemma L_null : (b.metric z).bil (c.L z) (c.L z) = 0 := by
  rw [L, h.temp.isMetric.bil_inv_mv]
  exact h.front_null 1

lemma L_dot : c.L z ⬝ᵥ c.front 1 z = 0 := by
  rw [dotProduct_comm, L, ← Mat.bil_eq_dot]
  exact h.front_null 1

lemma R_dot : c.R z ⬝ᵥ c.front 1 z = 1 := by
  change (_ + c.β z • c.L z) ⬝ᵥ _ = _
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, h.L_dot, smul_zero, add_zero]
  exact h.α_eq

lemma pair_RL : (b.metric z).bil (c.R z) (c.L z) = 1 :=
  (h.temp.isMetric.bil_inv_mv_right ..).trans h.R_dot

lemma pair_LR : (b.metric z).bil (c.L z) (c.R z) = 1 :=
  (h.temp.isMetric.symm.bil ..).trans h.pair_RL

lemma R_null : (b.metric z).bil (c.R z) (c.R z) = 0 := by
  have hn : (b.metric z).bil ((b.metric z).inv.mv (c.front 1 z))
      ((b.metric z).inv.mv (c.front 1 z)) = 0 := h.L_null
  simp only [R, partner, Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left,
    Mat.bil_smul_right, smul_eq_mul, hn]
  rw [h.temp.isMetric.bil_inv_mv_left, h.temp.isMetric.bil_inv_mv_right, β]
  linear_combination -(c.α z ^ 2) * (b.metric z).bil (c.front 1 z) (c.front 1 z) * h.α_eq

lemma invariant {r : ℝ} (hr : r ≠ 0) :
    (b.metric z).pull (c.boost z r) = b.metric z := by
  funext i j
  rw [pull_eq]
  simp only [column, Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left,
    Mat.bil_smul_right, smul_eq_mul, h.L_null, h.R_null, h.pair_LR, h.pair_RL]
  rw [Mat.bil_axis_axis]
  simp only [Mat.bil_axis_left, Mat.bil_axis_right, h.temp.isMetric.symm.tp_eq, L,
    Mat.mv_inv_mv h.temp.isMetric.det, back]
  field_simp
  ring

end Lit
end

lemma α_f : c.Paint c.α := by
  intro z hz
  apply ((c.front_f 1 z hz).dot (c.front_f 1 z hz)).inv
  have h₁ : Ev (len (c.front 1 z).tail = (c.beat 1 z)⁻¹) := by
    evt [c.lit hz] with h
    rw [h.front_tail, len_smul, h.optic_unit, mul_one, abs_of_pos (inv_pos.mpr (h.beat_pos 1))]
  simp only [← len_sq_dot]
  dominance! only [h₁, (c.beat_f 1 z hz).val, c.beat_lo hz 1,
    Ev.all (X.len_tail_le (c.front 1 z)), Ev.all (len_nonneg (c.front 1 z).tail)]

lemma β_f : c.Paint c.β := by
  intro z hz
  unfold β Mat.bil
  est [c.α_f z hz, c.metric_f z hz, c.front_f 1 z hz]

lemma L_f : c.Paint c.L := by
  intro z hz
  unfold L Mat.mv
  est [c.inverse_f z hz, c.front_f 1 z hz]

lemma R_f : c.Paint c.R := by
  intro z hz
  exact ((c.α_f z hz).smul (c.front_f 1 z hz)).add ((c.β_f z hz).smul (c.L_f z hz))

lemma back_f : c.Paint c.back := by
  intro z hz
  unfold back Mat.mv
  est [c.metric_f z hz, c.R_f z hz]

/-! ## Boosted tensors -/

structure Kills [Cur] (z : Desk) (i : Port) (h : Mat 4) : Prop where
  symm : h.Symm
  first : h.mv (c.front i z) = 0
  second : h.mv ((b.metric z).inv.mv (c.front i z)) = 0

lemma kills {H : ℋ (Desk → Port → Mat 4)} (hk : c.Kernel H)
    {z : ℋ Desk} (hz : Live z c.mask) (i : Port) :
    Ev (c.Kills z i (H z i)) := by
  evt [hk z hz i, c.lit hz] with hk h
  obtain ⟨hs, h₁, h₂, _⟩ := (h.chart i).char.kernel_iff.mp hk
  change (H z i).mv (c.w i z) = 0 at h₁
  change (H z i).mv ((b.metric z).inv.mv (c.w i z)) = 0 at h₂
  exact ⟨hs, by simp [front, h₁], by simp [front, h₂]⟩

/-- Boost column acting on a tensor: use jumps instead of full directions. -/
def masked [Cur] (z : Desk) (i : Port) (r : ℝ) (k : D) :=
  axis (X 4) k +
    c.front 1 z k • c.partner z ((r - 1) • c.jump i z) +
    c.back z k • (b.metric z).inv.mv ((r⁻¹ - 1) • c.jump i z)

lemma masked_mv [Cur] {z : Desk} {i : Port} {h : Mat 4} (hh : c.Kills z i h)
    (r : ℝ) (k : D) :
    h.mv (c.masked z i r k) = h.mv (c.column z r k) := by
  simp only [masked, column, R, partner, L, jump, Mat.mv_add, Mat.mv_sub, Mat.mv_smul,
    hh.first, hh.second]
  module

lemma fixed_vec {v : ℋ (Desk → X 4)} (hv : c.Paint v) (k : D) :
    c.Affine (fun z _ => v z k) :=
  .steady (fun z hz => (hv z hz).apply k)

lemma fixed_mat {h : ℋ (Desk → Mat 4)} (hh : c.Paint h) (k l : D) :
    c.Affine (fun z _ => h z k l) :=
  .steady (fun z hz => ((hh z hz).apply k).apply l)

lemma masked_affine (i : Port) (k l : D) :
    c.Affine (fun z r => c.masked z i r k l) := by
  have hj := c.fixed_vec (c.jump_f i)
  have h₁ (k : D) : c.Affine (fun z r => (r - 1) * c.jump i z k) := by
    simp only [sub_mul, one_mul]
    exact (Affine.generator (d := id) (fun _ => rfl) i k).sub (hj k)
  have h₂ (k : D) : c.Affine (fun z r => (r⁻¹ - 1) * c.jump i z k) := by
    simp only [sub_mul, one_mul]
    exact (Affine.generator (d := (·⁻¹)) (fun _ => inv_neg) i k).sub (hj k)
  have hn := c.fixed_vec (c.front_f 1)
  have hb := c.fixed_vec c.back_f
  have hi := c.fixed_mat c.inverse_f
  simp only [masked, partner, Mat.mv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  est [Affine.steady c.α_f, Affine.steady c.β_f]

lemma affine_pull {H : ℋ (Desk → Port → Mat 4)} (hp : c.Paint H) (hk : c.Kernel H)
    (i : Port) (j k : D) :
    c.Affine (fun z r => (H z i).pull (c.boost z r) j k) := by
  have ha : c.Affine (fun z r =>
      (H z i).bil (c.masked z i r j) (c.masked z i r k)) := by
    have hh := c.fixed_mat (fun z hz => (hp z hz).apply i)
    unfold Mat.bil
    est [c.masked_affine i]
  apply ha.congr
  intro z hz
  evt [c.kills hk hz i] with hh
  intro r _
  rw [pull_eq, Mat.bil_eq_dot, c.masked_mv hh, ← Mat.bil_eq_dot,
    hh.symm.bil, Mat.bil_eq_dot, c.masked_mv hh, ← Mat.bil_eq_dot]
  exact hh.symm.bil ..

/-! ## Boosted frequencies -/

/-- Covector boost divided by r. -/
def reduced [Cur] (z : Desk) (r : ℝ) :=
  r⁻¹ • (c.boost z r).tp.clm

lemma Lit.reduced_n {c : Cone b} [Cur] {z : Desk} (h : c.Lit z) {r : ℝ} (hr : r ≠ 0) :
    c.reduced z r (c.front 1 z) = c.front 1 z := by
  funext k
  change r⁻¹ * (c.boost z r).tp.mv _ k = _
  rw [boosted_cov, h.R_dot, h.L_dot]
  field_simp
  ring

lemma Lit.polar {c : Cone b} [Cur] {z : Desk} (h : c.Lit z) (i : Port) :
    c.L z ⬝ᵥ c.jump i z = (1/2) * b.pair z (c.jump i z) (c.jump i z) := by
  rw [dotProduct_comm, L, ← Mat.bil_eq_dot]
  change b.pair z (c.jump i z) (c.front 1 z) = _
  simp only [jump, map_sub, LinearMap.sub_apply, h.front_null]
  rw [h.symm (c.front i z)]
  ring

lemma affine_reduced_jump (i : Port) (k : D) :
    c.Affine (fun z r => c.reduced z r (c.jump i z) k) := by
  let u : ℋ (Desk → ℝ → X 4) := fun z r => r⁻¹ • c.jump i z
  let v : ℋ (Desk → ℝ → X 4) := fun z r => c.jump i z - u z r
  have hu k : c.Affine (fun z r => u z r k) :=
    Affine.generator (d := (·⁻¹)) (fun _ => inv_neg) i k
  have hv k : c.Affine (fun z r => v z r k) :=
    (c.fixed_vec (c.jump_f i) k).sub (hu k)
  have ha : c.Affine (fun z r => u z r k +
      c.front 1 z k * (c.R z ⬝ᵥ v z r) -
      c.back z k * ((1/2) * (b.metric z).inv.bil (u z r) (v z r))) := by
    unfold Mat.bil dotProduct
    est [c.fixed_vec (c.front_f 1), c.fixed_vec c.R_f, c.fixed_vec c.back_f,
      c.fixed_mat c.inverse_f]
  apply ha.congr
  intro z hz
  evt [c.lit hz] with h
  intro r hr
  change _ + _ - _ * (_ * b.pair z (u z r) (v z r)) =
    r⁻¹ * (c.boost z r).tp.mv _ k
  rw [boosted_cov, h.polar]
  simp only [v, u, map_smul, map_sub, LinearMap.smul_apply, Pi.smul_apply,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

lemma affine_reduced (i : Port) (k : D) :
    c.Affine (fun z r => c.reduced z r (c.front i z) k) := by
  apply ((c.fixed_vec (c.front_f 1) k).sub (c.affine_reduced_jump i k)).congr
  intro z hz
  evt [c.lit hz] with h
  intro r hr
  rw [jump, map_sub, h.reduced_n hr, Pi.sub_apply, sub_sub_cancel]

lemma reduced_tau_f (r : ℝ) (k : D) : c.Paint (fun z => c.reduced z r τ k) := by
  intro z hz
  change Fresh z (fun y => r⁻¹ * (c.boost y r).tp.mv τ k)
  simp only [boosted_cov]
  est [c.front_f 1 z hz, c.R_f z hz, c.L_f z hz, c.back_f z hz]

lemma affine_freq (i : Port) (k : D) :
    c.Affine (fun z r => c.reduced z r (shortFreq b i z) k) := by
  have hs : c.Affine (fun z r => c.slip i z * c.reduced z r τ k) :=
    Affine.harmless
      (fun r z hz => (c.slip_f i z hz).mul (c.reduced_tau_f r k z hz))
      (fun r => (c.free_slip i).mul (c.reduced_tau_f r k))
  have ha := ((Affine.steady (c.impulse_f i)).mul (c.affine_reduced i k)).add hs
  apply ((Affine.steady (fun _ _ => Fresh.const (b.ratio i))).mul ha).congr
  intro z hz
  evt [c.lit hz] with h
  intro r _
  have he : freqAt i z.2 = c.impulse i z • c.front i z + c.slip i z • τ := by
    rw [impulse, mul_smul, h.front_w, c.root_slip, sub_add_cancel]
  rw [shortFreq, he, map_smul, map_add, map_smul, map_smul]
  rfl

/-! ## Invariance finishes -/

lemma done : c.Case := by
  intro H hp hk
  apply Affine.finish
  let a : ℋ (Desk → ℝ → Port → Mat 4) :=
    fun z r i => (H z i).pull (c.boost z r)
  let x : ℋ (Desk → ℝ → Port → X 4) :=
    fun z r i => c.reduced z r (shortFreq b i z)
  have ha i j k : c.Affine (fun z r => a z r i j k) :=
    c.affine_pull hp hk i j k
  have hx i j : c.Affine (fun z r => x z r i j) :=
    c.affine_freq i j
  have he i p : c.Affine (fun z r => Tay.expo (x z r i) (a z r i) p) := by
    unfold Tay.expo
    simp only [smul_eq_mul]
    refine Affine.mul ?_ (ha _ _ _)
    induction p.1.word with
    | nil => exact Affine.fixed 1
    | cons j _ ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (hx i j).mul ih
  have hq p q j k : c.Affine (fun z _ =>
      Tay.q (Tay.base (b.metric z)) p q j k) :=
    Affine.steady fun _ hz =>
      (((((c.terrain hz).q_f b).apply p).apply q).apply j).apply k
  have h : c.Affine (fun z r => Tay.dot (a z r 2) (Tay.qsym (b.metric z)
      (x z r 0) (a z r 0) (x z r 1) (a z r 1))) := by
    simp only [Tay.dot, Tay.qsym, Tay.quad, Tay.cx_real, Pi.neg_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    est
  apply h.congr
  intro z hz
  evt [c.lit hz, c.kills hk hz 0, c.kills hk hz 1] with h h₀ h₁
  intro r hr
  have hx' i : x z r i = r⁻¹ • (c.boost z r).tp.mv (shortFreq b i z) := rfl
  rw [hx', hx', Tay.qsym_smul h.temp.isMetric, (Tay.dot_linear₂ _).map_smul, smul_eq_mul]
  congr 1
  exact Tay.qsym_pull h.temp.isMetric (h.invariant hr) h₀.symm h₁.symm _ _ (H z 2)

end Cone

-- end internal

/-- Abstract trilinear estimate for the principal quadratic interaction. -/
public theorem divide [Run] {g : ℋ Met} (hg : Roll.Climate g)
    {p : Port → ℝ} (hp : ∀ i, 0 < p i)
    (htri : p 0 ≤ max (p 1) (p 2) ∧
      p 1 ≤ max (p 0) (p 2) ∧ p 2 ≤ max (p 0) (p 1))
    {t : ℋ (Port → ℝ)} (ht : ∀ i, N.Mag (p i) (t i))
    {T : ℋ ℝ} (hT : N.Mag (max (p 0) (p 1)) T)
    {φ : ℋ (Desk → ℂ)} (hφ : Test φ)
    {S : ℋ (Finset (Torus.Z 4))} {M : ℋ (Torus.Z 4 → X 4 → Op)} (hr : Restore g S M)
    {Ω} (hrules : Rules Ω t
      (2 * (max (p 0) (p 1) - p 0) - min (p 0) (min (p 1) (p 2)))
      S M) :
    Ω (source g t T φ) := /-impl-/ by
  exact reduction ⟨g, hg, p, hp, htri, t, ht, T, hT, S, M, hr, Ω, hrules⟩
    Cone.done hφ

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division
