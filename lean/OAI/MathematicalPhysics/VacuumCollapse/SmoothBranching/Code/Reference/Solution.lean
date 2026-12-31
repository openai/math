module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Reference
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Reference.Fields
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import Mathlib.Tactic.ScopedNS

/-!
# Scalar reference existence

See Vj–Vk; outline and variants.
Here is the self-step estimate and the construction, completing
the proof that the reference runs and contractive linearizations
exist. For the invariant `Safe`, probe geometry, shade propagation
and landings, see `Fields`.

Since VI also uses bi-infinite ticks, we take a finite-depth sweep
of clipped updates within each year. Contraction of the linearization
on the (convex) invariant ensures sufficiently deep sweeps have small
step residual as needed; the years are still processed in order to
enforce handovers in running mode.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Reference

set_option autoImplicit false

noncomputable section

section
open scoped FilterAll RealArith Ultra.Grow Ultra.UPar

open Ultra Ultra.Budget Param Cal CPU CPU.Spec Stamps
open scoped ComplexConjugate

open MeasureTheory

/-! ## The linearization of a self step -/

/-- Linear extension of convolution on good kernels and signals. -/
def spreadLin (k : Spec1) : Spec1 →ₗ[ℝ] Spec1 :=
  LinearMap.pi fun q => ((Micro.hintegral volume).comp
    (Micro.diagOp (fun x => k (q-x)))).restrictScalars ℝ

lemma spreadLin_eq {k f : Spec1} (hk : Integrable k) (hf : MB f) :
    spreadLin k f = spread k f :=
  funext fun q => Micro.hintegral_eq volume (hf.integrable hk q)

section
variable [UIdx] (y : ℕ) (K : Kernels)

def probeLin (r : Bool) (z : ℝ) : States →ₗ[ℝ] Aut.Vec :=
  LinearMap.pi fun i => LinearMap.pi fun k =>
    (LinearMap.proj (factor y r i * z)).comp ((spreadLin K.lift).comp (LinearMap.proj k))

lemma probeLin_eq {f b} (hf : Ball f b) (hk : Integrable K.lift) (r z) :
    probeLin y K r z f = probe y K f r z :=
  funext fun _ => funext fun k => congrFun (spreadLin_eq hk (hf.mb k)) _

variable [Press] (f : States)

def derivativeRaw (x : States) (k : Track) : Spec1 :=
  fun z => ∑ r, weight y r z * Press.aut.deriv k (probe y K f r z) (probe y K x r z)

def derivativeLin (k : Track) : States →ₗ[ℝ] Spec1 :=
  LinearMap.pi fun z => ∑ r,
    weight y r z • ((Press.aut.deriv k (probe y K f r z)).comp (probeLin y K r z))

lemma derivativeLin_eq (k) {x b} (hx : Ball x b) (hk : Integrable K.lift) :
    derivativeLin y K f k x = derivativeRaw y K f x k := by
  funext z
  simp only [derivativeLin, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, probeLin_eq y K hx hk]
  rfl

public def tangent : States →ₗ[ℝ] States :=
  LinearMap.pi fun k =>
    if k ∈ Press.aut.tracks then (spreadLin K.r).comp (derivativeLin y K f k) else 0

lemma tangent_out {k} (hk : k ∉ Press.aut.tracks) (x) :
    tangent y K f x k = 0 := by simp [tangent, hk]

end

structure Admits (K : Kernels) : Prop where
  ml : Measurable K.lift
  il : Integrable K.lift
  mr : Measurable K.r
  ir : Integrable K.r

lemma admits [Scale] {K : Hy Kernels} (h : KernelOK K) : Ev (Admits K) :=
  filter_all _ => ⟨(¡(h.lift.cont)).measurable, ¡(h.lift.int),
    (¡(h.r.cont)).measurable, ¡(h.r.int)⟩

lemma probe_bound [UIdx] {K : Kernels} (hk : Integrable K.lift)
    (a : Aut) {f b} (hf : Ball f b) (y r z) :
    a.size (probe y K f r z) ≤ (∫ x, ‖K.lift x‖) * b :=
  a.size_le fun _ k _ => spread_norm_le hk fun x _ => hf.bound k x

lemma weight_mb [UIdx] (y r) : MB (fun z => (weight y r z : ℂ)) :=
  ⟨(Complex.continuous_ofReal.comp ((continuous_probeWeight ..).comp
      ((continuous_id.sub continuous_const).div_const _))).measurable,
    1, fun z => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_ok y r z).1]
      exact (weight_ok ..).2⟩

namespace Admits

variable [UIdx] {K : Kernels} (h : Admits K) (y : ℕ) {f x : States} {b c : ℝ}
include h

lemma probe_meas (a : Aut) (hf : Ball f b) (r) :
    Measurable (fun z => a.crop (probe y K f r z)) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun k =>
    ((hf.mb k).spread h.ml h.il).meas.comp (measurable_const.mul measurable_id)

open Metric in
lemma transfer (a : Aut) (hf : Ball f b) (hx : Ball x c)
    (φ : a.V × a.V → ℂ) (hφ : Continuous φ) :
    MB (fun z => ∑ r, weight y r z *
      φ (a.crop (probe y K f r z), a.crop (probe y K x r z))) := by
  let u (r : Bool) (z : ℝ) :=
    (a.crop (probe y K f r z), a.crop (probe y K x r z))
  suffices MB (∑ r, fun z => weight y r z * φ (u r z)) by
    refine (congrArg MB (funext fun z => ?_)).mp this
    rw [Finset.sum_apply]
  refine MB.sum _ fun r _ => (weight_mb ..).mul ⟨hφ.measurable.comp
    ((h.probe_meas y a hf r).prodMk (h.probe_meas y a hx r)), ?_⟩
  let l := ∫ z, ‖K.lift z‖
  obtain ⟨D, hD⟩ := IsCompact.exists_bound_of_continuousOn
    ((isCompact_closedBall 0 (l*b)).prod (isCompact_closedBall 0 (l*c))) hφ.continuousOn
  exact ⟨D, fun z => hD (u r z) ⟨mem_closedBall_zero_iff.mpr (probe_bound h.il a hf ..),
    mem_closedBall_zero_iff.mpr (probe_bound h.il a hx ..)⟩⟩

variable [Press]

lemma raw (hf : Ball f b) (k) : MB (selfRaw y K f k) := by
  unfold selfRaw
  simp_rw [Aut.aligned_crop]
  exact h.transfer y _ hf hf (Press.aut.full k ∘ Prod.fst)
    ((Press.aut.full_contDiff k).continuous.comp continuous_fst)

lemma deriv (hf : Ball f b) (hx : Ball x c) (k) : MB (derivativeRaw y K f x k) :=
  h.transfer y Press.aut hf hx (fun p => fderiv ℝ (Press.aut.full k) p.1 p.2)
    ((((Press.aut.full_contDiff k).fderiv_right (m := 0) (by decide)).continuous.comp
      continuous_fst).clm_apply continuous_snd)

lemma tangent_eq (hf : Ball f b) (hx : Ball x c) {k} (hk : k ∈ Press.aut.tracks) :
    tangent y K f x k = spread K.r (derivativeRaw y K f x k) := by
  rw [tangent, LinearMap.pi_apply, ite_eq_left hk, LinearMap.comp_apply,
    derivativeLin_eq y K f k hx h.il]
  exact spreadLin_eq h.ir (h.deriv y hf hx k)

omit [Press] in
lemma probe_add (hf : Ball f b) (hx : Ball x c) (r z) :
    probe y K (f+x) r z = probe y K f r z + probe y K x r z := by
  rw [← probeLin_eq y K (hf.add hx) h.il, ← probeLin_eq y K hf h.il, ← probeLin_eq y K hx h.il,
    map_add]

lemma remainder (hf : Ball f b) (hx : Ball x c) {k} (hk : k ∈ Press.aut.tracks) :
    selfRule y K (f+x) k - selfRule y K f k - tangent y K f x k =
    spread K.r (selfRaw y K (f+x) k - selfRaw y K f k - derivativeRaw y K f x k) := by
  have a := h.raw y (hf.add hx) k
  have b' := h.raw y hf k
  rw [selfRule, ite_eq_left hk, selfRule, ite_eq_left hk, h.tangent_eq y hf hx hk,
    spread_sub h.ir (a.sub b') (h.deriv y hf hx k), spread_sub h.ir a b']

end Admits

/-! ## Boolean estimates at budget B -/

lemma size_at (a : Aut) (v : Aut.Vec) : ∃ i k, k ∈ a.tracks ∧ a.size v = ‖v i k‖ := by
  obtain ⟨⟨i, k⟩, h, hmax⟩ := (Finset.univ ×ˢ a.tracks).exists_max_image (fun ik => ‖v ik.1 ik.2‖)
    ⟨(0, .print), Finset.mem_product.mpr ⟨Finset.mem_univ _, a.print_mem⟩⟩
  have hk := (Finset.mem_product.mp h).2
  exact ⟨i, k, hk, (a.size_le fun i k hk =>
    hmax (i, k) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hk⟩)).antisymm (a.le_size _ _ hk)⟩

section
variable [Press]

lemma size_at_ev (v : Hy Aut.Vec) : ∃ (i : Hy (Fin 3)) (k : Hy Track),
    Ev (k ∈ Press.aut.tracks) ∧ Ev (Press.aut.size v = ‖v i k‖) := by
  obtain ⟨i, h⟩ := ev_exists.mp (.of_forall (size_at Press.aut v))
  obtain ⟨k, g⟩ := ev_exists.mp h
  exact ⟨i, k, ev_and.mp g⟩

lemma bit_size (v : Hy Aut.Triangle) :
    Press.aut.size (Press.aut.bits v) ≲[B] 1 :=
  .of_le (.of_forall (Press.aut.size_nonneg _)) (.of_forall (Press.aut.size_bits _))

lemma diff_size {v w : Hy Aut.Vec} (hv : Press.aut.size v ≲[B] 1) (hw : Press.aut.size w ≲[B] 1) :
    Press.aut.size (v-w) ≲[B] 1 := by
  simp only [Aut.size, map_sub]
  exact (ale (.of_forall ((abs_norm _).trans_le (norm_sub_le ..))) (hv.add hw))

variable [PressOK] {v w : Hy Aut.Vec} {k : Hy Track}

lemma quadratic (hk : Ev (k ∈ Press.aut.tracks))
    (hv : Press.aut.size v ≲[B] 1) (hw : Press.aut.size w ≲[B] 1) :
    ‖Press.aut.aligned k v - Press.aut.aligned k w - Press.aut.deriv k w (v-w)‖
        ≲[B] Press.aut.size (v-w) ^ 2 ∧
    ∀ u : Hy Aut.Vec,
      ‖Press.aut.deriv k v u - Press.aut.deriv k w u‖
        ≲[B] Press.aut.size (v-w) * Press.aut.size u := by
  obtain ⟨M, hM, -, b⟩ := bound_level_iff.mp (hv.add hw)
  simp only [abs_one, mul_one] at b
  have hs := (PressOK.std_aut.mono (by decide : 1030 ≤ 1303)).map₂ hM Aut.Bounds
  obtain ⟨C, hC, e⟩ := hs.ev_exists.mp (.of_forall (Press.aut.bounds M))
  have a : Ev (Press.aut.size v ≤ M ∧ Press.aut.size w ≤ M) :=
    filter_all _ => by
      have g := (le_abs_self _).trans ¡b
      exact ⟨(le_add_of_nonneg_right (Press.aut.size_nonneg _)).trans g,
        (le_add_of_nonneg_left (Press.aut.size_nonneg _)).trans g⟩
  constructor
  · exact nle (filter_all _ => (¡e).taylor ¡hk (¡a).1 (¡a).2)
      (hC.level_bound.mul_left .rfl)
  · exact fun u => nle (filter_all _ =>
        ((¡e).lin_lip ¡hk (¡a).1 (¡a).2 u).trans_eq (mul_assoc ..))
      (hC.level_bound.mul_left .rfl)

end

lemma weight_unit (y : Hy ℕ) (r : Hy Bool) (z : Hy ℝ) (b : Budget) :
    weight y r z ≲[b] 1 :=
  .of_le (.of_forall (weight_ok ..).1) (.of_forall (weight_ok ..).2)

lemma norm_weight (y : Hy ℕ) (r : Hy Bool) (z : Hy ℝ) (b : Budget) :
    ‖(weight y r z : ℂ)‖ ≲[b] 1 :=
  eq_bd (weight_unit ..) (.of_forall (by
    intro; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_ok ..).1]))

lemma ball_probe [Press] [Scale] {K : Hy Kernels} (hk : KernelOK K)
    {x : Hy States} {b : Hy ℝ} (hx : Ev (Ball x b)) (y : Hy ℕ) (r : Hy Bool) (z : Hy ℝ) :
    Press.aut.size (probe y K x r z) ≲[B] b :=
  (Budget.Bound.of_le (.of_forall (Press.aut.size_nonneg _)) (filter_all _ =>
    probe_bound ¡(hk.lift.int) Press.aut ¡hx y r z)).trans
    ((hk.lift.l1.mono lowB).mul_left .rfl)

/-! ## The nearby legal configuration

At output point q we use pre-outer points z and probe choices r.
Compare the probe vector to the bits *at the offset point*,
even on the bad set where this comparison uses only weight
estimates and not the margin.
-/

section
variable [UIdx] [Press] [Device]

omit [Press] [Device] in
def tri (F : Frames) (y : ℕ) (t : ℤ) (x : ℝ) : Aut.Triangle :=
  fun i => F.state y t (grid.index y (cell y x i))

variable {F : Frames} {y : ℕ}

lemma valid_tri (h : Valid F y) (t x) :
    tri F y t x ∈ Press.aut.triangles := by
  obtain ⟨_, _, _, _, hv⟩ := h
  exact Press.aut.mem_triangles.mpr fun _ => hv.mem _ _

lemma tri_step (h : Valid F y) {t} (ht : cal.Awake t) (x) {k} (hk : k ∈ Press.aut.tracks) :
    Press.aut.aligned k (Press.aut.bits (tri F y t x)) = target F y (t+1) k x := by
  rw [Press.aut.aligned_bits hk (valid_tri h t x)]
  obtain ⟨_, _, _, _, hv⟩ := h
  unfold tri
  simp only [cell, Grid.index_add]
  rw [← hv.step ht]
  rfl

end

section
variable [Device] [Press] [Scale]

structure Sample (y : Hy ℕ) (F : Hy Frames) (K : Hy Kernels) (t : Hy ℤ)
    (f : Hy States) (q z : Hy ℝ) : Prop extends Stage y F K t f where
  inside : Ev (|q-1| ≤ 3 * grid.radius y)
  close : Close q z

variable {y : Hy ℕ} {t : Hy ℤ} {F : Hy Frames} {K : Hy Kernels} {f : Hy States}
  {q z : Hy ℝ}

lemma Stage.probe_size (s : Stage y F K t f) (r : Hy Bool) (z : Hy ℝ) :
    Press.aut.size (probe y K f r z) ≲[B] 1 :=
  (ball_probe s.kernel (s.safe.mono fun h => h.toBall) y r z).trans
    ((std_giant (by decide)).map (↑)).level_bound

namespace Sample

variable (s : Sample y F K t f q z) (r : Hy Bool)
include s

local notation "C" => weight y r z
local notation "v" => probe y K f r z
local notation "j" => jump y r q
local notation "p" => Press.aut.bits (tri F y t j)
local notation "W" => shade y (t+1) q

lemma shade_probe :
    W * Press.aut.size (v-p) ≲[B] T y := by
  obtain ⟨i, k, hk, e⟩ := size_at_ev (v-p)
  let x : Hy ℝ := cell y j i
  suffices W * ‖spread K.lift (f k) (factor y r i * z) - target F y t k x‖ ≲[B] T y from
    eq_bd this (e.mono (fun e => congrArg (_ * ·) e))
  refine s.kernel.lift.weighted lowB (s.safe.mono fun h => h.mb k)
    (fun u h => s.source_error hk (source_close s.year s.inside s.close
      (range_lift s.year.ok s.kernel h))) ?_
  have m : hh^(2*ι) ≲[B] T y :=
    (tiny_T s.year .rfl).trans (tinyD.bound.mul_left .rfl)
  exact m.mul_right ((shade_unit ..).mul_left (target_unit ..))

lemma clear_probe (h : Ev (Clear y r q)) :
    Press.aut.size (v-p) ≲[B] d^2 := by
  obtain ⟨i, k, hk, e⟩ := size_at_ev (v-p)
  refine Budget.Bound.trans (.of_ev_eq e) ?_
  exact s.kernel.lift.near lowB (s.safe.mono fun h => h.mb k)
    (fun u g => s.source_clear hk (source_close s.year s.inside s.close
      (range_lift s.year.ok s.kernel g)) h)
    ((tiny_pow s.year.ok .rfl 2).mul_right (target_unit ..))

lemma choose : Ev (Clear y r q) ∨ C ≲[B] d^4 :=
  dichotomy ((s.close.lt s.year).mono le_of_lt) r

lemma masked_probe :
    C * Press.aut.size (v-p) ^ 2 ≲[B] d ^ 4 := by
  rcases s.choose r with g|g
  · ugrow [s.clear_probe r g, weight_unit y r z B]
  · have h : Press.aut.size (v-p) ≲[B] 1 :=
      diff_size (s.probe_size ..) (bit_size ..)
    ugrow [h, g]

lemma once :
    C * Press.aut.size (v-p) ≲[B] d ^ 2 := by
  ugrow [s.masked_probe r, weight_unit y r z B]

variable [PressOK] {k : Hy Track} (hk : Ev (k ∈ Press.aut.tracks))
include hk

local notation "A" => Press.aut.aligned k v
local notation "next[" x "]" => target F y (t+1) k x

lemma update (ht : Ev (cal.Awake t)) :
    ‖A - next[j]‖ ≲[B] Press.aut.size (v-p) ^ 2 :=
  eq_bd (quadratic hk (s.probe_size ..) (bit_size ..)).1 (filter_all _ => by
    rw [Press.aut.deriv_bits ¡hk (valid_tri ¡(s.valid) _ _), sub_zero,
      tri_step ¡(s.valid) ¡ht _ ¡hk])

lemma linear (u : Hy Aut.Vec) :
    C * ‖Press.aut.deriv k v u‖ ≲[B] d^2 * Press.aut.size u := by
  have h : ‖Press.aut.deriv k v u‖ ≲[B] Press.aut.size (v-p) * Press.aut.size u :=
    eq_bd ((quadratic hk (s.probe_size ..) (bit_size ..)).2 u) (filter_all _ => by
      rw [Press.aut.deriv_bits ¡hk (valid_tri ¡(s.valid) _ _), sub_zero])
  ugrow [h, s.once r]

lemma step_err (ht : Ev (cal.Awake t)) :
    C * ‖A - next[j]‖ ≲[B] d^4 :=
  ((Budget.Bound.mul (.rfl : C ≲[B] C) (s.update r hk ht)).trans (s.masked_probe r))

end Sample

end

/-! ## Summing over probes -/

lemma weighted_triangle {a b c : Hy ℂ} {w X : Hy ℝ}
    (h : w * ‖a-b‖ ≲[B] X) (g : w * ‖b-c‖ ≲[B] X) :
    w * ‖a-c‖ ≲[B] X := by
  refine ale (.of_forall ?_) (h.abs.add g.abs)
  intro
  rw [abs_mul, abs_mul, abs_mul, abs_norm, abs_norm, abs_norm, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub ..) (abs_nonneg _)

lemma bool_sum {b : Budget} {X : Hy ℝ} (f : Hy (Bool → ℂ))
    (h : ∀ r : Hy Bool, ‖f r‖ ≲[b] X) :
    ‖∑ r, f r‖ ≲[b] X := by
  simp only [Fintype.sum_bool]
  exact cadd (h true) (h false)

lemma weight_norm [UIdx] (y r z) (u : ℂ) :
    ‖weight y r z * u‖ = weight y r z * ‖u‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_ok ..).1]

lemma estimate_raw [Press] {X : Hy ℝ} (m : Hy ℝ) {y : Hy ℕ} {z : Hy ℝ} {k : Hy Track}
    {K : Hy Kernels} {f : Hy States} {c : Hy ℂ}
    (h : ∀ r : Hy Bool,
      m * weight y r z * ‖Press.aut.aligned k (probe y K f r z) - c‖ ≲[B] X) :
    m * ‖selfRaw y K f k z - c‖ ≲[B] X := by
  let g : Hy (Bool → ℂ) := fun r =>
    weight y r z * (Press.aut.aligned k (probe y K f r z) - c)
  have s (r : Hy Bool) : |m| * ‖g r‖ ≲[B] X :=
    eq_bd (h r).abs (.of_forall (by
      intro
      rw [abs_mul, abs_norm, abs_mul, abs_of_nonneg (weight_ok ..).1, mul_assoc]
      unfold g
      rw [weight_norm]))
  have e : Ev (selfRaw y K f k z - c = ∑ r, g r) :=
    .of_forall (by
      intro
      simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Complex.ofReal_sum]
      rw [show (∑ r, weight y r z) = 1 from probeWeight_sum .., Complex.ofReal_one, one_mul]
      rfl)
  exact ale (filter_all _ => by
    rw [¡e, Fintype.sum_bool, abs_mul, abs_norm, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) (abs_nonneg _))
    ((s true).add (s false))

section

variable [Device] [Press] [Scale] [PressOK]
variable {y : Hy ℕ} {t : Hy ℤ} {F : Hy Frames} {K : Hy Kernels} {f : Hy States}
  {q z : Hy ℝ} {k : Hy Track}

local notation "W" => shade y (t+1) q
local notation "next[" x "]" => target F y (t+1) k x

namespace Sample

variable (s : Sample y F K t f q z) (hk : Ev (k ∈ Press.aut.tracks))
include s hk

lemma raw_size (ht : Ev (cal.Awake t)) : ‖selfRaw y K f k z‖ ≲[level 1300] 1 := by
  refine bool_sum _ fun r => ?_
  let a : Hy ℂ := Press.aut.aligned k (probe y K f r z)
  let b : Hy ℂ := next[jump y r q]
  have h : ‖weight y r z * a - weight y r z * b‖ ≲[B] d^4 := by
    simpa only [← mul_sub, weight_norm, a, b] using s.step_err r hk ht
  have h' : ‖weight y r z * a - weight y r z * b‖ ≲[level 1300] 1 := by
    ugrow [h, tinyD]
  exact eq_bd (cadd h' (omul (norm_weight ..) (target_unit ..)))
    (.of_forall (by intro; rw [sub_add_cancel]))

lemma raw_strong (ht : Ev (cal.Awake t)) (h : Ev (Strong y q)) :
    ‖selfRaw y K f k z - next[q]‖ ≲[B] d^4 := by
  refine eq_bd (estimate_raw 1 (c := next[q]) (K := K) (f := f) (z := z) (k := k) (y := y) ?_)
    (.of_forall (one_mul _).symm)
  intro r
  simp only [one_mul]
  refine weighted_triangle (s.step_err r hk ht) ?_
  rcases s.choose r with g|g
  · exact .of_abs_le (filter_all _ => by
      unfold target tileValue
      rw [(¡g).index ¡h, sub_self, norm_zero, mul_zero, abs_zero]
      exact abs_nonneg _)
  exact g.mul_right (csub (target_unit ..) (target_unit ..))

lemma raw_shade (ht : Ev (cal.Awake t)) :
    W * ‖selfRaw y K f k z - next[q]‖ ≲[B] d * T y := by
  refine estimate_raw W fun r => weighted_triangle (b := next[jump y r q]) ?_ ?_
  · ugrow [s.update r hk ht, s.once r, s.shade_probe r, tinyD]
  · exact eq_bd ((weight_unit ..).mul_left (s.target_discrepancy hk (jump_pitch s.year r q)))
      (.of_forall (by intro; rw [mul_comm _ (weight ..), mul_assoc]))

lemma raw_linear {x : Hy States} {b : Hy ℝ} (hx : Ev (Ball x b)) :
    ‖derivativeRaw y K f x k z‖ ≲[B] d^2 * b :=
  bool_sum _ (fun r => eq_bd ((s.linear r hk _).trans
    (Budget.Bound.mul .rfl (ball_probe s.kernel hx y r z))) (.of_forall (weight_norm ..)))

end Sample

namespace Stage

/-! ## Outside the sample region -/

section
omit [PressOK]

omit [Device] [Press] [Scale] in
lemma blank (a : Aut) {k} (hk : k ∈ a.tracks) :
    a.aligned k 0 = 0 ∧ ∀ v, a.deriv k 0 v = 0 := by
  have e : a.crop (a.bits 0) = a.crop 0 :=
    funext fun _ => funext fun k => a.val_zero k.property
  constructor
  · rw [a.aligned_crop, ← e, ← a.aligned_crop, a.aligned_bits hk a.blank_mem,
      show a.step 0 = 0 from a.step_zero, a.val_zero hk]
  · intro v
    have h := a.deriv_bits hk a.blank_mem v
    rw [Aut.deriv, e] at h
    exact h

variable (s : Stage y F K t f)
include s

lemma far_probe (hq : Ev (3 * grid.radius y < |q-1|)) (hz : Close q z) :
    Ev (∀ r, probe y K f r z = 0) := by
  have h : Ev (∀ r i k, probe y K f r z i k = 0) :=
    ev_forall.mpr fun r => ev_forall.mpr fun i => ev_forall.mpr fun k =>
      spread_vanish fun x hx => filter_all _ => by
        by_contra nz
        exact (¡(source_out s.year hq hz (range_lift s.year.ok s.kernel hx))).not_ge
          ((¡(s.safe)).supp k x nz)
  exact filter_all _ => fun r => funext fun i => funext ((¡h) r i)

variable (hk : Ev (k ∈ Press.aut.tracks))
include hk

lemma far_step (hq : Ev (3 * grid.radius y < |q-1|)) :
    Ev (spread K.r (selfRaw y K f k) q = 0) :=
  spread_vanish fun _ hz => filter_all _ => by
    simp [selfRaw, ¡(s.far_probe hq (range_r s.year.ok s.kernel hz)), (blank _ ¡hk).1]

lemma far_linear (hq : Ev (3 * grid.radius y < |q-1|)) (x : Hy States) :
    Ev (spread K.r (derivativeRaw y K f x k) q = 0) :=
  spread_vanish fun _ hz => filter_all _ => by
    simp [derivativeRaw, ¡(s.far_probe hq (range_r s.year.ok s.kernel hz)), (blank _ ¡hk).2]

end

/-! ## Closing the self estimates -/

variable (s : Stage y F K t f)
include s

omit [PressOK] in
lemma sample (hq : Ev (|q-1| ≤ 3*grid.radius y)) (hz : Ev (K.r (q-z) ≠ 0)) :
    Sample y F K t f q z :=
  ⟨s, hq, range_r s.year.ok s.kernel hz⟩

local notation "step" => spread K.r (selfRaw y K f k) q

lemma step_bounds (ht : Ev (cal.Awake t)) (hk : Ev (k ∈ Press.aut.tracks)) :
    Ev (‖step‖ ≤ giant 1302 ∧
      (Strong y q → ‖step - next[q]‖ ≤ d^3) ∧
      W * ‖step - next[q]‖ ≤ T y) := by
  by_cases hq : Ev (|q-1| ≤ 3*grid.radius y)
  swap
  · have g := (ev_not.mpr hq).mono lt_of_not_ge
    exact filter_all _ => by
      have e : next[q] = 0 := by
        by_contra nz
        rarith [¡g, (¡(s.valid)).band ¡hk nz, grid.radius_pos y]
      rw [¡(s.far_step hk g), e, sub_zero, norm_zero, mul_zero]
      exact ⟨Nat.cast_nonneg _, fun _ => pow_nonneg d_pos.le _, (T_pos _).le⟩
  have mb : Ev (MB (selfRaw y K f k)) :=
    filter_all _ => (¡(admits s.kernel)).raw y (¡(s.safe)).toBall k
  rw [ev_and, ev_and]
  refine ⟨allow (by decide : 1300 < 1302) (s.kernel.r.bound le_rfl
    (fun _ hz => (s.sample hq hz).raw_size hk ht)), ev_imp.mpr fun g => ?_,
    save ?_ (.of_forall (T_pos _).le)⟩
  · refine save ?_ (.of_forall (pow_nonneg d_pos.le _))
    rw [show (fun [UIdx] => d*d^3) = (fun [UIdx] => d^4) from by funext; rarith]
    exact s.kernel.r.near lowB mb (fun _ hz => (s.sample hq hz).raw_strong hk ht g)
      ((tiny_pow s.year.ok .rfl 4).mul_right (target_unit ..))
  · exact s.kernel.r.weighted lowB mb (fun _ hz => (s.sample hq hz).raw_shade hk ht)
      ((tiny_T s.year .rfl).mul_right ((shade_unit ..).mul_left (target_unit ..)))

variable {x : Hy States} {b : Hy ℝ} (hx : Ev (Ball x b))
include hx

lemma linear_track (hk : Ev (k ∈ Press.aut.tracks)) :
    let u : Hy ℂ := spread K.r (derivativeRaw y K f x k) q
    Ev (‖u‖ ≤ b/2 ∧ (u ≠ 0 → |q-1| ≤ 3*grid.radius y)) := by
  intro u
  have hb := hx.mono (fun h => div_nonneg h.nonneg zero_le_two)
  by_cases hq : Ev (|q-1| ≤ 3*grid.radius y)
  · have bd : ‖u‖ ≲[B] d^2 * b :=
      s.kernel.r.bound lowB (fun _ hz => (s.sample hq hz).raw_linear hk hx)
    exact ev_and.mpr ⟨save (by ugrow [bd, tinyD]) hb, filter_all _ => fun _ => ¡hq⟩
  · have e := s.far_linear hk ((ev_not.mpr hq).mono lt_of_not_ge) x
    exact filter_all _ => ⟨by unfold u; rw [¡e, norm_zero]; exact ¡hb,
      fun nz => (nz ¡e).elim⟩

lemma linear : Ev (Output Press.aut (3*grid.radius y) (tangent y K f x) (b/2)) := by
  have track : Ev (∀ k, Measurable (tangent y K f x k) ∧ ∀ q,
      ‖tangent y K f x k q‖ ≤ b/2 ∧
      (tangent y K f x k q ≠ 0 → |q-1| ≤ 3*grid.radius y)) := by
    refine ev_forall.mpr fun k => ?_
    by_cases hk : Ev (k ∈ Press.aut.tracks)
    · have h : Ev (∀ q, ‖spread K.r (derivativeRaw y K f x k) q‖ ≤ b/2 ∧
          (spread K.r (derivativeRaw y K f x k) q ≠ 0 → |q-1| ≤ 3*grid.radius y)) :=
        ev_forall.mpr fun _ => s.linear_track hx hk
      exact filter_all _ => by
        have g := ¡(admits s.kernel)
        have f' := (¡(s.safe)).toBall
        rw [g.tangent_eq y f' ¡hx ¡hk]
        exact ⟨((g.deriv y f' ¡hx k).spread g.mr g.ir).meas, ¡h⟩
    · exact filter_all _ => by
        rw [tangent_out _ _ _ ¡(ev_not.mpr hk)]
        exact ⟨measurable_const, fun q => ⟨norm_zero.trans_le (div_nonneg (¡hx).nonneg zero_le_two),
          fun nz => (nz rfl).elim⟩⟩
  exact filter_all _ => {
    meas k := ((¡track) k).1
    bound k q := (((¡track) k).2 q).1
    supp k q := (((¡track) k).2 q).2
    out hk := tangent_out _ _ _ hk x
  }

/-! ## Taylor remainder -/

variable (hb : Ev (b ≤ 1))
include hb

lemma point_taylor (hk : Ev (k ∈ Press.aut.tracks)) (z : Hy ℝ) (r : Hy Bool) :
    ‖Press.aut.aligned k (probe y K (f+x) r z) -
      Press.aut.aligned k (probe y K f r z) -
      Press.aut.deriv k (probe y K f r z) (probe y K x r z)‖ ≲[B] b^2 := by
  have b₁ : b ≲[B] 1 := .of_le (hx.mono fun h => h.nonneg) hb
  have e : Ev (probe y K (f+x) r z - probe y K f r z = probe y K x r z) :=
    filter_all _ => sub_eq_iff_eq_add'.mpr
      ((¡(admits s.kernel)).probe_add y (¡(s.safe)).toBall ¡hx r z)
  have plus : Press.aut.size (probe y K (f+x) r z) ≲[B] 1 :=
    (ball_probe s.kernel (filter_all _ => (¡(s.safe)).toBall.add ¡hx) y r z).trans
      (((std_giant (by decide)).map (↑)).level_bound.add b₁)
  refine eq_bd ((quadratic hk plus (s.probe_size r z)).1.trans ?_)
    (filter_all _ => by rw [¡e])
  exact eq_bd ((ball_probe s.kernel hx y r z).pow 2) (filter_all _ => by rw [¡e])

lemma raw_taylor (hk : Ev (k ∈ Press.aut.tracks)) (z : Hy ℝ) :
    ‖(selfRaw y K (f+x) k - selfRaw y K f k - derivativeRaw y K f x k) z‖ ≲[B] b^2 := by
  simp only [Pi.sub_apply, selfRaw, derivativeRaw, ← Finset.sum_sub_distrib, ← mul_sub]
  exact bool_sum _ fun r => cmul_left (norm_weight ..) (s.point_taylor hx hb hk z r)

lemma taylor (k : Hy Track) (q : Hy ℝ) :
    Ev (‖selfRule y K (f+x) k q - selfRule y K f k q - tangent y K f x k q‖ ≤
      giant 1304 * b^2) := by
  refine spend (by decide : 1303 < 1304) ?_ (.of_forall (sq_nonneg _))
  by_cases hk : Ev (k ∈ Press.aut.tracks)
  · exact eq_bd (s.kernel.r.bound lowB (q := q) (fun z _ => s.raw_taylor hx hb hk z))
      (filter_all _ => congrArg _ (congrFun
        ((¡(admits s.kernel)).remainder y (¡(s.safe)).toBall ¡hx ¡hk) q))
  · exact .of_abs_le (filter_all _ => by
      have h := ¡(ev_not.mpr hk)
      rw [selfRule, ite_eq_right h, selfRule, ite_eq_right h, tangent_out _ _ _ h,
        sub_self, Pi.zero_apply, sub_zero, norm_zero, abs_zero]
      exact abs_nonneg _)

end Stage

end

/-! ## Support clipping -/

section
variable [UIdx]

def clip (y : ℕ) (u : States) : States :=
  fun k q => if |q-1| ≤ 2 * grid.radius y then u k q else 0

lemma clip_norm (y) (u) (k q) : ‖clip y u k q‖ ≤ ‖u k q‖ := by
  unfold clip; split
  · exact le_rfl
  · exact norm_zero.trans_le (norm_nonneg _)

lemma clip_output [Press] {y u b} (h : Ball u b)
    (out : ∀ k, k ∉ Press.aut.tracks → u k = 0) :
    Output Press.aut (2 * grid.radius y) (clip y u) b where
  meas k := Measurable.ite
    (measurableSet_le (measurable_id'.sub_const 1).norm measurable_const)
    (h.meas k) measurable_const
  bound k q := (clip_norm ..).trans (h.bound ..)
  out hk := by funext q; simp [clip, out _ hk]
  supp k q h := by contrapose! h; exact ite_eq_right (not_le.mpr h)

lemma clip_error {y : ℕ} {u : States} {k q} (v : ℂ)
    (h : v ≠ 0 → |q-1| ≤ grid.radius y) :
    ‖clip y u k q - v‖ ≤ ‖u k q - v‖ := by
  unfold clip; split
  · exact le_rfl
  · next hn =>
      have e : v = 0 := by by_contra g; rarith [hn, h g, grid.radius_pos y]
      rw [e, sub_zero, norm_zero]
      exact norm_nonneg _

lemma clip_residual [Device] {y : ℕ} (u : States) (k q) {t} {v : ℂ}
    (h : v ≠ 0 → |q-1| ≤ grid.radius y)
    (g : shade y t q * ‖u k q - v‖ ≤ T y) :
    ‖clip y u k q - u k q‖ ≤ T y := by
  unfold clip; split
  · rw [sub_self, norm_zero]
    exact (T_pos _).le
  · next hn =>
      have e : v = 0 := by by_contra f; rarith [hn, h f, grid.radius_pos y]
      rw [e, sub_zero] at g
      rw [zero_sub, norm_neg]
      exact (le_mul_of_one_le_left (norm_nonneg _) (shade_ext (le_of_not_ge hn) t)).trans g

end

lemma Stage.preserve [Device] [Press] [PressOK] [Scale] {y : Hy ℕ} {t : Hy ℤ} {F : Hy Frames}
    {K : Hy Kernels} {f : Hy States} (s : Stage y F K t f) (ht : Ev (cal.Awake t)) :
    Ev (Safe F y (t+1) (clip y (selfRule y K f)) ∧
      ∀ k q, ‖clip y (selfRule y K f) k q - selfRule y K f k q‖ ≤ T y) := by
  let u : Hy States := selfRule y K f
  have p : Ev (∀ k, k ∈ Press.aut.tracks → ∀ q,
      ‖u k q‖ ≤ giant 1302 ∧
      (Strong y q → ‖u k q - target F y (t+1) k q‖ ≤ d^3) ∧
      shade y (t+1) q * ‖u k q - target F y (t+1) k q‖ ≤ T y) :=
    ev_forall.mpr fun k => ev_imp.mpr fun hk => ev_forall.mpr fun q => filter_all _ => by
      unfold u selfRule; rw [ite_eq_left ¡hk]
      exact ¡(s.step_bounds ht hk (q := q))
  have ge : Ev (↑(giant 1302) ≤ (giant 1303 : ℝ)) := by upar
  exact filter_all _ => by
    have out k (hk : k ∉ Press.aut.tracks) : u k = 0 := ite_eq_right hk
    have hu : Ball u (giant 1302) := by
      constructor
      · intro k; unfold u selfRule; split
        · have g := ¡(admits s.kernel)
          exact ((g.raw y (¡(s.safe)).toBall k).spread g.mr g.ir).meas
        · exact measurable_const
      · intro k q
        by_cases hk : k ∈ Press.aut.tracks
        · exact ((¡p) k hk q).1
        · rw [out k hk]
          exact norm_zero.trans_le (Nat.cast_nonneg _)
    have co := clip_output (y := y) hu out
    have strong k (hk : k ∈ Press.aut.tracks) q (g : Strong y q) :
        ‖clip y u k q - target F y (t+1) k q‖ ≤ d^3 :=
      (clip_error _ ((¡(s.valid)).band hk)).trans (((¡p) k hk q).2.1 g)
    constructor
    · refine {
        toOutput := co.mono ¡ge
        landing e := ((¡ht).succ.2 e).elim
        improved _ := co.bound
        strong _ := strong
        weak := ?_
        error := ?_
      }
      · intro k hk q m
        have dm : d ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (giant_pos _))
        exact (strong k hk q (m.weaken
          (mul_le_mul_of_nonneg_right ¡θ_small (grid.spacing_pos _).le))).trans
          (pow_le_pow_of_le_one d_pos.le dm (by decide))
      · intro k hk q
        exact (mul_le_mul_of_nonneg_left (clip_error _ ((¡(s.valid)).band hk))
          (shade_nonneg ..)).trans ((¡p) k hk q).2.2
    · intro k q
      by_cases hk : k ∈ Press.aut.tracks
      · exact clip_residual u k q ((¡(s.valid)).band hk) ((¡p) k hk q).2.2
      · change ‖clip y u k q - u k q‖ ≤ _
        rw [co.out hk, out k hk, sub_self, norm_zero]
        exact (T_pos _).le

/-! ## Internal estimates and contraction on the invariant -/

section
variable [UIdx] [Device] [Press]

def Certified (F : Frames) (y : ℕ) (K : Kernels) : Prop :=
  ∀ t f, Safe F y t f →
    (∀ x b, Ball x b →
      Output Press.aut (3*grid.radius y) (tangent y K f x) (b/2) ∧
      (b ≤ 1 → ∀ k q,
        ‖selfRule y K (f+x) k q - selfRule y K f k q -
          tangent y K f x k q‖ ≤ giant 1304 * b^2)) ∧
    (cal.Awake t →
      Safe F y (t+1) (clip y (selfRule y K f)) ∧
      ∀ k q, ‖clip y (selfRule y K f) k q - selfRule y K f k q‖ ≤ T y)

end

lemma certified [Device] [Press] [PressOK] [Scale] {F : Hy Frames} {K : Hy Kernels}
    {y : Hy ℕ} (hy : AliveYear y) (hK : KernelOK K) (hv : Ev (Valid F y)) :
    Ev (Certified F y K) :=
  ev_forall.mpr fun t => ev_forall.mpr fun f => ev_imp.mpr fun hf =>
    let s : Stage y F K t f := ⟨hy, hv, hK, hf⟩
    ev_and.mpr ⟨ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hx => ev_and.mpr
        ⟨s.linear hx, ev_imp.mpr fun hb =>
          ev_forall.mpr fun k => ev_forall.mpr fun q => s.taylor hx hb k q⟩,
        ev_imp.mpr s.preserve⟩

def mid (f g : States) : States := fun k q => (f k q + g k q) / 2

lemma mid_bound {z w : ℂ} {b : ℝ} (hz : ‖z‖ ≤ b) (hw : ‖w‖ ≤ b) :
    ‖(z+w)/2‖ ≤ b := by
  rw [norm_div, Complex.norm_ofNat, div_le_iff₀ zero_lt_two, mul_two]
  exact norm_add_le_of_le hz hw

lemma mid_near {z w c : ℂ} {b : ℝ} (hz : ‖z-c‖ ≤ b) (hw : ‖w-c‖ ≤ b) :
    ‖(z+w)/2 - c‖ ≤ b := by
  rw [show (z+w)/2 - c = ((z-c)+(w-c))/2 by ring]
  exact mid_bound hz hw

lemma mid_weighted {z w c : ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (hz : a * ‖z-c‖ ≤ b) (hw : a * ‖w-c‖ ≤ b) :
    a * ‖(z+w)/2 - c‖ ≤ b :=
  (le_total ‖z-c‖ ‖w-c‖).elim
    (fun h => (mul_le_mul_of_nonneg_left (mid_near h le_rfl) ha).trans hw)
    (fun h => (mul_le_mul_of_nonneg_left (mid_near le_rfl h) ha).trans hz)

lemma split_half {z w : ℂ} {b : ℝ} (h : ‖z-w‖ ≤ b) :
    ‖z-(z+w)/2‖ ≤ b/2 ∧ ‖(z+w)/2-w‖ ≤ b/2 := by
  rw [show z-(z+w)/2 = (z-w)/2 by ring, show (z+w)/2-w = (z-w)/2 by ring,
    and_self, norm_div, Complex.norm_ofNat]
  gcongr

section
variable [UIdx] [Device] [Press] {F : Frames} {y : ℕ} {K : Kernels}
variable {t : ℤ} {f g : States} {b : ℝ}

lemma safe_mid (hf : Safe F y t f) (hg : Safe F y t g) :
    Safe F y t (mid f g) where
  meas k := ((hf.meas k).add (hg.meas k)).div_const _
  bound k q := mid_bound (hf.bound k q) (hg.bound k q)
  out hk := by funext q; simp [mid, hf.out hk, hg.out hk]
  supp k q := by
    intro ne
    by_contra hq
    apply ne
    simp [mid, not_not.mp (mt (hf.supp k q) hq), not_not.mp (mt (hg.supp k q) hq)]
  landing e k hb := by
    funext q; simp [mid, hf.landing e k hb, hg.landing e k hb]
  improved e k q := mid_bound (hf.improved e k q) (hg.improved e k q)
  weak hk q h := mid_near (hf.weak hk q h) (hg.weak hk q h)
  strong e k hk q h := mid_near (hf.strong e k hk q h) (hg.strong e k hk q h)
  error hk q := mid_weighted (shade_nonneg ..) (hf.error hk q) (hg.error hk q)

/-- The pointwise step is Lipschitz on the invariant: subdivide
until the quadratic remainder is dominated by the linear bound. -/
lemma Certified.lip (h : Certified F y K) (hf : Safe F y t f) (hg : Safe F y t g)
    (hb : ∀ k q, ‖f k q - g k q‖ ≤ b) (k q) :
    ‖selfRule y K f k q - selfRule y K g k q‖ ≤ 3/4 * b := by
  let c : ℝ := giant 1304
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4*c*b) one_lt_two
  induction n generalizing f g b with
  | zero =>
    rw [pow_zero] at hn
    have hx : Ball (f-g) b := ⟨fun i => (hf.meas i).sub (hg.meas i), hb⟩
    have hc : 1 ≤ c := Nat.one_le_cast.mpr (giant_pos _)
    have hb1 : b ≤ 1 :=
      (le_mul_of_one_le_left hx.nonneg (show 1 ≤ 4*c by linarith only [hc])).trans hn.le
    obtain ⟨lin, quad⟩ := (h _ _ hg).1 _ _ hx
    have rem := quad hb1 k q
    rw [add_sub_cancel] at rem
    have he := norm_add_le_of_le rem (lin.bound k q)
    rw [sub_add_cancel] at he
    apply he.trans
    change c * b^2 + b/2 ≤ _
    linarith only [mul_le_mul_of_nonneg_right hn.le hx.nonneg]
  | succ n ih =>
    rw [pow_succ] at hn
    have hh : 4*c*(b/2) < 2^n := by linarith only [hn]
    have hm := safe_mid hf hg
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add
      (ih hf hm (fun i r => (split_half (hb i r)).1) hh)
      (ih hm hg (fun i r => (split_half (hb i r)).2) hh)).trans_eq (by ring))

end

/-! ## Construction of reference runs -/

section
variable [UIdx] [Device] [Press]

/- Enforce the invariant even if crossing from uncontrolled years. -/

open Classical in
def check (F : Frames) (y : ℕ) (t : ℤ) (x : States) : States :=
  if Safe F y t x then x
  else if h : Valid F y then (h.exists_safe t).choose else x

lemma check_eq {F y t x} (h : Safe F y t x) : check F y t x = x := ite_eq_left h

lemma check_safe {F y} (h : Valid F y) (t x) : Safe F y t (check F y t x) := by
  unfold check; split
  · assumption
  exact (h.exists_safe t).choose_spec

variable (K : ℕ → Kernels) (F : Frames)

/-- Finite depth solve within a year. Only the iteration cap and
(apart from the unused ticks) the landing use the seed value `x`. -/
def sweep (y : ℕ) (x : States) : ℕ → YearRun
  | 0 => fun t => check F y t x
  | n+1 => fun t =>
    if cal.Awake (t-1) then clip y (selfRule y (K y) (sweep y x n (t-1)))
    else check F y t x

lemma sweep_step {t} (ht : cal.Awake (t-1)) (y x n) :
    sweep K F y x (n+1) t = clip y (selfRule y (K y) (sweep K F y x n (t-1))) :=
  ite_eq_left ht

lemma sweep_base {t} (ht : ¬ cal.Awake (t-1)) (y x n) :
    sweep K F y x n t = check F y t x := by
  cases n
  · rfl
  · exact ite_eq_right ht

def cap (n : ℕ) : ℝ := (3/4)^n * (2 * giant 1303)

omit [Press] in
lemma depth_exists (y) : ∃ n, cap n ≤ T y := by
  have pos : 0 < 2 * (giant 1303 : ℝ) :=
    mul_pos zero_lt_two (Nat.cast_pos.mpr (giant_pos _))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (T_pos y) pos)
    (show (3:ℝ)/4 < 1 by norm_num)
  exact ⟨n, (le_div_iff₀ pos).mp hn.le⟩

def depth (y : ℕ) : ℕ := (depth_exists y).choose

def seed : ℕ → States
  | 0 => 0
  | y+1 => sendRule y (K y) (K (y+1)) (sweep K F y (seed y) (depth y) (cal.sendTick y))

public def orbit (y : ℕ) : YearRun := sweep K F y (seed K F y) (depth y)

variable {K F} {y : ℕ} (hv : Valid F y) (hc : Certified F y (K y))

lemma orbit_land (hr : cal.stop = none) (h : Safe F y 0 (seed K F y)) :
    orbit K F y 0 = seed K F y :=
  (sweep_base K F (fun g => (cal.awake_pred.mp g).2 ⟨hr, rfl⟩) ..).trans (check_eq h)

include hv hc

lemma sweep_safe (x n t) : Safe F y t (sweep K F y x n t) := by
  induction n generalizing t with
  | zero => exact check_safe hv t x
  | succ n ih =>
    simp only [sweep]
    split
    · next ht =>
        simpa only [sub_add_cancel] using ((hc _ _ (ih (t-1))).2 ht).1
    · exact check_safe hv t x

lemma sweep_change (x n t k q) :
    ‖sweep K F y x n t k q - sweep K F y x (n+1) t k q‖ ≤ cap n := by
  have safe := sweep_safe hv hc x
  induction n generalizing t k q with
  | zero =>
    rw [cap, pow_zero, one_mul, two_mul]
    exact norm_sub_le_of_le ((safe ..).bound k q) ((safe ..).bound k q)
  | succ n ih =>
    have hn : 0 ≤ cap (n+1) := by unfold cap; positivity
    by_cases ht : cal.Awake (t-1)
    · rw [sweep_step K F ht, sweep_step K F ht]
      unfold clip; split
      · rw [cap, pow_succ', mul_assoc]
        exact hc.lip (safe ..) (safe ..) (ih (t-1)) k q
      · rw [sub_self, norm_zero]; exact hn
    · rw [sweep_base K F ht, sweep_base K F ht, sub_self, norm_zero]; exact hn

lemma orbit_safe (t) : Safe F y t (orbit K F y t) := sweep_safe hv hc ..

lemma orbit_step {t} (ht : cal.Awake t) (k q) :
    ‖orbit K F y (t+1) k q - selfRule y (K y) (orbit K F y t) k q‖ ≤ T y := by
  by_cases hq : |q-1| ≤ 2 * grid.radius y
  · have h := sweep_change hv hc (seed K F y) (depth y) (t+1) k q
    rw [sweep_step K F (by simpa), add_sub_cancel_right, clip, ite_eq_left hq] at h
    exact h.trans (depth_exists y).choose_spec
  · have he : orbit K F y (t+1) k q = 0 :=
      not_not.mp (mt ((orbit_safe hv hc (t+1)).supp k q) hq)
    have h := ((hc _ _ (orbit_safe hv hc t)).2 ht).2 k q
    rw [clip, ite_eq_right hq] at h
    rwa [he]

end

@[instance_reducible, expose] public def construct [Device] [Press] : Reference where
  run := orbit
  diff := fun K F y t => tangent y (K y) (orbit K F y t)

lemma halted [UIdx] [Device] [Press] {F y t f} (hv : Valid F y) (h : Safe F y t f)
    (hr : cal.stop = none)
    (ht : cal.offTick y (grid.count y) + grid.count y ≤ t) (k q) :
    ‖f k q‖ ≤ T y := by
  by_cases hk : k ∈ Press.aut.tracks
  · have z : target F y t k q = 0 :=
      Classical.byContradiction fun nz => (hv.time hk nz hr).not_ge (by omega)
    have e := h.error hk q
    rw [z, sub_zero] at e
    have l : 1 ≤ shade y t q := (dusk_max hr ht).symm.trans_le (dusk_le_shade ..)
    exact (le_mul_of_one_le_left (norm_nonneg _) l).trans e
  · rw [h.out hk, Pi.zero_apply, norm_zero]
    exact (T_pos _).le

public theorem construct_ok [Device] [DeviceOK] [Press] [PressOK] :
    @ReferenceOK _ _ construct := by
  let : Reference := construct
  constructor
  intro _ K F y hy hK hL hv hw
  have hc := certified hy hK hv
  have s : Stage y F (K y) (cal.sendTick y) (run K F y (cal.sendTick y)) :=
    ⟨hy, hv, hK, filter_all _ => orbit_safe ¡hv ¡hc _⟩
  have sent : Ev (cal.stop = none → run K F (y+1) 0 =
      sendRule y (K y) (K (y+1)) (run K F y (cal.sendTick y))) :=
    ev_imp.mpr fun hr => filter_all _ => orbit_land ¡hr ¡(s.landing hr hw hL)
  exact filter_all _ =>
    let safe := orbit_safe ¡hv ¡hc
    { output t := (safe t).toOutput
      land hr hb := (safe 0).landing ⟨hr, rfl⟩ _ hb
      halt := halted ¡hv (safe _)
      stamp t _ hk q := (mul_le_mul_of_nonneg_right (stamp_le_shade ..) (norm_nonneg _)).trans
        ((safe t).error hk q)
      step := orbit_step ¡hv ¡hc
      send := ¡sent
      contracts := {
        out hk _ x := tangent_out _ _ _ hk x
        bound t _ _ hx := (((¡hc) _ _ (safe t)).1 _ _ hx).1
      }
      taylor t _ _ hx := (((¡hc) _ _ (safe t)).1 _ _ hx).2 }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Code.Reference.construct SmoothBranching.Code.Reference.construct_ok

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Reference
