module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ToneCusp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.LatticeFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemToneWhisk
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemBudOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncSingle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD

/-!
# Two inputs to the ordinary cell

Reflecting proof (ADS §hcell). In this file:
* `Cusp` : we pull the polar profile of the common field back
  to a candidate body frame and study its restriction to the equator.
* `WhiskLaw` : torque and its variation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

public section
noncomputable section

section
namespace Tone
open ZoomCalc Ultra WGeo

namespace Polar

variable [Request] [Design] [Block] [Book] [Loom] [Prime]

theorem rim [RimTheory] : Rim F := Classical.epsilon_spec RimTheory.spec

variable [RimTheory]

-- Uniform parameters throughout this provider's internal lemmas.

set_option linter.unusedSectionVars false

/-! ### Holomorphy inherited at the conormal scale -/

@[expose] def h (z : K) : K := |z| + plume

@[expose] def D (i : ℕ) (z : K) : K := iterZ i F z 1

variable [ArcTheory] {z : K} {r : ℝ}

theorem h_pos (z : K) : 0 < h z :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) plume_pos

theorem le_h (z : K) : |z| ≤ h z :=
  le_add_of_nonneg_right plume_pos.le

theorem low_h (z : K) : Low (1-a₀) (h z) :=
  plume_price.low.of_abs_le (by
    rw [abs_of_pos plume_pos, abs_of_pos (h_pos z)]
    exact le_add_of_nonneg_left (abs_nonneg _))

theorem hol (hz : |z| ≤ 1) (hr : Low r (h z)) : Hol F (disc r z) := by
  intro x a d
  have a' : Arc (fun t => (x t - z) / h z) := by
    simp only [div_eq_mul_inv]
    exact (a.sub (.const _)).mul (.const _)
  apply Arc.congr ((rim.arc hz).comp a' (fun _ ht => mem_delta.mpr (by
    simpa only [sub_self] using (mem_disc.mp (d ht)).div hr)))
  intro t _
  change F (z + h z * _) = _
  rw [mul_div_cancel₀ _ hr.ne_zero, add_sub_cancel]

theorem holD (hz : |z| ≤ 1) (hr : Low r (h z)) (i : ℕ) : Hol (D i) (disc r z) := by
  induction i with
  | zero => exact hol hz hr
  | succ i ih => exact ih.hol_difZ_const (.disc ..) 1

theorem localD (hz : |z| ≤ 1) (i) : HolAt (D i) z :=
  ⟨_, holD hz (low_h z) i⟩

theorem chainD {f : K → K} {t v a} (hz : |f t| ≤ 1)
    (d : HasDifZ f t v a) (i : ℕ) :
    HasDifZ (fun t => D i (f t)) t v (D (i+1) (f t) * a) := by
  have h := localD hz i
  have d' := d.comp h
  rwa [h.difZ_eq_smul, smul_eq_mul, mul_comm] at d'

theorem chain {f : K → K} {t v a} (hz : |f t| ≤ 1) (d : HasDifZ f t v a) :
    HasDifZ (fun t => F (f t)) t v (D 1 (f t) * a) :=
  chainD hz d 0

theorem p_pos : 0 < p₀ :=
  one_div_pos.mpr (Nat.cast_pos.mpr (c_pos (by decide)))

theorem a₀_pos : 0 < a₀ :=
  one_div_pos.mpr (Nat.cast_pos.mpr (c_pos (by decide)))

theorem tick_nonneg : 0 ≤ 1-a₀ :=
  by
    have hn := c_pos (q := 20) (by decide)
    exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hn)).mpr
      (Nat.one_le_cast.mpr hn))

variable [TransferTheory] [FilterTheory]

theorem liftsD (i) : LiftsOn (D i) (Set.Icc (-1) 1) := by
  refine LiftsOn.iterZ_family (f := fun _ => F) (r := 4)
    ?_ (fun z hz => hol (abs_le.mpr hz) ((low_h z).mono ?_)) .id (.const (1 : Fin i → K))
  · refine rim.lifts.comp (LiftsOn.id.snd) ?_
    rintro ⟨z,y⟩ ⟨⟨lo,hi⟩,hy⟩
    obtain ⟨lo',hi'⟩ := abs_le.mp (mem_disc.mp hy).abs_lt_mon.le
    exact ⟨by linarith, by linarith⟩
  · linarith [a₀_pos]

theorem lifts : LiftsOn F (Set.Icc (-1) 1) := liftsD 0

@[expose] def M : K := K.real (10000*p₀)

theorem M_pos : 0 < M :=
  (map_zero _).symm.trans_lt (K.real_strictMono (mul_pos (by norm_num) p_pos))

variable [IntegrationTheory]

theorem sub_le {x y : K} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |F y - F x| ≤ M * |y - x| := by
  wlog le : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm y]
    exact this hy hx (le_of_not_ge le)
  rcases le.eq_or_lt with rfl|lt
  · simp
  have sub := Set.Icc_subset_Icc (abs_le.mp hx).1 (abs_le.mp hy).2
  obtain ⟨z, hz, eq⟩ := IntegrationTheory.mean_valueZ (f' := D 1) lt (lifts.mono sub)
    (fun z hz => (localD (abs_le.mpr (sub (Set.Ioo_subset_Icc_self hz))) 0).hasDifZ 1)
  rw [eq, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (rim.slope (abs_le.mpr (sub (Set.Ioo_subset_Icc_self hz)))) (abs_nonneg _)

/-! ### Fog control -/

variable [GenericTheory] {f : K → K} {n : ℕ}

private theorem drift (a : Fog haze n (h (f 0)) f) {t} (ht : t ∈ delta)
    (p : Price r (h (f 0))) : High r (f t - f 0) :=
  a.arc.high_sub (fun _ => a.price p) ht zero_mem_delta

theorem arcD (hz : |f 0| ≤ 1) (a : Fog haze n (h (f 0)) f) (i : ℕ) :
    Arc (fun t => D i (f t)) := by
  obtain ⟨_,r⟩ := exists_exact (h_pos (f 0)).ne'
  exact (holD hz r.low i).arc a.arc (fun _ ht => mem_disc.mpr (drift a ht r.price))

theorem h_same (a : Fog haze n (h (f 0)) f) {t} (ht : t ∈ delta) :
    h (f t) ≐ₖ[haze] h (f 0) := by
  obtain ⟨_,r⟩ := exists_exact (h_pos (f 0)).ne'
  have le : |h (f t) - h (f 0)| ≤ |f t - f 0| := by
    rw [h, h, add_sub_add_right_eq_sub]
    exact abs_abs_sub_abs_le_abs_sub _ _
  have k := (high_iff_kstrict.mp ((drift a ht r.price).of_abs_le le)).trans_bound
    (exactPrice_iff_ksame.mp r).2
  simpa only [add_sub_cancel] using (k.mono haze_le_thin).add_same

private theorem pointD (hs : ∀ t ∈ delta, |f t| ≤ 1) (a : Fog haze n (h (f 0)) f)
    {t} (ht : t ∈ delta) {i : ℕ} (hi : i ≤ 3) :
    D (i+1) (f t) ≲ₖ[haze] (h (f 0))⁻¹ ^ i := by
  have old : h (f t)^i * D (i+1) (f t) ≲ₖ[haze] 1 := rim.conormal (hs t ht) _ hi
  have cmp := ((h_same a ht).2.inv_rev (h_pos _).ne').pow i
  have goal := cmp.mul_right old
  rwa [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (h_pos _).ne'), one_mul] at goal

theorem fogD (hs : ∀ t ∈ delta, |f t| ≤ 1) (a : Fog haze n (h (f 0)) f)
    (i : ℕ) (hi : i + n ≤ 3) :
    Fog haze n ((h (f 0))⁻¹ ^ i) (fun t => D (i+1) (f t)) := by
  have hz := hs 0 zero_mem_delta
  induction n generalizing i with
  | zero =>
    refine fog_scalar_iff.mpr ⟨arcD hz a _, fun _ ht => pointD hs a ht hi, fun j hj => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj, coeffZ_zero]
    exact pointD hs a zero_mem_delta hi
  | succ n ih =>
    apply Fog.of_deriv (arcD hz a _)
    · rw [Cart.size_k]
      exact (pointD hs a zero_mem_delta (by omega)).abs
    have b := (ih (a.down (Nat.le_succ _)) (i+1) (by omega)).mul a.deriv
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ (h_pos _).ne', mul_one] at b
    exact b.congr fun t ht => (chainD (hs t ht) (a.arc.hasDifZ ht _) _).difZ.symm

theorem fogD1 (hs : ∀ t ∈ delta, |f t| ≤ 1) (a : Fog haze n (h (f 0)) f) (hn : n ≤ 3) :
    Fog haze n 1 (fun t => D 1 (f t)) := by
  simpa only [pow_zero] using fogD hs a 0 (by simpa only [zero_add] using hn)

theorem fogF (hs : ∀ t ∈ delta, |f t| ≤ 1) (a : Fog haze 3 (h (f 0)) f) :
    Fog haze 3 (h (f 0)) (fun t => F (f t) - F 0) := by
  have hz := hs 0 zero_mem_delta
  apply Fog.of_deriv ((arcD hz a 0).sub (.const _))
  · rw [Cart.size_k]
    have le := sub_le (x := 0) (by simp) hz
    rw [sub_zero] at le
    exact (KBound.of_le (abs_nonneg _) le).trans ((KBound.real _).mul_left a.zero_val.abs)
  · refine (((fogD1 hs a le_rfl).down (Nat.le_succ 2)).mul_left a.deriv).congr ?_
    intro t ht
    simpa only [sub_zero] using
      ((chainD (hs t ht) (a.arc.hasDifZ ht 1) 0).sub (.const (F 0))).difZ.symm

/-! ### Equatorial restriction -/

variable [ElemTheory] {s : K}

@[expose] def Z (s x : K) := s * x.cos
@[expose] def Y (s x : K) := s * -x.sin

theorem absZ (s x : K) : |Z s x| ≤ |s| := by
  rw [Z, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (K.abs_cos_le_one _)

theorem absY (s x : K) : |Y s x| ≤ |s| := by
  rw [Y, abs_mul, abs_neg]
  exact mul_le_of_le_one_right (abs_nonneg _) (K.abs_sin_le_one _)

theorem unitZ (hs : |s| ≤ 1) (x) : |Z s x| ≤ 1 := (absZ s x).trans hs

theorem valE (hs : |s| ≤ 1) (x) : |E s x| ≤ M := rim.value (unitZ hs x)

theorem difZpath (s x) : HasDifZ (Z s) x 1 (Y s x) :=
  HasDifZ.const_smul (by
    simpa only [mul_one] using (HasDifZ.id (x := x) (v := 1)).cos) s

theorem difY (s x) : HasDifZ (Y s) x 1 (-Z s x) := by
  rw [Z, ← mul_neg]
  exact HasDifZ.const_smul (HasDifZ.neg (by
    simpa only [mul_one] using (HasDifZ.id (x := x) (v := 1)).sin)) s

theorem difE (hs : |s| ≤ 1) (x) :
    difZ (E s) x 1 = D 1 (Z s x) * Y s x :=
  (chain (unitZ hs x) (difZpath s x)).difZ

theorem slopeE (hs : |s| ≤ 1) (x) : |difZ (E s) x 1| ≤ M * |s| := by
  rw [difE hs x, abs_mul]
  exact mul_le_mul (rim.slope (unitZ hs x)) (absY _ _) (abs_nonneg _) M_pos.le

theorem perZ (s) : PeriodicAngle (Z s) :=
  (PeriodicAngle.const s).mul .cos

theorem perY (s) : PeriodicAngle (Y s) :=
  (PeriodicAngle.const s).mul (PeriodicAngle.sin.neg)

theorem liftsZ (s) : Lifts (Z s) :=
  (LiftsOn.const s).mul LiftsOn.id.cos

theorem liftsY (s) : Lifts (Y s) :=
  (LiftsOn.const s).mul LiftsOn.id.sin.neg

theorem ribbonE (hs : |s| ≤ 1) : Ribbon (1-a₀) (E s) where
  periodic := (perZ s).post F
  lifts := lifts.comp (liftsZ s) fun _ _ => abs_le.mp (unitZ hs _)
  hol x := by
    intro f a d
    have hd t (ht : t ∈ delta) := mem_disc.mp (d ht)
    have cos := a.cos (fun t ht =>
      ((hd t ht).sub_trans (hd 0 zero_mem_delta).sub_symm).price.mono tick_nonneg)
    refine (hol (unitZ hs x) (low_h _)).arc ((Arc.const s).mul cos) ?_
    intro t ht
    rw [mem_disc, Z, ← mul_sub]
    apply (hd t ht).of_abs_le
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (K.abs_cos_sub_cos_le ..)

theorem fogZ (a : Fog haze n (h (f 0)) f) (x : K) :
    Fog haze n (h (Z (f 0) x)) (fun t => Z (f t) x) := by
  refine (a.mul (Fog.constK (KBound.rfl (x := x.cos)))).mono (.of_abs_le ?_)
  rw [abs_mul, abs_of_pos (h_pos _), abs_of_pos (h_pos _), h, h, Z, abs_mul, add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right plume_pos.le (K.abs_cos_le_one _))

theorem fogE (hs : ∀ t ∈ delta, |f t| ≤ 1) (a : Fog haze 3 (h (f 0)) f) (x : K) :
    Fog haze 3 (h (f 0)) (fun t => E (f t) x - F 0) :=
  (fogF (fun t ht => unitZ (hs t ht) x) (fogZ a x)).mono
    (.of_le (h_pos _).le (add_le_add (absZ _ _) le_rfl))

theorem fogSlope (hs : ∀ t ∈ delta, |f t| ≤ 1) (a : Fog haze 3 (h (f 0)) f) (x : K) :
    Fog haze 3 (h (f 0)) (fun t => difZ (E (f t)) x 1) := by
  have b : -x.sin ≲ₖ[haze] 1 := .of_abs_le (by rw [abs_neg, abs_one]; exact K.abs_sin_le_one _)
  exact ((fogD1 (fun t ht => unitZ (hs t ht) x) (fogZ a x) le_rfl).mul_left
    (a.mul_right (Fog.constK b))).congr (fun t ht => (difE (hs t ht) x).symm)

/-! ### Variation via a one-dimensional primitive

We owe an integral of `|D 2|` with two powers of velocity. Integrate one power
and pay variation times acceleration. No monotonicity partition or assumptions
of convexity on the cusp are needed.
-/

private theorem chain_scalar {f g : K → K} {x y z}
    (d : HasDifZ f x 1 y) (e : HasDifZ g (f x) 1 z) :
    HasDifZ (fun x => g (f x)) x 1 (z*y) := by
  have l := d.limZ_value.sub (LimZ.const (f x))
  rw [sub_self] at l
  apply hasDifZ_iff_limZ.mpr
  refine ((e.limZ_slopeZ.comp l.tendsto).mul d.limZ).congr
    (Filter.Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [mul_comm, smul_eq_mul, mul_assoc, ← smul_eq_mul (f _ - _), smul_slopeZ]
  simp

private def density (z : K) : K := |D 2 (min (max z (-1)) 1)|

private theorem density_eq (hz : |z| ≤ 1) : density z = |D 2 z| := by
  rw [density, max_eq_left (abs_le.mp hz).1, min_eq_left (abs_le.mp hz).2]

private theorem liftsDensity : Lifts density :=
  ((liftsD 2).comp ((LiftsOn.id.max (.const (-1))).min (.const 1)) fun _ _ =>
    ⟨le_min (le_max_right ..) (by norm_num), min_le_right ..⟩).abs

private def V (z : K) : K := ∫ᶻ x in (-1)..z, density x

private theorem liftsV : Lifts V :=
  IntegrationTheory.liftsOn_boxZ (f := fun _ => density) (.const (-1)) .id
    (liftsDensity.comp LiftsOn.id.snd fun _ _ => trivial)

private theorem difV (z) : HasDifZ V z 1 (density z) :=
  IntegrationTheory.hasDifZ_primitive liftsDensity (Set.subset_univ _) .univ

private theorem monoV : Monotone V := by
  intro x y h
  rcases h.eq_or_lt with rfl|lt
  · exact le_rfl
  obtain ⟨z,_,e⟩ := IntegrationTheory.mean_valueZ lt (liftsV.mono (Set.subset_univ _))
    (fun z _ => difV z)
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg (show 0 ≤ density z from abs_nonneg _)
    (sub_nonneg.mpr h))

private theorem baseV : V (-1) = 0 := by
  change integralZ _ density = _
  rw [IntegrationTheory.integralZ_eq_sub (liftsV.mono (Set.subset_univ _))
    (liftsDensity.mono (Set.subset_univ _)) (fun z _ => difV z), sub_self]

private theorem boundV (hz : |z| ≤ 1) : |V z| ≤ M := by
  rw [abs_of_nonneg (baseV ▸ monoV (abs_le.mp hz).1)]
  apply (monoV (abs_le.mp hz).2).trans
  apply le_of_eq_of_le _ rim.variation
  refine integralZ_congr fun z hz => density_eq (abs_le.mpr ?_)
  rwa [boxZ_set_k, Set.uIcc_of_le (by norm_num : (-1 : K) ≤ 1)] at hz

private theorem curvature (hs : |s| ≤ 1) (x) :
    iterZ 2 (E s) x 1 =
      D 2 (Z s x) * Y s x * Y s x + D 1 (Z s x) * -Z s x := by
  change difZ (fun x => difZ (E s) x 1) x 1 = _
  rw [funext (difE hs)]
  exact ((chainD (unitZ hs x) (difZpath s x) 1).mul (difY s x)).difZ

private theorem liftsCurvature (hs : |s| ≤ 1) : Lifts (fun x => |iterZ 2 (E s) x 1|) := by
  have l i := (liftsD i).comp (liftsZ s) fun x _ => abs_le.mp (unitZ hs x)
  simp only [curvature hs]
  exact ((((l 2).mul (liftsY s)).mul (liftsY s)).add ((l 1).mul (liftsZ s).neg)).abs

private def flux (s x : K) : K :=
  density (Z s x) * Y s x * Y s x + V (Z s x) * -Z s x

private theorem liftsFlux (s) : Lifts (flux s) :=
  (((liftsDensity.comp (liftsZ s) fun _ _ => trivial).mul (liftsY s)).mul (liftsY s)).add
    ((liftsV.comp (liftsZ s) fun _ _ => trivial).mul (liftsZ s).neg)

private theorem flux_zero (s) : integralZ circleZ (flux s) = 0 :=
  circleZ_dif (((perZ s).post V).mul (perY s))
    ((liftsV.comp (liftsZ s) fun _ _ => trivial).mul (liftsY s)) (liftsFlux s)
    (fun x => (chain_scalar (difZpath s x) (difV _)).mul (difY s x))

private theorem flux_comparison (hs : |s| ≤ 1) (x : K) :
    |iterZ 2 (E s) x 1| ≤ flux s x + (M+M) * |s| := by
  have hz := unitZ hs x
  have prod (v : K) (hv : |v| ≤ M) : |v * -Z s x| ≤ M * |s| := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul hv (absZ s x) (abs_nonneg _) M_pos.le
  rw [curvature hs, flux, density_eq hz, add_mul, add_assoc]
  apply (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [mul_assoc, ← sq, abs_mul, abs_of_nonneg (sq_nonneg (Y s x)), mul_assoc, ← sq]
  · apply (prod _ (rim.slope hz)).trans
    rw [← add_assoc]
    exact le_add_of_nonneg_left (neg_le_iff_add_nonneg.mp (abs_le.mp (prod _ (boundV hz))).1)

theorem variationE (hs : |s| ≤ 1) :
    (∫ᶻ x, |iterZ 2 (E s) x 1| ∂circleZ) ≤ K.real (20000*p₀) * |s| := by
  have le := GenericAPI.BoundTheory.integralZ_mono_finite (μ := circleZ)
    (by rw [circleZ_mass]; exact zero_le_one)
    ((liftsCurvature hs).mono (Set.subset_univ _))
    (((liftsFlux s).mono (Set.subset_univ _)).add (.const _)) (fun x _ => flux_comparison hs x)
  have e : M+M = K.real (20000*p₀) := by rw [M, ← map_add]; congr 1; ring
  rwa [integralZ_add, flux_zero, circleZ_const, zero_add, e] at le

/-! ### Aside: average of the wedge -/

theorem avg_abs_cos : (∫ᶻ x, |K.cos x| ∂circleZ) = 2 / K.pi := by
  have tr := circleZ_translate (K.pi/2) (PeriodicAngle.sin.post abs) LiftsOn.id.sin.abs
  simp only [K.sin_add_pi_div_two] at tr
  have d (x) : HasDifZ K.cos x 1 (-K.sin x) := by
    simpa only [mul_one] using (HasDifZ.id (x := x) (v := 1)).cos
  have lo := IntegrationTheory.integralZ_eq_sub (a := 0) (b := K.pi)
    LiftsOn.id.cos.neg LiftsOn.id.sin.abs (fun x hx => by
      rw [Set.uIoo_of_lt K.pi_pos] at hx
      rw [abs_of_nonneg (K.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le)]
      simpa only [neg_neg] using (d x).neg)
  have hi := IntegrationTheory.integralZ_eq_sub (a := K.pi) (b := 2*K.pi)
    LiftsOn.id.cos LiftsOn.id.sin.abs (fun x hx => by
      rw [Set.uIoo_of_lt (lt_two_mul_self K.pi_pos)] at hx
      have pos := K.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hx.1.le)
        (by linarith [hx.2])
      rw [K.sin_sub_pi, Left.nonneg_neg_iff] at pos
      rw [abs_of_nonpos pos]
      exact d x)
  rw [tr, circleZ_eq_boxZ, ← IntegrationTheory.boxZ_add_k (b := K.pi) LiftsOn.id.sin.abs,
    lo, hi, K.cos_zero, K.cos_two_mul, K.cos_pi, K.sin_pi, smul_eq_mul]
  field_simp [K.pi_ne_zero]
  norm_num

/-! ### Opening and wedge error -/

theorem wedgeFacts : Pstar - K.real (book.factor * book.jump) ≺ₖ 1 ∧
    ∀ z, |z| ≤ 1 → Price (1/10) (F z - F 0 + Pstar * |z|) := by
  obtain ⟨P, near, approx⟩ := rim.wedge
  have err : Price (1/10) (Pstar - P) := by
    have q := (approx 1 (by simp)).neg
    rwa [abs_one, mul_one, neg_add', neg_sub] at q
  have k := (high_iff_kstrict.mp (err.high (by norm_num : (0:ℝ) < 1/10))).down
  rw [mon_zero] at k
  refine ⟨(by simpa only [sub_add_sub_cancel] using k.add near), fun z hz => ?_⟩
  have e := err.mul (Price.one.of_abs_le (a := z) (by rwa [abs_one])).abs
  rw [add_zero, sub_mul] at e
  simpa only [add_assoc, add_sub_cancel] using (approx z hz).add e

theorem star : 0 < Pstar ∧ Pstar ≐ₖ 1 := by
  have nn : (Finset.univ : Finset (Fin (Book.n (c 9)))).Nonempty :=
    ⟨⟨0,lt_of_lt_of_le (by decide) book_good.many⟩, Finset.mem_univ _⟩
  have fac : 0 < book.factor :=
    div_pos p_pos (Finset.sum_pos (fun i _ => book_good.m_pos i) nn)
  have jump : 0 < book.jump := Finset.sum_pos (fun i _ =>
    have h := sq_pos_of_pos (book_good.R_pos i)
    mul_pos (book_good.m_pos i)
      (div_pos h (add_pos_of_nonneg_of_pos (sq_nonneg _) h))) nn
  have real := mul_pos fac jump
  have pos := K.real_strictMono real
  rw [map_zero] at pos
  have same : K.real (book.factor * book.jump) ≐ₖ 1 := .real real.ne'
  have err := wedgeFacts.1.trans_bound same.2
  have le := err.lt
  rw [abs_of_pos pos, abs_lt] at le
  exact ⟨by linarith [le.1], by simpa only [add_sub_cancel] using err.add_same.trans same⟩

theorem bound : Pstar ≤ K.real (100000*p₀) := by
  have m := sub_le (x := 1) (y := 0) (by simp) (by simp)
  rw [zero_sub, abs_neg, abs_one, mul_one] at m
  exact (abs_le.mp m).2.trans (K.real_strictMono.monotone
    (mul_le_mul_of_nonneg_right (by norm_num) p_pos.le))

/-! ### Angular derivatives -/

variable [KmanTheory]

private theorem tangent (n : KS2) (v : Fin 3 → K) (t : v ⬝ᵥ n.1 = 0) :
    HasDifZ (fun x => (KSph.toSph x).1) n.1 v v := by
  have rad : HasDifZ krad n.1 v 0 := by
    have d : HasDifZ (fun x => x ⬝ᵥ x) n.1 v (v ⬝ᵥ n.1 + n.1 ⬝ᵥ v) := by
      unfold dotProduct
      rw [← Finset.sum_add_distrib]
      have coord := (HasDifZ.id (x := n.1) (v := v)).apply
      exact HasDifZ.sum (fun j _ => (coord j).mul (coord j))
    rw [dotProduct_comm n.1 v, t, add_zero] at d
    have d' := d.sqrt (by rw [n.2]; exact zero_lt_one)
    rw [zero_div] at d'
    rwa [funext krad_def]
  have a : Hol (fun n : KS2 => n.1) (kBall 0 n) := fun _ a _ => a.ksph_val
  have d := ((a.pull_ksph le_rfl).at_disc mem_disc_self).hasDifZ v
  have prod := rad.smul d
  rw [funext KSph.krad_smul_toSph, KSph.krad_val, zero_smul, zero_add, one_smul] at prod
  exact d.congr_value (prod.uniq .id)

theorem kR (n : KS2) (i) :
    kRderiv i Prime.stem.W n = D 1 (n.1 2) * kRframe i n 2 := by
  rw [funext rim.polar, kRderiv]
  have t := tangent n (kRframe i n) (kcross3_dot_right _ _)
  have d := ((t.apply 2).comp (localD (KSph.abs_le_one _ _) 0)).difZ
  rw [KSph.toSph_val_self,
    (localD (n.abs_le_one 2) 0).difZ_eq_smul, smul_eq_mul, mul_comm] at d
  exact d

theorem price : Price 0 Prime.stem.W :=
  price_pi_iff.mpr fun n => by
    rw [rim.polar]
    exact (Price.real _).of_abs_le ((rim.value (KSph.abs_le_one _ _)).trans (le_abs_self _))

theorem price_kR (i) : Price 0 (kRderiv i Prime.stem.W) :=
  price_pi_iff.mpr fun n => by
    rw [kR]
    have p : Price 0 (D 1 (n.1 2)) :=
      (Price.real _).of_abs_le ((rim.slope (KSph.abs_le_one n 2)).trans (le_abs_self _))
    simpa only [add_zero] using p.mul ((KGeom.price_kRframe i n).apply 2)

/-! ### Differentiating the wedge error

The estimate is uniform up to the poles. To handle disc estimates at
the very endpoint, use one-sided tests. Indeed, there is a point where
the arc and its reflection simultaneously attain their Gauss maxima.
-/

private theorem price_of_left (a : Arc f) (h : ∀ t ∈ delta, t ≤ 0 → Price r (f t)) :
    ∀ t ∈ delta, Price r (f t) := by
  let g : Bool → K → K
    | false => f
    | true => fun t => f (-t)
  have ga : ∀ i, Arc (g i)
    | false => a
    | true => a.comp Arc.id.neg (fun _ ht => (mem_delta.mp ht).neg)
  intro t ht
  obtain ⟨q,hq,qt⟩ := mem_delta.mp ht
  obtain ⟨u,e,H⟩ := arc_exists_test ga hq
  have d := e.price.high hq
  rcases le_total u 0 with hu|hu
  · exact H false _ (h u d hu) t qt
  · have h' : Price r (f (-(-t))) :=
      H true _ (h (-u) d.neg (neg_nonpos.mpr hu)) (-t) qt.neg
    rwa [neg_neg] at h'

private theorem arc_ray (hz : |z| ≤ 1) :
    Arc (fun t => F (z + z*t)) := by
  obtain ⟨_,p⟩ := exists_exact (h_pos z).ne'
  refine (hol hz p.low).arc ((Arc.const z).add ((Arc.const z).mul .id)) ?_
  intro t ht
  apply add_mem_disc
  simpa only [add_zero] using
    (p.price.of_abs_le ((le_h z).trans (le_abs_self _))).mul_high (mem_delta.mp ht)

theorem wedgeD (hz : |z| ≤ 1) :
    Price (1/10) (D 1 z * z + Pstar * |z|) := by
  let g t := F (z + z*t) - F 0 + (Pstar * |z|) * (1+t)
  have a : Arc g := ((arc_ray hz).sub (.const _)).add
    ((Arc.const _).mul ((Arc.const 1).add .id))
  have val t (ht : t ∈ delta) (lt : t ≤ 0) : Price (1/10) (g t) := by
    have pos : 0 ≤ 1+t :=
      neg_le_iff_add_nonneg'.mp (by
        have := (mem_delta.mp ht).abs_lt_mon.le
        rw [mon_zero] at this
        exact (abs_le.mp this).1)
    have e : |z + z*t| = |z| * (1+t) := by
      rw [← abs_of_nonneg pos, ← abs_mul, mul_add, mul_one]
    have hzt : |z + z*t| ≤ 1 := e.trans_le
      ((mul_le_of_le_one_right (abs_nonneg _) (add_le_of_nonpos_right lt)).trans hz)
    have q := wedgeFacts.2 _ hzt
    rwa [e, ← mul_assoc] at q
  have df := chain (by simpa using hz)
    ((HasDifZ.const z).add ((HasDifZ.id (x := 0) (v := 1)).const_smul z))
  have dg : HasDifZ g 0 1 (D 1 z * z + Pstar * |z|) :=
    ((df.sub (.const _)).add
      (((HasDifZ.const 1).add .id).const_smul _)).congr_value (by simp)
  rw [← dg.difZ, ← coeffZ_one]
  exact a.price_coeffZ (price_of_left a val) _

/-! ### Another slope estimate at the finest scale -/

theorem priceD2 (hz : |z| ≤ 1) : Price (-(1-a₀)) (D 2 z) := by
  have k : h z ^ 1 * D 2 z ≲ₖ[haze] 1 := rim.conormal hz 1 (by decide)
  rw [pow_one] at k
  have p : Price 0 (h z * D 2 z) := price_iff_kbound.mpr (by
    rw [mon_zero]; exact k.mono haze_le_thin)
  have q := (low_h z).inv.mul p
  rwa [← mul_assoc, inv_mul_cancel₀ (h_pos z).ne', one_mul, add_zero] at q

theorem priceD_sub {x y : K} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (dx : Price r (y-x)) : Price (r-(1-a₀)) (D 1 y - D 1 x) := by
  wlog le : x ≤ y generalizing x y
  · apply Price.sub_symm
    exact this hy hx dx.sub_symm (le_of_not_ge le)
  rcases le.eq_or_lt with rfl|lt
  · rw [sub_self]; exact .zero
  have sub := Set.Icc_subset_Icc (abs_le.mp hx).1 (abs_le.mp hy).2
  obtain ⟨z,hz,eq⟩ := IntegrationTheory.mean_valueZ (f' := D 2) lt ((liftsD 1).mono sub)
    (fun z hz => (localD (abs_le.mpr (sub (Set.Ioo_subset_Icc_self hz))) 1).hasDifZ 1)
  rw [eq, mul_comm, sub_eq_add_neg]
  exact dx.mul (priceD2 (abs_le.mpr (sub (Set.Ioo_subset_Icc_self hz))))

/-! ### Body frame and conclusion -/

theorem row (p : Reel) (hp : p.s^2 + p.c^2 = 1) (hc : -1 < p.c) :
    p.frm.rotate 2 = arr3 p.s 0 p.c :=
  funext (vertical_frame hp (neg_lt_iff_pos_add'.mp hc))

theorem body (p : Reel) (hp : p.s^2 + p.c^2 = 1) (hc : -1 < p.c) :
    p.bodyW = fun n => F (p.s * n.1 0 + p.c * n.1 2) := by
  funext n
  rw [Reel.bodyW, Function.comp_apply, rim.polar]
  change F (p.frm.rotate 2 ⬝ᵥ n.1) = _
  rw [row p hp hc]
  simp [dotProduct, Fin.sum_univ_succ]

theorem provider : Cusp where
  rim := rim
  price := price
  price_kRderiv := price_kR
  body := body
  equator p hp hc x := by
    simp [body p hp hc, KS2.longitude_val x 0 (by simp), E]
  P_pos := star.1
  P_bound := bound
  P_same := star.2
  P_near := wedgeFacts.1
  wedge := wedgeFacts.2 _
  wedge_E hs x := wedgeFacts.2 _ (unitZ hs x)
  value := valE
  slope := slopeE
  ribbon := ribbonE
  variation := variationE
  fog := fogE
  fog_slope := fogSlope
  avg_abs_cos := avg_abs_cos

end Polar
end Tone
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Tone.Polar.provider

end
end

noncomputable section

section
namespace Wr
open ZoomCalc Pack SingleTheory
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

lemma rang_detune (X : Sheaf) (a : Fin 3 → K) :
    (fun v => rang a (X v)) = X.detune a 0 := by
  funext v
  simp [Sheaf.detune]

lemma Ω_eq (x : Bud) (i : Fin 3) :
    x.Ω i = budPair x.lam x.X (x.X.detune (Pi.single i 1) 0) / 2 := by
  rw [Bud.Ω, rang_detune]

/-- The moment vector characterized by all linear moments. -/
lemma Ω_dot [SingleTheory] {x : Bud} (hx : x.X.Plain) (a : Fin 3 → K) :
    a ⬝ᵥ x.Ω = budPair x.lam x.X (x.X.detune a 0) / 2 := by
  let F : (Fin 3 → K) →ₗ[K] Sheaf :=
    { toFun := fun a => x.X.detune a 0
      map_add' := fun a b => by simpa using tunes.add a b 0 0 hx
      map_smul' := fun t a => by simpa using tunes.smul t a 0 hx }
  have h : F a = ∑ i, a i • F (Pi.single i 1) := by
    simp only [← map_smul, ← map_sum]
    congr 1
    ext i
    simp [Pi.single_apply]
  change _ = budPair _ _ (F a) / _
  simp only [h, dotProduct, Ω_eq, budPair_bilinear.sum_right, budPair_bilinear.smul_right,
    Finset.sum_div, mul_div_assoc]
  rfl

omit [Loom] in
lemma rotate_surj (r : KS3) (a : Fin 3 → K) : ∃ b, KS3.rotate r *ᵥ b = a := by
  suffices Function.Injective (KS3.rotate r).mulVecLin from
    LinearMap.injective_iff_surjective.mp this a
  intro u v h
  change KS3.rotate r *ᵥ u = KS3.rotate r *ᵥ v at h
  have e w : u ⬝ᵥ w = v ⬝ᵥ w := by rw [← KS3.rotate_dot r, h, KS3.rotate_dot]
  funext i
  simpa using e (Pi.single i 1)

lemma Ω_act [SingleTheory] [FitTheory] [Degree.PairTheory]
    {x : Bud} (hx : x.X.Plain) (r : KS3) (α : Word) :
    (x.act r α).Ω = KS3.rotate r *ᵥ x.Ω := by
  have e a : a ⬝ᵥ (x.act r α).Ω = a ⬝ᵥ (KS3.rotate r *ᵥ x.Ω) := by
    obtain ⟨b, rfl⟩ := rotate_surj r a
    rw [KS3.rotate_dot, Ω_dot (show (x.act r α).X.Plain from hx.act r α), Ω_dot hx]
    unfold Bud.act
    rw [tunes.act _ _ _ _ hx,
      Degree.PairTheory.budPair_act hx ((tunes.maneuver _ _).plain hx)]
  funext i
  simpa using e (Pi.single i 1)

omit [Loom] in
lemma whisk_eq (a : Fin 3 → K) (W ρ : KS2 → K) :
    whisk a W ρ = -((Trio.scalar W).rTurn a).pair (Trio.scalar ρ) := by
  rw [Trio.pair_comm, Trio.scalar_pair]
  change (∫ᶻ n, _ ∂kProb2) = -(∫ᶻ n, ρ n * -(a ⬝ᵥ fun i => kRderiv i W n) ∂kProb2)
  simp only [mul_neg, integralZ_neg, neg_neg]
  simp only [mul_comm (ρ _)]

lemma cased {x : Bud} (hx : x.Air) : x.X.Cased := by
  have ⟨_, _, _, _, hc, he, hf⟩ := hx
  exact hf.X.cased (hc.housed he)

lemma rho [SingleTheory] {x : Bud} (hx : x.Air) : EvenZ 1.1 x.ρ := by
  have ⟨_, _, hc, hf⟩ := cased hx
  exact (moments.tight hc x.lam hf).first

lemma Wgood {x : Bud} (hx : x.Air) : EvenZ 1.1 x.W := by
  have ⟨_, _, _, _, hc, _, hf⟩ := hx
  exact hf.W.weaken hc.tier.2

lemma whisk_bud [SingleTheory] {x : Bud} (hx : x.Air) (a : Fin 3 → K) :
    whisk a x.W x.ρ = (Trio.scalar x.W).pair ((budTrio x.lam x.X).rTurn a) := by
  rw [whisk_eq, trios.rTurn_pair (by norm_num) a (Trio.good_scalar (Wgood hx))
    (Trio.good_scalar (rho hx)), neg_neg, Trio.scalar_pair, Trio.scalar_pair]
  rfl

lemma turn [SingleTheory] [FitTheory] [Through] [WardLaw]
    {x : Bud} (hx : x.Air) (a : Fin 3 → K) :
    budPair x.lam x.G (x.X.rTurn a) = cross3 a x.w ⬝ᵥ x.Ω + whisk a x.W x.ρ := by
  have gust : x.gust = (Trio.scalar x.W).bend x.X - x.X.detune x.w 0 := by
    rw [← rang_detune, bends.scalar]
    rfl
  have hc := cased hx
  rw [(WardLaw.ward hx).turn, gust, budPair_bilinear.sub_left,
    wards.tune_turn _ _ _ hc, wards.bend_turn _ (Trio.good_scalar (Wgood hx)) hc,
    Ω_dot hc.plain, whisk_bud hx, budPair_comm]
  ring

/-! ## Analyticity of Ω -/

section
open Degree.PairTheory Engine
variable [SingleTheory] [Degree.PairTheory]

lemma Ω_arc {x : K → Bud} (hx : ∀ t ∈ delta, (x t).X.Plain) (ax : Arc x) :
    Arc (fun t => (x t).Ω) := by
  obtain ⟨al, _, _, _, _, aX⟩ := Bud.arc_iff.mp ax
  refine arc_pi_iff.mpr fun i => ?_
  simp only [Ω_eq, div_eq_mul_inv]
  exact .mul (arc_budPair hx (fun t h => (tunes.maneuver _ _).plain (hx t h)) aX
    (tunes.arc hx (.const _) (.const _) aX) al) (.const _)

variable [FitTheory]

lemma Ω_price {x : Bud} (hx : x.X.Plain) {r} (hr : r ≤ 0) (px : Price r x) :
    Price (4*r - Single.fee - 40) x.Ω := by
  obtain ⟨pl, _, _, _, _, pX⟩ := Bud.price_iff.mp px
  have pe : Price (2*r + r) (x.X.inflate x.lam) := by
    refine price_pi_iff.mpr fun w => Price.smul ((pl.pow _).mono ?_) (pX.apply w)
    refine mul_le_mul_of_nonpos_right ?_ hr
    exact_mod_cast satDeg_le w
  have lo : Low 0 (2 : K) := by
    simpa only [map_ofNat] using (ExactPrice.real (by norm_num : (2:ℝ) ≠ 0)).low
  refine price_pi_iff.mpr fun i => ?_
  have pi : Price 0 (Pi.single i (1 : K) : Fin 3 → K) := by
    refine price_pi_iff.mpr fun j => ?_
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  have h := price_budPair (hx.inflate x.lam) ((tunes.maneuver _ _).plain hx) pe
    (tunes.price hx pi .zero pX) .one
  rw [budPair_inflate_left, one_mul] at h
  rw [Ω_eq]
  exact (h.div lo).mono (by linarith)

end

open Engine
section
variable {C : Canopy} {primary ext : Bool} {p : ℝ} [Through] [CellarTheory]
  (hc : DeckOK C primary p) (he : ext ≤ primary)

def bag : Wallet Bud := ⟨_, (CellarTheory.sky hc he).cash⟩

lemma bagHas {x : Bud} (hx : x.Fits C ext p) : (bag hc he).Has x :=
  have ⟨_, px⟩ := (CellarTheory.sky hc he).finite hx
  ⟨_, hx, px⟩

variable [SingleTheory] [Degree.PairTheory] [FitTheory]

lemma Ω_ball (r : ℝ) :
    ∃ a, OnBall (bag hc he) (Wallet.cash _) r a Bud.Ω 0 := by
  have hp {x : Bud} (hx : x ∈ (bag hc he).ball r 0) : x.X.Plain ∧ Price r x := by
    rw [Wallet.mem_ball, sub_zero] at hx
    exact ⟨(hx.1.X.cased (hc.housed he)).plain, hx.2⟩
  refine ⟨_, .of_bound (fun _ ax hx => Ω_arc (fun _ h => (hp (hx h)).1) ax)
    (fun _ h => Ω_price (hp h).1 (min_le_right r 0) ((hp h).2.mono (min_le_left r 0)))⟩

variable [ArcTheory]
include hc he

lemma chain {z : K → Bud} {t} {y} (hz : ∀ i ∈ delta, (z i).Fits C ext p)
    (az : Arc z) (pz : ∀ i ∈ delta, Price t (z i)) (dz : HasDifZ z 0 1 y) :
    HasDifZ (Bud.Ω ∘ z) 0 1 (difZ Bud.Ω (z 0) y) := by
  have ⟨_, b⟩ := Ω_ball hc he t
  rw [← dz.difZ]
  refine b.path az fun i h => ?_
  rw [Wallet.mem_ball, sub_zero]
  exact ⟨hz i h, pz i h⟩

lemma Ω_deriv {x y : Bud} (hx : x.Fits C ext p) (hy : y.Fits C ext p) :
    HasDifZ Bud.Ω x y (difZ Bud.Ω x y) := by
  have ⟨r, px⟩ := bagHas hc he hx
  have ⟨_, b⟩ := Ω_ball hc he r
  exact b.hasDifZ (by rwa [Wallet.mem_ball, sub_zero]) (bagHas hc he hy)

end

lemma Ω_phase [SingleTheory] [FitTheory] {x : Bud} (hc : x.X.Cased) (α : Word) :
    difZ Bud.Ω x { (0 : Bud) with X := x.X.rPhase α } = 0 := by
  apply HasDifZ.difZ
  refine hasDifZ_pi_iff.mpr fun i => ?_
  let a : Fin 3 → K := Pi.single i 1
  let Y := x.X.rPhase α
  let d := budPair x.lam Y (Y.detune a 0) / 2
  have h : HasDifZ (fun t => x.Ω i + t^2 * d) (0 : K) 1 0 := by
    simpa using (HasDifZ.const (x.Ω i)).add
      (((HasDifZ.id (x := (0 : K)) (v := 1)).pow 2).mul (.const d))
  refine h.congr_line (Filter.Eventually.of_forall fun t => ?_)
  rw [Ω_eq, Ω_eq, Bud.add_lam, Bud.smul_lam, Bud.add_X, Bud.smul_X]
  have hx := hc.plain
  have hy : Y.Plain := hx.retain.freq α
  have hxy : budPair x.lam (x.X.detune a 0) Y = 0 :=
    budPair_rPhase_eq_zero (wards.tune_tap _ _ _ hc) α
  change budPair _ _ (x.X.detune a 0) / 2 + _ =
    budPair (x.lam + t • (0 : K)) (x.X + t • Y) ((x.X + t • Y).detune a 0) / 2
  rw [smul_zero, add_zero, (tunes.maneuver a 0).add hx (hy.smul t),
    (tunes.maneuver a 0).smul _ hy]
  simp only [budPair_bilinear.add_left, budPair_bilinear.add_right,
    budPair_bilinear.smul_left, budPair_bilinear.smul_right, smul_eq_mul]
  rw [← tunes.pair _ _ _ hx hy, budPair_comm _ Y, hxy]
  unfold d
  ring

lemma variation [SingleTheory] [FitTheory] [Degree.PairTheory] [Through] [CellarTheory]
    [ArcTheory] {s : Stem} {primary ext p} (hs : s.Ready primary p) (he : ext ≤ primary) :
    s.ΩVariation ext p := by
  have hc := hs.deck
  have hx := hs.fits.extend (Bool.false_le ext)
  have hp := hx.X.cased (hc.housed he)
  have ⟨r, px⟩ := bagHas hc he hx
  have ⟨_, b⟩ := Ω_ball hc he r
  have hh : s.toBud ∈ (bag hc he).ball r 0 := by rwa [Wallet.mem_ball, sub_zero]
  refine
    { dΩ_add := fun hy hz => b.difZ_add hh (bagHas hc he hy) (bagHas hc he hz)
      dΩ_smul := fun hy => b.difZ_smul hh (bagHas hc he hy)
      dΩ_phase := Ω_phase hp
      dΩ_act := ?_ }
  intro y hy r α
  apply HasDifZ.difZ
  have d := (b.hasDifZ hh (bagHas hc he hy)).linear (KS3.rotate r).mulVecLin
  refine d.congr_line (Filter.Eventually.of_forall fun t => ?_)
  change KS3.rotate r *ᵥ (s.toBud + t • y).Ω = ((s.toBud.act r α) + t • y.act r α).Ω
  have h := ((hx.add (hy.smul t)).X.cased (hc.housed he)).plain
  rw [← Ω_act h r α]
  unfold Bud.Ω Bud.act
  simp only [Bud.add_X, Bud.smul_X, Bud.add_lam, Bud.smul_lam, Sheaf.act_add, Sheaf.act_smul]

/-! ## Differentiate torque -/

variable [SingleTheory] {a : Fin 3 → K} {W V ρ : KS2 → K}

lemma whisk_transpose (hw : EvenZ 1.1 W) (hr : EvenZ 1.1 ρ) (a : Fin 3 → K) :
    whisk a W ρ = (Trio.scalar W).pair ((Trio.scalar ρ).rTurn a) := by
  rw [whisk_eq, trios.rTurn_pair (by norm_num) a (Trio.good_scalar hw)
    (Trio.good_scalar hr), neg_neg]

lemma whisk_affine (hw : EvenZ 1.1 W) (hv : EvenZ 1.1 V) (hr : EvenZ 1.1 ρ)
    (a : Fin 3 → K) (t : K) :
    whisk a (W + t • V) ρ = whisk a W ρ + t * whisk a V ρ := by
  have eq : Trio.scalar (W + t • V) = Trio.scalar W + t • Trio.scalar V := by
    apply Trio.ext <;> simp
  rw [whisk_transpose (hw.add (hv.smul t)) hr, whisk_transpose hw hr, whisk_transpose hv hr,
      eq, Trio.add_pair, Trio.smul_pair]

variable [ArcTheory]

lemma whisk_deriv (a : Fin 3 → K) (hw : EvenZ 1.1 W) {f : K → KS2 → K}
    (hf : ∀ t ∈ delta, EvenZ 1.1 (f t)) (af : Arc f) :
    HasDifZ (fun t => whisk a W (f t)) 0 1 (whisk a W (difZ f 0 1)) := by
  have hp : 0 < (1.1 : ℝ) := by norm_num
  let g t := Trio.scalar (f t)
  have hg t ht : (g t).Good 1.1 := Trio.good_scalar (hf t ht)
  have ag : Arc g := Trio.arc_iff.mpr ⟨af, .const 0, .const 0⟩
  have dg : difZ g 0 1 = Trio.scalar (difZ f 0 1) := by
    have d := (trios.solid hp).hasDifZ ag hg zero_mem_delta
    apply Trio.ext
    · have h : HasDifZ f 0 1 (difZ g 0 1).first := fun p =>
        have ⟨r, h⟩ := d p
        ⟨r, fun t ht ht' => (Trio.price_iff.mp (h t ht ht')).1⟩
      exact h.difZ.symm
    · funext n
      exact (d.apply n).snd.fst.uniq (.const 0)
    · funext n
      exact (d.apply n).snd.snd.uniq (.const 0)
  have u := trios.pair_dif hp
    (fun _ _ => trios.rTurn_good hp a (Trio.good_scalar hw)) hg (.const _) ag
  rw [dg, difZ_const, Trio.zero_pair, zero_add] at u
  simp only [whisk_eq]
  exact u.neg

lemma whisk_both (a : Fin 3 → K) (hw : EvenZ 1.1 W) (hv : EvenZ 1.1 V) {f : K → KS2 → K}
    (hf : ∀ t, EvenZ 1.1 (f t)) (af : Arc f) :
    HasDifZ (fun t => whisk a (W + t • V) (f t)) 0 1
      (whisk a W (difZ f 0 1) + whisk a V (f 0)) := by
  simp only [whisk_affine hw hv (hf _)]
  simpa using (whisk_deriv a hw (fun t _ => hf t) af).add
    (.mul .id (whisk_deriv a hv (fun t _ => hf t) af))

variable [FitTheory] [Degree.PairTheory] [Through] [CellarTheory] [WardLaw]

lemma lin {s : Stem} {primary ext p} {y : Bud}
    (hs : s.Ready primary p) (he : ext ≤ primary) (hy : y.Fits s.can ext p)
    (hg : s.G = 0) (hw : y.w = 0) (a : Fin 3 → K) :
    budPair s.lam (s.dG y) (s.X.rTurn a) =
      cross3 a s.w ⬝ᵥ s.dΩ y + whisk a s.W (s.dρ y) + whisk a y.W s.ρ := by
  have hc := hs.deck
  have hx := hs.fits.extend (Bool.false_le ext)
  have sk := CellarTheory.sky hc he
  let z (t : K) := s.toBud + t • y
  have z0 : z 0 = s.toBud := by simp [z]
  have hz t : (z t).Fits s.can ext p := hx.add (hy.smul t)
  have air t : (z t).Air := ⟨_, _, _, _, hc, he, hz t⟩
  have az : Arc z := by
    refine Gauze.arc fun e => ?_
    simp only [z, e.add, e.smul]
    exact Arc.line _ _
  obtain ⟨al, _, _, _, _, aX⟩ := Bud.arc_iff.mp az
  obtain ⟨u, pu⟩ := sk.finite hx
  obtain ⟨v, pv⟩ := sk.finite hy
  have pz : ∀ t ∈ delta, Price (min u v) (z t) := fun _ ht =>
    (pu.mono (min_le_left u v)).add (((High.price ht).smul pv).mono
      (by rw [zero_add]; exact min_le_right u v))
  have pl : ∀ t ∈ delta, (z t).X.Plain := fun t _ => (cased (air t)).plain

  -- Differentiating the Ward test. Freeze occupation by inflation;
  -- terms differentiating occupation or the tester pair with G = 0.
  have dl : HasDifZ (fun t => budPair (z t).lam (z t).G ((z t).X.rTurn a)) 0 1
      (budPair s.lam (s.dG y) (s.X.rTurn a)) := by
    have ag := (sk.arc (fun t _ => hz t) az pz).1
    have ab := Sheaf.arc_inflate al ((Sheaf.arc_actions aX pl).spin (.const a))
    have d := Degree.PairTheory.hasDifZ_budPair
      (fun t _ => ((sk.G (hz t)).cased (hc.housed he)).plain)
      (fun t ht => ((pl t ht).retain.spin a).inflate _) ag ab 1 zero_mem_delta
    rw [z0, hg, budPair_bilinear.zero_left, add_zero] at d
    simp only [budPair_inflate_right, one_mul] at d
    rw [show difZ (fun t => (z t).G) 0 1 = s.dG y from difZ_line] at d
    exact d

  have ar : Arc (fun t => (z t).ρ) := (Trio.arc_iff.mp (moments.arc pl al aX)).1
  have dw := whisk_both a (hx.W.weaken hc.tier.2) (hy.W.weaken hc.tier.2)
    (fun t => rho (air t)) ar
  rw [z0, show difZ (fun t => (z t).ρ) 0 1 = s.dρ y from difZ_line] at dw
  have dr := (hasDifZ_line_iff.mpr (Ω_deriv hc he hx hy)).linear
    (dotProductBilin K K (cross3 a s.w))
  have zw t : (z t).w = s.w := by simp [z, hw]
  simp only [turn (air _), zw] at dl
  rw [add_assoc]
  exact dl.uniq (dr.add dw)

end Wr

variable [Request] [Design] [Block] [Loom] [Through]
variable [SingleTheory] [FitTheory] [Degree.PairTheory] [WardLaw] [CellarTheory]
variable [ZoomCalc.ArcTheory]

public theorem whiskLaw : WhiskLaw where
  Ω_act hx := Wr.Ω_act (Wr.cased hx).plain
  turn := Wr.turn
  variation := Wr.variation
  lin := Wr.lin
  chain hc he := Wr.chain hc he

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.whiskLaw

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
