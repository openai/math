module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import Mathlib.MeasureTheory.Measure.Prod

-- internal

/-!
# Non-concentration along the null cone, in velocity or covelocity space

In a bounded ball of spatial momenta, the part whose projection is
at most δ in absolute value has volume O(√δ), uniformly in controlled temporal metrics
and unit projection directions.

To obtain this non-sharp estimate we eliminate the square root, so the bad
region is essentially covered by a sublevel set of a nonzero quadratic
form. We slice along a direction where this form is bounded away from zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set
open scoped Real

-- begin internal

lemma dot_at {Z : Type} [TopologicalSpace Z] {z : Z} {n : ℕ} {x y : Z → X n}
    (hx : ContinuousAt x z) (hy : ContinuousAt y z) :
    ContinuousAt (fun t => x t ⬝ᵥ y t) z :=
  ((continuous_fst.dotProduct continuous_snd).continuousAt.comp (hx.prodMk hy) :)

-- end internal

public lemma continuous_cov_momentum {n : ℕ} (g : Mat (n+1)) (μ : ℝ) :
    Continuous (cov g μ) := /-impl-/ by
  have e : Continuous (energy g μ) := by
    unfold energy radicand Mat.bil
    fun_prop
  have h : Continuous (ham g μ) :=
    (continuous_const.mul e).sub (continuous_const.dotProduct continuous_id)
  exact X.continuous_cons.comp (h.neg.prodMk continuous_id)

/-- Joint continuity including zero momentum. -/
public lemma continuousAt_null_vel {n : ℕ} {g : Mat (n+1)} (hg : Temporal g) (w : X n) :
    ContinuousAt (fun z => vel z.1 0 z.2) (g, w) := /-impl-/ by
  have e : ContinuousAt (fun z => energy z.1 0 z.2) (g, w) :=
    ((radicand_reg hg 0 w).continuousAt.comp_of_eq
      (continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)) rfl).sqrt
  have q : ContinuousAt (fun z => ham z.1 0 z.2) (g, w) :=
    ((hg.lapse_reg.continuousAt.comp_of_eq continuousAt_fst rfl).mul e).sub
      (dot_at (hg.shift_reg.continuousAt.comp_of_eq continuousAt_fst rfl) continuousAt_snd)
  have c : ContinuousAt (fun z => cov z.1 0 z.2) (g, w) :=
    (X.continuous_cons.continuousAt.comp (q.neg.prodMk continuousAt_snd) :)
  have i : ContinuousAt (fun z => Mat.inv z.1) (g, w) :=
    (Mat.continuousAt_inv hg.lorentz.det).comp_of_eq continuousAt_fst rfl
  exact (Mat.smooth_mv.continuous.continuousAt.comp (i.prodMk c) :)

-- begin internal

namespace Strip

abbrev W := X 3
abbrev A := X 4
abbrev Pair := Mat (3+1) × A

variable {g : Mat (3+1)} {ξ : A}

/-! ### The quadratic form and direction selection

The only algebraic point is that `poly` cannot vanish identically.
Indeed its first term is a multiple of a positive definite form,
the second has rank ≤ 1, and they can't both be zero (`ξ ≠ 0`).
See `poly_ne`; the link to projection is `factorization`. -/

def coeff (g : Mat (3+1)) (ξ : A) := ξ ⬝ᵥ g.normal

def poly (g : Mat (3+1)) (ξ : A) (w : W) :=
  (coeff g ξ)^2 * radicand g 0 w - g.slice.inv.bil ξ.tail w ^ 2

lemma poly_ne (h : Temporal g) (hn : ξ ≠ 0) : ∃ w, poly g ξ w ≠ 0 := by
  by_contra! hall
  let L : W →ₗ[ℝ] ℝ := {
    toFun := g.slice.inv.bil ξ.tail
    map_add' := Mat.bil_add_right _ _
    map_smul' := fun c x => Mat.bil_smul_right .. }
  have ni : ¬ Function.Injective L := by
    intro hi
    have := LinearMap.finrank_le_finrank_of_injective hi
    simp [W, X] at this
  rw [injective_iff_map_eq_zero L] at ni
  push Not at ni
  obtain ⟨w, z, ne⟩ := ni
  have c : coeff g ξ = 0 := by
    have e := hall w
    rw [poly, show g.slice.inv.bil _ _ = 0 from z] at e
    simpa [((Ray.radicand_zero_pos h).mpr ne).ne'] using e
  have s (u : W) : g.slice.inv.bil ξ.tail u = 0 := by
    simpa [poly, c] using hall u
  have t : ξ.tail = 0 := by
    by_contra tn
    have p := (Ray.radicand_zero_pos h).mpr tn
    simp [Ray.radicand, s] at p
  rw [coeff, ← X.cons_tail ξ, ← X.cons_tail g.normal, X.dot_cons, t] at c
  have z0 : ξ 0 = 0 := by simpa [h.normal_zero, h.lapse_pos.ne'] using c
  rw [← X.cons_tail ξ, z0, t] at hn
  simp at hn

lemma poly_line (w v : W) :
    ∃ b : ℝ, ∀ t : ℝ, poly g ξ (w+t • v) = poly g ξ v * t^2 + b*t + poly g ξ w := by
  refine ⟨(coeff g ξ)^2 * (g.slice.inv.bil w v + g.slice.inv.bil v w)
    - 2 * g.slice.inv.bil ξ.tail w * g.slice.inv.bil ξ.tail v, fun t => ?_⟩
  simp only [poly, Ray.radicand, Mat.bil_add_left, Mat.bil_add_right,
    Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul]
  ring

def projection (z : Pair) (w : W) := z.2 ⬝ᵥ vel z.1 0 w

lemma factorization {z : Pair} (hg : Temporal z.1) (w : W) :
    poly z.1 z.2 w = projection z w * projection z (-w) := by
  have f (u : W) :
      projection z u = energy z.1 0 u * coeff z.1 z.2 + z.1.slice.inv.bil z.2.tail u := by
    rw [projection, vel_eq hg, dotProduct_add, dotProduct_smul]
    refine congrArg (energy z.1 0 u * coeff z.1 z.2 + ·) ?_
    nth_rw 1 [← X.cons_tail z.2]
    rw [X.dot_cons, mul_zero, zero_add, Mat.bil_eq_dot]
  have e : energy z.1 0 (-w) = energy z.1 0 w := by simp [energy, radicand]
  rw [poly, f, f, e, Mat.bil_neg_right]
  rw [show radicand z.1 0 w = (energy z.1 0 w)^2 from
    (Real.sq_sqrt (radicand_nonneg hg le_rfl w)).symm]
  ring

lemma projection_cont {Z : Type} [TopologicalSpace Z] {p : Z → Pair} {w : Z → W} {x : Z}
    (hg : Temporal (p x).1) (hp : ContinuousAt p x) (hw : ContinuousAt w x) :
    ContinuousAt (fun y => projection (p y) (w y)) x := by
  unfold projection
  refine dot_at hp.snd ?_
  exact ((continuousAt_null_vel hg (w x)).comp_of_eq (hp.fst.prodMk hw) rfl :)

/-- Choose direction of uniformly quantitative nondegeneracy by compactness. -/
lemma direction {S : Set Pair} (hc : IsCompact S)
    (hs : ∀ z ∈ S, Temporal z.1 ∧ z.2 ≠ 0) :
    ∃ C > (0 : ℝ), ∀ z ∈ S, ∃ v : W, ‖v‖ ≤ C ∧ 1 ≤ C * |poly z.1 z.2 v| := by
  apply exists_uniform_of_compact hc
  intro z hz
  obtain ⟨hg, ne⟩ := hs z hz
  obtain ⟨v, hv⟩ := poly_ne hg ne
  let f (y : Pair) := |projection y v * projection y (-v)|
  have e (y : Pair) (hy : y ∈ S) : |poly y.1 y.2 v| = f y :=
    congrArg abs (factorization (hs y hy).1 _)
  have p : 0 < f z := (e z hz) ▸ abs_pos.mpr hv
  have cont : ContinuousAt f z :=
    ((projection_cont hg continuousAt_id continuousAt_const).mul
      (projection_cont hg continuousAt_id continuousAt_const)).abs
  refine ⟨max ‖v‖ (2 / f z), ?_⟩
  filter_upwards [cont.eventually_const_lt (half_lt_self p)] with y hy
  intro hyS B hB
  obtain ⟨nv, low⟩ := max_le_iff.mp hB
  refine ⟨v, nv, ?_⟩
  rw [e y hyS]
  apply le_trans _ (mul_le_mul_of_nonneg_left hy.le ((norm_nonneg _).trans nv))
  linarith only [(div_le_iff₀ p).mp low]

/-! ### Strip volume -/

lemma quad_length {a b c d r : ℝ} (na : a ≠ 0) (nr : 0 ≤ r) (h : 2*d ≤ |a| * r^2)
    {S : Set ℝ} (hs : ∀ t ∈ S, |a*t^2+b*t+c| ≤ d) : volume S ≤ ENNReal.ofReal (4*r) := by
  rcases S.eq_empty_or_nonempty with e | ⟨s, sin⟩
  · rw [e, measure_empty]; exact zero_le
  let u := -s-b/a
  have sub : S ⊆ Metric.closedBall s r ∪ Metric.closedBall u r := by
    intro t ht
    have le : |a*(t-s)*(t-u)| ≤ 2*d := by
      rw [show a*(t-s)*(t-u) = (a*t^2+b*t+c) - (a*s^2+b*s+c) by
        unfold u; field_simp; ring]
      rw [two_mul]
      exact (abs_sub ..).trans (add_le_add (hs t ht) (hs s sin))
    rw [abs_mul, abs_mul, mul_assoc] at le
    simp only [mem_union, Metric.mem_closedBall, Real.dist_eq]
    by_contra! x
    apply not_lt_of_ge (le.trans h)
    rw [sq]
    exact mul_lt_mul_of_pos_left (mul_lt_mul'' x.1 x.2 nr nr) (abs_pos.mpr na)
  apply (measure_mono sub).trans
  apply (measure_union_le ..).trans
  rw [Real.volume_closedBall, Real.volume_closedBall, ← ENNReal.ofReal_add]
  · exact le_of_eq (congrArg _ (by ring))
  all_goals positivity

/-- Fubini on `D = {(t,w) | w + tv ∈ S}`, with time in `[0,1]` and
momentum in a larger ball. At each time the slice is a translate
of our set, while at each momentum we have the 1D bound. -/
lemma slice {S : Set W} (m : MeasurableSet S) {A : ℝ} (b : S ⊆ Metric.closedBall 0 A)
    (v : W) {L R : ℝ} (hv : ‖v‖ ≤ L) (hR : 0 ≤ R)
    (h : ∀ w (T : Set ℝ), (∀ t ∈ T, w+t • v ∈ S) → volume T ≤ ENNReal.ofReal R) :
    volume.real S ≤ volume.real (Metric.closedBall (0 : W) (A+L)) * R := by
  let B := Metric.closedBall (0 : W) (A+L)
  let T := Icc (0 : ℝ) 1
  let D := (fun z : ℝ × W => z.2 + z.1 • v) ⁻¹' S
  have p : MeasurableSet D := m.preimage (by fun_prop)
  have e : ((volume.restrict T).prod (volume.restrict B)) D = volume S := by
    rw [Measure.prod_apply p, setLIntegral_congr_fun measurableSet_Icc (g := fun _ => volume S)]
    · simp
    intro t ht
    have sub : Prod.mk t ⁻¹' D ⊆ B := by
      intro w ws
      have n : ‖w+t • v‖ ≤ A := by simpa using b ws
      rw [← add_sub_cancel_right w (t • v)]
      simp only [B, Metric.mem_closedBall, dist_zero_right]
      exact (norm_sub_le ..).trans (add_le_add n (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv))
    dsimp only
    rw [Measure.restrict_apply' measurableSet_closedBall, inter_eq_left.mpr sub]
    exact measure_preimage_add_right volume (t • v) S
  have est : volume S ≤ ENNReal.ofReal R * volume B := by
    rw [← e, Measure.prod_apply_symm p, ← setLIntegral_const]
    apply lintegral_mono
    intro w
    exact (Measure.restrict_apply_le ..).trans (h w _ (fun _ ws => ws))
  have fin : volume B ≠ ⊤ := (measure_closedBall_lt_top ..).ne
  have r := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) est
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR, mul_comm] at r
  exact r

lemma volume_bound {S : Set Pair} (hc : IsCompact S)
    (hs : ∀ z ∈ S, Temporal z.1 ∧ z.2 ≠ 0) (R : ℝ) :
    ∃ C > (0 : ℝ), ∀ z ∈ S, ∀ δ : ℝ, 0 ≤ δ →
      volume.real {w | ‖w‖ ≤ R ∧ |projection z w| ≤ δ} ≤ C * √δ := by
  obtain ⟨L, lp, low⟩ := direction hc hs
  obtain ⟨b, hb⟩ := (hc.prod (isCompact_closedBall (0 : W) R)).exists_bound_of_continuousOn
    (f := fun p => projection p.1 p.2)
    (fun p hp => (projection_cont (p := Prod.fst) (hs _ hp.1).1 continuousAt_fst
      continuousAt_snd).continuousWithinAt)
  let B := max b 0
  have bp : 0 ≤ B := le_max_right ..
  let M := volume.real (Metric.closedBall (0 : W) (R+L))
  refine ⟨max 1 (M * (4*√(2*B*L))), by positivity, ?_⟩
  intro z hz δ d
  obtain ⟨hg, _⟩ := hs z hz
  obtain ⟨v, nv, hv⟩ := low z hz
  have cont : Continuous (projection z) := continuous_iff_continuousAt.mpr fun x =>
    projection_cont (p := fun _ => z) hg continuousAt_const continuousAt_id
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _))
  rw [mul_assoc, mul_assoc 4]
  refine slice ?_ (fun w h => by simpa using h.1) v nv (by positivity) ?_
  · exact ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le cont.abs continuous_const)).measurableSet
  intro w T h
  obtain ⟨a, e⟩ := poly_line (g := z.1) (ξ := z.2) w v
  have nz : poly z.1 z.2 v ≠ 0 := by
    intro bad
    rw [bad, abs_zero, mul_zero] at hv
    exact not_le.mpr zero_lt_one hv
  refine quad_length (b := a) (c := poly z.1 z.2 w) (d := δ * B) nz (by positivity) ?_ ?_
  · rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt d]
    linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg d bp)]
  · intro t ht
    obtain ⟨hw, hp⟩ := h t ht
    rw [← e, factorization hg, abs_mul]
    refine mul_le_mul hp ?_ (abs_nonneg _) d
    have hmem : -(w+t • v) ∈ Metric.closedBall 0 R := by
      rwa [Metric.mem_closedBall, dist_zero_right, norm_neg]
    exact (hb (z, _) ⟨hz, hmem⟩).trans (le_max_left ..)

def pairs (K : ℝ) : Set Pair :=
  {g | Temporal g ∧ temporalSize g ≤ K} ×ˢ Metric.sphere 0 1

lemma compact (K : ℝ) : IsCompact (pairs K) :=
  (isCompact_temporal ..).prod (isCompact_sphere ..)

lemma good {K : ℝ} : ∀ z ∈ pairs K, Temporal z.1 ∧ z.2 ≠ 0 := by
  intro z hz
  have n := hz.2
  exact ⟨hz.1.1, fun e => by simp [e] at n⟩

def lower (z : Pair) : Pair := (z.1, z.1.mv z.2)

lemma lower_cont : Continuous lower :=
  continuous_fst.prodMk Mat.smooth_mv.continuous

lemma lower_good {K : ℝ} : ∀ z ∈ lower '' pairs K, Temporal z.1 ∧ z.2 ≠ 0 := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hg, ne⟩ := good z hz
  exact ⟨hg, fun e => ne (Mat.mv_injective hg.lorentz.det (e.trans z.1.mv_zero.symm))⟩

lemma project_lower (hg : Temporal g) (b : A) (w : W) :
    cov g 0 w ⬝ᵥ b = projection (lower (g, b)) w := by
  rw [dotProduct_comm, ← mv_vel hg, ← Mat.dot_tp_mv, hg.lorentz.symm.tp_eq, dotProduct_comm]
  rfl

end Strip

open Strip

-- end internal

public theorem cov_strip (K R : ℝ) :
    ∃ C > (0 : ℝ), ∀ g : Mat (3+1), Temporal g → temporalSize g ≤ K →
      ∀ b : X (3+1), ‖b‖ = 1 → ∀ δ : ℝ, 0 ≤ δ →
        volume.real {ξ : X 3 | ‖ξ‖ ≤ R ∧ |cov g 0 ξ ⬝ᵥ b| ≤ δ} ≤ C * √δ := /-impl-/ by
  obtain ⟨C, p, bound⟩ := volume_bound ((compact K).image lower_cont) lower_good R
  refine ⟨C, p, fun g hg hK b hb δ hd => ?_⟩
  simp only [project_lower hg]
  have mem : (g, b) ∈ pairs K := ⟨⟨hg, hK⟩, by simpa using hb⟩
  exact (bound _ (mem_image_of_mem lower mem) δ hd :)

public theorem vel_strip (K R : ℝ) :
    ∃ C > (0 : ℝ), ∀ g : Mat (3+1), Temporal g → temporalSize g ≤ K →
      ∀ b : X (3+1), ‖b‖ = 1 → ∀ δ : ℝ, 0 ≤ δ →
        volume.real {ξ : X 3 | ‖ξ‖ ≤ R ∧ |b ⬝ᵥ vel g 0 ξ| ≤ δ} ≤ C * √δ := /-impl-/ by
  obtain ⟨C, p, bound⟩ := volume_bound (compact K) good R
  refine ⟨C, p, fun g hg hK b hb δ hd => ?_⟩
  have mem : (g, b) ∈ pairs K := ⟨⟨hg, hK⟩, by simpa using hb⟩
  exact (bound _ mem δ hd :)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
