module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Base
import Mathlib.Algebra.Polynomial.Identities

noncomputable section
@[expose] public section

/-!
# Elementary simple-root estimates
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Cyc

open Polynomial Common.Hodge

variable {p : Nat.Primes} {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma slope (f : (LocalInt K)[X]) {x y : LocalInt K}
    (h : valp p ((derivative f).eval x).val < valp p (y-x).val) :
    valp p (f.eval y - f.eval x).val =
      valp p ((derivative f).eval x).val + valp p (y-x).val := by
  obtain ⟨k,e⟩ := f.binomExpansion x (y-x)
  rw [add_sub_cancel] at e
  let d := (derivative f).eval x
  have he : f.eval y - f.eval x = (d + k*(y-x)) * (y-x) := by
    rw [e]
    unfold d
    ring
  rw [he]
  change valp p ((d.val + k.val * (y-x).val) * _) = _
  rw [(valp p).map_mul, (valp p).map_add_eq_of_lt_left]
  rw [(valp p).map_mul]
  exact h.trans_le (le_add_of_nonneg_left ((valp_nonneg p).mpr k.property))

private lemma local_unique (f : (LocalInt K)[X]) (x : LocalInt K) {y z : LocalInt K}
    (hy : valp p ((derivative f).eval x).val < valp p (x-y).val)
    (hz : valp p ((derivative f).eval x).val < valp p (x-z).val)
    (he : f.eval y = f.eval z) : y = z := by
  let w := (valp p).comap (localSubring K).subtype
  let d (x) := (derivative f).eval x
  have hdy : w (d y) = w (d x) := by
    obtain ⟨b,hb⟩ := (derivative f).evalSubFactor x y
    rw [show d y = d x - b * (x-y) by rw [← hb]; simp [d]]
    apply w.map_sub_eq_of_lt_left
    rw [w.map_mul]
    exact hy.trans_le (le_add_of_nonneg_left ((valp_nonneg p).mpr b.property))
  have h : w (d y) < w (z-y) := by
    rw [hdy, show z-y = (x-y)-(x-z) by ring]
    apply lt_of_lt_of_le _ (w.map_sub (x-y) (x-z))
    exact lt_inf_iff.mpr ⟨hy, hz⟩
  have hv : w (f.eval z - f.eval y) = w (d y) + w (z-y) := slope f h
  rw [he, sub_self, w.map_zero] at hv
  have ht : w (d y) ≠ ⊤ := (h.trans_le le_top).ne
  have hi : w (z-y) = ⊤ := (WithTop.add_eq_top.mp hv.symm).resolve_left ht
  exact (sub_eq_zero.mp (Subtype.ext ((valp p).zero_iff.mp hi))).symm

private lemma near (f : K[X]) (hf : f.Splits) (x : K) {r : ℝ}
    (ht : valp p ((derivative f).eval x) < ↑r)
    (he : ↑(r+r) ≤ valp p (f.eval x)) :
    ∃ y, f.eval y = 0 ∧ ↑r ≤ valp p (x-y) := by
  classical
  let w := valp (K := K) p
  by_contra! hn
  have hx : f.eval x ≠ 0 := fun h => by simpa using hn x h
  have hs (s : Multiset K) (h : ∀ y ∈ s, w (x-y) < ↑r) :
      ↑(-r) ≤ w (s.map (fun y => 1 / (x-y))).sum := by
    induction s using Multiset.induction with
    | empty => simp
    | cons y s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons]
      apply le_trans _ (w.map_add _ _)
      refine le_min ?_ (ih fun _ hy => h _ (by simp [hy]))
      have hy := h y (by simp)
      have hne : w (x-y) ≠ ⊤ := (hy.trans_le le_top).ne
      apply (WithTop.add_le_add_iff_right hne).mp
      rw [← w.map_mul, one_div_mul_cancel (w.ne_top_iff.mp hne), w.map_one]
      exact (add_le_add le_rfl hy.le).trans (by rw [← WithTop.coe_add, neg_add_cancel]; rfl)
  rw [hf.eval_derivative_eq_eval_mul_sum hx, AddValuation.map_mul] at ht
  have lb := add_le_add he (hs f.roots fun y hy => hn y (mem_roots'.mp hy).2)
  rw [← WithTop.coe_add, add_neg_cancel_right] at lb
  exact ht.not_ge lb

/-- Newton ball in an algebraically closed field. -/
lemma newton [IsAlgClosed K] (f : (LocalInt K)[X]) (x : LocalInt K) {r : ℝ}
    (ht : valp p ((derivative f).eval x).val < ↑r)
    (he : ↑(r+r) ≤ valp p (f.eval x).val) :
    ∃! y, f.eval y = 0 ∧ ↑r ≤ valp p (x-y).val := by
  let i := (localSubring K).subtype
  obtain ⟨y, hy, h⟩ := near (p := p) (r := r) (f.map i) (IsAlgClosed.splits _) (i x)
    (by rw [derivative_map, eval_map_apply]; exact ht)
    (by rw [eval_map_apply]; exact he)
  have yn : ‖y‖ ≤ 1 := by
    have hv : 0 ≤ valp p (i x-y) :=
      ((valp_nonneg p).mpr ((derivative f).eval x).property).trans (ht.le.trans h)
    rw [show y = i x - (i x-y) by ring, ← valp_nonneg p]
    exact (le_min ((valp_nonneg p).mpr x.property) hv).trans ((valp p).map_sub _ _)
  let z : LocalInt K := ⟨y, yn⟩
  have hz : f.eval z = 0 := by
    apply Subtype.ext
    change i _ = 0
    rw [← eval_map_apply]; exact hy
  exact ⟨z, ⟨hz,h⟩, fun _ h' =>
    local_unique _ _ (ht.trans_le h'.2) (ht.trans_le h) (h'.1.trans hz.symm)⟩

end BSD.P3.Cyc

/-!
# Motion and approximation

For a separable layer element, agreement near 1 to cyclotomic level n gives
valuation agreement through p^n (in fact depth·p^n−O(1)). Its sharp coordinate
at n can be approximated through valuation 1/2 by an algebraic local element
fixed under the same Galois neighborhood.

The fixed neighborhood here is independent of n. In use it contains the
subgroup over a fixed finite global level; the additional cyclotomic
condition is fixing μ_{p^n}.
-/

namespace BSD.P3.Cyc

open Topology Filter Polynomial
open Common Common.Hodge

variable {p : Nat.Primes}

abbrev Formula := (ℤ[X])[X]

namespace Formula

variable {R R' : Type*} [CommRing R] [CommRing R']

def assign (u : R) : ℤ[X] →+* R :=
  eval₂RingHom (Int.castRingHom _) u

def realize (P : Formula) (u : R) : R[X] :=
  P.map (assign u)

lemma map_realize (P : Formula) (f : R →+* R') (u : R) :
    (P.realize u).map f = P.realize (f u) := by
  unfold realize
  rw [Polynomial.map_map]
  congr 1
  exact Polynomial.ringHom_ext' (Subsingleton.elim _ _) (by simp [assign])

lemma map_eval (P : Formula) (f : R →+* R') (u : R) (x) :
    f ((P.realize u).eval x) = (P.realize (f u)).eval (f x) := by
  rw [← P.map_realize, eval_map_apply]

lemma map_eval_derivative (P : Formula) (f : R →+* R') (u : R) (x) :
    f ((derivative (P.realize u)).eval x) =
      (derivative (P.realize (f u))).eval (f x) := by
  rw [← P.map_realize, derivative_map, eval_map_apply]

end Formula

private def O : LocalInt (F p) →+* TiltInt p :=
  ((F p).subtype.comp (localSubring _).subtype).codRestrict
    (localSubring _) (fun x => x.property)

private lemma integral_formula {x : TiltInt p} (hx : x.val ∈ sep (F p)) :
    ∃ P : (LocalInt (F p))[X],
      (P.map O).eval x = 0 ∧ (derivative (P.map O)).eval x ≠ 0 := by
  let g := minpoly (F p) x.val
  have hs : g.Separable := hx
  let i := (F p).subtype
  let f := (localSubring (Tilt p)).subtype
  have hg : g.eval₂ i (f x) = 0 := minpoly.aeval _ _
  let M := nonZeroDivisors (LocalInt (F p))
  let P := IsLocalization.integerNormalization M g
  obtain ⟨b,b0,h⟩ := IsLocalization.integerNormalization_spec M g
  have hb : i b.val ≠ 0 := fun e => nonZeroDivisors.ne_zero b0 (Subtype.ext (Subtype.ext e))
  have hp : (P.map O).map f = C (i b.val) * g.map i := by
    rw [Polynomial.map_map, show f.comp O = i.comp (algebraMap _ _) from rfl,
      ← Polynomial.map_map, h, ← IsScalarTower.algebraMap_smul (F p) b g, smul_eq_C_mul,
      Polynomial.map_mul, map_C]
    rfl
  refine ⟨P, Subtype.ext ?_, ?_⟩
  · change f _ = 0
    rw [← eval_map_apply, hp, eval_mul, eval_map, hg, mul_zero]
  · intro he
    have := congrArg f he
    rw [map_zero, ← eval_map_apply, ← derivative_map, hp, derivative_C_mul,
      eval_mul, eval_C, derivative_map, eval_map] at this
    exact mul_ne_zero hb (hs.eval₂_derivative_ne_zero i hg) this

private lemma lift_formula (P : (LocalInt (F p))[X]) (r : ℝ) :
    ∃ Q : Formula, (Q.realize (epsilon p)).map (trunc p r) = (P.map O).map (trunc p r) := by
  let E := Formula.assign (epsilon p)
  simp only [Formula.realize, Polynomial.map_map]
  apply (lifts_iff_set_range _).mp
  rw [lifts_iff_coeff_lifts]
  intro n
  let x := P.coeff n
  let i := ZMod.castHom (dvd_refl (p:ℕ)) (TiltInt p)
  obtain ⟨g,hg⟩ := completeBase_precision i (show 0 < v (param p) by simp [v_param, depth_pos])
    (param_ne_zero p) (show (O x).val ∈ _ from F_le_completeBase i x.val.property) r
  rw [coeff_map, RingHom.comp_apply, trunc_eq_iff.mpr hg]
  have h : g.eval₂ i (param p) ∈ E.range := by
    clear hg
    induction g using Polynomial.induction_on with
    | C c =>
      rw [eval₂_C, ← ZMod.natCast_zmod_val c, map_natCast]
      exact natCast_mem _ _
    | add f g hf hg =>
      rw [eval₂_add]
      exact add_mem hf hg
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, eval₂_mul, eval₂_X]
      refine mul_mem ih ⟨X-1, ?_⟩
      simp [param, E, Formula.assign]
  obtain ⟨a,ea⟩ := h
  exact ⟨a, congrArg (trunc p r) ea⟩

/-- The simple root relation can be expressed using ε to any precision,
with uniform derivative valuation. -/
lemma exists_formula {x : TiltInt p} (hx : x.val ∈ sep (F p)) :
    ∃ d : ℝ, ∀ r : ℝ, ∃ Q : Formula, ↑r ≤ v ((Q.realize (epsilon p)).eval x) ∧
      v ((derivative (Q.realize (epsilon p))).eval x) = ↑d := by
  obtain ⟨P,hP,hd⟩ := integral_formula hx
  obtain ⟨d,hd⟩ := v_real hd
  refine ⟨d, fun r => ?_⟩
  obtain ⟨Q,hQ⟩ := lift_formula P (max r (d+1))
  refine ⟨Q, le_trans (WithTop.coe_le_coe.mpr (le_max_left r (d+1))) ?_, ?_⟩
  · rw [← trunc_zero, ← eval_map_apply, hQ, eval_map_apply, hP, map_zero]
  · rw [← hd]
    apply v_eq_of_lt_sub
    refine lt_of_lt_of_le (hd.trans_lt (WithTop.coe_lt_coe.mpr
      (show d < max r (d+1) from lt_max_of_lt_right (by linarith)))) ?_
    rw [← trunc_eq_iff, ← eval_map_apply, ← derivative_map, ← hQ, derivative_map, eval_map_apply]

/-- Cyclotomic congruence to 1. -/
def Cong (n : ℕ) (g : Gp p) : Prop :=
  PadicInt.toZModPow n (cyc ℚ_[p] p g : ℤ_[p]) = 1

lemma epsPow_cong {n} {g : Gp p} (h : Cong n g) (a : ℤ_[p]) :
    ↑((p:ℕ)^n * depth p) ≤ v (g • epsPow p a - epsPow p a) := by
  unfold Cong at h
  rw [smul_epsPow, v_epsPow_ge, map_mul, h, one_mul]

private lemma van_motion {t : TiltInt p} {P : Formula}
    {n : ℕ} {g : Gp p}
    (hP : ↑((p:ℕ)^n * depth p) ≤ v ((P.realize (epsilon p)).eval t)) (h : Cong n g) :
    ↑((p:ℕ)^n * depth p) ≤ v ((P.realize (epsilon p)).eval (g • t)) := by
  let f := trunc (K := Tilt p) p ((p:ℕ)^n * depth p)
  let σ := MulSemiringAction.toRingHom (Gp p) (TiltInt p) g
  let f' := f.comp σ
  have e : f' (epsilon p) = f (epsilon p) := trunc_eq_iff.mpr (epsPow_cong h 1)
  apply trunc_zero.mp
  rw [P.map_eval f, ← e]
  change (P.realize _).eval (f' t) = 0
  rw [← P.map_eval]
  apply trunc_zero.mpr
  change _ ≤ v (g • _)
  rwa [v_smul]

lemma motion [ContinuousSMul (Gp p) (TiltInt p)]
    {t : TiltInt p} (ht : t.val ∈ sep (F p)) :
    ∃ C : ℝ, ∀ᶠ g : Gp p in 𝓝 1, ∀ n, Cong n g →
      ↑((p:ℕ)^n * depth p - C) ≤ v (g • t - t) := by
  obtain ⟨C,H⟩ := exists_formula ht
  use C
  have hu : Tendsto (fun g : Gp p => g • t) (𝓝 1) (𝓝 t) := by
    nth_rw 2 [← one_smul (Gp p) t]
    exact (continuous_id'.smul (continuous_const (y := t))).tendsto (1 : Gp p)
  filter_upwards [hu.eventually (eventually_v_sub (C+1) t)] with g hg n hn
  obtain ⟨P,hP,hC⟩ := H ((p:ℕ)^n * depth p)
  let f := P.realize (epsilon p)
  have e : v (f.eval (g • t) - f.eval t) =
      v ((derivative f).eval t) + v (g • t - t) := by
    apply slope
    change v ((derivative f).eval t) < v (g • t - t)
    rw [hC]
    exact (WithTop.coe_lt_coe.mpr (show C < C+1 by linarith)).trans_le hg
  rw [hC] at e
  apply (WithTop.add_le_add_iff_left (x := (C : WithTop ℝ)) WithTop.coe_ne_top).mp
  rw [← e, ← WithTop.coe_add, add_sub_cancel]
  exact (le_min (van_motion hP hn) hP).trans (v.map_sub _ _)

lemma pow_depth (p : Nat.Primes) :
    Tendsto (fun n : ℕ => (p : ℕ)^n * depth p) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (p_gt p)).atTop_mul_const (depth_pos p)

lemma eventually_stab [ContinuousSMul (Gp p) (TiltInt p)]
    {t : TiltInt p} (ht : t.val ∈ sep (F p)) :
    ∀ᶠ g : Gp p in 𝓝 1, cyc ℚ_[p] p g = 1 → g • t = t := by
  obtain ⟨C,hC⟩ := motion ht
  filter_upwards [hC] with g hg he
  by_contra hn
  obtain ⟨r,hr⟩ := v_real (sub_ne_zero.mpr hn)
  obtain ⟨n, hn⟩ := ((pow_depth p).eventually (eventually_gt_atTop (r+C))).exists
  have := hg n (by simp [Cong, he])
  rw [hr, WithTop.coe_le_coe, sub_le_iff_le_add] at this
  exact hn.not_ge this

lemma exists_motion [ContinuousSMul (Gp p) (TiltInt p)]
    {t : TiltInt p} (ht : t.val ∈ sep (F p)) :
    ∃ U ∈ 𝓝 (1 : Gp p), ∀ᶠ n in atTop, ∀ g ∈ U, Cong n g →
      ↑(((p : ℕ) : ℝ)^n) ≤ v (g • t - t) := by
  obtain ⟨C,hC⟩ := motion ht
  refine ⟨_, hC, ?_⟩
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt (p_gt p)).atTop_mul_const
      (sub_pos.mpr (one_lt_depth p))).eventually (eventually_ge_atTop C)] with n hn g hg e
  refine le_trans ?_ (hg n e)
  rw [WithTop.coe_le_coe]
  linarith

private def lifts (p : Nat.Primes) (n : ℕ) := slice n (epsPow p 1)

private lemma derivative_control (P : Formula) (n : ℕ) (t : TiltInt p) {r : ℝ} (hr : r ≤ 1) :
    ↑r ≤ Cp.v ((derivative (P.realize (lifts p n))).eval (slice n t)).val ↔
      ↑((p : ℕ)^n*r) ≤ v ((derivative (P.realize (epsilon p))).eval t) := by
  rw [← sliceCut_zero n hr, P.map_eval_derivative, ← trunc_eq_zero, P.map_eval_derivative]
  rfl

private lemma through_one {P : Formula} {t : TiltInt p}
    (n : ℕ) (he : ↑(((p:ℕ):ℝ)^n*1) ≤ v ((P.realize (epsilon p)).eval t)) :
    1 ≤ Cp.v ((P.realize (lifts p n)).eval (slice n t)).val := by
  rw [← sliceCut_zero n le_rfl, P.map_eval] at he
  rw [← WithTop.coe_one, ← trunc_eq_zero, P.map_eval]
  exact he

private lemma smul_lifts {n : ℕ} {g : Gp p} (h : Cong n g) :
    g • lifts p n = lifts p n := by
  apply Subtype.ext
  rw [CpInt.coe_smul, lifts, slice_epsPow, Cp.smul_algebraMap, apply_zetaPow]
  unfold Cong at h
  unfold zetaPow
  rw [map_mul, h, one_mul]

private lemma smul_eval_zero {n : ℕ} {g : Gp p} (h : Cong n g) {P : Formula} {x : CpInt p}
    (hx : (P.realize (lifts p n)).eval x = 0) :
    (P.realize (lifts p n)).eval (g • x) = 0 := by
  let f := MulSemiringAction.toRingHom (Gp p) (CpInt p) g
  have e : f (lifts p n) = lifts p n := smul_lifts h
  have hz := congrArg f hx
  rw [map_zero, P.map_eval, e] at hz
  exact hz

private lemma root_alg {n : ℕ} {P : Formula} {y : CpInt p}
    (hp : P.realize (lifts p n) ≠ 0) (hy : (P.realize (lifts p n)).eval y = 0) :
    ∃ b : PadicAlgCl p, algebraMap _ (Cp p) b = y.val := by
  let i := (localSubring (Cp p)).subtype
  let j := algebraMap (PadicAlgCl p) (Cp p)
  let g := P.realize (zetaPow p n 1)
  have hm : g.map j = (P.realize (lifts p n)).map i := by
    dsimp only [g]
    rw [P.map_realize, P.map_realize,
      show i (lifts p n) = j (zetaPow p n 1) from slice_epsPow n 1]
  have hn : g ≠ 0 := by
    intro h
    apply hp
    apply Polynomial.map_injective i Subtype.val_injective
    rw [← hm, h, Polynomial.map_zero, Polynomial.map_zero]
  have ha : IsAlgebraic (PadicAlgCl p) (i y) := by
    refine ⟨g, hn, ?_⟩
    rw [← eval_map_algebraMap, hm, eval_map_apply, hy, map_zero]
  apply IntermediateField.mem_bot.mp
  exact ha.isIntegral.mem_intermediateField_of_minpoly_splits ((IsAlgClosed.splits _).map _)

theorem approx [ContinuousSMul (Gp p) (TiltInt p)]
    {t : TiltInt p} (ht : t.val ∈ sep (F p)) :
    ∃ U ∈ 𝓝 (1 : Gp p), ∀ᶠ n in atTop, ∃ y : PadicAlgCl p,
      ‖y‖ ≤ 1 ∧
      ↑(1/2 : ℝ) ≤ Cp.v ((slice n t).val - algebraMap _ _ y) ∧
      ∀ g, (g ∈ U ∨ g • t = t) → Cong n g → g y = y := by
  obtain ⟨d,H⟩ := exists_formula ht
  obtain ⟨U,hU,hm⟩ := exists_motion ht
  refine ⟨U,hU, ?_⟩
  filter_upwards [hm, ((tendsto_pow_atTop_atTop_of_one_lt (p_gt p)).atTop_mul_const
    (by norm_num : (0:ℝ)<1/2)).eventually (eventually_gt_atTop d)] with n hn hnd
  obtain ⟨P,hP,hd⟩ := H (((p:ℕ):ℝ)^n*1)
  let f := P.realize (lifts p n)
  let x := slice n t
  have hf : Cp.v ((derivative f).eval x).val < ↑(1/2 : ℝ) := by
    rw [← not_le, derivative_control _ _ _ (by norm_num), hd, WithTop.coe_le_coe]
    exact hnd.not_ge
  obtain ⟨z, ⟨hz,hxz⟩, hu⟩ := newton f x hf (by
    norm_num; exact through_one n hP)
  have hne : f ≠ 0 := by
    intro he
    simp [he] at hf
  obtain ⟨y,hy⟩ := root_alg hne hz
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [← norm_algebraMap' (Cp p), hy]
    exact z.property
  · rw [hy]
    exact hxz
  intro g hg hc
  apply (algebraMap _ (Cp p)).injective
  rw [← Cp.smul_algebraMap, hy]
  suffices g • z = z from congrArg Subtype.val this
  apply hu
  refine ⟨smul_eval_zero hc hz, ?_⟩
  have hgx : ↑(1/2 : ℝ) ≤ Cp.v ((g • x).val - x.val) := by
    dsimp only [x]
    apply le_trans (WithTop.coe_le_coe.mpr (by norm_num : (1:ℝ)/2 ≤ 1))
    rw [← slice_smul, slice_diff n le_rfl, mul_one]
    rcases hg with hg|hg
    · exact hn g hg hc
    · simp [hg]
  have hge : ↑(1/2 : ℝ) ≤ Cp.v ((g • x).val - (g • z).val) := by
    apply le_trans hxz
    rw [CpInt.coe_smul, CpInt.coe_smul, ← smul_sub, valp_le_valp_iff]
    exact (by simpa using dist_smul g (x.val - z.val) 0 :
      ‖g • (x.val - z.val)‖ = ‖x.val-z.val‖).le
  have hh := (le_min hge hgx).trans (Cp.v.map_sub _ _)
  rw [sub_sub_sub_cancel_left] at hh
  exact hh

end BSD.P3.Cyc

end OAI.NumberTheory.BirchSwinnertonDyer
