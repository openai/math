module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Venue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Flags
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
Pencil FS weights and caps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
open BSD.Common CategoryTheory Set Filter Topology BSD.P2


open scoped BSD.Common.Analytic ComplexConjugate
open BasisRatio Metric
open Real (exp sqrt)
namespace Propagation


lemma one_le_spanFS (z : ℂ) : 1 ≤ spanFS z :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

lemma spanFS_pos (z : ℂ) : 0 < spanFS z := one_pos.trans_le (one_le_spanFS z)

lemma norm_le_spanFS (z : ℂ) : ‖z‖ ≤ spanFS z :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left one_pos.le)

lemma sq_spanFS (z : ℂ) : spanFS z ^ 2 = 1 + ‖z‖^2 := Real.sq_sqrt (by positivity)

lemma spanFS_cross {z w : ℂ} (h : z*w = 1) : spanFS z * ‖w‖ = spanFS w := by
  apply (sq_eq_sq₀ (mul_nonneg (spanFS_pos z).le (norm_nonneg _)) (spanFS_pos w).le).mp
  rw [mul_pow, sq_spanFS, sq_spanFS, add_mul, ← mul_pow, ← norm_mul,h]
  simp [add_comm]

@[fun_prop] lemma continuous_spanFS : Continuous spanFS := by
  unfold spanFS
  fun_prop

/-- FS-linear form norming at x. -/
def capAt (x z : ℂ) := (1 + conj x * z) / (spanFS x)

lemma capAt_analytic (x z : ℂ) : AnalyticAt ℂ (capAt x) z :=
  (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div_const

lemma capAt_sq (x z : ℂ) :
    ‖capAt x z‖^2 = spanFS z ^ 2 - ‖z-x‖^2 / spanFS x ^ 2 := by
  rw [capAt,norm_div,Complex.norm_real,Real.norm_of_nonneg (spanFS_pos x).le,div_pow]
  have := spanFS_pos x
  field_simp
  rw [sq_spanFS, sq_spanFS]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

lemma norm_capAt_self (x : ℂ) : ‖capAt x x‖ = spanFS x :=
  (sq_eq_sq₀ (norm_nonneg _) (spanFS_pos x).le).mp (by simp [capAt_sq])

lemma norm_capAt_lt {x z : ℂ} (h : z ≠ x) : ‖capAt x z‖ < spanFS z :=
  (sq_lt_sq₀ (norm_nonneg _) (spanFS_pos z).le).mp (by
    rw [capAt_sq]
    have := spanFS_pos x
    have : 0 < ‖z-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    exact sub_lt_self _ (by positivity))

lemma norm_capAt_le (x z : ℂ) : ‖capAt x z‖ ≤ spanFS z := by
  rcases eq_or_ne z x with rfl|h
  · exact (norm_capAt_self _).le
  · exact (norm_capAt_lt h).le

variable {D : Type} [TopologicalSpace D]

lemma plate_of_cap {v : ℂ → D} {t : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn v (closedBall 0 r)) (ho : map v (𝓝 0) = 𝓝 (v 0))
    (ha : AnalyticOnNhd ℂ t (closedBall 0 r))
    (hne : ∀ z, ‖z‖ = r → t z ≠ t 0) :
    ∃ p : PlateDisk D, p.val = v ∧ p.r = r ∧ ∃ ε > 0, Cap p ε t := by
  let g := capAt (t 0)
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun x => (capAt_analytic _ x).continuousAt
  obtain ⟨u,w,hu,_,hu0,hw,h⟩ := generalized_tube_lemma
    (s:={(0:ℝ)}) isCompact_singleton
    ((isCompact_sphere (0:ℂ) r).image_of_continuousOn
      (ha.continuousOn.mono sphere_subset_closedBall))
    (n:={p : ℝ × ℂ | exp (2*p.1) * ‖g p.2‖ < spanFS p.2 * exp (-p.1)})
    (isOpen_lt (by fun_prop) (by fun_prop)) (by
      rintro ⟨a,b⟩ ⟨ha,z,hz,rfl⟩
      obtain rfl := mem_singleton_iff.mp ha
      simpa [g] using norm_capAt_lt (hne z (by simpa using hz)))
  obtain ⟨ε,hεu,hε⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (hu.eventually_mem (hu0 (mem_singleton _)))).and self_mem_nhdsWithin
    (f:=𝓝[>] (0:ℝ))).exists
  let c (z : ℂ) := (exp (2*ε) : ℂ) * g (t z)
  have cn z : ‖c z‖ = exp (2*ε) * ‖g (t z)‖ := by
    rw [show c z = _ from rfl, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have ca : AnalyticOnNhd ℂ c (closedBall 0 r) :=
    fun z hz => analyticAt_const.mul ((capAt_analytic _ _).comp (ha z hz))
  let heart := closedBall 0 r ∩ {z | spanFS (t z) < ‖c z‖ * exp (-ε)}
  have h0 := mem_closedBall_self (x:=(0:ℂ)) hr.le
  have hh : heart ∈ 𝓝 0 := inter_mem (closedBall_mem_nhds _ hr)
    (Filter.Tendsto.eventually_lt ((continuous_spanFS.continuousAt).comp (ha 0 h0).continuousAt)
      ((ca 0 h0).continuousAt.norm.mul continuousAt_const) (by
        dsimp only [Function.comp_apply, Pi.mul_apply]
        rw [cn, mul_comm _ ‖_‖, mul_assoc, ← Real.exp_add, show 2*ε+-ε=ε by ring]
        simpa [g,norm_capAt_self] using
          lt_mul_of_one_lt_right (spanFS_pos (t 0)) (Real.one_lt_exp_iff.mpr hε)))
  refine ⟨⟨v,r,hr,hc,heart,inter_subset_left,ho ▸ image_mem_map hh⟩,rfl,rfl,ε,hε,c,ca,
    fun _ hz => hz.2.le,fun z hz => ?_⟩
  rw [cn]
  exact le_of_lt (h (a:=(ε,t z)) ⟨hεu, hw ⟨z,(mem_sphere_zero_iff_norm).mpr hz,rfl⟩⟩)

lemma Cap.shrink {p : PlateDisk D} {t : ℂ → ℂ} {ε δ : ℝ} (h : Cap p ε t) (he : δ ≤ ε) :
    Cap p δ t := by
  have e := Real.exp_le_exp.mpr (neg_le_neg he)
  obtain ⟨c,hc,h₁,h₂⟩ := h
  exact ⟨c,hc,fun z hz => (h₁ z hz).trans (mul_le_mul_of_nonneg_left e (norm_nonneg _)),
    fun z hz => (h₂ z hz).trans (mul_le_mul_of_nonneg_left e (spanFS_pos _).le)⟩

lemma ratio_cross {R : Type} [CommRing R] {X : Sch R} {L : LineBundle X}
    {s t : L.Section} {σ : R →+* ℂ} {x : X.pt σ} (hs : On s x) (ht : On t x) :
    ratio s t x * ratio t s x = 1 := by
  rw [ratio_pow_one t, ← pow_one (ratio s t x), ← gr_change _ hs ht,
    ← ratio_pow_one,ratio_ok _ hs, coord_framed]

lemma finite_ratio {T : Tower} (S : DivTable T) (τ : Emb) (c : ℂ) :
    {x : T.C.pt τ | On S.low x ∧ ratio S.low T.refLow x = c}.Finite := by
  let s := S.low.bc τ
  let t := T.refLow.bc τ
  have h : t - c • s ≠ 0 := by
    intro e
    let a : S.I := Classical.ofNonempty
    have hs : s.app (f := RingHom.id ℂ) (S.here τ a) = 0 :=
      not_not.mp (mt (on_field _ _).mpr (S.off τ a))
    have ht : t.app (f := RingHom.id ℂ) (S.here τ a) ≠ 0 :=
      (on_field _ _).mp (S.ref_here τ a)
    simp [sub_eq_zero.mp e, hs] at ht
  apply (LineBundle.Section.finite_vanish h).subset
  rintro x ⟨hs,hc⟩
  have hs' : On s (f:=RingHom.id ℂ) x := hs
  change ratio s t x = c at hc
  refine not_not.mp (mt (on_field _ _).mpr (mt (ratio_ne _ hs').mpr (not_not.mpr ?_)))
  rw [ratio_ok _ hs', LineBundle.Total.coord_sub, ← ratio_ok, hc]
  simp [coord_framed]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation
