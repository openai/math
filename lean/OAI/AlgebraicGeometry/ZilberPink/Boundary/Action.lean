/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Analysis.SpecialFunctions.Complex.Circle
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Setup
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Multiplicative action on X

Via the central step translations. Since step(1) is in Γ and Γ commutes
with all steps, this is well-defined with multiplicative parameter.
Stabilizers finite. Holomorphic.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Filter Topology Analytic
open scoped PointedDomain
variable [Needs] [DomainLaws]
open AG
variable {S} {s : System} (T : Setup S s)

section
omit [Needs] [DomainLaws]

def wind (z : ℂ) := Complex.exp (tatePeriod * z)
def blog (z : ℂ) := Complex.log z / tatePeriod

lemma wind_add (z w) : wind (z+w) = wind z * wind w := by
  rw [wind,mul_add,Complex.exp_add]
  rfl

lemma wind_zero : wind 0 = 1 := by rw [wind,mul_zero,Complex.exp_zero]

lemma wind_ne (z) : wind z ≠ 0 := Complex.exp_ne_zero _

lemma wind_blog {z} (hz : z ≠ 0) : wind (blog z) = z := by
  rw [wind,blog,mul_div_cancel₀ _ tatePeriod_ne_zero,Complex.exp_log hz]

lemma wind_eq (x y) : wind x = wind y ↔ ∃ n : ℤ, x = y + n := by
  rw [wind,wind,Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  rw [← tatePeriod,mul_comm _ tatePeriod,← mul_add,
    mul_right_inj' tatePeriod_ne_zero]

lemma wind_pow (z) (n : ℕ) : wind z ^ n = wind (n*z) := by
  rw [wind,wind,← Complex.exp_nat_mul,mul_left_comm]

lemma wind_section {t} (ht : t ≠ 0) :
    ∃ f, HolAt f t ∧ ∀ᶠ u in 𝓝 t, wind (f u) = u := by
  refine ⟨fun u => blog (u/t) + blog t, holAt_iff.mpr ?_,?_⟩
  · exact (((analyticAt_id.div analyticAt_const ht).clog (by simp [ht])).div
      analyticAt_const tatePeriod_ne_zero).add analyticAt_const
  filter_upwards [eventually_ne_nhds ht] with u hu
  rw [wind_add,wind_blog (div_ne_zero hu ht),wind_blog ht,div_mul_cancel₀ _ ht]

lemma wind_infinite : (range (fun t : ℚ => wind t)).Infinite := by
  let f (n : ℕ+) : ℚ := 1 / n.val
  have h (n : ℕ+) : IsPrimitiveRoot (wind (f n)) n.val := by
    simpa [wind,f,tatePeriod,div_eq_mul_inv] using Complex.isPrimitiveRoot_exp _ n.ne_zero
  have hi : Function.Injective (fun n => wind (f n)) :=
    fun a b (e : wind (f a) = wind (f b)) => Subtype.ext ((h a).unique (e.symm ▸ h b))
  exact (infinite_range_of_injective hi).mono (by rintro _ ⟨n,rfl⟩; exact ⟨_,rfl⟩)

end
/-- Fixed, non-holomorphic lift. -/
def up (x : T.X) := Function.surjInv T.π_surj x

lemma π_up (x) : T.π (T.up x) = x := Function.surjInv_eq ..

lemma descent {D : Type*} (f : S.jac.dom → D) (x)
    (hf : ∀ g ∈ T.Γ, f (S.jac.act g x) = f x) : f (T.up (T.π x)) = f x := by
  obtain ⟨g,hg,e⟩ := (DomainLaws.proj_fiber ..).mp (T.π_up (T.π x)).symm
  rw [← e,hf _ hg]

/-- ℂˣ action, parameterized on ℂ (junk at zero). -/
def scale (t : ℂ) (x : T.X) := T.π (S.jac.act (S.step T.k (blog t)) (T.up x))

lemma scale_wind (z x) :
    T.scale (wind z) (T.π x) = T.π (S.jac.act (S.step T.k z) x) := by
  let f (t : ℂ) (y : S.jac.dom) := T.π (S.jac.act (S.step T.k t) y)
  have he : Function.Periodic f 1 := by
    intro t
    funext y
    dsimp only [f]
    rw [add_comm t 1,S.step_add,PointedDomain.act_mul (S.step_moves ..) (S.step_moves ..),
      T.π_act T.step_mem]
  obtain ⟨m,hm⟩ := (wind_eq ..).mp (wind_blog (wind_ne z))
  have hz : f (blog (wind z)) = f z := by rw [hm,← mul_one (m:ℂ),he.int_mul]
  change f _ _ = _
  rw [hz]
  apply T.descent
  intro g hg
  have hc : Commute g (S.step T.k z) := by
    rw [Commute,SemiconjBy,← mul_inv_eq_iff_eq_mul,S.conj_step,T.m_eq hg,
      Units.val_one,one_mul]
  have h := S.jac.Gamma_moves _ hg
  dsimp only [f]
  rw [← PointedDomain.act_mul (S.step_moves ..) h, ← hc.eq,
    PointedDomain.act_mul h (S.step_moves ..), T.π_act hg]

lemma scale_one (x) : T.scale 1 x = x := by
  obtain ⟨x,rfl⟩ := T.π_surj x
  rw [← wind_zero,T.scale_wind,S.step_zero,PointedDomain.act_one]

lemma scale_mul {t u : ℂ} (ht : t ≠ 0) (hu : u ≠ 0) (x) :
    T.scale (t*u) x = T.scale t (T.scale u x) := by
  obtain ⟨x,rfl⟩ := T.π_surj x
  rw [← wind_blog ht,← wind_blog hu,← wind_add,T.scale_wind,T.scale_wind,T.scale_wind,
    S.step_add,PointedDomain.act_mul (S.step_moves ..) (S.step_moves ..)]

lemma Rπ (x) : T.R (T.π x) = T.σ (S.r x) := T.proj x

lemma R_scale (t x) : T.R (T.scale t x) = T.R x := by
  rw [scale,T.Rπ,S.r_step,← T.Rπ,T.π_up]

lemma scale_hol (p : T.X × ℂ) (ht : p.2 ≠ 0) :
    HolAt (fun q => T.scale q.2 q.1) p := by
  obtain ⟨i,hi,he⟩ := T.π_section p.1
  obtain ⟨f,hf,h⟩ := wind_section ht
  refine ((T.π_hol _).comp ((S.step_act_hol T.k _).comp
    ((hf.comp regAt_snd).prodMk (hi.comp regAt_fst)))).congr ?_
  filter_upwards [continuous_fst.continuousAt.eventually he,
    continuous_snd.continuousAt.eventually h] with q hiq hfq
  change T.π (S.jac.act (S.step T.k (f q.2)) (i q.1)) = _
  rw [← T.scale_wind,hiq,hfq]

lemma stabilizer {t : ℂ} (ht : t ≠ 0) {x} (e : T.scale t x = x) : t ^ T.k.val = 1 := by
  obtain ⟨y,rfl⟩ := T.π_surj x
  rw [← wind_blog ht,T.scale_wind] at e
  obtain ⟨g,hg,h⟩ := (DomainLaws.proj_fiber ..).mp e.symm
  have hj := S.jac.Gamma_moves _ hg
  have hp : S.p g = 1 := DomainLaws.free T.crispS (T.p_mem hg) (x := S.r y)
    (by rw [← S.r_act hj,h,S.r_step])
  obtain rfl := S.W_free hj (S.step_moves ..)
    (S.kernel_p T.crispJ hg hp) (S.lev_step ..) h
  obtain ⟨a,ha⟩ := S.int_u (T.crispJ.integral hg)
  rw [← wind_blog ht,wind_pow,← ha,← wind_zero]
  exact (wind_eq ..).mpr ⟨a,(zero_add _).symm⟩

lemma scale_inverse {t : ℂ} (ht : t ≠ 0) (x) : T.scale t⁻¹ (T.scale t x) = x := by
  rw [← T.scale_mul (inv_ne_zero ht) ht,inv_mul_cancel₀ ht,T.scale_one]

lemma finite_scale (x x') : {t | t ≠ 0 ∧ T.scale t x = x'}.Finite := by
  rcases ({t | t ≠ 0 ∧ T.scale t x = x'}).eq_empty_or_nonempty with h|⟨u,hu,e⟩
  · rw [h]; exact finite_empty
  refine (((Polynomial.nthRootsFinset T.k.val (1:ℂ)).finite_toSet).image
    (fun v => u * v)).subset ?_
  rintro t ⟨ht,h⟩
  refine ⟨u⁻¹ * t,(Polynomial.mem_nthRootsFinset T.k.pos _).mpr
    (T.stabilizer (mul_ne_zero (inv_ne_zero hu) ht) (x := x) ?_),mul_inv_cancel_left₀ hu t⟩
  rw [T.scale_mul (inv_ne_zero hu) ht,h,← e,T.scale_inverse hu]

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
