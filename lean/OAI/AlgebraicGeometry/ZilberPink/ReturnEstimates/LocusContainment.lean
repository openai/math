module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Disk
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ
import Mathlib.Analysis.Analytic.Order

/-!
# Staying inside the locus

If pushes of raw equations vanish there.
Includes copying/adapting the ODE argument from
`OAI.NumberTheory.Transcendence.IteratedPeriods.G.Joint.Propagation`;
-/

public section
namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Filter Topology

section Ode
variable {B : Type} [Fintype B]

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (f : I → ℂ → E) {U : Set ℂ} (o : IsOpen U) (conn : IsPreconnected U)
  (step : B → I → I) (c : B → ℂ → ℂ) (an : ∀ b, AnalyticOnNhd ℂ (c b) U)
  (ode : ∀ i z, z ∈ U → HasDerivAt (f i) (∑ b, c b z • f (step b i) z) z)
include o conn an ode

private lemma ode_zero {z} (hz : z ∈ U) (h : ∀ i, f i z = 0) (i) : Set.EqOn (f i) 0 U := by
  have a (i) : AnalyticOnNhd ℂ (f i) U := DifferentiableOn.analyticOnNhd
    (fun y hy => (ode i y hy).differentiableAt.differentiableWithinAt) o
  refine (a i).eqOn_zero_of_preconnected_of_eventuallyEq_zero conn hz <|
    analyticOrderAt_eq_top.mp <| ENat.eq_top_iff_forall_ge.mpr ?_
  intro n
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have eq : deriv (f i) =ᶠ[𝓝 z] ∑ b, c b • f (step b i) := by
      filter_upwards [o.mem_nhds hz] with y hy
      rw [(ode i y hy).deriv, Finset.sum_apply]
      rfl
    rw [Nat.cast_succ, ← analyticOrderAt_deriv_ge_iff (a i _ hz) (h i),
      analyticOrderAt_congr eq]
    refine Finset.sum_induction _ (fun g => (n : ℕ∞) ≤ analyticOrderAt g z)
      (fun _ _ p q => (le_min p q).trans le_analyticOrderAt_add) ?_ ?_
    · rw [analyticOrderAt_eq_top.mpr (by simp)]
      exact le_top
    · intro b _
      rw [analyticOrderAt_smul (an _ _ hz) (a _ _ hz)]
      exact (ih _).trans le_add_self

end Ode

namespace Disk
open MvPolynomial Metric Set AG

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {o : Disk ι κ} {S x}

private lemma radial (h : o.Good S x)
    (p : MvPolynomial ι ℂ) (t : κ → ℂ) {z : ℂ}
    (hz : z • t ∈ o.patch) :
    HasDerivAt (fun z : ℂ => eval (o.g (z • t)) p)
      (∑ j, (t j / eval (o.g (z • t)) o.factor) *
        eval (o.g (z • t)) (o.push j p)) z := by
  have deriv : HasDerivAt (fun z : ℂ => z • t) t z := by
    simpa using (hasDerivAt_id' z).smul_const t
  have an := (analytic_eval p _).comp (h.analytic _ hz)
  refine (an.differentiableAt.hasFDerivAt.comp_hasDerivAt z deriv).congr_deriv ?_
  have e : ∑ j, t j • unitAt j = t := by
    classical
    ext
    simp [Finset.sum_apply, unitAt, Pi.single_apply]
  conv_lhs => arg 2; rw [← e]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,h.push_eval p hz,← mul_assoc,div_mul_cancel₀ _ (h.nonzero hz)]
  rfl

theorem Good.stays (h : o.Good S x) {Z} (closed : ZC Z) (hx : x ∈ Z)
    (step : ∀ p : MvPolynomial ι ℂ, (∀ y ∈ Z, eval y p = 0) →
      ∀ j, ∀ y ∈ Z, eval y (o.push j p) = 0) :
    S ⊆ Z := by
  refine h.covers.trans (zcl_minimal ?_ closed)
  rintro _ ⟨t,ht,rfl⟩
  by_contra hn
  obtain ⟨p,ne,zero⟩ := Imm.id.sep_poly closed hn
  let I := {p : MvPolynomial ι ℂ // ∀ y ∈ Z, eval y p = 0}
  let U := (fun z : ℂ => z • t) ⁻¹' o.patch
  have h0 : (0 : ℂ) ∈ U := by simpa [U] using h.mem
  have h1 : (1 : ℂ) ∈ U := by simpa [U] using ht
  have op : IsOpen U := isOpen_ball.preimage (by fun_prop)
  have co : Convex ℝ U := (convex_ball ..).linear_preimage
    ((LinearMap.lsmul ℂ (κ → ℂ)).flip t |>.restrictScalars ℝ)
  have z := ode_zero (fun p : I => fun z => eval (o.g (z • t)) p.val)
    op co.isPreconnected (fun j p => ⟨_,step p.val p.property j⟩)
    (fun j z => t j / eval (o.g (z • t)) o.factor) ?_
    (fun p z hz => radial h p.val t hz) h0 ?_ ⟨p,zero⟩ h1
  · exact ne (by simpa using z)
  · intro j z hz
    have a : AnalyticAt ℂ (fun z : ℂ => z • t) z :=
      analyticAt_id.smul analyticAt_const
    exact analyticAt_const.div (((analytic_eval ..).comp (h.analytic _ hz)).comp_of_eq
      a rfl) (h.nonzero hz)
  · intro q
    rw [zero_smul,h.center]
    exact q.property _ hx

/-- From tangency on the good part of the hull, deduce step. -/
theorem Good.stays_hull (h : o.Good S x)
    (r : Root ι) (hx : x ∈ r.base)
    (raw : ∀ i j, ∀ y ∈ r.hull x,
      eval y (o.push j (map (algebraMap ℤ ℂ) (r.raw i))) = 0) :
    S ⊆ r.hull x := by
  refine h.stays (r.zc_hull hx) (r.mem_hull hx) (fun p hp j => ?_)
  let v y i := eval y (o.vector j i)
  have tan y (hy : y ∈ r.hull x) : v y ∈ r.tan y := by
    refine r.mem_tan.mpr fun i => ?_
    have e := raw i j y hy
    simp_rw [push,initialVector_eval,eval_map] at e
    exact e
  have sub : r.hull x ⊆ {y | eval y (o.push j p) = 0} := by
    refine r.hull_minimal hx (zc_singleton.preimage (Morph.aeval Morph.id.apply _)) ?_
    have vanish : ∀ᶠ z in 𝓝[r.base] x, aeval z p = 0 :=
      Filter.mem_of_superset (r.hull_germ hx) hp
    filter_upwards [r.hull_germ hx, self_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr vanish]
      with y hy hyb hp'
    rw [push,initialVector_eval]
    exact r.annihilate hyb p hp' (tan y hy)
  exact fun _ hy => sub hy

end Disk
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
