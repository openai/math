module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Drive
public import OAI.MathematicalPhysics.NewtonianGravity.Three.PolyHam.PolyBCH
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Workshop
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Eval
import OAI.MathematicalPhysics.NewtonianGravity.Three.Laws
import OAI.MathematicalPhysics.NewtonianGravity.Three.GermFlow
import OAI.MathematicalPhysics.NewtonianGravity.Integral
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Basic

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Compression

@[expose] section

/-!
## Rational interpolation by moment matching

For each coefficient through a fixed degree, a rational linear combination
of evaluations at rational nodes extracting that coefficient. We use just
the moment identities; this file gives the existence proof by duality,
and the analytic error estimate after zooming in.
-/

namespace Rule

variable {σ : Type}

/-- Evaluate a monomial. -/
def mon {R : Type} [CommMonoid R] (r : σ →₀ ℕ) (z : σ → R) : R :=
  r.prod fun i n => z i ^ n

variable [Fintype σ]

open MvPolynomial in
private theorem exists_extraction (p : ℕ) (r : σ →₀ ℕ) :
    ∃ w : (σ → ℚ) →₀ ℚ, ∀ f : MvPolynomial σ ℚ, f.totalDegree ≤ p →
      (w.sum fun z a => a * eval z f) = f.coeff r := by
  let S := restrictTotalDegree σ ℚ p
  let v (z : σ → ℚ) : Module.Dual ℚ S := (aeval z).toLinearMap.comp S.subtype
  have val (z) (f : S) : v z f = eval z f.1 := by
    exact congrFun (aeval_eq_eval _) _
  let c : Module.Dual ℚ S := (lcoeff ℚ r).comp S.subtype
  -- The span of evaluations has zero pre-annihilator (a polynomial
  -- vanishing at all rational vectors is zero).
  have hc : c ∈ Submodule.span ℚ (Set.range v) := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℚ (Set.range v))]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro f hf
    have e : f = 0 := by
      apply Subtype.ext
      apply MvPolynomial.funext
      intro z
      rw [← val, ← val, map_zero]
      exact (Submodule.mem_dualCoannihilator _).mp hf _ (Submodule.subset_span ⟨z, rfl⟩)
    rw [e, map_zero]
  obtain ⟨w, hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hc
  refine ⟨w, fun f hf => ?_⟩
  let g : S := ⟨f, (mem_restrictTotalDegree ..).mpr hf⟩
  change _ = c g
  rw [← hw]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, val]
  rfl

open Classical in
@[no_expose] def weights (p : ℕ) (r : σ →₀ ℕ) : (σ → ℚ) →₀ ℚ :=
  if r = 0 then Finsupp.single 0 1 else (exists_extraction p r).choose

theorem weights_zero (p : ℕ) :
    weights (σ := σ) p 0 = Finsupp.single 0 1 :=
  ite_eq_left rfl

open MvPolynomial in
private theorem weights_spec (p : ℕ) (r : σ →₀ ℕ) (f : MvPolynomial σ ℚ) (hf : f.totalDegree ≤ p) :
    ((weights p r).sum fun z a => a * eval z f) = f.coeff r := by
  rw [weights]
  split
  · subst r
    simp only [Finsupp.sum_single_index, zero_mul, one_mul, eval_zero, constantCoeff_eq]
  · exact (exists_extraction ..).choose_spec f hf

def node (z : σ → ℚ) : σ → ℝ := fun i => z i

def range (p : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le p).toFinset

theorem mem_range {p} {r : σ →₀ ℕ} :
    r ∈ range p ↔ r.degree ≤ p :=
  Set.Finite.mem_toFinset _

variable {V : Type} [AddCommMonoid V] [Module ℝ V]

/-- Extract one coefficient by sampling. -/
@[no_expose] def pick (p : ℕ) (r : σ →₀ ℕ) : ((σ → ℝ) → V) →ₗ[ℝ] V where
  toFun f := (weights p r).sum fun z a => (a : ℝ) • f (node z)
  map_add' f g := by simp only [Finsupp.sum, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [Finsupp.sum, Pi.smul_apply, smul_comm _ a, RingHom.id_apply, Finset.smul_sum]

theorem pick_apply (p : ℕ) (r : σ →₀ ℕ) (f : (σ → ℝ) → V) :
    pick p r f = (weights p r).sum fun z a => (a : ℝ) • f (node z) := by
  rw [pick]; rfl

theorem pick_zero_index (p : ℕ) (f : (σ → ℝ) → V) : pick p 0 f = f 0 := by
  simp [pick_apply, weights_zero, show node (σ := σ) 0 = 0 by ext; simp [node]]

open MvPolynomial in
theorem pick_mon [DecidableEq σ] {p} {r t : σ →₀ ℕ} (h : t.degree ≤ p) :
    pick p r (mon t) = if t = r then (1 : ℝ) else 0 := by
  have hw := weights_spec p r (monomial t 1) ((totalDegree_monomial_le ..).trans h)
  have hc := congrArg (fun y : ℚ => (y : ℝ)) hw
  simpa only [pick_apply, mon, node, smul_eq_mul, Finsupp.sum, Finsupp.prod,
    eval_monomial, one_mul, coeff_monomial, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod,
    Rat.cast_pow, apply_ite Rat.cast, Rat.cast_one, Rat.cast_zero] using hc

theorem pick_map {W : Type} [AddCommMonoid W] [Module ℝ W] (p : ℕ) (r : σ →₀ ℕ)
    (f : (σ → ℝ) → V) (g : V →ₗ[ℝ] W) :
    pick p r (fun z => g (f z)) = g (pick p r f) := by
  simp [pick_apply, Finsupp.sum]

theorem pick_smul (p : ℕ) (r : σ →₀ ℕ) (f : (σ → ℝ) → ℝ) (v : V) :
    pick p r (fun z => f z • v) = pick p r f • v :=
  pick_map p r f (LinearMap.toSpanSingleton _ _ v)

variable (p : ℕ) (r : σ →₀ ℕ)

/-- Reconstructed value. -/
@[no_expose] def interp (z : σ → ℝ) : ((σ → ℝ) → V) →ₗ[ℝ] V :=
  ∑ t ∈ range p, mon t z • pick p t

theorem interp_apply (z : σ → ℝ) (f : (σ → ℝ) → V) :
    interp p z f = ∑ t ∈ range p, mon t z • pick p t f := by
  rw [interp, LinearMap.sum_apply]; rfl

theorem interp_mon (v : V) (z : σ → ℝ) (hr : r.degree ≤ p) :
    interp p z (fun u => mon r u • v) = mon r z • v := by
  classical
  simp [interp_apply, pick_smul, pick_mon hr, mem_range, hr, ite_smul, smul_ite]

section
omit [Fintype σ]
variable {R : Type} [CommMonoid R]

@[simp] theorem mon_zero (z : σ → R) : mon 0 z = 1 := by simp [mon]

theorem mon_single (z : σ → R) (a : σ) : mon (Finsupp.single a 1) z = z a := by
  simp [mon]

theorem mon_add (z : σ → R) (t : σ →₀ ℕ) : mon (r + t) z = mon r z * mon t z := by
  classical
  exact Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ => pow_add _)
end

private def defect (z : σ → ℝ) : ((σ → ℝ) → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj z - interp (V := ℝ) p z

private theorem defect_mon (z) (hr : r.degree ≤ p) (v) :
    defect p z (fun u => mon r u * v) = 0 :=
  sub_eq_zero.mpr (interp_mon p r v z hr).symm

/-! ### Analytic error

Hadamard expansion done by recursion. Start by splitting
f(y,z) = f(y,0) + ∑ zᵢ gᵢ(y,z); after substituting δ z, gain one
power δ for the terms that have not hit an exact moment yet.
-/

open Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} {l : Filter ι} {w : ι → ℝ}
  {x : E} {f : ι → E × (σ → ℝ) → ℝ}

/-- Hadamard decomposition with an everywhere identity (define
arbitrarily away from the germ). -/
private theorem decompose (h : AEst l (fun _ => (x, 0)) 1 f w) :
    ∃ g : σ → ι → E × (σ → ℝ) → ℝ,
      (∀ a, AEst l (fun _ => (x, 0)) 1 (g a) w) ∧
      ∀ i y, f i y = f i (y.1, 0) + ∑ a, y.2 a * g a i y := by
  classical
  have aux (i : ι) (y : E × (σ → ℝ)) :
      ∃ L : (σ → ℝ) →L[ℝ] ℝ, L y.2 = f i y - f i (y.1, 0) ∧
        (hdmd (f i) y y.2 = f i y - f i (y.1, 0) → L = hdmd (f i) y) := by
    by_cases e : hdmd (f i) y y.2 = f i y - f i (y.1, 0)
    · exact ⟨_, e, fun _ => rfl⟩
    have ne : y.2 ≠ 0 := by
      intro he
      apply e
      rw [he, map_zero]
      exact (sub_eq_zero.mpr (congrArg _ (show y = (y.1, 0) from Prod.ext rfl he))).symm
    obtain ⟨a, ha⟩ := Function.ne_iff.mp ne
    refine ⟨((f i y - f i (y.1, 0)) / y.2 a) • ContinuousLinearMap.proj a, ?_,
      fun he => (e he).elim⟩
    exact div_mul_cancel₀ _ ha
  choose L hL he using aux
  have hb : AEst l (fun _ => (x, 0)) 1 L w := by
    simpa only [Pi.one_apply, div_one] using
      h.hdmd.congr (h.eventually_hdmd_apply.mono fun _ hy => he _ _ hy)
  refine ⟨fun a i y => L i y (Pi.single a 1),
    fun a => hb.clm (ContinuousLinearMap.apply ℝ ℝ (Pi.single a 1)), fun i y => ?_⟩
  have e : ∑ a, y.2 a • Pi.single a (1 : ℝ) = y.2 := by
    ext
    simp [Pi.single_apply]
  rw [← sub_eq_iff_eq_add', ← hL]
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (L i y) e.symm

private def remFn (δ : ℝ) (g : E × (σ → ℝ) → ℝ) (y : E × (σ → ℝ)) : ℝ :=
  defect p y.2 (fun z => mon r z * g (y.1, δ • z))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem recurse (hr : r.degree ≤ p) (δ : ℝ)
    (u : E × (σ → ℝ) → ℝ) (v : σ → E × (σ → ℝ) → ℝ)
    (h : ∀ y, u y = u (y.1, 0) + ∑ a, y.2 a * v a y)
    (y : E × (σ → ℝ)) :
    remFn p r δ u y = δ * ∑ a, remFn p (r + Finsupp.single a 1) δ (v a) y := by
  have e : (fun z => mon r z * u (y.1, δ • z)) =
      (fun z => mon r z * u (y.1, 0)) +
      δ • (∑ a, fun z => mon (r + Finsupp.single a 1) z * v a (y.1, δ • z)) := by
    ext z
    dsimp only [Pi.add_apply, Pi.smul_apply]
    rw [h (y.1, δ • z), mul_add, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [mon_add, mon_single, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [mul_left_comm (mon _ _)]
  unfold remFn
  rw [e, map_add, defect_mon p r _ hr, zero_add, map_smul, map_sum]
  rfl

open scoped Topology
variable {δ : ι → ℝ}

private theorem mul_fixed {u : ι → E → ℝ} (h : AEst l (fun _ => x) 1 u w)
    {a : E → ℝ} (ha : AnalyticAt ℝ a x) :
    AEst l (fun _ => x) 1 (fun i y => a y * u i y) w := by
  simpa only [one_mul] using! (AEst.fixed ha tendsto_const_nhds).mul h

private theorem analytic_mon {g : E → σ → ℝ} (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => mon r (g y)) x :=
  Finset.analyticAt_fun_prod _ fun i _ =>
    (((ContinuousLinearMap.proj i).analyticAt _).comp hg).pow _

theorem interp_est {u : ι → E → (σ → ℝ) → ℝ}
    (h : ∀ v, AEst l (fun _ => x) 1 (fun i y => u i y v) w)
    {g : E → σ → ℝ} (hg : AnalyticAt ℝ g x) :
    AEst l (fun _ => x) 1 (fun i y => interp p (g y) (u i y)) w := by
  simp only [interp_apply, pick_apply, Finsupp.sum]
  refine AEst.sum (h 0).pos (fun t _ => mul_fixed ?_ (analytic_mon t hg))
  exact AEst.sum (h 0).pos (fun z _ => mul_fixed (h _) analyticAt_const)

private theorem rem_base (z) (hδ : Tendsto δ l (𝓝 0))
    (h : AEst l (fun _ => (x, 0)) 1 f w) :
    AEst l (fun _ => (x, z)) 1 (fun i => remFn p r (δ i) (f i)) w := by
  have comp (g : E × (σ → ℝ) → σ → ℝ) (hg : AnalyticAt ℝ g (x, z)) :
      AEst l (fun _ => (x, z)) 1
        (fun i y => mon r (g y) * f i (y.1, δ i • g y)) w := by
    refine mul_fixed ?_ (analytic_mon r hg)
    refine (h.move ?_).comp ((AEst.id h.pos (Asymptotics.isBigO_const_one ℝ (x, z) _)).fst.prodMk
      (f := fun _ y => y.1) (g := fun i y => δ i • g y) ?_)
    · have ht : Tendsto (fun i => (x, δ i • g (x, z))) l (𝓝 (x, 0)) :=
        tendsto_const_nhds.prodMk_nhds (by simpa only [zero_smul] using hδ.smul_const (g (x, z)))
      exact (Asymptotics.isLittleO_one_iff ℝ).mpr (by
        simpa only [sub_self] using ht.sub_const (x, 0))
    · simpa only [Pi.one_apply, one_mul] using!
        (AEst.const h.pos ((Asymptotics.isLittleO_one_iff ℝ).mpr hδ).isBigO).smul
          (AEst.fixed hg tendsto_const_nhds)
  exact (comp _ analyticAt_snd).sub
    (interp_est p (fun v => comp (fun _ => v) analyticAt_const) analyticAt_snd)

private theorem rem_step (z) (n : ℕ) (hr : r.degree + n ≤ p + 1) (hδ : Tendsto δ l (𝓝 0))
    (h : AEst l (fun _ => (x, 0)) 1 f w) :
    AEst l (fun _ => (x, z)) 1 (fun i => remFn p r (δ i) (f i)) (fun i => δ i ^ n * w i) := by
  induction n generalizing r f with
  | zero =>
    simpa only [pow_zero, one_mul] using rem_base p r z hδ h
  | succ n ih =>
    obtain ⟨g, hg, e⟩ := decompose h
    have hsum := AEst.sum (S := Finset.univ) h.pos (fun a _ =>
      ih (r + Finsupp.single a 1) (by rw [map_add, Finsupp.degree_single]; omega) (hg a))
    have hmul := (AEst.const h.pos (Asymptotics.isBigO_refl δ _)).mul hsum
    simp only [← mul_assoc, ← pow_succ'] at hmul
    exact hmul.congr (Eventually.of_forall fun y => recurse p r (by omega) (δ y.1)
      (f y.1) (fun a => g a y.1) (e _) y.2)

/-- Joint error estimate for offset interpolation after zooming in.

Analytic estimates on base × offset; the interpolation rule operates
only on the offset. -/
theorem error (h : AEst l (fun _ => (x, 0)) 1 f w) (hδ : Tendsto δ l (𝓝 0)) (z) :
    AEst l (fun _ => (x, z)) 1
      (fun i y => f i (y.1, δ i • y.2) - interp p y.2 (fun v => f i (y.1, δ i • v)))
      (fun i => δ i ^ (p + 1) * w i) := by
  have g := rem_step p 0 z (p + 1) (by simp) hδ h
  unfold remFn at g
  simp only [mon_zero, one_mul] at g
  exact g

end Rule

end

section Interpolation

/-!
## Interpolation of sampled Hamiltonians

Interpolate values in the normalized offset z to fixed degree p.
Store as a polynomial in the canonical offset coordinates x = s z.
The normalized coefficient convention in `PolyHam` has an extra s²
compared to plain coefficients in z; compensate by s⁻².

The map commutes with reindexing and aggregation. We relate quality of
the data to weight and tick calibration of the polynomial. Finally we
bind the joint interpolation estimate to an error estimate on the field.
-/

open Filter Asymptotics Cal PolyHam
open scoped Topology FastCore

variable {D : Dim} {ι κ : Type} {l : Filter ι} {u : Filter κ} {ρ : κ → ι}
  {J : ι → Type} [∀ i, Fintype (J i)]

variable (M : Model D l) (p : ℕ)

/-- Interpolate sampled data as a canonical Hamiltonian polynomial. -/
def interpolate : (D.Z → NGerm D l ℝ) →ₗ[ℝ] NHam D l :=
  ∑ m ∈ Rule.range p,
    ((nmono M.s m).restrictScalars ℝ).comp
      ((LinearMap.mulLeft ℝ (M.s⁻¹.val ^ 2)).comp (Rule.pick p m))

variable (f : D.Z → NGerm D l ℝ)

theorem interpolate_apply :
    interpolate M p f =
      ∑ m ∈ Rule.range p, nmono M.s m (M.s⁻¹.val ^ 2 * Rule.pick p m f) := by
  rw [interpolate, LinearMap.sum_apply]; rfl

theorem ncoeff_interpolate (m : Index D.d) :
    ncoeff M.s m (interpolate M p f) =
      if m.degree ≤ p then M.s⁻¹.val ^ 2 * Rule.pick p m f else 0 := by
  simp [interpolate_apply, ncoeff_nmono, Rule.mem_range]

theorem totalDegree_interpolate :
    (interpolate M p f).totalDegree ≤ p := by
  refine Finset.sup_le fun m hm => ?_
  change m.degree ≤ p
  by_contra h
  apply (MvPolynomial.mem_support_iff.mp hm)
  rw [← ncoeff_eq_zero M.s, ncoeff_interpolate, ite_eq_right h]

theorem coeff_zero_interpolate :
    (interpolate M p f).coeff 0 = f 0 := by
  rw [← factor_ncoeff M.s, ncoeff_interpolate, map_zero, factor_zero,
    ite_eq_left (Nat.zero_le p), Rule.pick_zero_index, ← Units.val_pow_eq_pow_val,
    inv_pow, Units.mul_inv_cancel_left]

theorem reidx_interpolate (h : Tendsto ρ u l) :
    (interpolate M p f).reidx h =
      interpolate (M.reindex h) p (fun z => (f z).reidx h) := by
  refine ncoeff_ext (M.reindex h).s fun m => ?_
  rw [← M.reidx_ncoeff, ncoeff_interpolate, ncoeff_interpolate]
  split
  · rw [AGerm.reidx_mul, AGerm.reidx_pow, M.reidx_s_inv]
    exact congrArg (_ * ·) (Rule.pick_map p m f (AGerm.reidxL h)).symm
  · exact AGerm.reidx_zero _

theorem aggregate_interpolate (v : ι → ℝ) (g : D.Z → NGerm D (widen l J) ℝ) :
    (interpolate (M.wide J) p g).aggregate J v =
      interpolate M p (fun z => (g z).aggregate J v) := by
  refine ncoeff_ext M.s fun m => ?_
  rw [M.ncoeff_aggregate, ncoeff_interpolate, ncoeff_interpolate]
  split
  · rw [Model.wide, ← M.reidx_s_inv, ← AGerm.reidx_pow, AGerm.aggregate_mul_right]
    exact congrArg (_ * ·) (Rule.pick_map p m g (AGerm.aggregateL J v)).symm
  · exact AGerm.aggregate_zero _ _

/-! ### Calibration -/

variable {M f} {c d : ι → ℝ}

private theorem pick_unitless (m : Index D.d) {t : ℝ} (h : ∀ z, M.Unitless t (f z)) :
    M.Unitless t (Rule.pick p m f) := by
  rw [Rule.pick_apply, Finsupp.sum]
  exact .sum fun _ _ => (h _).const_smul _

private theorem pick_mul (m : Index D.d) (a : NGerm D l ℝ) (g : D.Z → NGerm D l ℝ) :
    Rule.pick p m (fun z => a * g z) = a * Rule.pick p m g :=
  Rule.pick_map p m g (LinearMap.mulLeft ℝ a)

private theorem pick_const (m : Index D.d) (a : NGerm D l ℝ) (hm : m ≠ 0) :
    Rule.pick p m (fun _ => a) = 0 := by
  have h := Rule.pick_smul p m (Rule.mon 0) a
  rw [Rule.pick_mon (by simp), ite_eq_right (Ne.symm hm), zero_smul] at h
  simpa only [Rule.mon_zero, one_smul] using h

open AGerm (const)

/-- The normalized positive-degree coefficients to marker precision.
No boundedness of counts required. -/
private theorem calibrated (h : Model.Quality M c d f) (m : Index D.d)
    (hm : m ≠ 0) (hd : m.degree ≤ p) :
    M.Unitless (-0.0013)
      (ncoeff M.s m (interpolate M p f) - const c * Rule.pick p m (Model.marker M)) := by
  let f₁ (z) := M.s⁻¹.val ^ 2 * (f z - f 0)
  let f₂ (z) := const c * Model.marker M z
  have hu := pick_unitless p m (f := f₁ - f₂) h.offset
  rw [map_sub] at hu
  unfold f₁ f₂ at hu
  rw [pick_mul, pick_mul] at hu
  have e : (fun z => f z - f 0) = f - fun _ => f 0 := rfl
  rw [e, map_sub, pick_const _ _ _ hm, sub_zero] at hu
  rw [ncoeff_interpolate, ite_eq_left hd]
  exact hu

theorem weight_interpolate (h : Model.Quality M c d f) (hc : c =O[l] (1 : ι → ℝ)) :
    M.Weight (-0.001) (interpolate M p f) where
  base := by
    rw [coeff_zero_interpolate]
    exact h.base.pure.mono (by norm_num)
  offsets m hm := by
    by_cases hd : m.degree ≤ p
    · have he := calibrated p h m hm hd
      have hu := (pick_unitless p m (Model.unitless_marker M)).scale_bdd hc
      simpa only [sub_add_cancel] using (he.mono (by norm_num)).add hu
    · rw [ncoeff_interpolate, ite_eq_right hd]
      exact .zero

theorem tick_interpolate (h : Model.Quality M 1 1 f) :
    M.Tick 1 (interpolate M p f) where
  cal := by rw [coeff_zero_interpolate]; exact h.base
  offsets := (weight_interpolate p h (isBigO_refl _ _)).offsets

variable {p}

private theorem pick_marker (M : Model D l) (hp : 1 ≤ p) (a : Axis D.d) :
    Rule.pick p (Finsupp.single a 1) (Model.marker M) = Model.marker M (Pi.single a 1) := by
  have e : Model.marker M = ∑ b, fun z =>
      Rule.mon (Finsupp.single b 1) z • Model.marker M (Pi.single b 1) := by
    funext z
    simpa only [Finset.sum_apply, Rule.mon_single] using Model.marker_eq_sum M z
  conv_lhs => rw [e, map_sum]
  have hd (b : Axis D.d) : (Finsupp.single b 1).degree ≤ p := by
    rw [Finsupp.degree_single]; exact hp
  simp only [Rule.pick_smul, Rule.pick_mon (hd _), ite_smul, one_smul, zero_smul,
    Finsupp.single_left_inj one_ne_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem mark_interpolate (h : Model.Quality M c d f) (hp : 1 ≤ p) :
    M.Mark c (interpolate M p f) := by
  intro a
  have hu := calibrated p h (Finsupp.single a.swap 1) (by simp) (by
    rw [Finsupp.degree_single]; exact hp)
  rw [pick_marker M hp, Model.marker_basis, Sum.swap_swap, mul_smul_comm] at hu
  have e : (Axis.sign a.swap : ℝ) * Axis.sign a.swap = 1 := by
    cases a <;> simp [Axis.sign]
  have hs := hu.const_smul (Axis.sign a.swap : ℝ)
  rw [smul_sub, smul_smul, e, one_smul] at hs
  exact hs

/-! ### Evaluation -/

variable (M p)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : ADom ι E}
  {α : Type} {s : Finset α} {v : α → AGerm B ℝ} {r : α → ι → E → ℝ}

private theorem rep_prod (h : ∀ j, (v j).Rep (r j)) :
    (∏ j ∈ s, v j).Rep (fun i x => ∏ j ∈ s, r j i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact AGerm.one_rep
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h j).mul ih

private theorem pick_rep
    {σ : Type} [Fintype σ] (m : σ →₀ ℕ)
    {g : (σ → ℝ) → AGerm B ℝ} {g₀ : (σ → ℝ) → ι → E → ℝ}
    (h : ∀ z, (g z).Rep (g₀ z)) :
    (Rule.pick p m g).Rep (fun i x => Rule.pick p m (fun z => g₀ z i x)) := by
  simp only [Rule.pick_apply, Finsupp.sum]
  exact AGerm.sum_rep fun _ _ => (h _).const_smul _

end

private theorem eval_nmono' (m : Index D.d) (a : NGerm D l ℝ) :
    evalPh M.s (nmono M.s m (M.s⁻¹.val ^ 2 * a)) =
      (∏ i, zpos i ^ (m i)) * a.onPh D.d := by
  rw [evalPh_nmono, mul_comm (∏ i, _), ← AGerm.onPhAlg_apply, ← AGerm.onPhAlg_apply,
    ← map_pow, ← map_mul, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul,
    AGerm.onPhAlg_apply]

private theorem interp_rep {f₀ : D.Z → ι → D.NB → ℝ} (h : ∀ z, (f z).Rep (f₀ z)) :
    (evalPh M.s (interpolate M p f)).Rep
      (fun i y => Rule.interp p y.2 (fun z => f₀ z i y.1)) := by
  simp only [interpolate_apply, map_sum, eval_nmono', Rule.interp_apply]
  apply AGerm.sum_rep
  intro m _
  simp only [Rule.mon, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  exact (rep_prod (fun i => (zpos_rep i).pow _)).mul ((pick_rep p m h).onPh D.d)

private theorem interp_gest {w : ι → ℝ} (h : ∀ z, GEst w (f z)) :
    GEst w (evalPh M.s (interpolate M p f)) := by
  refine (interp_rep M p (fun z => (f z).rep_ok)).gest fun x hx =>
    Rule.interp_est p (fun z => ?_) analyticAt_snd
  exact ((h z).pre LMap.fst).aest ((f z).rep_ok.pre LMap.fst_rep) hx

/-! ### Accuracy -/

variable {M} {b : Drive D ι}

open Drive (slice slice_rep)

private theorem slice_field
    {N c d} (h : b.Good M N c d) (a : ℚ) :
    (b.field M).pre (slice M a) =
      (M.tensor.phase D.d M.s).ham (b.germ.pre (slice M a)) := by
  have ht := M.valid.tensor_rep.phase D.d M.s_rep
  have hg := (Drive.germ_rep h.each_h).pre (slice_rep M a)
  refine ((Drive.field_rep h.field).pre (slice_rep M a)).eq (ht.ham hg)
    (.of_forall fun _ => ?_)
  rw [Function.comp_apply, Drive.rawField]
  rfl

private theorem interpolation_error {N c d} (h : b.Good M N c d) (a : ℚ) :
    Est M.scale (-0.04 * ((p + 1 : ℕ) : ℝ) + 1)
      (b.germ.pre (slice M a) - evalPh M.s (interpolate M p (b.sample M a))) := by
  rw [Est, M.scale.w_add, M.scale.w_mul_nat, M.scale.w_neg]
  have hg := (Drive.germ_rep h.each_h).pre (slice_rep M a)
  have hi := interp_rep M p (Drive.sample_rep M h.each_h a)
  refine (hg.sub hi).gest ?_
  rintro ⟨x, z⟩ hx
  let H (i : ι) (y : D.NPhase) := b.enlarge M i (a * τ M i, y)
  have hH : AEst l (fun _ => (x, 0)) 1 H (M.w 1) :=
    h.enlarged.pre (slice_rep M a) _ ⟨hx.1, trivial⟩
  have e (i : ι) (u v) : H i (u, (zoom M i)⁻¹ • v) = b.freeze M a v i u :=
    congrArg (fun w => b.freeze M a w i u) (smul_inv_smul₀ (zoom_pos M i).ne' v)
  have he := Rule.error p hH ((tendsto_zoom M).inv_tendsto_atTop) z
  simp only [Pi.inv_apply, e] at he
  exact he

/-- Error in the field of the interpolant compared to the sampled field.
Allows perturbing the samples to project onto small support. -/
theorem field_error {N c d} (h : b.Good M N c d) (a : ℚ) (hp : 200 ≤ p)
    (hf : ∀ z, Est M.scale (-(p : ℝ)) (b.sample M a z - f z)) :
    Est M.scale (-0.0005 * p) ((b.field M).pre (slice M a) - M.field (interpolate M p f)) := by
  have hp' : (200 : ℝ) ≤ p := by exact_mod_cast hp
  have hi : Est M.scale (-(p : ℝ))
      (evalPh M.s (interpolate M p (b.sample M a - f))) :=
    interp_gest M p hf
  rw [map_sub, map_sub] at hi
  rw [slice_field h, Model.field, fieldPh_def, ← map_sub]
  have he := interpolation_error p h a
  push_cast at he
  have hs := he.add (hi.mono (by linarith only [hp']))
  rw [sub_add_sub_cancel] at hs
  exact (M.est_phase.ham hs).mono (by linarith only [hp'])

end Interpolation

/-!
## Two-level BCH collapse (§CF)

Here we combine sampled Hamiltonians. We use
ordinary finite analytic splitting to choose a sample list for each
time-ordered flow (depending only on truncation order), then BCH within
each list, finally variable-length BCH over the slots.

The leading calibration comes entirely from linear terms. By the weight
calculus, higher terms are negligible even when summed across slots.

We also show this approximates the composed flows, given accurate
sample data. The data may already include projection onto terms with small
support in external parameters; locality and prediction are handled
separately.
-/

open Filter Asymptotics Cal PolyHam
open scoped FastCore

variable {D : Dim} {ι : Type} {l : Filter ι}

/-- Sample data: time argument a represents slow time a * τ; offset z
is normalized. For many slots widen l over `Fin` up to their count. -/
abbrev Data (D : Dim) (l : Filter ι) := ℚ → D.Z → NGerm D l ℝ

/-- Splitting method (slow-time multipliers and weights), in composition order. -/
@[expose] def samples (R : BCH.Results) (p : ℕ) : List (ℚ × ℚ) :=
  (R.samples p).choose

variable (M : Model D l) (p : ℕ) (ps : List (ℚ × ℚ)) (n : ι → ℕ)

/-- Interpolated Hamiltonian multiplied by the splitting weight. -/
@[expose] def piece (f : Data D l) (q : ℚ × ℚ) : NHam D l :=
  (q.2 : ℝ) • interpolate M p (f q.1)

/-- BCH within a single slot. -/
@[expose] def slotLog (f : Data D l) : NHam D l :=
  letI := M.tensor.poisson
  pbTrunc p (ps.map (piece M p f))

/-- Full log: now BCH over slots. -/
@[expose] def collapse (f : Data D (widenFin l n)) : NHam D l :=
  vtrunc M.tensor p n (slotLog (M.wide _) p ps f)

theorem totalDegree_slotLog (f : Data D l) :
    (slotLog M p ps f).totalDegree ≤ p * p := by
  let := M.tensor.poisson
  refine totalDegree_pbTrunc_le p fun _ h => ?_
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
  exact (MvPolynomial.totalDegree_smul_le ..).trans (totalDegree_interpolate ..)

theorem totalDegree_collapse (f : Data D (widenFin l n)) :
    (collapse M p ps n f).totalDegree ≤ p ^ 3 := by
  rw [pow_succ', pow_two]
  exact (totalDegree_vtrunc_le ..).trans (Nat.mul_le_mul_left _ (totalDegree_slotLog ..))

/-! ### Quality and averaging -/

abbrev Slot (n : ι → ℕ) := (i : ι) × Fin (n i)

/-- Full count on designated slot. -/
@[expose] def slotCount (t : ι → ℕ) (j : Slot n) : ℝ :=
  if j.2.val = t j.1 then n j.1 else 0

/-- Quality of sampled data with length multiplier. -/
structure Full (f : Data D (widenFin l n)) (t u : ι → ℕ) : Prop where
  length : (fun i => (n i : ℝ)) =O[l] M.w 0.00001
  designated : ∀ᶠ i in l, t i < n i ∧ u i < n i
  quality (a) : Model.Quality (M.wide _) (slotCount n t) (slotCount n u)
    (fun z => AGerm.const (fun j => (n j.1 : ℝ)) * f a z)

variable {M n}

open AGerm (const)

namespace Full

variable {f : Data D (widenFin l n)} {t u : ι → ℕ}

private def avg (n : ι → ℕ) (i : ι) : ℝ := (n i : ℝ)⁻¹

private theorem avg_count (ht : ∀ᶠ i in l, t i < n i) :
    (fun i => avg n i * ∑ j, slotCount n t ⟨i, j⟩) =ᶠ[l] 1 := by
  filter_upwards [ht] with i hi
  rw [Fintype.sum_eq_single (⟨t i, hi⟩ : Fin (n i))]
  · rw [slotCount, ite_eq_left rfl]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  · exact fun j hj => ite_eq_right (fun e => hj (Fin.ext e))

private theorem nonempty (j : Slot n) : 1 ≤ n j.1 :=
  Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt j.2.isLt)

private theorem avg_cancel (j : Slot n) :
    avg n j.1 * n j.1 = (1 : ℝ) :=
  inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt (nonempty j)))

private theorem cancel (g : NGerm D (widenFin l n) ℝ) :
    const (avg n ∘ Sigma.fst) * (const (fun j => (n j.1 : ℝ)) * g) = g := by
  have e : (avg n ∘ Sigma.fst) * (fun j : Slot n => (n j.1 : ℝ)) = 1 :=
    funext avg_cancel
  rw [← mul_assoc, ← AGerm.const_mul, e, AGerm.const_one, one_mul]

theorem quality_sum (h : Full M n f t u) (a : ℚ) :
    Model.Quality M 1 1 (fun z => (f a z).aggregate _ 1) := by
  have hv : (fun i => avg n i * Fintype.card (Fin (n i))) =ᶠ[l] 1 := by
    filter_upwards [h.designated] with i hi
    rw [Fintype.card_fin]
    exact avg_cancel ⟨i, t i, hi.1⟩
  have e (g : NGerm D (widenFin l n) ℝ) :
      (const (fun j : Slot n => (n j.1 : ℝ)) * g).aggregate _ (avg n) = g.aggregate _ 1 := by
    rw [← mul_one (avg n), AGerm.aggregate_scale, smul_eq_mul,
      ← AGerm.aggregate_mul_right, AGerm.reidx_const, cancel]
  have hq := ((h.quality a).aggregate hv.isBigO).congr
    (avg_count (h.designated.mono fun _ => And.left))
    (avg_count (h.designated.mono fun _ => And.right))
  simpa only [e] using hq

theorem weight (h : Full M n f t u) (a : ℚ) :
    (M.wide _).Weight (-0.001) (interpolate (M.wide _) p (f a)) := by
  have hv : (avg n ∘ Sigma.fst) =O[widenFin l n] (1 : Slot n → ℝ) := by
    refine isBigO_of_le _ fun j => ?_
    simp only [Function.comp_apply, avg, norm_inv, Real.norm_natCast, Pi.one_apply, norm_one]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast nonempty j)
  have hq := (h.quality a).scale hv
  simp only [cancel] at hq
  refine weight_interpolate p hq (isBigO_of_le _ fun j => ?_)
  simp only [Pi.mul_apply, slotCount, Function.comp_apply, Pi.one_apply]
  split
  · rw [avg_cancel]
  · simp

end Full

/-! ### Weight through inner BCH -/

section

variable {xs : List (NHam D l)}

private theorem sum_weight (h : ∀ H ∈ xs, M.Weight (-0.001) H) :
    M.Weight (-0.001) xs.sum := by
  induction xs with
  | nil => rw [List.sum_nil]; exact .zero
  | cons x xs ih =>
    rw [List.sum_cons]
    exact (h _ List.mem_cons_self).add (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem term_weight (h : ∀ H ∈ xs, M.Weight (-0.001) H)
    (m : ℕ) (hm : 2 ≤ m) :
    letI := M.tensor.poisson
    M.Weight (-0.002) (pbTerm m xs) := by
  let := M.tensor.poisson
  rw [pbTerm_def]
  suffices ∀ X : Fin m → NHam D l, (∀ j, M.Weight (-0.001) (X j)) →
      M.Weight (-0.002) (pbNest m X) from
    .sum fun i _ => .rat_smul (this _ fun j => h _ (List.get_mem ..)) _
  intro Y hX
  induction m, hm using Nat.le_induction with
  | base =>
    rw [pbNest_succ (by omega), pbNest_one]
    exact ((hX _).pb (hX _)).mono (by norm_num)
  | succ m hm ih =>
    rw [pbNest_succ (by omega)]
    exact ((hX _).pb (ih (Y := Fin.tail Y) (fun _ => hX _))).mono (by norm_num)

private theorem trunc_high (h : ∀ H ∈ xs, M.Weight (-0.001) H)
    {p : ℕ} (hp : 1 ≤ p) :
    letI := M.tensor.poisson
    M.Weight (-0.002) (pbTrunc p xs - xs.sum) := by
  let := M.tensor.poisson
  induction p, hp using Nat.le_induction with
  | base =>
    simp only [pbTrunc_def, Finset.sum_range_succ, Finset.sum_range_zero, pbTerm_zero,
      pbTerm_one, zero_add, sub_self]
    exact .zero
  | succ p hp ih =>
    rw [pbTrunc_succ, add_sub_right_comm]
    exact ih.add (term_weight h _ (by omega))

end

namespace Full

variable {p} {f : Data D (widenFin l n)} {t u : ι → ℕ}

theorem weight_piece (p : ℕ) (h : Full M n f t u) (q : ℚ × ℚ) :
    (M.wide _).Weight (-0.001) (piece (M.wide _) p f q) :=
  (h.weight _ _).const_smul _

private theorem weight_mem (p : ℕ) (h : Full M n f t u) :
    ∀ H ∈ ps.map (piece (M.wide _) p f), (M.wide _).Weight (-0.001) H := by
  intro _ hmem
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hmem
  exact h.weight_piece _ q

private theorem slotLog_high (h : Full M n f t u) (hp : 1 ≤ p) :
    (M.wide _).Weight (-0.002)
      (slotLog (M.wide _) p ps f - (ps.map (piece (M.wide _) p f)).sum) :=
  trunc_high (h.weight_mem ps p) hp

theorem weight_slotLog (h : Full M n f t u) (hp : 1 ≤ p) :
    (M.wide _).Weight (-0.001) (slotLog (M.wide _) p ps f) := by
  simpa only [sub_add_cancel] using
    ((h.slotLog_high ps hp).mono (by norm_num)).add (sum_weight (h.weight_mem ps p))

/-! ### Calibration through outer BCH -/

/-- Outer linear term (from inner linear terms) is again an interpolation. -/
private theorem leading (h : Full M n f t u) (p : ℕ) :
    ∃ g, Model.Quality M (fun _ => (ps.map Prod.snd).sum) (fun _ => (ps.map Prod.snd).sum) g ∧
      (ps.map (piece (M.wide _) p f)).sum.aggregate _ 1 = interpolate M p g := by
  induction ps with
  | nil =>
    refine ⟨0, ?_, ?_⟩
    · simp only [List.map_nil, List.sum_nil, Rat.cast_zero]; exact .zero
    · rw [List.map_nil, List.sum_nil, PolyHam.aggregate_zero, map_zero]
  | cons q ps ih =>
    obtain ⟨g, hg, he⟩ := ih
    let r : ℝ := q.2
    have hq := ((h.quality_sum q.1).const_smul r).add hg
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]
    have er : r • (1 : ι → ℝ) = fun _ => (q.2 : ℝ) := funext fun _ => mul_one _
    rw [er] at hq
    refine ⟨_, hq, ?_⟩
    rw [aggregate_add, he, map_add, piece, ← aggregateL_apply, map_smul, aggregateL_apply,
      aggregate_interpolate, map_smul]

/-- Remainder after subtracting leading term has higher weight despite
the variable slot count. -/
private theorem remainder (h : Full M n f t u) (hp : 1 ≤ p) :
    M.Weight (-0.0013) (collapse M p ps n f -
      (ps.map (piece (M.wide _) p f)).sum.aggregate _ 1) := by
  have hb : (fun i => (1 : ι → ℝ) i * Fintype.card (Fin (n i))) =O[l] M.w 0.00001 := by
    simpa only [Pi.one_apply, one_mul, Fintype.card_fin] using h.length
  have hi := (h.slotLog_high ps hp).aggregate hb
  have ho := ((h.weight_slotLog ps hp).mono (by norm_num)).vhigher h.length hp
  rw [vhigher] at ho
  rw [aggregate_sub] at hi
  simpa only [collapse, sub_add_sub_cancel] using ho.add (hi.mono (by norm_num))

/-- Tick calibration and marker correctness of full log. -/
theorem calibration (R : BCH.Results) (h : Full M n f t u) (hp : 1 ≤ p) :
    M.Tick 1 (collapse M p (samples R p) n f) ∧ M.Mark 1 (collapse M p (samples R p) n f) := by
  obtain ⟨g, hq, he⟩ := h.leading (samples R p) p
  have hs : ((samples R p).map Prod.snd).sum = 1 := (R.samples p).choose_spec.1
  rw [hs, Rat.cast_one] at hq
  change Model.Quality M 1 1 g at hq
  have hr := h.remainder (samples R p) hp
  rw [he] at hr
  constructor
  · simpa only [zero_add, sub_add_cancel] using
      (hr.tick (by norm_num)).add (tick_interpolate p hq)
  · simpa only [zero_add, sub_add_cancel] using
      (hr.mark le_rfl).add (mark_interpolate hq hp)

end Full

/-! ### Fidelity of inner BCH -/

open Drive (slice)
open LMap (Near)

private theorem bch_precision (M : Model D l) :
    (τ M ^ (p + 1)) =O[l] M.w (-0.0005 * p) := by
  rw [τ, ← M.scale.w_mul_nat]
  exact M.scale.big (by push_cast; linarith)

variable {p}

private theorem slot_fidelity (R : BCH.Results)
    {d : Drive D ι} {f : Data D l} {N c b}
    (hd : d.Good M N c b) (hp : 200 ≤ p)
    (hf : ∀ a z, Est M.scale (-(p : ℝ)) (d.sample M a z - f a z))
    (hw : ∀ q, M.Weight (-0.001) (piece M p f q)) :
    Near (M.w (-0.0005 * p)) (d.flow M) (M.exp (slotLog M p (samples R p) f)).val := by
  let X (q : ℚ × ℚ) := (q.2 : ℝ) • (d.field M).pre (slice M q.1)
  let Y (q : ℚ × ℚ) := M.field (piece M p f q)
  have hfield : GEst (τ M) (d.field M) :=
    hd.field.gest.mono (M.scale.big (by norm_num))
  have hx q : GEst (τ M) (X q) := (hfield.pre _).const_smul _
  have hy q : GEst (τ M) (Y q) := (hw q).field.mono (by norm_num)
  have he q : GEst (M.w (-0.0005 * p)) (X q - Y q) := by
    unfold X Y
    rw [piece, map_smul, ← smul_sub]
    exact GEst.const_smul (field_error p hd q.1 hp (hf _)) _
  have pos : ∀ᶠ i in l, 0 < τ M i := .of_forall (τ_pos M)
  let P := samples R p
  have h₁ : Near (τ M ^ (p + 1)) (d.flow M) (P.map (flowExp ∘ X)).prod.val := by
    rw [Drive.flow, ← Drive.slice_zero M]
    exact (R.samples p).choose_spec.2 _ _ _ (Drive.slice_rep M) pos (tendsto_τ M)
      (isBigO_refl _ _) hfield
  have h₂ (qs : List (ℚ × ℚ)) : Near (M.w (-0.0005 * p))
      (qs.map (flowExp ∘ X)).prod.val ((qs.map Y).map flowExp).prod.val := by
    induction qs with
    | nil => exact .refl _ _
    | cons q qs ih =>
      simp only [List.map_cons, List.prod_cons, Units.val_mul, Function.comp_apply]
      exact .mul (flow_near ((hx q).small (tendsto_τ M)).complete
        ((hy q).small (tendsto_τ M)).complete (he q)) ih
  refine ((h₁.mono (bch_precision p M)).trans (h₂ P)).trans
    (Near.mono ?_ (bch_precision p M))
  let := M.tensor.poisson
  rw [Model.exp, slotLog, Model.field, fieldPh_pbTrunc,
    List.map_map (f := piece M p f)]
  refine R.realize p (P.map Y) pos (tendsto_τ M) ?_
  intro _ hmem
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hmem
  exact hy q

/-! ### Fidelity of outer BCH -/

/-- Accuracy for the composed flow, assuming accurate samples. -/
theorem Full.fidelity (R : BCH.Results)
    {f : Data D (widenFin l n)} {t u} (h : Full M n f t u)
    {d : Drive D (Slot n)} {N c b} (hd : d.Good (M.wide _) N c b)
    (hp : 200 ≤ p)
    (hf : ∀ a z, Est (M.wide (fun i => Fin (n i))).scale (-(p : ℝ)) (d.sample (M.wide _) a z - f a z)) :
    Near (M.w (-0.0004 * p)) (LMap.vprod n (d.flow (M.wide _)))
      (M.exp (collapse M p (samples R p) n f)).val := by
  let M' := M.wide (fun i => Fin (n i))
  let H := slotLog M' p (samples R p) f
  have hp' : (200 : ℝ) ≤ p := by exact_mod_cast hp
  have he : Near (M.w (-0.0005 * p) ∘ Sigma.fst) (d.flow M') (M'.exp H).val :=
    slot_fidelity R hd hp hf (h.weight_piece p)
  have length (a : ℝ) :
      (fun i => n i * M.w a i) =O[l] M.w (0.00001 + a) := by
    rw [M.scale.w_add]
    exact h.length.mul (isBigO_refl _ _)
  have hs : LMap.Short n (τ M) (d.flow M') :=
    ⟨Drive.flow_near hd.field,
      (length _).trans_tendsto (M.scale.tendsto_w_neg (by norm_num))⟩
  have hs' := hs.replace he.symm (M.scale.big (by linarith only [hp']))
  have hprod := (hs.near_vprod hs' he).mono (length _)
  refine (hprod.mono (M.scale.big (by linarith only [hp']))).trans ?_
  refine Near.mono ?_ ((bch_precision p M).trans (M.scale.big (by linarith only [hp'])))
  unfold Model.exp
  rw [collapse, M.field_vtrunc]
  exact R.vrealize p n (M'.field H) (.of_forall (τ_pos M)) (tendsto_τ M)
    ((length (-0.001)).trans (M.scale.big (by norm_num)))
    (h.weight_slotLog _ (by omega)).field

end OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Compression
