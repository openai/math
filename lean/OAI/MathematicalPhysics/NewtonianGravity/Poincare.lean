module

public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Flow
public import OAI.MathematicalPhysics.NewtonianGravity.Primitive
public import OAI.MathematicalPhysics.NewtonianGravity.Jet
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Primitives and Hamiltonian polynomials

Two applications of interchange of derivatives and integrals:

* Poincaré lemma for closed one-forms by radial contraction.
* `hasFDerivAt_integral_param`: tracking dependence of a Hamiltonian flow on
  a parameter (e.g. time-dependent canonical transforms in finite-order averaging).

Also Hamiltonian vector fields on a vector space with constant form: existence of
global smooth Hamiltonian; polynomial and homogeneous versions; Taylor truncation,
polynomial spans and antiderivatives.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed Topology ContDiff

set_option maxSynthPendingDepth 3

/-! ## Derivative under the interval integral -/

namespace OAI.MathematicalPhysics.NewtonianGravity

open Filter Set MeasureTheory
open Function (uncurry)

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → ℝ → F} {x : E} {a b : ℝ}

theorem hasFDerivAt_intervalIntegral_of_continuous {f' : E → ℝ → E →L[ℝ] F}
    (hi : ∀ᶠ y in 𝓝 x, IntervalIntegrable (f y) volume a b)
    (hd : ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc a b, HasFDerivAt (fun z => f z t) (f' y t) y)
    (hc : ∀ t ∈ uIcc a b, ContinuousAt (uncurry f') (x, t)) :
    HasFDerivAt (fun y => ∫ t in a..b, f y t) (∫ t in a..b, f' x t) x := by
  have hxc (t) (ht : t ∈ uIcc a b) : ContinuousAt (f' x) t :=
    (hc t ht).comp (f := fun s => (x, s)) (continuousAt_const.prodMk_nhds continuousAt_id)
  have hx : ContinuousOn (f' x) (uIcc a b) := fun t ht => (hxc t ht).continuousWithinAt
  have hb : ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc a b, ‖f' y t‖ < ‖f' x t‖ + 1 :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (hc t ht).norm.eventually_lt
        (((hxc t ht).norm.comp (x := (x, t)) continuousAt_snd).add continuousAt_const) (lt_add_one _)
  obtain ⟨s, hs, h⟩ := eventually_iff_exists_mem.mp (hd.and hb)
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun t => ‖f' x t‖ + 1) hs
    (hi.mono fun _ h => (intervalIntegrable_iff.mp h).aestronglyMeasurable)
    hi.self_of_nhds
    (intervalIntegrable_iff.mp hx.intervalIntegrable).aestronglyMeasurable
    (Eventually.of_forall fun t ht y hy => ((h y hy).2 t (uIoc_subset_uIcc ht)).le)
    ((hx.norm.add continuousOn_const).intervalIntegrable)
    (Eventually.of_forall fun t ht y hy => (h y hy).1 t (uIoc_subset_uIcc ht))

private theorem continuousAt_fderiv_slice {t : ℝ}
    (hf : ContDiffAt ℝ 1 (uncurry f) (x, t)) :
    ContinuousAt (fun p => fderiv ℝ (fun y => f y p.2) p.1) (x, t) := by
  exact (ContDiffAt.fderiv (f := fun p : E × ℝ => fun y => f y p.2) (n := 1)
    (hf.comp (f := fun q : (E × ℝ) × E => (q.2, q.1.2)) ((x, t), x)
      (contDiffAt_snd.prodMk contDiffAt_fst.snd))
    contDiffAt_fst (m := 0) (by simp)).continuousAt

theorem intervalIntegrable_fderiv_slice
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (uncurry f) (x, t)) :
    IntervalIntegrable (fun t => fderiv ℝ (fun y => f y t) x) volume a b :=
  ContinuousOn.intervalIntegrable fun t ht =>
    ((continuousAt_fderiv_slice (hf t ht)).comp (f := fun s => (x, s)) (x := t)
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

theorem hasFDerivAt_intervalIntegral
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (uncurry f) (x, t)) :
    HasFDerivAt (fun y => ∫ t in a..b, f y t)
      (∫ t in a..b, fderiv ℝ (fun y => f y t) x) x := by
  have h : ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (uncurry f) (y, t) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (hf t ht).eventually (by decide)
  apply hasFDerivAt_intervalIntegral_of_continuous
    (f' := fun y t => fderiv ℝ (fun z => f z t) y)
  · refine h.mono fun y hy => ContinuousOn.intervalIntegrable fun t ht => ?_
    exact ((hy t ht).continuousAt.comp (f := fun s => (y, s)) (x := t)
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  · exact h.mono fun y hy t ht =>
      (((hy t ht).differentiableAt one_ne_zero).comp (f := fun z => (z, t)) y
        (differentiableAt_id.prodMk (differentiableAt_const _))).hasFDerivAt
  · exact fun t ht => continuousAt_fderiv_slice (hf t ht)

theorem fderiv_intervalIntegral
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (uncurry f) (x, t)) (u : E) :
    fderiv ℝ (fun y => ∫ t in a..b, f y t) x u =
      ∫ t in a..b, fderiv ℝ (fun y => f y t) x u := by
  rw [(hasFDerivAt_intervalIntegral hf).fderiv]
  exact ContinuousLinearMap.intervalIntegral_apply (intervalIntegrable_fderiv_slice hf) u

end OAI.MathematicalPhysics.NewtonianGravity

/-! ## Primitives -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

open Set Filter MeasureTheory
open Function (uncurry)

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : E} {t a b : ℝ} {n : ℕ∞ω}

private theorem hasFDerivAt_integral {L : ℝ → E → ℝ} {B : ℝ → Lin E ℝ}
    (hl : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (uncurry L) (t, x))
    (hd : ∀ t ∈ uIcc a b, ∀ u, HasDerivAt (fun s => B s u) (fderiv ℝ (L t) x u) t) :
    HasFDerivAt (fun y => ∫ t in a..b, L t y) (B b - B a) x := by
  have h (t) (ht : t ∈ uIcc a b) : ContDiffAt ℝ 1 (uncurry fun y s => L s y) (x, t) :=
    (hl t ht).comp (f := fun p => (p.2, p.1)) (x, t) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hi := intervalIntegrable_fderiv_slice h
  refine (hasFDerivAt_intervalIntegral h).congr_fderiv
    (ContinuousLinearMap.ext fun u => ?_)
  rw [intervalIntegral_apply hi, sub_apply]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => B t u) (fun t ht => hd t ht u)
    ⟨(apply ℝ ℝ u).integrable_comp hi.1, (apply ℝ ℝ u).integrable_comp hi.2⟩

/-! ### Poincaré lemma -/

section
open AffineMap (lineMap)

variable {c : E} {α : E → Lin E ℝ}

/-- Primitive by radial contraction, on 1-forms. -/
def radial1 (c : E) (α : E → Lin E ℝ) (x : E) : ℝ :=
  ∫ t in (0 : ℝ)..1, α (lineMap c x t) (x - c)

private theorem radial_cd (ha : ContDiffAt ℝ n α (lineMap c x t)) :
    ContDiffAt ℝ n (fun z => α (lineMap c z.2 z.1) (z.2 - c)) (t, x) := by
  have hs : ContDiffAt ℝ n (fun z => z.2 - c) (t, x) :=
    contDiffAt_snd.sub contDiffAt_const
  have hl : ContDiffAt ℝ n (fun z => lineMap c z.2 z.1) (t, x) :=
    (contDiffAt_fst.smul hs).add (contDiffAt_const (c := c))
  exact (ha.comp (f := fun z : ℝ × E => lineMap c z.2 z.1) (t, x) hl).clm_apply hs

theorem contDiffAt_radial1 (ha : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ n α (lineMap c x t)) :
    ContDiffAt ℝ n (radial1 c α) x := by
  rw [← uIcc_of_le zero_le_one] at ha
  exact contDiffAt_intervalIntegral fun t ht =>
    (radial_cd (ha t ht)).comp (f := fun p => (p.2, p.1)) (x, t)
      (contDiffAt_snd.prodMk contDiffAt_fst)

theorem hasFDerivAt_radial1
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 α (lineMap c x t))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, d1 α (lineMap c x t) = 0) :
    HasFDerivAt (radial1 c α) (α x) x := by
  rw [← uIcc_of_le zero_le_one] at ha hd
  let B (t : ℝ) := t • α (lineMap c x t)
  have he : B 1 - B 0 = α x := by simp [B]
  rw [← he]
  apply hasFDerivAt_integral
    (L := fun t y => α (lineMap c y t) (y - c)) (fun t ht => radial_cd (ha t ht))
  -- For each u show that the spatial derivative applied to u
  -- of the integrand equals the time-derivative of B t u.
  intro t ht u
  have da := (ha t ht).differentiableAt one_ne_zero
  have hz : HasDerivAt (lineMap c x) (x - c) t :=
    (((hasDerivAt_id t).smul_const (x - c)).add_const c).congr_deriv (one_smul _ _)
  have dL : HasFDerivAt (fun y => lineMap c y t) (t • .id ℝ E) x :=
    (((hasFDerivAt_id x).sub_const c).const_smul t).add_const c
  have hv : HasDerivAt (fun s => α (lineMap c x s) u)
      (fderiv ℝ α (lineMap c x t) (x - c) u) t := by
    rw [← fderiv_eval_const da]
    exact (da.clm_apply (differentiableAt_const u)).hasFDerivAt.comp_hasDerivAt t hz
  refine ((hasDerivAt_id t).smul hv).congr_deriv ?_
  have hs : fderiv ℝ α (lineMap c x t) (x - c) u =
      fderiv ℝ α (lineMap c x t) u (x - c) := by
    rw [← sub_eq_zero, ← d1_apply, hd t ht]
    rfl
  symm
  refine (fderiv_eval (A := α ∘ fun y => lineMap c y t)
    (da.comp x dL.differentiableAt) (differentiableAt_id.sub_const c) u).trans ?_
  rw [fderiv_comp x da dL.differentiableAt, dL.fderiv,
      comp_apply, smul_apply, id_apply, map_smul, smul_apply, hs,
      ((hasFDerivAt_id x).sub_const c).fderiv, one_smul]
  rfl

theorem radial1_zero (α : E → Lin E ℝ) :
    radial1 0 α = fun x => ∫ t in (0 : ℝ)..1, α (t • x) x := by
  funext x
  simp only [radial1, AffineMap.lineMap_apply_module', sub_zero, add_zero]

theorem hasFDerivAt_radial
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 α (t • x))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, d1 α (t • x) = 0) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, α (t • y) y) (α x) x := by
  rw [← radial1_zero]
  apply hasFDerivAt_radial1 <;>
    simp only [AffineMap.lineMap_apply_module', sub_zero, add_zero] <;> assumption

@[simp] theorem radial1_self (c : E) (α : E → Lin E ℝ) : radial1 c α c = 0 := by
  simp [radial1]

end

/-- Every globally smooth infinitesimally symplectic vector field in a vector space has
a globally smooth Hamiltonian. -/
theorem IsHam.exists_primitive {β : Bil E} {X : E → E} (h : IsHam β X)
    (hs : IsSkew β) :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ ∀ x, HasFDerivAt H (β (X x)) x :=
  have ha : ContDiff ℝ ∞ (β ∘ X) := β.contDiff.comp h.smooth
  ⟨radial1 0 (β ∘ X), contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_radial1 fun _ _ => ha.contDiffAt, fun _ =>
    hasFDerivAt_radial1 (fun _ _ => (ha.of_le (by decide)).contDiffAt)
      (fun _ _ => h.d1 hs _)⟩

theorem isHam_iff [FiniteDimensional ℝ E] {β : Bil E} (hs : IsSymp β) {X : E → E} :
    IsHam β X ↔ ∃ H, ContDiff ℝ ∞ H ∧ ham (fun _ => β) H = X := by
  constructor
  · intro h
    obtain ⟨H, hH, hx⟩ := h.exists_primitive hs.skew
    exact ⟨H, hH, funext fun x => ham_eq hs (hx x)⟩
  · rintro ⟨H, hH, rfl⟩
    exact isHam_ham hs hH

/-! ### Variation in a Hamiltonian parameter -/

section

-- If at time t the flux is α, the Hamiltonian condition and chain rule give
-- α + g dp = d(H ∘ f)  where  g = ∂ₚH ∘ f.
-- Here the forms are in the variables (p, x), and f also takes the parameter p.
-- Thus the mixed components of dα (the variation) are given by the x-derivative of g.
private theorem d1_mixed {α : ℝ × E → Lin (ℝ × E) ℝ} {g K : ℝ × E → ℝ}
    {p : ℝ} (ha : DifferentiableAt ℝ α (p, x)) (hg : DifferentiableAt ℝ g (p, x))
    (hk : ∀ᶠ z in 𝓝 (p, x), HasFDerivAt K (α z + g z • fst ℝ ℝ E) z) (u : E) :
    d1 α (p, x) (1, 0) (0, u) = fderiv ℝ (fun y => g (p, y)) x u := by
  have hd : DifferentiableAt ℝ (fun z => g z • fst ℝ ℝ E) (p, x) :=
    hg.smul (differentiableAt_const _)
  have h₀ := d1_eq_zero_of_exact (ha.add hd) hk
  rw [d1_add ha hd, d1_smul hg (differentiableAt_const _)] at h₀
  rw [eq_neg_of_add_eq_zero_left h₀, fderiv_slice_right hg]
  simp [wedge1_apply, d1_apply]

private theorem chain_param {H : ℝ × F → ℝ} {f : ℝ × E → F} {z : ℝ × E}
    {A : Lin F ℝ} (hh : DifferentiableAt ℝ H (z.1, f z))
    (ha : HasFDerivAt (fun y => H (z.1, y)) A (f z))
    (hf : DifferentiableAt ℝ f z) :
    HasFDerivAt (fun w => H (w.1, f w))
      (A.comp (fderiv ℝ f z) + fderiv ℝ H (z.1, f z) (1, 0) • fst ℝ ℝ E) z := by
  change DifferentiableAt ℝ (uncurry (Function.curry H)) _ at hh
  refine (hh.hasFDerivAt.comp (f := fun w => (w.1, f w)) z
    ((fst ℝ ℝ E).hasFDerivAt.prodMk hf.hasFDerivAt)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  rw [comp_apply, prod_apply, fderiv_uncurry hh, vel_eq hh,
      add_apply, comp_apply, smul_apply, smul_eq_mul, mul_comm, add_comm]
  rw [← ha.fderiv]
  rfl

variable {Ω : F → Bil F} {H : ℝ → ℝ × F → ℝ} {f : ℝ → ℝ × E → F} {p : ℝ}

/-- If `f t` are solutions for the family of Hamiltonians `H`, then the integral
of the parameter derivative of `H` along solutions is a primitive for the flux
difference with respect to the parameter. In applications with parameter-independent
initial data the second flux vanishes. -/
theorem hasFDerivAt_integral_param
    (hc : ∀ t ∈ uIcc a b, IsClosedAt Ω (f t (p, x)))
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry f) (t, p, x))
    (hh : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry H) (t, p, f t (p, x)))
    (hv : ∀ t ∈ uIcc a b, ∀ᶠ z in 𝓝 (p, x),
      HasFDerivAt (fun w => H t (z.1, w)) (Ω (f t z) (vel f t z)) (f t z)) :
    HasFDerivAt (fun y => ∫ t in a..b, fderiv ℝ (H t) (p, f t (p, y)) (1, 0))
      (flux Ω (Function.curry (f b)) p x - flux Ω (Function.curry (f a)) p x) x := by
  let g := fun t (z : ℝ × E) => fderiv ℝ (H t) (z.1, f t z) (1, 0)
  have hg (t) (ht : t ∈ uIcc a b) : ContDiffAt ℝ 1 (uncurry g) (t, p, x) := by
    have h := contDiffAt_slice_fderiv (hh t ht) (m := 1) le_rfl
    exact (h.comp (f := fun z => (z.1, z.2.1, uncurry f z)) (t, p, x)
      (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk ((hf t ht).of_le (by decide))))).clm_apply
      contDiffAt_const
  refine hasFDerivAt_integral (L := fun t y => g t (p, y))
    (B := fun t => flux Ω (Function.curry (f t)) p x) ?_ ?_
  · exact fun t ht => (hg t ht).comp (f := fun z => (z.1, p, z.2)) (t, x)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  · intro t ht u
    have he : (fun s => flux Ω (Function.curry (f s)) p x u) =ᶠ[𝓝 t]
        fun s => pull2 Ω (f s) (p, x) (1, 0) (0, u) := by
      filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
        (eventually_diff (hf t ht) (by decide))] with s hs
      exact flux_eq_mixed (f := Function.curry (f s)) (slice_diff (g := f) (x := s) hs) u
    obtain ⟨hd, hp⟩ := variation_pull2 (hc t ht) (hf t ht)
    refine ((hp _ _).congr_of_eventuallyEq he).congr_deriv ?_
    refine d1_mixed (K := fun z => H t (z.1, f t z)) hd
      (slice_diff ((hg t ht).differentiableAt one_ne_zero)) ?_ u
    have hf' := slice_cd (hf t ht)
    have hlim : Tendsto (fun z => (z.1, f t z)) (𝓝 (p, x)) (𝓝 (p, f t (p, x))) :=
      continuousAt_fst.prodMk_nhds hf'.continuousAt
    filter_upwards [hlim.eventually (eventually_diff (slice_cd (hh t ht)) (by decide)),
      hv t ht, eventually_diff hf' (by decide)] with z hh hv hf
    exact chain_param hh hv hf

end

end OAI.MathematicalPhysics.NewtonianGravity.Symp

/-! ## Hamiltonian polynomials -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Bil E} {k : ℕ} {X : E → E} {H : E → ℝ}

theorem taylor_ham (Ω : Bil E) {x : E}
    (hh : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) H x) :
    taylor k (ham (fun _ => Ω) H) x = ham (fun _ => Ω) (taylor (k + 1) H x) := by
  funext v
  unfold ham
  rw [fderiv_taylor hh]
  exact taylor_clm Ω.inverse (hh.fderiv_right (by simp)) v

theorem hom_ham (Ω : Bil E) {x : E}
    (hh : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) H x) :
    hom k (ham (fun _ => Ω) H) x = ham (fun _ => Ω) (hom (k + 1) H x) := by
  funext v
  unfold ham
  rw [fderiv_hom hh]
  exact hom_clm Ω.inverse (hh.fderiv_right (by simp)) v

theorem isPoly_ham (Ω : Bil E) (hh : IsPoly (k + 1) H) :
    IsPoly k (ham (fun _ => Ω) H) :=
  hh.fderiv.clm Ω.inverse

theorem isHom_ham (Ω : Bil E) (hh : IsHom (k + 1) H) :
    IsHom k (ham (fun _ => Ω) H) :=
  hh.fderiv.clm Ω.inverse

theorem fderiv_ham (Ω : Bil E) {x : E} (hh : ContDiffAt ℝ 2 H x) (v : E) :
    fderiv ℝ (ham (fun _ => Ω) H) x v =
      ham (fun _ => Ω) (fun y => fderiv ℝ H y v) x := by
  have hd := (hh.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let A := ContinuousLinearMap.apply ℝ ℝ v
  change fderiv ℝ (Ω.inverse ∘ fderiv ℝ H) x v = Ω.inverse (fderiv ℝ (A ∘ fderiv ℝ H) x)
  rw [(Ω.inverse.hasFDerivAt.comp x hd.hasFDerivAt).fderiv,
    (A.hasFDerivAt.comp x hd.hasFDerivAt).fderiv, comp_apply]
  exact congrArg Ω.inverse (ContinuousLinearMap.ext fun w =>
    hh.isSymmSndFDerivAt (by simp) v w)

private theorem k_le_infty (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞)))

open Filter

/-- Taking homogeneous terms preserves the infinitesimal Hamiltonian condition. -/
theorem isHam_hom {x : E} (hx : ContDiffAt ℝ k X x)
    (he : ∀ᶠ y in 𝓝 x, fderiv ℝ X y ∈ spAlg Ω) :
    IsHam Ω (hom k X x) := by
  cases k with
  | zero =>
    rw [show hom 0 X x = fun _ => X x from funext (hom_zero X x)]
    exact isHam_const Ω _
  | succ k =>
    refine ⟨(hom_isHom _ _ _).contDiff, fun v => ?_⟩
    rw [fderiv_hom hx]
    intro a b
    let L := (Ω.flip b).comp (ContinuousLinearMap.apply ℝ E a)
    let R := -((Ω a).comp (ContinuousLinearMap.apply ℝ E b))
    have he' : (fun y => L (fderiv ℝ X y)) =ᶠ[𝓝 x] fun y => R (fderiv ℝ X y) :=
      he.mono fun _ h => h a b
    have hd := hx.fderiv_right (m := k) (by simp)
    exact (hom_clm L hd v).symm.trans ((congrFun (hom_congr k he') v).trans (hom_clm R hd v))

theorem isHam_taylor {x : E} (hx : ContDiffAt ℝ k X x)
    (he : ∀ᶠ y in 𝓝 x, fderiv ℝ X y ∈ spAlg Ω) :
    IsHam Ω (taylor k X x) := by
  induction k with
  | zero =>
    rw [show taylor 0 X x = fun _ => X x from funext (taylor_zero X x)]
    exact isHam_const Ω _
  | succ k ih =>
    rw [show taylor (k + 1) X x = taylor k X x + hom (k + 1) X x from funext (taylor_succ k X x)]
    exact (ih (hx.of_le (by exact_mod_cast Nat.le_succ k))).add (isHam_hom hx he)

protected theorem IsHam.taylor (h : IsHam Ω X) (k : ℕ) (x : E) :
    IsHam Ω (taylor k X x) :=
  isHam_taylor (h.smooth.of_le (k_le_infty k)).contDiffAt (Eventually.of_forall h.mem)

protected theorem IsHam.hom (h : IsHam Ω X) (k : ℕ) (x : E) :
    IsHam Ω (hom k X x) :=
  isHam_hom (h.smooth.of_le (k_le_infty k)).contDiffAt (Eventually.of_forall h.mem)

variable [FiniteDimensional ℝ E]

/-- A polynomial Hamiltonian vector field admits a polynomial Hamiltonian. -/
theorem IsHam.exists_poly (h : IsHam Ω X) (hs : IsSymp Ω) (hp : IsPoly k X) :
    ∃ H, IsPoly (k + 1) H ∧ ham (fun _ => Ω) H = X := by
  obtain ⟨H, hh, rfl⟩ := (isHam_iff hs).mp h
  exact ⟨_, taylor_isPoly _ H 0,
    (taylor_ham Ω (hh.of_le (k_le_infty _)).contDiffAt).symm.trans hp.taylor_at_zero⟩

/-- Surjectivity of directional differentiation on Hamiltonian polynomials. -/
theorem IsHam.antideriv (h : IsHam Ω X) (hs : IsSymp Ω) (hp : IsPoly k X)
    {v : E} (hv : v ≠ 0) :
    ∃ Y, IsHam Ω Y ∧ IsPoly (k + 1) Y ∧ ∀ x, fderiv ℝ Y x v = X x := by
  obtain ⟨H, hh, rfl⟩ := h.exists_poly hs hp
  obtain ⟨G, hg, h'⟩ := hh.antideriv hv
  exact ⟨_, isHam_ham hs hg.contDiff, isPoly_ham Ω hg, fun x => by
    rw [fderiv_ham Ω hg.contDiff.contDiffAt, funext h']⟩

theorem IsHam.exists_hom (h : IsHam Ω X) (hs : IsSymp Ω) (hp : IsHom k X) :
    ∃ H, IsHom (k + 1) H ∧ ham (fun _ => Ω) H = X := by
  obtain ⟨H, hh, rfl⟩ := (isHam_iff hs).mp h
  exact ⟨_, hom_isHom _ H 0,
    (hom_ham Ω (hh.of_le (k_le_infty _)).contDiffAt).symm.trans hp.hom_eq⟩

theorem IsHam.antideriv_hom (h : IsHam Ω X) (hs : IsSymp Ω) (hp : IsHom k X)
    {v : E} (hv : v ≠ 0) :
    ∃ Y, IsHam Ω Y ∧ IsHom (k + 1) Y ∧ ∀ x, fderiv ℝ Y x v = X x := by
  obtain ⟨H, hh, rfl⟩ := h.exists_hom hs hp
  obtain ⟨G, hg, h'⟩ := hh.antideriv hv
  exact ⟨_, isHam_ham hs hg.contDiff, isHom_ham Ω hg, fun x => by
    rw [fderiv_ham Ω hg.contDiff.contDiffAt, funext h']⟩

theorem ham_pow_pair (hs : IsSymp Ω) (v : E) (k : ℕ) :
    ham (fun _ => Ω) (fun x => Ω v x ^ (k + 1)) =
      (k + 1 : ℝ) • fun x => Ω v x ^ k • v := by
  funext x
  rw [ham_pow_clm, hs.inverse_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_smul]
  rfl

theorem isHam_pow_pair (hs : IsSymp Ω) (v : E) (k : ℕ) :
    IsHam Ω (fun x => Ω v x ^ k • v) := by
  have h := isHam_ham hs ((Ω v).contDiff.pow (k + 1))
  rw [ham_pow_pair hs] at h
  have h' := h.smul (k + 1 : ℝ)⁻¹
  rwa [inv_smul_smul₀ (by positivity : (k + 1 : ℝ) ≠ 0)] at h'

omit [FiniteDimensional ℝ E] in
private theorem ham_mem_of_span {s : Set (E → ℝ)} (hh : H ∈ Submodule.span ℝ s)
    {P : Submodule ℝ (E → E)}
    (hb : ∀ G ∈ s, Differentiable ℝ G ∧ ham (fun _ => Ω) G ∈ P) :
    Differentiable ℝ H ∧ ham (fun _ => Ω) H ∈ P := by
  induction hh using Submodule.span_induction with
  | mem => exact hb _ ‹_›
  | zero => exact ⟨differentiable_const _, Set.mem_of_eq_of_mem (ham_const _ 0) P.zero_mem⟩
  | add g h _ _ ig ih =>
    refine ⟨ig.1.add ih.1, ?_⟩
    have e : ham _ (g + h) = ham (fun _ => Ω) g + ham (fun _ => Ω) h :=
      funext fun x => ham_add _ (ig.1 x) (ih.1 x)
    rw [e]
    exact P.add_mem ig.2 ih.2
  | smul c g _ ih =>
    rw [ham_smul]
    exact ⟨ih.1.const_smul c, P.smul_mem c ih.2⟩

theorem IsHam.mem_span_dense (h : IsHam Ω X) (hs : IsSymp Ω) (hp : IsHom k X)
    {s : Set E} (hd : Dense s) :
    X ∈ Submodule.span ℝ {G | ∃ v ∈ s, G = fun x => Ω v x ^ k • v} := by
  obtain ⟨H, hh, rfl⟩ := h.exists_hom hs hp
  have hds := hs.surjective.denseRange.dense_image Ω.continuous hd
  refine (ham_mem_of_span (hh.mem_span_scalar_dense hds) ?_).2
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  rw [ham_pow_pair hs]
  exact ⟨(Ω v).differentiable.pow _, Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, rfl⟩)⟩

/-- Spanning by elementary shear fields in each homogeneous degree. -/
theorem IsHam.mem_span (h : IsHam Ω X) (hs : IsSymp Ω) (hp : IsHom k X) :
    X ∈ Submodule.span ℝ {G | ∃ v, G = fun x => Ω v x ^ k • v} := by
  simpa only [Set.mem_univ, true_and] using h.mem_span_dense hs hp dense_univ

end OAI.MathematicalPhysics.NewtonianGravity.Symp
