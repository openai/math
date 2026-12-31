module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Expansion of outflow speed

We compute the first and second coefficients of the outflow speed
on perturbed radial graphs. We use the convention

`sheet Γ L D s = Γ − sL − s² D`.

The first coefficient is `−linear B a L`, involving the transport
operator of the generators. We encapsulate negativity of the
second coefficient as `Negative`. Its key feature is that, at a
given point and keeping `D` fixed, it is unaffected by changes of
`L` preserving its first jet up to an overall sign.

We also construct the pin-local normalization from a pin ribbon. See Aj1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Function Set
open scoped ContDiff Topology

local notation "X" => ℝ × V 3
local notation "Y" => ℝ × (X →L[ℝ] ℝ)

/-- Second derivative in a fixed direction. -/
def bend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v : E) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x v v

/-- Linearized speed applied to a perturbation of radius. -/
def linear (B : X → V 3) (a v : X → ℝ) (q : X) : ℝ :=
  fderiv ℝ v q (1, B q) - a q * v q

/-- Pure second variation. -/
def quad (F : X × Y → ℝ) (Γ v : X → ℝ) (q : X) : ℝ :=
  bend (fun y => F (q, y)) (jet Γ q) (jet v q)

/-- Negativity of the second coefficient. -/
def Negative (F : X × Y → ℝ) (Γ : X → ℝ) (B : X → V 3) (a L D : X → ℝ) (q : X) :
    Prop :=
  quad F Γ L q < 2 * linear B a D q

section Chain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma bend_neg (f : E → ℝ) (x v : E) : bend f x (-v) = bend f x v := by
  simp [bend]

private lemma chain_aux {f : E → ℝ} {y : ℝ → E} {y₀ v w : E}
    (base : y 0 = y₀)
    (cf : ContDiffAt ℝ 2 f y₀)
    (cy : ContDiffAt ℝ 2 y 0)
    (d : deriv y 0 = v) (dd : deriv (deriv y) 0 = w) :
    deriv (f ∘ y) 0 = fderiv ℝ f y₀ v ∧
    deriv (deriv (f ∘ y)) 0 = bend f y₀ v + fderiv ℝ f y₀ w := by
  subst y₀ v w
  exact ⟨((cf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0
    (cy.differentiableAt (by decide)).hasDerivAt).deriv, chain₂ cf cy⟩

end Chain

variable {P : ℝ} {F : X × Y → ℝ} {Γ : X → ℝ} {B : X → V 3}
  {a L D u v : X → ℝ} {q : X}

attribute [local irreducible] bend ContDiffAt

private lemma partial_jet (h : Linearization P F Γ B a) (hq : rad q.2 = 1) (u : X → ℝ) :
    fderiv ℝ (fun y => F (q, y)) (jet Γ q) (jet u q) = linear B a u q := by
  have d := ((h.cd q hq).differentiableAt (by decide)).hasFDerivAt.comp (jet Γ q)
    (hasFDerivAt_prodMk_right q (jet Γ q))
  exact (DFunLike.congr_fun d.fderiv (jet u q)).trans (h.lin q hq _ _)

/-- The first two derivatives of the residual for a family.
The coefficients at a given angle and time involve just the first
time-angle jets of the family derivatives. -/
lemma res_coeff (h : Linearization P F Γ B a)
    {G : ℝ × X → ℝ} (hq : rad q.2 = 1)
    (base : (fun q => G (0, q)) = Γ)
    (cd : ContDiffAt ℝ 3 G (0, q))
    (dG : (fun q => ps G (0, q)) = u)
    (ddG : (fun q => ps (ps G) (0, q)) = v) :
    let S := fun s => res F (fun x => G (s, x)) q
    deriv S 0 = linear B a u q ∧
    deriv (deriv S) 0 = quad F Γ u q + linear B a v q := by
  dsimp only
  rw [← partial_jet h hq u, ← partial_jet h hq v]
  refine chain_aux (y := fun s => jetc G (s, q))
    (f := fun y => F (q, y)) (congrArg (fun g => jet g q) base)
    ?_ ?_ ?_ ?_
  · exact (h.cd q hq).comp (f := Prod.mk q) (jet Γ q)
      (contDiffAt_const.prodMk contDiffAt_id)
  · exact (cd_jetc cd (m := 2) le_rfl).comp (f := fun s => (s, q)) 0
      (contDiffAt_id.prodMk contDiffAt_const)
  · exact (ps_jetc (cd.of_le (by decide))).trans (congrArg (fun g => jet g q) dG)
  · exact (ps_ps_jetc cd).trans (congrArg (fun g => jet g q) ddG)

/-! ### Algebra of the coefficients -/

variable (F Γ B a)

lemma linear_neg (u : X → ℝ) (q : X) :
    linear B a (fun x => -u x) q = -linear B a u q := by
  rw [linear, linear, fderiv_fun_neg, neg_apply, mul_neg]
  exact (neg_sub_neg _ _).trans (neg_sub _ _).symm

lemma linear_add (du : DifferentiableAt ℝ u q) (dv : DifferentiableAt ℝ v q) :
    linear B a (fun x => u x + v x) q = linear B a u q + linear B a v q := by
  rw [linear, linear, linear, fderiv_fun_add du dv, add_apply,
    mul_add, add_sub_add_comm]

lemma linear_const_mul (du : DifferentiableAt ℝ u q) (c : ℝ) :
    linear B a (fun x => c * u x) q = c * linear B a u q := by
  rw [linear, linear, fderiv_const_mul du, smul_apply,
    smul_eq_mul, mul_left_comm (a q), mul_sub]

lemma linear_mul (du : DifferentiableAt ℝ u q) (dv : DifferentiableAt ℝ v q) :
    linear B a (fun x => u x * v x) q =
      u q * linear B a v q + fderiv ℝ u q (1, B q) * v q := by
  rw [linear, linear, fderiv_fun_mul du dv, add_apply,
    smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, add_sub_right_comm, mul_left_comm (a q), mul_sub, mul_comm (v q)]

lemma linear_congr (eq : jet u q = jet v q) : linear B a u q = linear B a v q := by
  have e1 : u q = v q := congrArg Prod.fst eq
  have e2 : fderiv ℝ u q = fderiv ℝ v q := congrArg Prod.snd eq
  rw [linear, linear, e1, e2]

lemma period_linear (hu : Periodic u (P, 0)) (hb : Periodic B (P, 0)) (ha : Periodic a (P, 0)) :
    Periodic (linear B a u) (P, 0) := fun q => by
  rw [linear, linear, hu q, hb q, ha q, period_df hu q]

lemma cd_linear {m : ℕ∞ω} (cu : ContDiffAt ℝ (m + 1) u q)
    (cb : ContDiffAt ℝ m B q) (ca : ContDiffAt ℝ m a q) :
    ContDiffAt ℝ m (linear B a u) q :=
  ((cu.fderiv_right le_rfl).clm_apply (contDiffAt_const.prodMk cb)).sub
    (ca.mul (cu.of_le le_self_add))

lemma jet_neg (u : X → ℝ) (q : X) : jet (fun x => -u x) q = -jet u q :=
  Prod.ext rfl fderiv_fun_neg

lemma jet_congr (eq : u =ᶠ[𝓝 q] v) : jet u q = jet v q :=
  Prod.ext eq.self_of_nhds eq.fderiv_eq

lemma jet_mul (hu : jet u q = (1, 0)) (du : DifferentiableAt ℝ u q)
    (dv : DifferentiableAt ℝ v q) : jet (fun x => u x * v x) q = jet v q := by
  have e1 : u q = 1 := congrArg Prod.fst hu
  have e2 : fderiv ℝ u q = 0 := congrArg Prod.snd hu
  rw [jet, jet, fderiv_fun_mul du dv, e1, e2, smul_zero, add_zero, one_smul, one_mul]

lemma quad_neg (v : X → ℝ) (q : X) : quad F Γ (fun x => -v x) q = quad F Γ v q := by
  rw [quad, quad, jet_neg, bend_neg]

variable {F Γ B a}

lemma Negative.congr (h : Negative F Γ B a L D q) (eq : jet u q = jet L q) :
    Negative F Γ B a u D q := by
  rw [Negative, quad, eq]
  exact h

lemma Negative.congr_neg (h : Negative F Γ B a L D q) (eq : jet u q = -jet L q) :
    Negative F Γ B a u D q := by
  rw [Negative, quad, eq, bend_neg]
  exact h

/-! ### Strict sign -/

private lemma ps_sheet (Γ L D : X → ℝ) (s : ℝ) (q : X) :
    ps (Function.uncurry (sheet Γ L D)) (s, q) = -L q - (2 * s) * D q := by
  have d := (((hasDerivAt_const s (Γ q)).sub ((hasDerivAt_id' s).mul_const (L q))).sub
    (((hasDerivAt_id' s).pow 2).mul_const (D q)))
  simp only [one_mul, zero_sub, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one] at d
  exact d.deriv

private lemma ps_ps_sheet (Γ L D : X → ℝ) (q : X) :
    ps (ps (Function.uncurry (sheet Γ L D))) (0, q) = -2 * D q := by
  have d := ((hasDerivAt_const (0 : ℝ) (-L q)).sub
    (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (D q))).deriv
  rw [mul_one, zero_sub, ← neg_mul] at d
  rw [ps, funext (fun s => ps_sheet Γ L D s q)]
  exact d

/-- Strict sign test on a compact portion of the cylinder. -/
lemma strict_on (h : Linearization P F Γ B a)
    (cl : ContDiff ℝ 3 L) (cd : ContDiff ℝ 3 D)
    {K : Set X} (compact : IsCompact K) (sub : ∀ q ∈ K, rad q.2 = 1)
    (nonneg : ∀ q ∈ K, 0 ≤ linear B a L q)
    (neg : ∀ q ∈ K, linear B a L q = 0 → Negative F Γ B a L D q) :
    ∃ c < 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ q ∈ K, res F (sheet Γ L D s) q ≤ c * s ^ 2 := by
  let G := Function.uncurry (sheet Γ L D)
  let S (p : ℝ × X) := res F (sheet Γ L D p.1) p.2
  have base : (fun q => G (0, q)) = Γ := sheet_zero Γ L D
  have cg : ContDiff ℝ 3 G := cd_sheet h.Γ_cd cl cd
  have coeff (q : X) (hq : q ∈ K) :
      ps S (0, q) = -linear B a L q ∧
      ps (ps S) (0, q) = quad F Γ L q - 2 * linear B a D q := by
    rw [← linear_neg, ← quad_neg, sub_eq_add_neg, ← neg_mul,
      ← linear_const_mul _ _ (cd.differentiable (by decide) q)]
    refine res_coeff h (sub q hq) base cg.contDiffAt ?_ (funext (ps_ps_sheet _ _ _))
    exact funext fun x => (ps_sheet Γ L D 0 x).trans (by rw [mul_zero, zero_mul, sub_zero])
  refine quadratic_margin compact (u := S) ?_ ?_ ?_ ?_
  · intro q hq
    have cf : ContDiffAt ℝ 2 F (q, jetc G (0, q)) := by
      change ContDiffAt ℝ 2 F (q, jet (fun x => G (0, x)) q)
      rw [base]
      exact h.cd q (sub q hq)
    exact cf.comp (f := fun p => (p.2, jetc G p)) (0, q)
      (contDiffAt_snd.prodMk (cd_jetc cg.contDiffAt le_rfl))
  · intro q hq
    change res F (sheet Γ L D 0) q ≤ 0
    rw [sheet_zero, h.zero q (sub q hq)]
  · intro q hq
    rw [(coeff q hq).1, neg_nonpos]
    exact nonneg q hq
  · intro q hq
    rw [(coeff q hq).1, neg_eq_zero, (coeff q hq).2, sub_neg]
    exact neg q hq

/-- Global strict sign test. -/
lemma strict (h : Linearization P F Γ B a) (hP : 0 < P)
    (cl : ContDiff ℝ 3 L) (cd : ContDiff ℝ 3 D)
    (pl : Periodic L (P, 0)) (pd : Periodic D (P, 0))
    (nonneg : ∀ q : X, rad q.2 = 1 → 0 ≤ linear B a L q)
    (neg : ∀ q : X, rad q.2 = 1 → linear B a L q = 0 → Negative F Γ B a L D q) :
    ∃ c < 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ q : X, rad q.2 = 1 →
      res F (sheet Γ L D s) q ≤ c * s ^ 2 := by
  obtain ⟨c, cn, test⟩ := strict_on h cl cd (compact_cycle P) (fun _ hq => hq.2)
    (fun q hq => nonneg q hq.2) (fun q hq => neg q hq.2)
  refine ⟨c, cn, test.mono fun s hs => cycle_all hP ?_ hs⟩
  exact (period_res h.period (period_sheet h.Γ_period pl pd s)).comp (· ≤ c * s ^ 2)

/-! ### Local gauging from the ribbon

Rather than solving a cohomological equation on a whole neighborhood
of the source, we normalize just on the pin, building an initial gauge
`L` for which the first coefficient vanishes there together with its
(spherical) first derivatives. And we choose `D` such that the second
coefficient is negative there. This is enough: we can subsequently
adjust to get a strict first-order sign elsewhere.

We do the local normalization directly using jets of the ribbon.
As the family of residuals has vanishing first jet along the ribbon ray,
the jet trick ensures first derivatives of its first coefficient vanish
at the pin, and that even its second coefficient vanishes there. But
the ribbon is *not* periodic to second order! We reparametrize through
second order to correct the shift. This costs a strictly negative
change to the second coefficient, giving exactly the desired sign.

This gives a version of the argument checking the sign of average b
in Aj1.2; here we start with the stationary-jet form of the pin return
hypothesis (see `Defs.lean`).
-/

/-- Gauge with desired signs/jets at the pin only. -/
structure LocalGauge (n : ℕ) (P : ℝ) (F : X × Y → ℝ) (Γ : X → ℝ)
    (B : X → V 3) (a : X → ℝ) (pin : ℝ → V 3) (L D : X → ℝ) : Prop where
  L_cd : ContDiff ℝ n L
  D_cd : ContDiff ℝ n D
  L_period : Periodic L (P, 0)
  D_period : Periodic D (P, 0)
  pos (t : ℝ) : 0 < L (t, pin t)
  flat (t : ℝ) : jet (linear B a L ∘ proj) (t, pin t) = 0
  neg (t : ℝ) : Negative F Γ B a L D (t, pin t)

variable {n : ℕ} {pin : ℝ → V 3} {G : ℝ × X → ℝ} {c : ℝ}

lemma LocalGauge.congr (g : LocalGauge n P F Γ B a pin L D) (hp : ∀ t, rad (pin t) = 1)
    (cu : ContDiff ℝ n u) (pu : Periodic u (P, 0))
    (eq : ∀ t, u =ᶠ[𝓝 (t, pin t)] L) :
    LocalGauge n P F Γ B a pin u D where
  L_cd := cu
  D_cd := g.D_cd
  L_period := pu
  D_period := g.D_period
  pos t := (g.pos t).trans_eq (eq t).self_of_nhds.symm
  neg t := (g.neg t).congr (jet_congr (eq t))
  flat t := by
    refine (jet_congr ?_).trans (g.flat t)
    have tc := (cd_proj (q := (t, pin t)) (m := 0) (hp t)).continuousAt.tendsto
    rw [proj_eq (hp t)] at tc
    exact (tc.eventually (eventually_eventually_nhds.mpr (eq t))).mono fun x hx =>
      linear_congr B a (jet_congr hx)

private lemma ribbon_flat (h : Linearization P F Γ B a)
    (base : (fun q => G (0, q)) = Γ)
    (cd : ∀ q, ContDiffAt ℝ 3 G (0, q))
    (hq : rad q.2 = 1)
    (ray : ∃ y : ℝ → X, y 0 = q ∧ ∀ᶠ s in 𝓝 0, DifferentiableAt ℝ y s ∧
      jetc (ribbonRes F G) (s, y s) = 0)
    (dG : (fun x => ps G (0, x)) = u)
    (ddG : (fun x => ps (ps G) (0, x)) = v) :
    jet (linear B a u ∘ proj) q = 0 ∧
    quad F Γ u q + linear B a v q = 0 := by
  let S := ribbonRes F G
  have cs : ContDiffAt ℝ 2 S (0, q) := by
    have cf : ContDiffAt ℝ 2 F (proj q, jetc G (0, proj q)) := by
      change ContDiffAt ℝ 2 F (proj q, jet (fun x => G (0, x)) (proj q))
      rw [base]
      exact h.cd _ (proj_mem q)
    have cp : ContDiffAt ℝ 2 (fun p : ℝ × X => proj p.2) (0, q) :=
      (cd_proj hq).comp (0, q) contDiffAt_snd
    exact cf.comp (f := fun p => (proj p.2, jetc G (p.1, proj p.2))) (0, q)
      (cp.prodMk ((cd_jetc (cd (proj q)) le_rfl).comp (f := fun p => (p.1, proj p.2))
        (0, q) (contDiffAt_fst.prodMk cp)))
  have h0 (x) : S (0, x) = 0 := by
    change res F (fun q => G (0, q)) (proj x) = 0
    rw [base, h.zero _ (proj_mem x)]
  have vanish : jetc (ps S) (0, q) = 0 ∧ ps (ps S) (0, q) = 0 := by
    obtain ⟨y, rfl, along⟩ := ray
    exact jet_trick cs h0 along
  have coeff (x : X) : ps S (0, x) = (linear B a u ∘ proj) x ∧
      ps (ps S) (0, x) = quad F Γ u (proj x) + linear B a v (proj x) :=
    res_coeff h (proj_mem x) base (cd _) dG ddG
  refine ⟨?_, ?_⟩
  · rw [← funext (fun x => (coeff x).1)]
    exact vanish.1
  · have eq := (coeff q).2
    rwa [proj_eq hq, vanish.2, eq_comm] at eq

private lemma linear_time (du : DifferentiableAt ℝ u q) :
    linear B a (fun x => x.1 * u x) q = q.1 * linear B a u q + u q := by
  rw [linear_mul _ _ differentiableAt_fst du, hasFDerivAt_fst.fderiv]
  change _ + (1 : ℝ) * _ = _
  rw [one_mul]

private lemma correct (du : DifferentiableAt ℝ u q) (dv : DifferentiableAt ℝ v q)
    (hk : 0 < c) (hu : u q < 0)
    (zero : linear B a u q = 0) (cancel : quad F Γ u q + linear B a v q = 0) :
    Negative F Γ B a (fun x => -u x)
      (fun x => (-2 : ℝ)⁻¹ * (v x + c * (x.1 * u x))) q := by
  have dt := differentiableAt_fst.fun_mul du
  have dk := (differentiableAt_const c).fun_mul dt
  rw [Negative, quad_neg, linear_const_mul _ _ (dv.fun_add dk),
      linear_add _ _ dv dk, linear_const_mul _ _ dt, linear_time du, zero, mul_zero, zero_add]
  rw [inv_neg, neg_mul, mul_neg, mul_inv_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0),
    eq_neg_of_add_eq_zero_left cancel, neg_lt_neg_iff, add_lt_iff_neg_left]
  exact mul_neg_of_pos_of_neg hk hu

private lemma jump_cancel {t c u v : ℝ} (hP : 0 < P) :
    v - c * u + (c / P) * ((t + P) * u) = v + (c / P) * (t * u) := by
  rw [add_mul t, mul_add (c / P), ← mul_assoc (c / P) P,
    div_mul_cancel₀ c hP.ne', add_comm _ (c * u), ← add_assoc, sub_add_cancel]

lemma exists_localGauge (h : Linearization P F Γ B a) (hP : 0 < P)
    (hn : 1 ≤ n) (ribbon : HasRibbon n P F Γ pin) (hp : ∀ t, rad (pin t) = 1) :
    ∃ L D, LocalGauge n P F Γ B a pin L D := by
  obtain ⟨G, c, r⟩ := ribbon
  let u (q : X) := ps G (0, q)
  let v (q : X) := ps (ps G) (0, q)
  have cn : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have ne : (n : ℕ∞ω) ≠ 0 := ne_of_gt (zero_lt_one.trans_le cn)
  have cd (q) : ContDiffAt ℝ 3 G (0, q) :=
    (r.cd q).of_le (show (1 : ℕ∞ω) + 2 ≤ _ from add_le_add_left cn _)
  have cu0 (q) : ContDiffAt ℝ (n + 1) (ps G) (0, q) :=
    cd_ps (r.cd q) (by rw [add_assoc]; exact le_rfl)
  have cu : ContDiff ℝ n u := contDiff_iff_contDiffAt.mpr fun q =>
    ((cu0 q).of_le le_self_add).comp (f := Prod.mk 0) q
      (contDiffAt_const.prodMk contDiffAt_id)
  have cv : ContDiff ℝ n v := contDiff_iff_contDiffAt.mpr fun q =>
    (cd_ps (cu0 q) le_rfl).comp (f := Prod.mk 0) q (contDiffAt_const.prodMk contDiffAt_id)
  have flat (t) := ribbon_flat h (funext r.base) cd (hp t) (r.stationary t)
    (show (fun x => ps G (0, x)) = u from rfl) (show (fun x => ps (ps G) (0, x)) = v from rfl)
  refine ⟨(fun q => -u q), (fun q => (-2 : ℝ)⁻¹ * (v q + (c / P) * (q.1 * u q))), {
    L_cd := cu.neg
    D_cd := contDiff_const.mul (cv.add (contDiff_const.mul (contDiff_fst.mul cu)))
    L_period := fun q => congrArg Neg.neg (r.loop q)
    D_period := ?_
    pos := fun t => neg_pos.mpr (r.transverse t)
    flat := ?_
    neg := ?_
  }⟩
  · intro q
    simp only [u, v, Prod.fst_add]
    rw [r.jump, r.loop, jump_cancel hP]
  · intro t
    have eq : linear B a (fun x => -u x) ∘ proj = fun x => -(linear B a u ∘ proj) x :=
      funext fun _ => linear_neg ..
    rw [eq, jet_neg, (flat t).1, neg_zero]
  · intro t
    have zero : linear B a u (proj (t, pin t)) = 0 := congrArg Prod.fst (flat t).1
    rw [proj_eq (hp t)] at zero
    exact correct (cu.differentiable ne _) (cv.differentiable ne _) (div_pos r.pos hP)
      (r.transverse t) zero (flat t).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj
