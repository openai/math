module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.Mat
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Defs
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Pos

open Hol Set Filter Topology
open scoped FastNormed ContDiff Matrix.Norms.Operator

local notation "𝓝+" => 𝓝[>] (0 : ℝ)

/-! ## The six jet coefficients and the matrix to analyze -/

section Obstruction
open LieCoords FP

@[expose] public section

/-- Critical limits along the arc. -/
def HasLead (T : ℝ → FP.Test → ℝ) : Prop :=
  ∃ c, Critical c ∧ ∀ i : FP.Test, Lead i.deg (fun u => T u i) (c i)

lemma scale_critical {c} (hc : Critical c) {w : ℝ} (hw : w ≠ 0) :
    Critical (fun i => w * c i) := by
  refine ⟨mul_ne_zero hw hc.θθ, mul_ne_zero hw hc.θl, mul_ne_zero hw hc.ll, ?_⟩
  intro x
  rw [← mul_neg, mul_left_comm 2 w]
  simp only [mul_assoc, ← mul_sub, ← mul_add, ne_eq, mul_eq_zero, or_iff_right hw]
  rw [← mul_assoc 2]
  exact hc.clash x

lemma HasLead.scale {T} (hT : HasLead T) {w : ℝ → ℝ} {a} (hw : Tendsto w 𝓝+ (𝓝 a)) (ha : a ≠ 0) :
    HasLead (fun u i => w u * T u i) := by
  obtain ⟨_, hc, hl⟩ := hT
  exact ⟨_, scale_critical hc ha, fun i => (hl i).mul_left hw⟩

lemma HasLead.tends_zero {T} (hT : HasLead T) (i) :
    Tendsto (fun u => T u i) 𝓝+ (𝓝 0) := by
  obtain ⟨_, -, hl⟩ := hT
  exact (hl i).tends_zero (by cases i <;> decide)

/-- The odd bending of the Hamiltonian vector field. -/
def bend (t : FP.Test → ℝ) : Mat :=
  shape (-t .θθ) (t .θl) (t .ll) (t .lj) (-t .θj)

end

/-- Correction to the connection matrix in a varying frame `P`
(with arc derivative `v`). -/
def correction (t : FP.Test → ℝ) (P v : Mat) : Mat :=
  P⁻¹ * (bend t * P - (2 * t .τ) • v)

lemma correction_scale (w : ℝ) (t P v) :
    correction (fun i => w * t i) P v = w • correction t P v := by
  rw [correction, correction, ← mul_smul_comm, smul_sub, ← smul_mul_assoc]
  simp only [bend, shape_sum, smul_add, smul_smul, mul_neg, mul_left_comm 2 w]

lemma correction_adj (t P v) {C} (hu : UnitMat C) :
    correction t (P * C⁻¹) (v * C⁻¹) = adj C (correction t P v) := by
  rw [correction, correction, adj_apply, Matrix.mul_inv_rev, hu.inv_inv, ← mul_assoc (bend _),
    ← smul_mul_assoc, ← sub_mul, ← mul_assoc, mul_assoc C]

/-! ## Leading terms in the frame with P(0) = 1 -/

lemma correction_diff (t P v) (hu : UnitMat P) :
    P⁻¹ * (bend t * (P - 1) - (P - 1) * bend t - (2 * t .τ) • v) =
      correction t P v - bend t := by
  rw [mul_sub (bend t), sub_mul, mul_one, one_mul, sub_sub_sub_cancel_right,
    sub_right_comm, mul_sub, hu.inv_mul_cancel, correction]

lemma append_high {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g r : ℝ → E} {a b} {d k} (hg : Lead d g a) (hr : Lead k r b) (hl : d < k) :
    Lead d (fun u => g u + r u) a :=
  (hg.add (hr.lower hl)).cast (add_zero _)

variable {D : Submodule ℝ Mat} {P S : ℝ → Mat}

/-- Extract the first of two terms modulo D and strip it. -/
lemma peel (hs : ContDiffAt ℝ 5 S 0) {d} (hd : d ≤ 10)
    {z : ℝ → ℝ} {r : ℝ → Mat} {a : ℝ} {x : Mat}
    (ha : a ≠ 0) (hl : Lead d (fun u => z u • x + r u) (a • x))
    (hm : ∀ᶠ u in 𝓝+, S u + (z u • x + r u) ∈ D) :
    x ∈ D ∧ ∀ᶠ u in 𝓝+, S u + r u ∈ D := by
  have hx := (D.smul_mem_iff ha).mp (hl.mem hd hs hm)
  refine ⟨hx, hm.mono fun u hu => ?_⟩
  rwa [add_left_comm, D.add_mem_iff_right (D.smul_mem _ hx)] at hu

variable {T : ℝ → FP.Test → ℝ}

lemma deriv_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ContDiffAt ℝ 5 g 0) :
    Tendsto (deriv g) 𝓝+ (𝓝 (deriv g 0)) :=
  (hg.derivWithin (m := 1) (by decide)).continuousAt.mono_left nhdsWithin_le_nhds

/-- Effect of the varying frame first appears at scale seven, as a bracket. -/
lemma bracket_term {B : Mat}
    (hP : ContDiffAt ℝ 5 P 0) (hP0 : P 0 = 1)
    (hB : Lead 5 (fun u => bend (T u)) B)
    (ht : Lead 7 (fun u => 2 * T u .τ) 0) :
    Lead 7 (fun u => correction (T u) (P u) (deriv P u) - bend (T u))
      (B * deriv P 0 - deriv P 0 * B) := by
  have h0 := Special.one.unit
  have h1 := tendstoEnd (hP.continuousAt.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) hP0
  have hi : Tendsto (fun u => (P u)⁻¹) 𝓝+ (𝓝 1) :=
    tendstoEnd (h0.continuous.tendsto.comp h1) inv_one
  have slope := right_slope ((hP.differentiableAt (by decide)).hasDerivAt.sub_const 1)
    (sub_eq_zero.mpr hP0)
  have hl :=
    (((hB.mul_slope slope).sub (hB.slope_mul slope)).sub (ht.smul (deriv_limit hP))).mul_left hi
  rw [one_mul, zero_smul, sub_zero] at hl
  exact hl.congr ((h1.eventually h0.eventually).mono fun _ hu => correction_diff _ _ _ hu)

lemma minus {g : ℝ → ℝ} {d a} (hg : Lead d g a) :
    Lead d (fun u => -g u) (-a) :=
  (hg.limit.neg).congr fun _ => (mul_neg ..).symm

/-- The scales 5, 6, 7 force the full linear part `sl₂`.
Hence if D is proper there is no translation part. -/
lemma linear_part
    (hD : D ≤ lieSpace) (hL : LieClosed D) (hp : ¬ lieSpace ≤ D)
    (hP : ContDiffAt ℝ 5 P 0) (hP0 : P 0 = 1) (hs : ContDiffAt ℝ 5 S 0)
    (hT : HasLead T)
    (hm : ∀ᶠ u in 𝓝+, S u + correction (T u) (P u) (deriv P u) ∈ D) :
    ∀ Y ∈ D, Y 0 2 = 0 ∧ Y 1 2 = 0 := by
  obtain ⟨c, hc, hl⟩ := hT
  -- Lead of the three pieces of bend (lower, diagonal, rest).
  have h5 := (minus (hl .θθ)).smul_const f
  have h6 := (hl .θl).smul_const h
  let rest u := T u .ll • e + (T u .lj • p + -T u .θj • q)
  have h7 : Lead 7 rest (c .ll • e) := by
    have hq := (minus (hl .θj)).smul_const q
    have hp' := (hl .lj).smul_const p
    exact append_high ((hl .ll).smul_const e) ((hp'.lower (by decide)).add hq) (by decide)
  let B := -c .θθ • f
  have hB : Lead 5 (fun u => bend (T u)) B := by
    simp only [bend, shape_sum]
    exact append_high h5 (append_high h6 h7 (by decide)) (by decide)
  -- Add the varying frame term to the rest.
  have bt := bracket_term hP hP0 hB (((hl .τ).mul_left tendsto_const_nhds).lower (by decide))
  have H7 := h7.add bt
  have H6 := append_high h6 H7 (by decide)
  have H5 := append_high h5 H6 (by decide)
  -- Peel in turn.
  obtain ⟨hf, hm6⟩ := peel hs (by decide) (neg_ne_zero.mpr hc.θθ) H5 (hm.mono fun u hu => by
    have he : bend (T u) = -T u .θθ • f + (T u .θl • h + rest u) := shape_sum ..
    rw [← add_assoc (T u .θl • h), ← add_assoc (-T u .θθ • f), ← he, add_sub_cancel]
    exact hu)
  obtain ⟨hh, hm7⟩ := peel hs (by decide) hc.θl H6 hm6
  refine last_col hD hL hf hh (H7.mem (by decide) hs hm7) ?_ hp
  -- The (0,1) entry is not affected by the bracket.
  rw [show B = -c .θθ • f from rfl, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, f_comm, smul_zero, add_zero,
    show e 0 1 = 1 from rfl, smul_eq_mul, mul_one]
  exact hc.ll

/-! ## Translation obstruction -/

def Fits (g : ℝ → ℝ) : Prop :=
  ∃ s, ContDiffAt ℝ 5 s 0 ∧ g =ᶠ[𝓝+] s

lemma Fits.vanish {g} (hf : Fits g) {d x} (hd : d ≤ 10)
    (hg : Lead d g x) : x = 0 := by
  obtain ⟨_, hs, he⟩ := hf
  exact (hg.congr he).rigid hd hs

/-- If a smooth frame's last column did not have to absorb anything singular,
its derivative would solve incompatible equations. -/
lemma no_fit (hT : HasLead T)
    {a b j : ℝ → ℝ} (ha : ContDiffAt ℝ 5 a 0) (hb : ContDiffAt ℝ 5 b 0)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (hj : Tendsto j 𝓝+ (𝓝 1))
    (hx : Fits (fun u => T u .θl * a u + T u .ll * b u + T u .lj * j u -
      2 * T u .τ * deriv a u))
    (hy : Fits (fun u => -T u .θθ * a u + -T u .θl * b u + -T u .θj * j u -
      2 * T u .τ * deriv b u)) : False := by
  obtain ⟨c, hc, hl⟩ := hT
  have sa := right_slope (ha.differentiableAt (by decide)).hasDerivAt ha0
  have sb := right_slope (hb.differentiableAt (by decide)).hasDerivAt hb0
  have ht := (hl .τ).mul_left (tendsto_const_nhds (x := 2))
  have ya := minus (hl .θθ)
  have yb := (minus (hl .θl)).mul_slope sb
  have yj := (minus (hl .θj)).mul hj
  have yd := ht.mul (deriv_limit hb)
  -- Scale 7 in the second component forces a' = 0.
  have hzero : deriv a 0 = 0 := by
    have y7 := append_high (append_high (ya.mul_slope sa) yb (by decide)) yj (by decide)
    have hy7 := hy.vanish (by decide) (y7.sub (yd.lower (by decide)))
    rw [sub_zero] at hy7
    exact (mul_eq_zero.mp hy7).resolve_left (neg_ne_zero.mpr hc.θθ)
  -- Scales 8 and 9.
  apply hc.clash (deriv b 0)
  · have ya8 := ya.mul_flat (ha.of_le (by decide)) ha0 hzero (k := 8) (by decide)
    have hy8 := hy.vanish (by decide) (((ya8.add yb).add yj).sub yd)
    rwa [zero_add, mul_one, add_comm, neg_mul, ← sub_eq_add_neg] at hy8
  · have xa := (hl .θl).mul_flat (ha.of_le (by decide)) ha0 hzero (k := 9) (by decide)
    have xb := (hl .ll).mul_slope sb
    have xj := (hl .lj).mul hj
    have ha' := ha.derivWithin (m := 1) (by decide)
    have xd := ht.mul_slope (right_slope (ha'.differentiableAt (by decide)).hasDerivAt hzero)
    have hx9 := hx.vanish (by decide) (((xa.add xb).add xj).sub (xd.lower (by decide)))
    rwa [sub_zero, zero_add, mul_one, add_comm] at hx9

lemma normalized
    (hD : D ≤ lieSpace) (hL : LieClosed D)
    (hP : ContDiffAt ℝ 5 P 0) (hP0 : P 0 = 1) (hs : ContDiffAt ℝ 5 S 0)
    (hT : HasLead T)
    (hm : ∀ᶠ u in 𝓝+, S u + correction (T u) (P u) (deriv P u) ∈ D) :
    lieSpace ≤ D := by
  by_contra hp
  have last := linear_part hD hL hp hP hP0 hs hT hm
  have vanish {Y} (hy : Y ∈ D) (X : Mat) (i) : (X * Y) i 2 = 0 := by
    obtain ⟨h0, h1⟩ := last Y hy
    have h2 := (hD hy).2 2
    rw [Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h2]
    simp only [mul_zero, add_zero]
  let c (i) := (elem i 2) ∘ P
  have hc (i) : ContDiffAt ℝ 5 (c i) 0 :=
    (elem i 2).contDiff.contDiffAt.comp _ hP
  have hc0 i : c i 0 = (1 : Mat) i 2 := congrArg (elem i 2) hP0
  have fit (i) : Fits (fun u =>
      bend (T u) i 0 * c 0 u + bend (T u) i 1 * c 1 u + bend (T u) i 2 * c 2 u -
        2 * T u .τ * deriv (c i) u) := by
    refine ⟨_, ((elem i 2).contDiff.contDiffAt.comp 0 (hP.mul hs)).neg, ?_⟩
    have hau : UnitMat (P 0) := hP0.symm ▸ Special.one.unit
    have hne := (hP.continuousAt.eventually hau.eventually).and (hP.eventually (by decide))
    filter_upwards [hm, hne.filter_mono nhdsWithin_le_nhds] with u hu ⟨hunit, had⟩
    have he := vanish hu (P u) i
    rw [mul_add, correction, hunit.mul_inv_cancel, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply (M := bend _), Fin.sum_univ_three] at he
    have dc : deriv (c i) u = deriv P u i 2 :=
      ((elem i 2).hasFDerivAt.comp_hasDerivAt u
        (had.differentiableAt (by decide)).hasDerivAt).deriv
    rw [dc]
    exact eq_neg_of_add_eq_zero_right he
  exact no_fit hT (hc 0) (hc 1) (hc0 0) (hc0 1)
    (tendstoEnd ((hc 2).continuousAt.mono_left nhdsWithin_le_nhds) (hc0 2)) (fit 0) (fit 1)

/-! ## Returning to arbitrary initial frame -/

/-- The correction along the arc cannot extend smoothly even modulo
any proper Lie subalgebra. We allow scaling with nonzero limit. -/
theorem obstruction
    (hD : D ≤ lieSpace) (hL : LieClosed D)
    (hP : ContDiffAt ℝ 5 P 0) (hu : UnitMat (P 0)) {k} (hk : HasSpin (P 0) k)
    (hs : ContDiffAt ℝ 5 S 0)
    (hT : HasLead T)
    {w : ℝ → ℝ} {b} (hw : Tendsto w 𝓝+ (𝓝 b)) (hb : b ≠ 0)
    (hm : ∀ᶠ u in 𝓝+, S u + w u • correction (T u) (P u) (deriv P u) ∈ D) :
    lieSpace ≤ D := by
  let C := P 0
  let D' := D.comap (adj C⁻¹).toLinearMap
  have hmem (X) : X ∈ D' ↔ adj C⁻¹ X ∈ D := Iff.rfl
  have mem (X) : adj C X ∈ D' ↔ X ∈ D := by rw [hmem, hu.inv_adj_cancel]
  have hd' : D' ≤ lieSpace := fun _ hx =>
    ((hk.inv hu).adj_mem_iff hu.inv).mp (hD hx)
  have hl' : LieClosed D' := by
    intro X Y hx hy
    rw [hmem, hu.inv.adj_bracket]
    exact hL hx hy
  suffices lieSpace ≤ D' from fun _ hx => (mem _).mp (this (hk.adj_mem hu hx))
  refine normalized hd' hl'
    (hP.mul (contDiffAt_const (c := C⁻¹))) hu.mul_inv
    ((adj C).contDiff.contDiffAt.comp _ hs)
    (hT.scale hw hb) ?_
  filter_upwards [hm, (hP.eventually (by decide)).filter_mono nhdsWithin_le_nhds]
    with u hx had
  have der : deriv (fun x => P x * C⁻¹) u = deriv P u * C⁻¹ :=
    ((had.differentiableAt (by decide)).hasDerivAt.mul_const _).deriv
  change adj C (S u) + correction (fun i => w u * T u i) (P u * C⁻¹)
    (deriv (fun x => P x * C⁻¹) u) ∈ D'
  rw [der, correction_adj _ _ _ hu, correction_scale, ← map_add, mem]
  exact hx

end Obstruction

/-! ## Continuation along a curve

A function given locally in analytic form along a curve has the
isolated-zeros property if the variable giving that representation
has isolated fibers.
-/

lemma propagate {s : Set ℝ} (hs : IsPreconnected s) {z} (hz : z ∈ s)
    {f : ℝ → ℝ}
    (hloc : ∀ x ∈ s, ∃ y g : ℝ → ℝ, ContinuousAt y x ∧
      Tendsto y (𝓝[≠] x) (𝓝[≠] (y x)) ∧ AnalyticAt ℝ g (y x) ∧ f =ᶠ[𝓝 x] g ∘ y)
    (hf : ∀ᶠ x in 𝓝 z, f x = 0) :
    ∀ x ∈ s, f x = 0 := by
  let t := interior {x | f x = 0}
  have zeroOn : t ⊆ {x | f x = 0} := interior_subset
  have sub : s ⊆ t ∪ (closure t)ᶜ := by
    intro x hx
    by_cases hxt : x ∈ t
    · exact Or.inl hxt
    right
    intro hc
    have hfreq : ∃ᶠ u in 𝓝[≠] x, f u = 0 :=
      frequently_nhdsWithin_iff.mpr ((mem_closure_iff_frequently.mp hc).mono fun _ hu =>
        ⟨zeroOn hu, ne_of_mem_of_not_mem hu hxt⟩)
    obtain ⟨y, g, hy, hy', hg, he⟩ := hloc x hx
    have hgf := (hfreq.and_eventually (he.filter_mono nhdsWithin_le_nhds)).mono
      (fun _ hu => hu.2.symm.trans hu.1)
    have hz' := hg.frequently_zero_iff_eventually_zero.mp ((frequently_map.mpr hgf).filter_mono hy')
    exact hxt (mem_interior_iff_mem_nhds.mpr <| (he.and (hy.eventually hz')).mono
      fun _ hu => hu.1.trans hu.2)
  rcases hs.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) sub with h | h
  · exact fun _ hx => zeroOn (h hx)
  · exact (h hz (subset_closure (mem_interior_iff_mem_nhds.mpr hf))).elim

section Jets

variable {x y : ℝ} {m : Plane → Mat}

lemma analytic_direction {z} (hm : AnalyticAt ℝ m z) (v : Plane) :
    AnalyticAt ℝ (fun p => fderiv ℝ m p v) z :=
  ((hm.contDiffAt (n := ω)).fderiv_right (by decide) |>.clm_apply contDiffAt_const).analyticAt

lemma analytic_jet {z} (hm : AnalyticAt ℝ (vel m) z) (n) :
    AnalyticAt ℝ (jet m n) z := by
  induction n with
  | zero => exact analytic_direction hm _
  | succ n ih => exact analytic_direction ih _

lemma line (x y : ℝ) :
    HasDerivAt (fun t => (x, t)) (0, 1) y :=
  (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)

lemma dy_line (L : Mat →L[ℝ] ℝ) {g : Plane → Mat}
    (hg : AnalyticAt ℝ g (x, y)) :
    HasDerivAt (fun t => L (g (x, t))) (L (dy g (x, y))) y :=
  L.hasFDerivAt.comp_hasDerivAt _
    (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt _ (line x y))

lemma line_jet (L : Mat →L[ℝ] ℝ) (a : ℝ)
    (hm : AnalyticAt ℝ (vel m) (x, y)) (n : ℕ) :
    iteratedDeriv (n + 1) (fun t => L (vel m (x, t)) - a) y = L (jet m n (x, y)) := by
  induction n generalizing y with
  | zero =>
    rw [iteratedDeriv_succ, iteratedDeriv_zero]
    exact ((dy_line L hm).sub_const a).deriv
  | succ n ih =>
    rw [iteratedDeriv_succ]
    refine EventuallyEq.deriv_eq ?_ |>.trans (dy_line L (analytic_jet hm n)).deriv
    exact ((line x y).continuousAt.eventually hm.eventually_analyticAt).mono fun _ hu => ih hu

lemma analytic_line (L : Mat →L[ℝ] ℝ) (a : ℝ)
    (hm : AnalyticAt ℝ (vel m) (x, y)) :
    AnalyticAt ℝ (fun t => L (vel m (x, t)) - a) y :=
  (((L.analyticAt _).comp hm).comp (analyticAt_const.prod analyticAt_id)).sub analyticAt_const

lemma jet_vanish (L : Mat →L[ℝ] ℝ)
    (hm : AnalyticAt ℝ (vel m) (x, y)) (hz : ∀ n, L (jet m n (x, y)) = 0) :
    ∀ᶠ t in 𝓝 y, L (vel m (x, t)) - L (vel m (x, y)) = 0 := by
  refine analyticOrderAt_eq_top.mp ?_
  by_contra hn
  obtain ⟨n, h⟩ := ENat.exists_nat_gt hn
  apply h.not_ge
  refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analytic_line L _ hm)).mpr ?_
  rintro (_ | k) -
  · rw [iteratedDeriv_zero, sub_self]
  · rw [line_jet L _ hm, hz]

end Jets

variable {A : Atlas} {h h₀ : ℝ} {p₀ : Plane}

/-- Criterion using velocities along an arc: if these don't stay constant
modulo any proper subalgebra, the curvature jet test already works
at a single arc point. -/
lemma via_arc (U : ℝ → Mat)
    (hU : ∀ᶠ f in 𝓝+, ∃ p m x, ∃ y : ℝ → ℝ,
      (h, p) ∈ connectedComponentIn A.dom (h₀, p₀) ∧
      Represents A h p m (x, y f) ∧
      AnalyticAt ℝ (vel m) (x, y f) ∧
      ContinuousAt y f ∧ Tendsto y (𝓝[≠] f) (𝓝[≠] (y f)) ∧
      ∀ᶠ t in 𝓝 f, U t = vel m (x, y t))
    (hfull : ∀ D : Submodule ℝ Mat, D ≤ lieSpace → LieClosed D →
      ∀ C, (∀ᶠ f in 𝓝+, U f - C ∈ D) → lieSpace ≤ D) :
    Witness A h₀ p₀ := by
  obtain ⟨r, hr, hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  change 0 < r at hr
  obtain ⟨f, hf⟩ := nonempty_Ioo.mpr hr
  obtain ⟨p, m, x, y, hp, hm, ha, hy, -, he⟩ := hi hf
  -- C is the reference velocity at our test point. Jet propagation gives
  -- U-C in D at each other arc point t. We check via linear functionals.
  let C := vel m (x, y f)
  refine ⟨h, p, m, (x, y f), hp, hm, fun D hD hd hj =>
    hfull D hD hd C (mem_of_superset (Ioo_mem_nhdsGT hr) ?_)⟩
  intro t ht
  change U t - C ∈ D
  by_contra hn
  obtain ⟨L', hne, hbot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let L := L'.toContinuousLinearMap
  have hz (n) : L (jet m n (x, y f)) = 0 := by
    have : L (jet m n (x, y f)) ∈ D.map L' := ⟨_, hj n, rfl⟩
    rwa [hbot] at this
  apply hne
  rw [map_sub]
  refine propagate isPreconnected_Ioo hf (f := fun u => L (U u) - L C) ?_ ?_ t ht
  · intro f' hf'
    obtain ⟨-, m', x', y', -, -, ha', hy', hy'', he'⟩ := hi hf'
    exact ⟨y', _, hy', hy'', analytic_line L (L C) ha',
      he'.mono fun _ hu => congrArg (fun v => L v - L C) hu⟩
  · filter_upwards [he, hy.eventually (jet_vanish L ha hz)] with u hu huz
    rw [hu]
    exact huz

/-! ## Regular edge charts -/

lemma endo_inj {L : Plane →L[ℝ] Plane} (h : Function.Surjective L) :
    Function.Injective L :=
  (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mpr h

lemma analytic_vert (hA : IsAtlas A) {p} (hp : (h, p) ∈ A.dom) :
    AnalyticAt ℝ (A.vert h) p :=
  (hA.vert _ hp).comp (analyticAt_const.prod analyticAt_id)

lemma invert {f : Plane → Plane} {p} (hf : AnalyticAt ℝ f p)
    (hs : Function.Surjective (fderiv ℝ f p)) :
    ∃ v : Plane → Plane, AnalyticAt ℝ v (f p) ∧
      (∀ᶠ q in 𝓝 p, v (f q) = q) ∧ ∀ᶠ a in 𝓝 (f p), f (v a) = a := by
  let e := (LinearEquiv.ofBijective (fderiv ℝ f p).toLinearMap
    ⟨endo_inj hs, hs⟩).toContinuousLinearEquiv
  have he : HasFDerivAt f (e : Plane →L[ℝ] Plane) p := hf.differentiableAt.hasFDerivAt
  have hω : (ω : ℕ∞ω) ≠ 0 := by decide
  have hstrict := hf.contDiffAt.hasStrictFDerivAt' he hω
  exact ⟨_, (hf.contDiffAt.to_localInverse he hω).analyticAt,
    hstrict.eventually_left_inverse, hstrict.eventually_right_inverse⟩

lemma edge (hA : IsAtlas A) {p} (hp : (h, p) ∈ A.dom)
    (hs : Function.Surjective (fderiv ℝ (A.vert h) p)) :
    ∃ m, Represents A h p m (A.vert h p) ∧ AnalyticAt ℝ (vel m) (A.vert h p) ∧
      AnalyticAt ℝ m (A.vert h p) ∧
      ∀ᶠ q in 𝓝 p, m (A.vert h q) = A.tran h q := by
  obtain ⟨v, hv, hl, hr⟩ := invert (analytic_vert hA hp) hs
  let m := A.tran h ∘ v
  have hvp := hl.self_of_nhds
  have hm : AnalyticAt ℝ m (A.vert h p) :=
    AnalyticAt.comp (by
      rw [hvp]
      exact (hA.tran _ hp).comp (analyticAt_const.prod analyticAt_id)) hv
  have hu : UnitMat (m (A.vert h p)) := by
    rw [show m _ = _ from congrArg (A.tran h) hvp]
    exact (hA.special hp).unit
  refine ⟨m, ⟨hp, v, 1, 0, one_ne_zero, hvp, hv.differentiableAt, ?_⟩,
    (hu.analytic_inv hm).mul (analytic_direction hm _), hm,
    hl.mono fun _ hq => congrArg (A.tran h) hq⟩
  exact hr.mono fun _ ha => ⟨by rw [ha, one_smul, add_zero], rfl⟩

lemma pair_surj {X Y : Plane →L[ℝ] ℝ} {V W : Plane}
    (hx : X V ≠ 0) (hy : Y V = 0) (hn : Y W ≠ 0) :
    Function.Surjective (X.prod Y) := by
  rintro ⟨a, b⟩
  let c := b / Y W
  let d := (a - c * X W) / X V
  refine ⟨d • V + c • W, Prod.ext ?_ ?_⟩
  · change X _ = a
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      div_mul_cancel₀ _ hx, sub_add_cancel]
  · change Y _ = b
    rw [map_add, map_smul, hy, smul_zero, zero_add, map_smul]
    exact div_mul_cancel₀ _ hn

lemma regular {p v : Plane → Plane} {x y : Plane → ℝ}
    {z V dz : Plane}
    (hv : DifferentiableAt ℝ v (p z)) (hp : DifferentiableAt ℝ p z)
    (hx : DifferentiableAt ℝ x z) (hy : DifferentiableAt ℝ y z)
    (he : v ∘ p = fun u => (x u, y u))
    (hX : fderiv ℝ x z V ≠ 0) (hY : fderiv ℝ y z V = 0)
    (hn : dy y z ≠ 0) (hd : fderiv ℝ x z dz = 0) (hne : dz ≠ 0) :
    Function.Surjective (fderiv ℝ v (p z)) ∧ fderiv ℝ y z dz ≠ 0 := by
  have hs := pair_surj hX hY hn
  constructor
  · have h := hv.hasFDerivAt.comp z hp.hasFDerivAt
    rw [he] at h
    rw [← h.unique (hx.hasFDerivAt.prodMk hy.hasFDerivAt)] at hs
    exact Function.Surjective.of_comp (f := fderiv ℝ v (p z)) (g := fderiv ℝ p z) hs
  · intro h
    apply hne
    apply endo_inj hs
    rw [map_zero]
    exact Prod.ext hd h

/-! ## Formula for the velocity -/

/-- A factorization m = Q P on a chart, differentiated along the Hamiltonian
direction V, tangent to the second vertex level. -/
lemma velocity_aux
    {x y : Plane → ℝ} {z V : Plane} {P Q m : Plane → Mat} {B : Mat}
    (hx : DifferentiableAt ℝ x z) (hy : DifferentiableAt ℝ y z)
    (hP : DifferentiableAt ℝ P z) (hQ : DifferentiableAt ℝ Q z)
    (hm : DifferentiableAt ℝ m (x z, y z))
    (hfac : ∀ᶠ u in 𝓝 z, m (x u, y u) = Q u * P u)
    (hu : UnitMat (P z)) (hmu : UnitMat (m (x z, y z)))
    (hY : fderiv ℝ y z V = 0)
    (hB : fderiv ℝ Q z V = -(Q z * B)) :
    fderiv ℝ x z V • vel m (x z, y z) = (P z)⁻¹ * (fderiv ℝ P z V - B * P z) := by
  have hd :
      fderiv ℝ m (x z, y z) (fderiv ℝ x z V, fderiv ℝ y z V) =
        Q z * fderiv ℝ P z V + fderiv ℝ Q z V * P z := by
    have hl := hm.hasFDerivAt.comp z (hx.hasFDerivAt.prodMk hy.hasFDerivAt)
    have hr := (hQ.hasFDerivAt.mul' hP.hasFDerivAt).congr_of_eventuallyEq
      (f₁ := m ∘ (fun u => (x u, y u))) hfac
    exact DFunLike.congr_fun (hl.unique hr) V
  have hpair :
      (fderiv ℝ x z V, fderiv ℝ y z V) = fderiv ℝ x z V • ((1, 0) : ℝ × ℝ) :=
    Prod.ext (mul_one _).symm (hY.trans (mul_zero _).symm)
  have he : Q z = m (x z, y z) * (P z)⁻¹ := by
    rw [hfac.self_of_nhds, mul_assoc, hu.mul_inv, mul_one]
  rw [hpair, map_smul, hB, neg_mul, mul_assoc, ← sub_eq_add_neg, ← mul_sub, he, mul_assoc] at hd
  rw [vel, dx, ← mul_smul_comm]
  exact (congrArg ((m (x z, y z))⁻¹ * ·) hd).trans (hmu.inv_mul_cancel _)

/-- Change basis in the formula to horizontal and arc derivatives. -/
lemma velocity_split (X : Plane →L[ℝ] ℝ) (dP : Plane →L[ℝ] Mat)
    (P : Mat) {V dz : Plane} {t : FP.Test → ℝ} {M : Mat}
    (hx : X (1, 0) ≠ 0) (hv : X V ≠ 0) (hd : X dz = 0)
    (hz : dz.2 = 1) (hw : V.2 = 2 * t .τ)
    (hm : X V • M = P⁻¹ * (dP V - bend t * P)) :
    (X (1, 0))⁻¹ • (P⁻¹ * dP (1, 0)) + (-(X V)⁻¹) • correction t P (dP dz) = M := by
  let c := 2 * t .τ
  let a := V.1 - c * dz.1
  have he : V = a • ((1, 0) : Plane) + c • dz := by
    apply Prod.ext
    · change V.1 = _ * 1 + c * dz.1
      rw [mul_one, sub_add_cancel]
    · change V.2 = a * 0 + c * dz.2
      rw [mul_zero, zero_add, hz, mul_one]
      exact hw
  have ha : X V * (X (1, 0))⁻¹ = a := by
    rw [he, map_add, map_smul, map_smul, hd, smul_zero, add_zero, smul_eq_mul,
      mul_assoc, mul_inv_cancel₀ hx, mul_one]
  apply (smul_right_inj hv).mp
  rw [hm, smul_add, smul_smul, ha, neg_smul, smul_neg, smul_inv_smul₀ hv,
    correction, ← sub_eq_add_neg, ← mul_smul_comm, ← mul_sub, sub_sub_eq_add_sub,
    he, map_add, map_smul, map_smul]

/-! ## The arc criterion -/

/-- Outgoing conditions at a single point z. The arc is in loss coordinates,
which map via p to the atlas; the second vertex function is y. V is the
Hamiltonian direction keeping y fixed; t are the jet coefficients giving
the bend. -/
public structure AtEdge (A : Atlas) (h h₀ : ℝ) (p₀ : Plane) (p : Plane → Plane)
    (y : Plane → ℝ) (P : Plane → Mat)
    (z V : Plane) (t : FP.Test → ℝ) : Prop where
  component : (h, p z) ∈ connectedComponentIn A.dom (h₀, p₀)
  ne : dy y z ≠ 0
  zero : fderiv ℝ y z V = 0
  snd : V.2 = 2 * t .τ
  factor : ∃ Q : Plane → Mat, DifferentiableAt ℝ Q z ∧
    (∀ᶠ u in 𝓝 z, A.tran h (p u) = Q u * P u) ∧
    fderiv ℝ Q z V = -(Q z * bend t)

/-- Intrinsic velocity along an arc at parameter f, formulated in terms
of any local chart. `Y` is the second vertex along the arc; X is constant. -/
structure Reading (A : Atlas) (h h₀ : ℝ) (p₀ : Plane)
    (q : ℝ → Plane) (X : ℝ) (Y : ℝ → ℝ) (f : ℝ) (M : Mat) : Prop where
  component : (h, q f) ∈ connectedComponentIn A.dom (h₀, p₀)
  cont : ContinuousAt q f
  pair : A.vert h (q f) = (X, Y f)
  surj : Function.Surjective (fderiv ℝ (A.vert h) (q f))
  speed : ∃ a, HasDerivAt Y a f ∧ a ≠ 0
  velocity {m : Plane → Mat} : DifferentiableAt ℝ m (X, Y f) →
    (∀ᶠ u in 𝓝 (q f), m (A.vert h u) = A.tran h u) → M = vel m (X, Y f)

lemma via_reading (hA : IsAtlas A)
    {q : ℝ → Plane} {X : ℝ} {Y : ℝ → ℝ} (U : ℝ → Mat)
    (hU : ∀ᶠ f in 𝓝+, Reading A h h₀ p₀ q X Y f (U f))
    (hfull : ∀ D : Submodule ℝ Mat, D ≤ lieSpace → LieClosed D →
      ∀ C, (∀ᶠ f in 𝓝+, U f - C ∈ D) → lieSpace ≤ D) :
    Witness A h₀ p₀ := by
  refine via_arc (h := h) U ?_ hfull
  filter_upwards [(eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_Ioi).mpr hU]
    with f he
  have hr := he.self_of_nhds
  obtain ⟨a, ha, hn⟩ := hr.speed
  obtain ⟨m, hm, hv, hd, hq⟩ :=
    edge hA (connectedComponentIn_subset _ _ hr.component) hr.surj
  rw [hr.pair] at hm hv hd
  refine ⟨q f, m, X, Y, hr.component, hm, hv, ha.continuousAt,
    ha.tendsto_nhdsNE hn, ?_⟩
  filter_upwards [he, hr.cont.eventually hq.eventually_nhds,
      (tendsto_const_nhds.prodMk_nhds ha.continuousAt).eventually hd.eventually_analyticAt]
    with t ht hqt hdt
  exact ht.velocity hdt.differentiableAt hqt

variable {p : Plane → Plane} {P : Plane → Mat} {x y : Plane → ℝ} {z : ℝ → Plane}

/-- The smooth part of the velocity. -/
def background (x : Plane → ℝ) (P : Plane → Mat) (u : Plane) : Mat :=
  (dx x u)⁻¹ • ((P u)⁻¹ * dx P u)

lemma point (hA : IsAtlas A)
    (he : ∀ u, A.vert h (p u) = (x u, y u))
    {f X : ℝ} {V : Plane} {t : FP.Test → ℝ}
    (ha : AtEdge A h h₀ p₀ p y P (z f) V t)
    (hp : DifferentiableAt ℝ p (z f)) (hP : DifferentiableAt ℝ P (z f))
    (hu : UnitMat (P (z f)))
    (hz : DifferentiableAt ℝ z f) (hi : ∀ g, (z g).2 = g)
    (hc : ∀ᶠ g in 𝓝 f, x (z g) = X)
    (hx : dx x (z f) ≠ 0) (hv : fderiv ℝ x (z f) V ≠ 0) :
    Reading A h h₀ p₀ (p ∘ z) X (y ∘ z) f
      (background x P (z f) + (-(fderiv ℝ x (z f) V)⁻¹) •
        correction t (P (z f)) (deriv (P ∘ z) f)) := by
  obtain rfl : x (z f) = X := hc.self_of_nhds
  have hdom := connectedComponentIn_subset _ _ ha.component
  have hav := (analytic_vert hA hdom).differentiableAt
  have he' : A.vert h ∘ p = fun u => (x u, y u) := funext he
  have hd := hav.comp _ hp
  rw [he'] at hd
  have hxd : DifferentiableAt ℝ x (z f) := hd.fst
  have hyd : DifferentiableAt ℝ y (z f) := hd.snd
  have hzd := hz.hasDerivAt
  have hzi : (deriv z f).2 = 1 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hzd).unique
      ((hasDerivAt_id' f).congr_of_eventuallyEq (.of_forall hi))
  have hzx : fderiv ℝ x (z f) (deriv z f) = 0 :=
    (hxd.hasFDerivAt.comp_hasDerivAt _ hzd).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hc)
  have hne : deriv z f ≠ 0 := fun h => one_ne_zero (hzi.symm.trans (congrArg Prod.snd h))
  -- Horizontal direction V changes x only; arc tangent changes y only.
  obtain ⟨hs, hy⟩ := regular hav hp hxd hyd he' hv ha.zero ha.ne hzx hne
  refine ⟨ha.component, (hp.comp _ hz).continuousAt, he _, hs,
    ⟨_, hyd.hasFDerivAt.comp_hasDerivAt _ hzd, hy⟩, ?_⟩
  intro m hm heq
  rw [Function.comp_apply] at heq
  obtain ⟨Q, hQ, hfac, hB⟩ := ha.factor
  have hdp : deriv (P ∘ z) f = fderiv ℝ P (z f) (deriv z f) :=
    (hP.hasFDerivAt.comp_hasDerivAt _ hzd).deriv
  rw [hdp]
  refine velocity_split _ _ _ hx hv hzx hzi ha.snd
    (velocity_aux hxd hyd hP hQ hm ?_ hu ?_ ha.zero hB)
  · filter_upwards [hp.continuousAt.eventually heq, hfac] with u hu hf
    rw [← he]
    exact hu.trans hf
  · rw [← he, heq.self_of_nhds]
    exact (hA.special hdom).unit

lemma smooth_dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Plane → E} {u} (hg : ContDiffAt ℝ 6 g u) :
    ContDiffAt ℝ 5 (dx g) u :=
  (hg.fderiv_right (by decide)).clm_apply contDiffAt_const

/-- Vertical arc criterion for full infinitesimal affine rank.

Near loss, the plane coordinates are delay and binding `(τ, f)`. The arc
`z` has fixed incoming vertex X with nonzero derivative in delay at
the loss. `P` is the smooth transport from the incoming frame to
the loss chart. At positive f, outgoing conditions must hold
with the six coefficients `T` from the chart expansion; those must
obey the leading-term test. -/
public theorem vertical (hA : IsAtlas A)
    (hp : ContDiffAt ℝ 6 p (z 0))
    (he : ∀ u, A.vert h (p u) = (x u, y u))
    (hx : ContDiffAt ℝ 6 x (z 0)) (hd : dx x (z 0) ≠ 0)
    (hz : ContDiffAt ℝ 6 z 0) (hi : ∀ f, (z f).2 = f)
    {X} (hc : ∀ᶠ f in 𝓝 0, x (z f) = X)
    (hP : ContDiffAt ℝ 6 P (z 0)) (hu : UnitMat (P (z 0))) {k} (hk : HasSpin (P (z 0)) k)
    {T} (hT : HasLead T)
    {V : ℝ → Plane} (hv : Tendsto V 𝓝+ (𝓝 (-2, 0)))
    (ha : ∀ᶠ f in 𝓝+, AtEdge A h h₀ p₀ p y P (z f) (V f) (T f)) :
    Witness A h₀ p₀ := by
  have hz0 : Tendsto z 𝓝+ (𝓝 (z 0)) := hz.continuousAt.mono_left nhdsWithin_le_nhds
  let a := fderiv ℝ x (z 0) (-2, 0)
  have han : a ≠ 0 := by
    unfold a
    rw [show ((-2, 0) : Plane) = (-2 : ℝ) • ((1, 0) : Plane) from
      Prod.ext (mul_one _).symm (mul_zero _).symm, map_smul, smul_eq_mul]
    exact mul_ne_zero (by norm_num) hd
  let r f := fderiv ℝ x (z f) (V f)
  have hr : Tendsto r 𝓝+ (𝓝 a) := by
    have hcont : ContinuousAt (fun u : Plane × Plane => fderiv ℝ x u.1 u.2) (z 0, -2, 0) :=
      ((hx.continuousAt_fderiv (by decide)).comp (f := Prod.fst) continuousAt_fst).clm_apply
        continuousAt_snd
    have hlim := hcont.tendsto.comp (hz0.prodMk_nhds hv)
    exact hlim
  let U f := background x P (z f) +
    (-(r f)⁻¹) • correction (T f) (P (z f)) (deriv (P ∘ z) f)
  refine via_reading (h := h) (q := p ∘ z) (X := X) (Y := y ∘ z) hA U ?_ ?_
  · filter_upwards [ha, hr.eventually_ne han,
        hz0.eventually ((smooth_dx hx).continuousAt.eventually_ne hd),
        hz0.eventually (hp.eventually (by decide)),
        hz0.eventually (hP.eventually (by decide)),
        hz0.eventually (hP.continuousAt.eventually hu.eventually),
        (hz.eventually (by decide)).filter_mono nhdsWithin_le_nhds,
        hc.eventually_nhds.filter_mono nhdsWithin_le_nhds]
      with f haf hrf hxf hpf hPf huf hzf hcf
    exact point hA he haf (hpf.differentiableAt (by decide)) (hPf.differentiableAt (by decide))
      huf (hzf.differentiableAt (by decide)) hi hcf hxf hrf
  · intro D hD hL C hm
    have hp5 : ContDiffAt ℝ 5 P (z 0) := hP.of_le (by decide)
    have hz5 : ContDiffAt ℝ 5 z 0 := hz.of_le (by decide)
    have hs : ContDiffAt ℝ 5 (background x P) (z 0) :=
      ((smooth_dx hx).inv hd).smul ((hu.contDiff_inv hp5).mul (smooth_dx hP))
    refine obstruction hD hL (hp5.comp _ hz5) hu hk
      ((hs.comp _ hz5).sub (contDiffAt_const (c := C))) hT
      (hr.inv₀ han).neg (neg_ne_zero.mpr (inv_ne_zero han)) (hm.mono fun f hf => ?_)
    rw [sub_add_eq_add_sub]
    exact hf

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Pos
