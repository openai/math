module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo.Crease

import OAI.MathematicalPhysics.NewtonianGravity.Slice
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Planar
import OAI.MathematicalPhysics.NewtonianGravity.FastBox
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo
open Filter Symp
open scoped Topology ContDiff FastNormed FastBox
open Function (Injective Surjective)

local notation "D" => fderiv ℝ

/-- Differentials independent, expressed using a prescribed image pair. -/
def Transverse (f g : Quad → ℝ) (x : Quad) : Prop :=
  ∀ a b, ∃ v, D f x v = a ∧ D g x v = b

namespace PoissonFold

variable {f g : Quad → ℝ} {x : Quad}

def X (f : Quad → ℝ) := ham (fun _ => form4) f
def P (f g : Quad → ℝ) := poisson (fun _ => form4) g f

lemma form_X (f x) : form4 (X f x) = D f x := symp_form4.apply_inverse _

lemma analytic_X (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (X f) x := by
  unfold X ham
  cd [hf]

lemma X_self (f x) : D f x (X f x) = 0 := by rw [← form_X, symp_form4.self]

lemma P_form (f g x) : P f g x = form4 (X g x) (X f x) := by rw [form_X]; rfl

lemma P_skew (f g) : P f g = - P g f := by
  funext x
  rw [Pi.neg_apply, P_form, P_form]
  exact symp_form4.skew _ _

lemma analytic_P (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (P f g) x := by
  change AnalyticAt ℝ (fun y => D g y (X f y)) x
  cd [analytic_X hf, hg]

/-! ### Testing both characteristic lines -/

/-- At a zero of area the tangent plane of the intersection is spanned by
the two characteristic lines. Test against a basis completed by lifting
unit transverse directions. -/
lemma span_characteristics (ht : Transverse f g x)
    (L : Pair →L[ℝ] Quad) (hi : Injective L)
    (h0 : form4 (L (1, 0)) (L (0, 1)) = 0)
    (hf : ∀ u, D f x (L u) = 0) (hg : ∀ u, D g x (L u) = 0)
    (u : Pair) :
    ∃ a b : ℝ, L u = a • X f x + b • X g x := by
  obtain ⟨r, rf, rg⟩ := ht 1 0
  obtain ⟨s, sf, sg⟩ := ht 0 1
  let M := L.coprod ((ContinuousLinearMap.toSpanSingleton ℝ r).coprod (.toSpanSingleton ℝ s))
  -- Complete `L` to an isomorphism. Test a kernel vector against `D f, D g`.
  have hm : Injective M := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, a, b⟩ he
    change L v + (a • r + b • s) = 0 at he
    have ea : a = 0 := by vector [congrArg (D f x) he, hf v, rf, sf]
    have eb : b = 0 := by vector [congrArg (D g x) he, hg v, rg, sg]
    refine Prod.ext (hi ?_) (Prod.ext ea eb)
    simpa only [ea, eb, zero_smul, add_zero, Prod.fst_zero, map_zero] using he
  -- Expand `form4 (L u)` in terms of `D f, D g` by testing on this basis.
  refine ⟨form4 (L u) r, form4 (L u) s, symp_form4.ext_right fun w => ?_⟩
  obtain ⟨⟨v, a, b⟩, rfl⟩ := (isInvertible_of_injective hm rfl).surjective w
  have h := form4_det L u v
  rw [h0, mul_zero] at h
  rw [show M (v, a, b) = L v + (a • r + b • s) from rfl]
  simp only [map_add, map_smul, form_X, add_apply, smul_apply, h, rf, sf, rg, sg, hf, hg]
  vector

variable {h : Pair → Quad}

lemma tangent {z : Pair} (ha : AnalyticAt ℝ h z) (hf : AnalyticAt ℝ f (h z))
    (he : ∀ᶠ u in 𝓝 z, f (h u) = 0) :
    ∀ᶠ u in 𝓝 z, ∀ v, D f (h u) (D h u v) = 0 := by
  filter_upwards [ha.eventually_analyticAt, ha.continuousAt.eventually hf.eventually_analyticAt,
    he.eventually_nhds] with u hu fu eu v
  have eq : (fun u => f (h u)) =ᶠ[𝓝 u] fun _ => 0 := eu
  have d := AutoDiff.diffEq ℝ eq v
  fd [hu, fu] at d
  exact d

/-- The fold test on the `f` side (at a transverse intersection). -/
def Simple (f g : Quad → ℝ) (x : Quad) : Prop :=
  P f g x = 0 ∧ D (P f g) x (X f x) ≠ 0

/-- Simple zero of area gives a simple zero of the bracket along one characteristic. -/
lemma choose_line {t : ℝ} (ha : AnalyticAt ℝ h (t, 0))
    (hf : AnalyticAt ℝ f (h (t, 0))) (hg : AnalyticAt ℝ g (h (t, 0)))
    (ht : Transverse f g (h (t, 0)))
    (he : ∀ᶠ z in 𝓝 (t, 0), f (h z) = 0 ∧ g (h z) = 0)
    (hc : Crease h t) :
    Simple f g (h (t, 0)) ∨ Simple g f (h (t, 0)) := by
  have tf := tangent ha hf (he.mono fun _ => And.left)
  have tg := tangent ha hg (he.mono fun _ => And.right)
  have span := span_characteristics ht _ hc.inj hc.zero tf.self_of_nhds tg.self_of_nhds
  obtain ⟨a, b, e₁⟩ := span (1, 0)
  obtain ⟨c, d, e₂⟩ := span (0, 1)
  -- Hold the expansion coefficients fixed. Area equals a constant
  -- times the bracket modulo product of two vanishing errors.
  let R (a b : ℝ) (v : Pair) (z : Pair) :=
    D h z v - (a • X f (h z) + b • X g (h z))
  let r := R a b (1, 0)
  let s := R c d (0, 1)
  have ar (a b v) : AnalyticAt ℝ (R a b v) (t, 0) := by
    unfold R
    cd [ha, analytic_X hf, analytic_X hg]
  have r0 : r (t, 0) = 0 := sub_eq_zero.mpr e₁
  have s0 : s (t, 0) = 0 := sub_eq_zero.mpr e₂
  let k := a * d - b * c
  have eq : area h =ᶠ[𝓝 (t, 0)] fun z => k * P f g (h z) + form4 (r z) (s z) := by
    filter_upwards [tf, tg] with z tf tg
    rw [← form_X] at tf tg
    rw [P_form]
    unfold k r s R area
    vector [tf (1, 0), tf (0, 1), tg (1, 0), tg (0, 1), symp_form4.skew]
  -- Evaluate at the point; also differentiate along the intersection.
  have eq0 := eq.self_of_nhds
  simp only [hc.zero, s0, map_zero, add_zero] at eq0
  have line : Tendsto (fun u => (u, (0 : ℝ))) (𝓝 t) (𝓝 (t, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have ds : deriv (area h ∘ fun u => (u, 0)) t ≠ 0 := hc.simple
  rw [(eq.comp_tendsto line).deriv_eq] at ds
  have ar' : AnalyticAt ℝ r (t, 0) := ar _ _ _
  have as' : AnalyticAt ℝ s (t, 0) := ar _ _ _
  fd [ha, analytic_P hf hg, ar', as'] at ds
  simp only [r0, s0, map_zero, zero_apply, add_zero, e₁, map_add, map_smul] at ds
  -- The first area derivative is nonzero, so `k` is nonzero and
  -- at least one of the characteristic directions works.
  obtain ⟨hk, hd⟩ := mul_ne_zero_iff.mp ds
  have hp := (mul_eq_zero.mp eq0.symm).resolve_left hk
  by_cases hxf : D (P f g) (h (t, 0)) (X f (h (t, 0))) = 0
  · rw [hxf, smul_zero, zero_add, smul_eq_mul] at hd
    right
    unfold Simple
    rw [P_skew, Pi.neg_apply, hp, neg_zero, fderiv_neg, neg_apply]
    exact ⟨rfl, neg_ne_zero.mpr (mul_ne_zero_iff.mp hd).2⟩
  · exact Or.inl ⟨hp, hxf⟩

/-! ### Form of a flow chart -/

def vertical : Quad := (0, (1, 0))

def coeff (B : Bil Quad) : ℝ := B ((1, 0), 0) ((0, 1), 0)

def VerticalKernel (B : Bil Quad) : Prop := ∀ w : Quad, w.2.2 = 0 → B vertical w = 0

lemma restriction {B : Bil Quad} (h : IsSkew B) (hk : VerticalKernel B)
    (v w : Quad) (hv : v.2.2 = 0) (hw : w.2.2 = 0) :
    B v w = coeff B * canon ℝ v.1 w.1 := by
  have h₁ := hk ((1, 0), 0) rfl
  have h₂ := hk ((0, 1), 0) rfl
  unfold vertical at h₁ h₂
  rcases v with ⟨⟨_, _⟩, _, _⟩
  rcases w with ⟨⟨_, _⟩, _, _⟩
  dsimp only at hv hw
  subst_vars
  rw [canon_real_apply, coeff]
  vector [h, h₁, h₂]

lemma coeff_ne {B : Bil Quad} (h : IsSymp B) (hk : VerticalKernel B) :
    coeff B ≠ 0 := by
  intro hz
  let e : Quad := (0, (0, 1))
  -- Otherwise the form vanishes on a 3-plane.
  have eq (v w : Quad) (hv : v.2.2 = 0) : B v w = w.2.2 * B v e := by
    have hw : (w - w.2.2 • e).2.2 = 0 := by unfold e; vector
    vector [hz, restriction h.skew hk v _ hv hw]
  let a : Quad := ((1, 0), 0)
  have prop : B vertical e • a = B a e • vertical := by
    apply h.ext_right
    intro w
    vector [eq a w rfl, eq vertical w rfl]
  have he : B vertical e = 0 := by
    have := congrArg (fun v : Quad => v.1.1) prop
    simpa [vertical, a] using this
  have zero : vertical = 0 := h.eq_zero fun w => by rw [eq vertical w rfl, he, mul_zero]
  exact one_ne_zero (congrArg (fun v : Quad => v.2.1) zero)

/-- To finish given chart equations, it suffices that the vertical
coordinate lines are characteristic (on the levels of `f`). -/
lemma fold_of_chart (hf : AnalyticAt ℝ f x) {φ : Quad → Quad} (hφ : AnalyticAt ℝ φ 0)
    (h0 : φ 0 = x) (hi : Injective (D φ 0)) {c : ℝ} (hc : c ≠ 0)
    (chart : ∀ᶠ z in 𝓝 0, f (φ z) = z.2.2 ∧ g (φ z) = c * (z.1.2 - z.2.1 ^ 2) ∧
      ∃ k : ℝ, D φ z vertical = k • X f (φ z)) :
    Scattering.Fold f g x := by
  subst x
  let B z := pull form4 (D φ z)
  have hb := (isInvertible_of_injective hi rfl).bijective
  have ha : AnalyticAt ℝ (fun z => coeff (B z)) 0 := by
    simp only [coeff, B, pull_apply]
    cd [hφ]
  have hk : ∀ᶠ z in 𝓝 0, VerticalKernel (B z) := by
    have eq : (fun z => f (φ z)) =ᶠ[𝓝 0] fun z => z.2.2 := chart.mono fun _ => And.left
    filter_upwards [chart, hφ.eventually_analyticAt,
      hφ.continuousAt.eventually hf.eventually_analyticAt, eq.eventuallyEq_nhds] with
      z hz cz fz ez w hw
    obtain ⟨k, he⟩ := hz.2.2
    have d := AutoDiff.diffEq ℝ ez w
    fd [fz, cz] at d
    unfold B
    rw [pull_apply, he, map_smul, smul_apply, form_X, d, hw, smul_zero]
  have hn := coeff_ne (symp_form4.pull hb) hk.self_of_nhds
  refine ⟨φ, c, (fun z => coeff (B z)), hφ, rfl, hb, hc, ha, ?_⟩
  filter_upwards [chart, hk, ha.continuousAt.eventually_ne hn] with z hz kz ne
  refine ⟨hz.1, hz.2.1, ne, fun _ v w hv hw => ?_⟩
  have h := restriction (symp_form4.skew.pull _) kz v w hv hw
  rw [pull_apply] at h
  exact h

/-! ### Absorbing the quadratic factor -/

section
variable {E : Type} [FastBox E] {G H : E × ℝ → ℝ}

/-- Two divisions. Here `H` is the fiberwise derivative of `G`. -/
lemma quadratic_factor (ha : AnalyticAt ℝ G 0)
    (hd : ∀ᶠ z in 𝓝 0, D G z (0, 1) = H z)
    (hc : ∀ᶠ x in 𝓝 0, H (x, 0) = 0) (hne : D H 0 (0, 1) ≠ 0) :
    ∃ U : E × ℝ → ℝ, AnalyticAt ℝ U 0 ∧ U 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, G z = G (z.1, 0) + z.2 ^ 2 * U z := by
  have ha := ha.contDiffAt (n := ω)
  let V := divLast G
  have hv : ContDiffAt ℝ ω V 0 := ContDiffAt.divLast ha (by decide)
  have v0 : ∀ᶠ x in 𝓝 0, V (x, 0) = 0 := by
    have ht : Tendsto (fun x : E => (x, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hc, ht.eventually hd] with x hx dx
    exact divLast_zero.trans (dx.trans hx)
  have eq : G =ᶠ[𝓝 0] fun z => G (z.1, 0) + z.2 * V z := by
    filter_upwards [(ContDiffAt.eventually_smul_divLast ha) (by decide)] with z hz
    unfold V
    vector [hz]
  refine ⟨divLast V, (ContDiffAt.divLast hv (by decide)).analyticAt, ?_, ?_⟩
  · have ht : Tendsto (fun z : E × ℝ => (z.1, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
      continuous_fst.continuousAt.prodMk_nhds tendsto_const_nhds
    -- To see the quadratic coefficient is nonzero, differentiate
    -- the first division identity twice.
    have de : H =ᶠ[𝓝 0] fun z => V z + z.2 * D V z (0, 1) := by
      filter_upwards [hd, eq.fderiv (𝕜 := ℝ), ht.eventually (ha.eventually (by decide)),
        hv.eventually (by decide)] with z dz ez gz vz
      rw [← dz, ez]
      fd lhs [gz, vz]
      vector
    rw [de.fderiv_eq] at hne
    fd [hv] at hne
    rw [show (0 : E × ℝ) = (0, 0) from rfl, divLast_zero]
    intro hz
    apply hne
    vector! [hz]
  · have ht : Tendsto (Prod.fst : E × ℝ → E) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
    filter_upwards [eq, (ContDiffAt.eventually_smul_divLast hv) (by decide), ht.eventually v0] with z
      ez dz hz
    vector [ez, dz, hz]

/-- Analytic change of fiber coordinate `r = R(x,t) = t S(x,t)`,
normalized so `G` on each fiber is critical value minus `c t²`. Absorb
the quadratic factor `U` by solving `S² U(x,tS) = U(0)`. -/
lemma morse (ha : AnalyticAt ℝ G 0)
    (hd : ∀ᶠ z in 𝓝 0, D G z (0, 1) = H z)
    (hc : ∀ᶠ x in 𝓝 0, H (x, 0) = 0) (hne : D H 0 (0, 1) ≠ 0) :
    ∃ (c : ℝ) (R : E × ℝ → ℝ),
      c ≠ 0 ∧ AnalyticAt ℝ R 0 ∧ R 0 = 0 ∧ (∀ v, D R 0 v = v.2) ∧
      ∀ᶠ z in 𝓝 0, G (z.1, R z) = G (z.1, 0) - c * z.2 ^ 2 := by
  obtain ⟨U, hu, h0, he⟩ := quadratic_factor ha hd hc hne
  let F (p : (E × ℝ) × ℝ) := p.2 ^ 2 * U (p.1.1, p.1.2 * p.2) - U 0
  have hf : ContDiffAt ℝ ω F (0, 1) := by unfold F; cd [hu]; vector
  have hf0 : F (0, 1) = 0 := by unfold F; simp [Prod.mk_zero_zero]
  have hi : (D (fun s => F (0, s)) 1).IsInvertible := by
    apply isInvertible_real
    simp only [F, Prod.fst_zero, Prod.snd_zero, zero_mul, Prod.mk_zero_zero]
    fd
    intro eq
    exact h0 (by vector [eq])
  obtain ⟨S, hs0, hs, heq, -⟩ := exists_implicit hf (by decide) hf0 hi
  let R (z : E × ℝ) := z.2 * S z
  have hr : AnalyticAt ℝ R 0 := by unfold R; cd [hs]
  have hr0 : R 0 = 0 := zero_mul _
  refine ⟨-U 0, R, neg_ne_zero.mpr h0, hr, hr0, fun v => ?_, ?_⟩
  · unfold R
    fd [hs]
    vector [hs0]
  · have ht : Tendsto (fun z => (z.1, R z)) (𝓝 0) (𝓝 0) :=
      continuous_fst.continuousAt.prodMk_nhds (by simpa only [hr0] using hr.continuousAt.tendsto)
    filter_upwards [heq, ht.eventually he] with z hz ez
    dsimp only [F] at hz
    unfold R at ez ⊢
    vector [hz, ez]

end

/-! ### Local normal form at a simple point -/

abbrev Base := Pair × ℝ

/-- Flow box coordinates `(((a,b),h),r)`: `r` is flow time, `h` is `f`, and
`b` is the critical value of `g` along the flow, attained at `r = 0`. -/
lemma fold_of_flow (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hs : Simple f g x)
    {ψ : Base × ℝ → Quad} (ha : AnalyticAt ℝ ψ 0) (h0 : ψ 0 = x)
    (hi : Injective (D ψ 0))
    (hfψ : ∀ᶠ z in 𝓝 0, f (ψ z) = z.1.2)
    (hgψ : ∀ᶠ b in 𝓝 0, g (ψ (b, 0)) = b.1.2 ∧ P f g (ψ (b, 0)) = 0)
    (hd : ∀ᶠ z in 𝓝 0, D ψ z (0, 1) = X f (ψ z)) :
    Scattering.Fold f g x := by
  subst x
  have hdg : ∀ᶠ z in 𝓝 0, D (g ∘ ψ) z (0, 1) = (P f g ∘ ψ) z := by
    filter_upwards [ha.eventually_analyticAt, ha.continuousAt.eventually hg.eventually_analyticAt,
      hd] with z az gz dz
    fd [gz, az]
    rw [dz]
    rfl
  have hdp : D (P f g ∘ ψ) 0 (0, 1) ≠ 0 := by
    fd [ha, analytic_P hf hg]
    rw [hd.self_of_nhds]
    exact hs.2
  obtain ⟨c, R, hc, ar, r0, dr, he⟩ :=
    morse (hg.comp ha) hdg (hgψ.mono fun _ => And.right) hdp
  -- Change coordinates, also rescaling b.
  let B (z : Quad) := ((z.1.1, c * z.1.2), z.2.2)
  let r (z : Quad) := R (B z, z.2.1)
  let T (z : Quad) := (B z, r z)
  have b0 : B 0 = 0 := by unfold B; vector
  have atime : AnalyticAt ℝ r 0 := by unfold r B; cd [ar]; vector
  have at' : AnalyticAt ℝ T 0 := by unfold T B; cd [atime]
  have t0 : T 0 = 0 :=
    Prod.ext b0 (show r 0 = 0 by unfold r; rw [b0]; exact r0)
  have aφ : AnalyticAt ℝ (ψ ∘ T) 0 := by cd [ha, at']; exact t0
  refine fold_of_chart hf aφ (congrArg ψ t0) ?_ hc ?_
  · rw [injective_iff_map_eq_zero]
    intro v ev
    unfold T r B at ev
    fd [ha, ar] at ev
    · rw [dr, ← map_zero (D ψ 0)] at ev
      vector [hi ev, hc]
    · vector
    · exact t0
  · have ht : Tendsto T (𝓝 0) (𝓝 0) := by simpa only [t0] using at'.continuousAt.tendsto
    have hb : Tendsto B (𝓝 0) (𝓝 0) := continuous_fst.continuousAt.tendsto.comp ht
    have hp : Tendsto (fun z => (B z, z.2.1)) (𝓝 0) (𝓝 0) :=
      hb.prodMk_nhds continuous_snd.fst.continuousAt
    filter_upwards [ht.eventually hfψ, hp.eventually he, hb.eventually hgψ,
      ht.eventually hd, ht.eventually ha.eventually_analyticAt, atime.eventually_analyticAt] with
      z fz ez gz dz az rz
    refine ⟨fz, ?_, D r z vertical, ?_⟩
    · change g (ψ (T z)) = g (ψ (B z, 0)) - c * z.2.1 ^ 2 at ez
      rw [Function.comp_apply, ez, gz.1, mul_sub]
    · rw [Function.comp_apply, ← dz, ← map_smul]
      unfold T B
      fd lhs [az, rz]
      congr 1
      unfold vertical
      vector

/-- Coordinates made of the two defining functions, their bracket,
and an auxiliary function `l` parametrizing the critical curve. -/
def K (l f g : Quad → ℝ) (x : Quad) : Quad := ((l x, g x), (P f g x, f x))

/-- Flow `X f` from a section on which the bracket vanishes. -/
lemma fold_of_section {l : Quad → ℝ}
    (hl : AnalyticAt ℝ l x) (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hs : Simple f g x)
    {σ : Base → Quad} (ha : AnalyticAt ℝ σ 0) (h0 : σ 0 = x)
    (he : ∀ᶠ b in 𝓝 0, K l f g (σ b) = (b.1, (0, b.2))) :
    Scattering.Fold f g x := by
  subst x
  let Y : OAI.MathematicalPhysics.NewtonianGravity.VF Quad :=
    ⟨_, X f, isOpen_analyticAt ℝ f,
      fun _ hz => (analytic_X hz).contDiffAt.contDiffWithinAt⟩
  have hv : AnalyticOnNhd ℝ Y.vec Y.dom := fun _ hz => analytic_X hz
  have ht := Y.zero_mem_times.mpr hf
  let ψ (z : Base × ℝ) := Y.flow z.2 (σ z.1)
  have aψ : AnalyticAt ℝ ψ 0 := by
    unfold ψ
    cd [ha, Y.analyticAt_flow hv ht] <;> rfl
  have ψ0 : ψ 0 = σ 0 := Y.flow_zero _
  have eq : (fun b => K l f g (ψ (b, 0))) =ᶠ[𝓝 0] fun b => (b.1, (0, b.2)) := by
    simpa only [EventuallyEq, ψ, Y.flow_zero] using he
  have t : Tendsto (Prod.fst : Base × ℝ → Base) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  have hd : ∀ᶠ z in 𝓝 0, D ψ z (0, 1) = X f (ψ z) := by
    have dom : ∀ᶠ z : Base × ℝ in 𝓝 0, z.2 ∈ Y.times (σ z.1) :=
      (continuous_snd.continuousAt.prodMk_nhds (ha.continuousAt.tendsto.comp t))
        (Y.domain_mem_nhds ht)
    filter_upwards [dom, t.eventually ha.eventually_analyticAt] with z hz az
    unfold ψ
    fd [az, Y.analyticAt_flow hv hz]
    rw [Y.fderiv_uncurry_flow hz]
    simp only [one_smul, map_zero, add_zero]
    rfl
  -- Univalence to first order: if the section column cancels
  -- the flow column, apply `D P`; then test the other coordinates.
  have hi : Injective (D ψ 0) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨b, r⟩ h
    have dl : D ψ 0 (b, 0) = -r • X f (σ 0) := by
      rw [← ψ0, ← hd.self_of_nhds]
      vector [h]
    have d := AutoDiff.diffEq ℝ eq b
    unfold K at d
    fd [hl, hf, hg, analytic_P hf hg, aψ] at d
    · rw [dl] at d
      have dz := congrArg (fun v : Quad => v.2.1) d
      dsimp only at dz
      rw [map_smul, smul_eq_mul] at dz
      have dr := neg_eq_zero.mp ((mul_eq_zero.mp dz).resolve_right hs.2)
      vector [d, dr]
    all_goals first | rfl | exact ψ0
  refine fold_of_flow hf hg hs aψ ψ0 hi ?_ ?_ hd
  · filter_upwards [t.eventually he] with z hz
    calc
      f (ψ z) = f (σ z.1) := Y.eq_of_first_integral
        (fun _ hz => AnalyticAt.differentiableAt hz) (fun _ _ => X_self _ _) _ _
      _ = z.1.2 := congrArg (fun v : Quad => v.2.2) hz
  · exact eq.mono fun _ e =>
      ⟨congrArg (fun v : Quad => v.1.2) e, congrArg (fun v : Quad => v.2.1) e⟩

/-! ### Coordinates and persistence -/

lemma coords (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (ht : Transverse f g x) (hs : Simple f g x) :
    ∃ l, AnalyticAt ℝ l x ∧ l x = 0 ∧ (D (K l f g) x).IsInvertible := by
  obtain ⟨w, fw, gw⟩ := ht 0 1
  let l := fun y => form4 w (y - x)
  refine ⟨l, by unfold l; cd, by unfold l; vector, ?_⟩
  have surj : Surjective (D (K l f g) x) := by
    have lf : form4 w (X f x) = 0 := by rw [symp_form4.skew, form_X, fw, neg_zero]
    have lg : form4 w (X g x) = -1 := by rw [symp_form4.skew, form_X, gw]
    have gf : D g x (X f x) = 0 := hs.1
    have fg : D f x (X g x) = 0 := by
      change P g f x = 0
      rw [P_skew, Pi.neg_apply, hs.1, neg_zero]
    intro z
    obtain ⟨v, fv, gv⟩ := ht z.2.2 z.1.2
    -- Add along the g-characteristic to match l, then along the
    -- f-characteristic to match the bracket.
    let u := v + (form4 w v - z.1.1) • X g x
    let dP := D (P f g) x
    refine ⟨u + ((z.2.1 - dP u) / dP (X f x)) • X f x, ?_⟩
    unfold K l
    fd [hf, hg, analytic_P hf hg]
    unfold dP u
    simp only [map_add, map_smul, X_self, gf, fg, fv, gv, lf, lg]
    vector [hs.2]
  exact isInvertible_of_injective
    ((LinearMap.injective_iff_surjective (f := (D (K l f g) x).toLinearMap)).mpr surj) rfl

variable {A : Type} [FastBox A] {F G : A → Quad → ℝ} {p : A}

open Function (uncurry)

/-- Persistence, starting with a simple bracket zero along `X f`. -/
lemma persist
    (hf : AnalyticAt ℝ (uncurry F) (p, x)) (hg : AnalyticAt ℝ (uncurry G) (p, x))
    (he : F p x = 0 ∧ G p x = 0)
    (ht : Transverse (F p) (G p) x) (hs : Simple (F p) (G p) x) :
    ∃ y, y p = x ∧ AnalyticAt ℝ y p ∧ ∀ᶠ q in 𝓝 p,
      F q (y q) = 0 ∧ G q (y q) = 0 ∧ Scattering.Fold (F q) (G q) (y q) := by
  obtain ⟨l, hl, hl0, hi⟩ := coords (by cd [hf]) (by cd [hg]) ht hs
  have hX : AnalyticAt ℝ (fun z => X (F z.1) z.2) (p, x) := by unfold X ham; cd [hf]
  have hP : AnalyticAt ℝ (fun z => P (F z.1) (G z.1) z.2) (p, x) := by
    change AnalyticAt ℝ (fun z => D (G z.1) z.2 (X (F z.1) z.2)) (p, x)
    cd [hg, hX]
  have hd : AnalyticAt ℝ
      (fun z => D (P (F z.1) (G z.1)) z.2 (X (F z.1) z.2)) (p, x) := by cd [hP, hX]
  -- Solve for a point on the bracket-zero section.
  let H (z : (A × Base) × Quad) :=
    K l (F z.1.1) (G z.1.1) z.2 - (z.1.2.1, (0, z.1.2.2))
  have ha : ContDiffAt ℝ ω H ((p, 0), x) := by unfold H K; cd [hl, hf, hg, hP]
  have h0 : H ((p, 0), x) = 0 :=
    sub_eq_zero.mpr (Prod.ext (Prod.ext hl0 he.2) (Prod.ext hs.1 he.1))
  obtain ⟨σ, hσ0, hσ, hσe, -⟩ := exists_implicit ha (by decide) h0
    (by dsimp only [H]; rw [fderiv_sub_const]; exact hi)
  let y (q : A) := σ (q, 0)
  have hy : AnalyticAt ℝ y p := by unfold y; cd [hσ]
  refine ⟨y, hσ0, hy, ?_⟩
  have ty : Tendsto y (𝓝 p) (𝓝 x) := by rw [← hσ0]; exact hy.continuousAt
  have tz := tendsto_id.prodMk_nhds ty
  have tb : Tendsto (fun q => (q, (0 : Base))) (𝓝 p) (𝓝 (p, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ty.eventually hl.eventually_analyticAt,
    tz.eventually hf.eventually_analyticAt, tz.eventually hg.eventually_analyticAt,
    tz.eventually (hd.continuousAt.eventually_ne hs.2),
    tb.eventually hσ.analyticAt.eventually_analyticAt,
    tb.eventually hσe.eventually_nhds] with q lq fq gq dq σq eq
  have section_eq : ∀ᶠ b in 𝓝 0, K l (F q) (G q) (σ (q, b)) = (b.1, (0, b.2)) := by
    have t : Tendsto (fun b : Base => (q, b)) (𝓝 0) (𝓝 (q, 0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (t.eventually eq).mono fun _ => sub_eq_zero.mp
  have ez := section_eq.self_of_nhds
  refine ⟨congrArg (fun v : Quad => v.2.2) ez, congrArg (fun v : Quad => v.1.2) ez, ?_⟩
  exact fold_of_section lq (by cd [fq]) (by cd [gq])
    ⟨congrArg (fun v : Quad => v.2.1) ez, dq⟩ (σ := fun b => σ (q, b)) (by cd [σq]) rfl section_eq

end PoissonFold
open PoissonFold

/-- A crease on a transverse intersection gives a fold to one side.
And this persists analytically in parameters, with no family of creases needed. -/
theorem persistent_fold {A : Type} [FastBox A] (E : Side → A × Quad → ℝ)
    (p : A) {h : Pair → Quad} {t : ℝ}
    (ha : ∀ i, AnalyticAt ℝ (E i) (p, h (t, 0)))
    (hh : AnalyticAt ℝ h (t, 0))
    (ht : Transverse (fun x => E .past (p, x)) (fun x => E .future (p, x)) (h (t, 0)))
    (he : ∀ᶠ z in 𝓝 (t, 0), E .past (p, h z) = 0 ∧ E .future (p, h z) = 0)
    (hc : Crease h t) :
    ∃ i y, y p = h (t, 0) ∧ AnalyticAt ℝ y p ∧
      ∀ᶠ q in 𝓝 p, (∀ j, E j (q, y q) = 0) ∧
        Scattering.Fold (fun x => E i (q, x)) (fun x => E i.flip (q, x)) (y q) := by
  let F q x := E .past (q, x)
  let G q x := E .future (q, x)
  have e := he.self_of_nhds
  rcases choose_line hh (by cd [ha]) (by cd [ha]) ht he hc with hf | hg
  · obtain ⟨y, y0, ay, hy⟩ := persist (F := F) (G := G) (ha _) (ha _) e ht hf
    refine ⟨.past, y, y0, ay, ?_⟩
    filter_upwards [hy] with q hq
    exact ⟨fun | .past => hq.1 | .future => hq.2.1, hq.2.2⟩
  · have ht' : Transverse (G p) (F p) (h (t, 0)) := by
      intro a b
      obtain ⟨v, hv⟩ := ht b a
      exact ⟨v, hv.symm⟩
    obtain ⟨y, y0, ay, hy⟩ := persist (F := G) (G := F) (ha _) (ha _) e.symm ht' hg
    refine ⟨.future, y, y0, ay, ?_⟩
    filter_upwards [hy] with q hq
    exact ⟨fun | .past => hq.2.1 | .future => hq.1, hq.2.2⟩

/-! ### Application to the Euler crossing -/

open Euler Scattering

/-- Transversality from extra mismatch parameters: the differential of
`g ∘ b` remains onto even restricted to the tangent of `f = 0`. -/
lemma transverse_of_mismatch {f g : Quad → ℝ} {b x y : Quad → Quad}
    (hx : AnalyticAt ℝ x 0) (hy : AnalyticAt ℝ y 0)
    (hb : AnalyticAt ℝ b (x 0)) (h0 : b (x 0) = y 0)
    (hf : AnalyticAt ℝ f (x 0)) (fn : D f (x 0) ≠ 0)
    (hg : AnalyticAt ℝ g (y 0)) (gn : D g (y 0) ≠ 0)
    (fx : (fun d => f (x d)) =ᶠ[𝓝 0] fun _ => 0)
    (gy : (fun d => g (y d)) =ᶠ[𝓝 0] fun _ => 0)
    (hi : Injective (D (fun d => y d - b (x d)) 0)) :
    Transverse f (g ∘ b) (x 0) := by
  have surj {L : Quad →L[ℝ] ℝ} (hn : L ≠ 0) : Surjective L :=
    (LinearMap.surjective_iff_ne_zero (f := L.toLinearMap)).mpr fun e =>
      hn (ContinuousLinearMap.ext fun v => DFunLike.congr_fun e v)
  intro a c
  obtain ⟨v, hv⟩ := surj fn a
  -- Correct along `x`, exploiting that along `x` the differential
  -- of `g ∘ b` equals minus the `g`-component of mismatch differential.
  obtain ⟨w, hw⟩ := surj gn (D (g ∘ b) (x 0) v - c)
  obtain ⟨d, hd⟩ := (isInvertible_of_injective hi rfl).surjective w
  refine ⟨v + D x 0 d, ?_, ?_⟩
  · have e := AutoDiff.diffEq ℝ fx d
    fd [hf, hx] at e
    rw [map_add, hv, e, add_zero]
  · have e := AutoDiff.diffEq ℝ gy d
    fd [hg, hy] at e
    fd [hb, hx, hy] at hd
    fd rhs [hg, hb] at hw
    · rw [← hd, map_sub, e] at hw
      fd [hg, hb]
      · vector [hw]
      · exact h0
    · exact h0

variable {δ ε ρ j t : ℝ} {m : Wedge} {x : Pair × Quad → Quad}

/-- Use that our landed points stay near the end, so the branch function vanishes. -/
lemma vanishes {s : Side} {F : Param × Quad → ℝ} (hle : ε ≤ δ)
    (l : Lands m.frame s ε ρ j t x)
    (hF : ∀ᶠ z in 𝓝 ((m, j), x ((t, 0), 0)), BranchAt F s δ ρ z) :
    ∀ᶠ u in 𝓝 ((t, 0), 0), F ((m, j), x u) = 0 := by
  filter_upwards [l.stays, (tendsto_const_nhds.prodMk_nhds l.analytic.continuousAt).eventually hF]
    with u lu hu
  apply hu.branch.branch.mpr
  intro b hb
  obtain ⟨r, z, θ, hz, h⟩ := lu.2.2 b hb
  exact ⟨r, z, θ, hz.trans_le hle, h⟩

lemma family_of_equations (f : FrameSpec) {p : Param} (hm : p.1.Pos) (hj : 0 < p.2)
    (E : Side → Param × Quad → ℝ) {h : Pair → Quad}
    {b : Param × Quad → Quad} {e : Param × Quad → Pair}
    (hb : AnalyticAt ℝ b (p, h (t, 0))) (he : AnalyticAt ℝ e (p, h (t, 0)))
    (hop : ∀ᶠ z in 𝓝 (p, h (t, 0)),
      let o := z.1.1.frame
      0 < (e z).1 ∧ Hop o.m 0 (o.slice .past ρ 0 (z.1.2, z.2))
        (o.slice .future ρ 0 (z.1.2, b z)) (e z))
    (branches : ∀ᶠ z in 𝓝 (p, h (t, 0)),
      OnBranch z.1.1.frame .past δ ρ z.1.2 z.2 (E .past z) ∧
      OnBranch z.1.1.frame .future δ ρ z.1.2 (b z) (E .future z))
    (ha : ∀ i, AnalyticAt ℝ (E i) (p, h (t, 0)))
    (hh : AnalyticAt ℝ h (t, 0))
    (ht : Transverse (fun x => E .past (p, x)) (fun x => E .future (p, x)) (h (t, 0)))
    (hz : ∀ᶠ z in 𝓝 (t, 0), E .past (p, h z) = 0 ∧ E .future (p, h z) = 0)
    (hc : Crease h t) :
    ∃ side point bridge fee eqn, Family p δ ρ side point bridge fee eqn := by
  obtain ⟨i, point, h0, hp, fold⟩ := persistent_fold E p ha hh ht hz hc
  rw [← h0] at hb he hop branches ha
  have good : ∀ᶠ q in 𝓝 p, q.1.frame.Good := by
    have pos : ∀ᶠ q in 𝓝 p, q.1.Pos :=
      eventually_all.mpr fun k =>
        ((continuous_apply (A := fun _ => ℝ) k).comp (continuous_fst (Y := ℝ))).continuousAt
          (lt_mem_nhds (hm k))
    exact pos.mono fun _ => f.frame
  refine ⟨i, point, b, e, E, hp, ?_, hb, he, ha, ?_, ?_⟩
  · cd [hp, Wedge.analytic_cut hm .past branches.self_of_nhds.1.on]
  · filter_upwards [branches, hb.eventually_analyticAt, he.eventually_analyticAt,
      hop.eventually_nhds, continuousAt_fst.eventually good]
      with z br bz ez hz gz
    refine ⟨br.1, br.2, ?_, hz.self_of_nhds⟩
    -- Bridge preserves the form between cuts at fixed parameters.
    have src := gz.sliceAt .past br.1.on
    have dst := gz.sliceAt .future br.2.on
    have r : Tendsto (fun w => (z.1, w)) (𝓝 z.2) (𝓝 z) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have pres := src.preserves (bz.continuousAt.tendsto.comp r) dst
      (ez.continuousAt.tendsto.comp r) ((r.eventually hz).mono fun _ => And.right)
    exact (pres.isInvertible src.symp).bijective
  · filter_upwards [good, fold, continuousAt_snd.eventually (lt_mem_nhds hj)]
      with q g ff pos
    exact ⟨g, pos, ff⟩

/-- Local Euler hypersurfaces and inner crossings give the
scattering-fold statement. -/
public theorem scattering_of_crossing (f : FrameSpec) (s : StableSpec)
    (c : ∀ {m : Wedge}, m.Ordered → Crosses m) : ScatteringFold := by
  intro m j hm hj
  filter_upwards [s m j hm hj, self_mem_nhdsWithin] with δ patch hδ
  obtain ⟨ε, hε, patch⟩ := patch
  filter_upwards [patch, c hm j hj (min ε δ) (lt_min hε hδ)] with ρ stab cross
  obtain ⟨t, x, y, B, cr⟩ := cross
  obtain ⟨F, hF⟩ := stab .past _ (lt_min_iff.mp cr.src.stays.self_of_nhds.2.1).1
  obtain ⟨G, hG⟩ := stab .future _ (lt_min_iff.mp cr.dst.stays.self_of_nhds.2.1).1
  obtain ⟨e, he, hop⟩ := cr.bridge.flow
  -- Restrict bridge to energy zero.
  let p : Param := (m, j)
  let h z := x (z, 0)
  let embed (z : Param × Quad) : Vars Quad := (z.1.1, 0, z.1.2, z.2)
  have inc : AnalyticAt ℝ embed (p, h (t, 0)) := by unfold embed; cd
  let b := B ∘ embed
  have hb : AnalyticAt ℝ b (p, h (t, 0)) := cr.bridge.analytic.comp_of_eq inc rfl
  have agrees : ∀ᶠ z in 𝓝 (t, 0), b (p, h z) = y (z, 0) := cr.agrees
  have h0 := agrees.self_of_nhds
  have fx := vanishes (min_le_right ..) cr.src hF
  have gy := vanishes (min_le_right ..) cr.dst hG
  -- On the common section: pull the outgoing equation back by the bridge.
  let E : Side → Param × Quad → ℝ
    | .past => F
    | .future => fun z => G (z.1, b z)
  have trans : Transverse (fun w => E .past (p, w)) (fun w => E .future (p, w)) (h (t, 0)) := by
    have td : Tendsto (fun d : Quad => ((t, (0 : ℝ)), d)) (𝓝 0) (𝓝 ((t, 0), 0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have F0 := hF.self_of_nhds
    have G0 := hG.self_of_nhds
    exact transverse_of_mismatch (x := fun d => x ((t, 0), d)) (y := fun d => y ((t, 0), d))
      (f := fun w => F (p, w)) (g := fun w => G (p, w)) (b := fun w => b (p, w))
      (by cd [cr.src.analytic]) (by cd [cr.dst.analytic]) (by cd [hb]) h0
      (by cd [F0.analytic]) F0.submersion (by cd [G0.analytic]) G0.submersion
      (td.eventually fx) (td.eventually gy) cr.mismatch
  refine family_of_equations (h := h) (p := p) f hm.pos hj E hb (he.comp_of_eq inc rfl)
    (inc.continuousAt.eventually hop) ?_ ?_ ?_ trans ?_ cr.crease
  · have tb : Tendsto (fun z => (z.1, b z)) (𝓝 (p, h (t, 0))) (𝓝 (p, y ((t, 0), 0))) := by
      rw [← h0]
      exact continuousAt_fst.prodMk_nhds hb.continuousAt
    filter_upwards [hF, tb.eventually hG] with z hz hz'
    exact ⟨hz.branch, hz'.branch⟩
  · rintro (_ | _)
    case past => exact hF.self_of_nhds.analytic
    case future =>
      change AnalyticAt ℝ (fun z => G (z.1, b z)) _
      cd [hb, hG.self_of_nhds.analytic]
      exact Prod.ext rfl h0
  · unfold h; cd [cr.src.analytic]
  · have th : Tendsto (fun z : Pair => (z, (0 : Quad))) (𝓝 (t, 0)) (𝓝 ((t, 0), 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [th.eventually fx, th.eventually gy, agrees] with z fz gz az
    refine ⟨fz, ?_⟩
    change G (p, b (p, h z)) = 0
    rw [az]
    exact gz

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo
