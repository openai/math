module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Unif.UnifBase

/-!
# Uniformization, addition theorem

Translation by a point preserves the ODE; by uniqueness and
surjectivity it thus spells translation of the argument by some d
(at least locally). Identify d by comparing poles. This works away
from degeneracies; then use associativity with an auxiliary generic
argument to remove this restriction.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Unif

open UpperHalfPlane WeierstrassCurve Affine Filter Topology

variable {τ : ℍ} {z u : ℂ}

private lemma iff_cubic (a b : ℂ) :
    (short τ).toAffine.Nonsingular a b ↔ b ^ 2 = a ^ 3 + A τ * a + B τ := by
  rw [← equation_iff_nonsingular,equation_iff]
  simp [short]

private lemma ns (h : z ∉ lattice τ) :
    (short τ).toAffine.Nonsingular (x τ z) (y τ z) :=
  (iff_cubic ..).mpr (cubic h)

private def P (τ : ℍ) (z : ℂ) : (short τ).toAffine.Point := by
  classical
  exact if h : z ∈ lattice τ then 0 else .some _ _ (ns h)

private lemma p₀ : P τ z = 0 ↔ z ∈ lattice τ := by
  unfold P; split <;> simp_all

private lemma p (hz : z ∉ lattice τ) : P τ z = .some _ _ (ns hz) :=
  _root_.dite_eq_right hz

private def M (τ : ℍ) (a b w : ℂ) := (y τ w - b) / (x τ w - a)
private def U (τ : ℍ) (a b w : ℂ) := (M τ a b w)^2 - a - x τ w
private def V (τ : ℍ) (a b w : ℂ) := M τ a b w * (a - U τ a b w) - b

private lemma add (hu : u ∉ lattice τ) (hz : z ∉ lattice τ) (ne : x τ z ≠ x τ u) :
    ∃ h, P τ u + P τ z = .some (U τ (x τ u) (y τ u) z) (V τ (x τ u) (y τ u) z) h := by
  have go {a b a' b' : ℂ} {n : (short τ).toAffine.Nonsingular a b}
      (ha : a = a') (hb : b = b') :
      ∃ h, Point.some a b n = Point.some a' b' h := by
    subst a' b'; exact ⟨_,rfl⟩
  rw [p hu,p hz,Point.add_of_X_ne ne.symm]
  have e : (short τ).toAffine.slope (x τ u) (x τ z) (y τ u) (y τ z) =
      M τ (x τ u) (y τ u) z := by
    rw [slope_of_X_ne ne.symm,M,← neg_sub (y τ z),← neg_sub (x τ z),neg_div_neg_eq]
  apply go
  · rw [e]; simp [U,addX,short]
  · rw [e]; simp [V,U,addY,negY,negAddY,addX,short]; ring

private lemma trans {a b : ℂ} (h : b ^ 2 = a ^ 3 + A τ * a + B τ)
    (hz : z ∉ lattice τ) (ne : x τ z ≠ a) :
    Ode τ (U τ a b) (V τ a b) z := by
  let X := x τ z; let Y := y τ z; let m := M τ a b z
  have d : X - a ≠ 0 := sub_ne_zero.mpr ne
  have e : m * (X-a) = Y-b := div_mul_cancel₀ _ d
  have k : m * (Y+b) = X^2+a*X+a^2+A τ := by
    have c : Y^2 = X^3 + A τ * X + B τ := cubic hz
    apply mul_left_cancel₀ d
    linear_combination (Y+b)*e + c - h
  have dm : HasDerivAt (M τ a b) (rho * (X - U τ a b z)) z := by
    convert! ((dy hz).sub_const b).div ((deriv_x hz).sub_const a) d using 1
    rw [eq_div_iff (pow_ne_zero _ d)]
    unfold U
    linear_combination rho*((X-a)*k - ((X-a)*m + 2*Y)*e)
  have du : HasDerivAt (U τ a b) (rho * 2 * V τ a b z) z := by
    convert! ((dm.pow 2).sub_const a).sub (deriv_x hz) using 1
    norm_num [V]
    linear_combination -(rho*2)*e
  refine ⟨du,?_⟩
  convert! (dm.mul (du.const_sub a)).sub_const b using 1
  unfold V U
  linear_combination rho*(-m*e-k)

/-- Pole of the translated x-coordinate at −u. -/
private lemma force (hu : u ∉ lattice τ) (nu : y τ u ≠ 0) {d : ℂ}
    (e : U τ (x τ u) (y τ u) =ᶠ[𝓝 z] fun w ↦ x τ (w+d)) :
    -u+d ∈ lattice τ := by
  let a := x τ u; let b := y τ u
  have m : Meromorphic (U τ a b) :=
    (((((my τ).sub mc).div ((mx τ).sub mc)).pow).sub mc).sub (mx τ)
  have h := extend m (ms τ d) (e.filter_mono nhdsWithin_le_nhds) (-u)
  by_contra n
  have i : -u ∉ lattice τ := by simpa
  let f (w) := (y τ w - b)^2
  let g (w) := (x τ w - a)^2 * (x τ (w+d) + x τ w + a)
  have cf : ContinuousAt f (-u) :=
    ((analytic_y i).continuousAt.sub continuousAt_const).pow _
  have cg : ContinuousAt g (-u) :=
    (((analytic_x i).continuousAt.sub continuousAt_const).pow _).mul
      ((((analytic_x n).continuousAt.comp (f := (· + d)) (continuousAt_id.add continuousAt_const)).add
        (analytic_x i).continuousAt).add continuousAt_const)
  have eq : f =ᶠ[𝓝[≠] (-u)] g := by
    filter_upwards [h,avoid_x τ (-u) a] with w he hn
    simp only [f,g,← he,U,M]
    field_simp [sub_ne_zero.mpr hn]
    ring
  have q := tendsto_nhds_unique_of_eventuallyEq cf.continuousWithinAt cg.continuousWithinAt eq
  simp [f,g,a,b,x_neg,y_neg] at q
  exact nu (by linear_combination - q / 2)

private lemma periodic (e : z-u ∈ lattice τ) : P τ z = P τ u := by
  have k : z ∈ lattice τ ↔ u ∈ lattice τ := by
    simpa using (add_mem_cancel_left (y := u) e)
  by_cases h : u ∈ lattice τ
  · rw [p₀.mpr h,p₀.mpr (k.mpr h)]
  · rw [p h,p (mt k.mp h)]
    exact Point.some.injEq .. |>.mpr ⟨x_eq e,y_eq e⟩

private lemma generic (hu : u ∉ lattice τ) (nu : y τ u ≠ 0)
    (hz : z ∉ lattice τ) (ne : x τ z ≠ x τ u) :
    P τ (u+z) = P τ u + P τ z := by
  obtain ⟨n,e⟩ := add hu hz ne
  have ode : ∀ᶠ w in 𝓝 z, Ode τ (U τ (x τ u) (y τ u)) (V τ (x τ u) (y τ u)) w := by
    filter_upwards [open_off hz,(analytic_x hz).continuousAt.eventually_ne ne] with w h k
    exact trans (cubic hu) h k
  obtain ⟨d,h,ey,ex⟩ := shift ode ((iff_cubic ..).mp n)
  rw [e]
  symm
  refine Eq.trans (b := P τ (z+d)) ?_ (periodic ?_)
  · rw [p h]
    exact Point.some.injEq .. |>.mpr ⟨ex.self_of_nhds,ey⟩
  · rw [show z+d-(u+z) = -u+d by abel]
    exact force hu nu ex

private lemma almost (τ z v) :
    ∀ᶠ u in 𝓝[≠] v, P τ (u+z) = P τ u + P τ z := by
  filter_upwards [off τ v,avoid_y τ v,avoid_x τ v (x τ z)] with u h k l
  by_cases n : z ∈ lattice τ
  · rw [p₀.mpr n,add_zero]
    exact periodic (by simpa)
  · exact generic h k n l.symm

private lemma plus (τ z w) : P τ (z+w) = P τ z + P τ w := by
  have t : Tendsto (· + z) (𝓝[≠] 0) (𝓝[≠] (0+z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousAt_id.add continuousAt_const).continuousWithinAt)
      ((eventually_mem_nhdsWithin).mono fun u h e ↦ h (add_right_cancel e))
  obtain ⟨u,a,b,c⟩ := ((almost τ z 0).and
    ((t.eventually (almost τ w _)).and (almost τ (z+w) 0))).exists
  apply add_left_cancel (a := P τ u)
  rw [← c,← add_assoc,b,a,add_assoc]

theorem uniform (τ : ℍ) :
    ∃ P : ℂ →+ (short τ).toAffine.Point, Function.Surjective P ∧
      (∀ z, P z = 0 ↔ z ∈ lattice τ) ∧
      (∀ z, z ∉ lattice τ → ∃ h, P z = .some (x τ z) (y τ z) h) := by
  refine ⟨⟨⟨P τ,p₀.mpr (zero_mem _)⟩,plus τ⟩,?_,fun _ ↦ p₀,fun _ h ↦ ⟨_,p h⟩⟩
  rintro (_|⟨a,b,h⟩)
  · exact ⟨0,p₀.mpr (zero_mem _)⟩
  · obtain ⟨v,k,rfl,rfl⟩ := onto ((iff_cubic ..).mp h)
    exact ⟨v,p k⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Unif
