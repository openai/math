module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Analytic
public import OAI.AlgebraicGeometry.ZilberPink.Listing.TaylorEstimate
public import OAI.AlgebraicGeometry.ZilberPink.Listing.Retractions

/-!
# Pair constraints and horizontal sections

We cut out horizontal frames Q on a patch using a closed semialgebraic constraint on every pair
of points and their values. 'Closed' here is at fixed base points.
Such a frame differs from the comparison P by a constant
left multiplier.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open Set Classical

open Period Groups PeriodBounds Matrix
open Filter _root_.Topology

variable {i : FI} (X : AffineSystem i)

open Metric

abbrev GroupGL := GL X.n ℂ

def ceilingP (x : i → ℂ) : ℝ := (2 + ‖x‖)^X.bud

def Nice (j : X.patch) (c : Optic i) (B : ℝ) (z : i → ℂ) : Prop :=
  let q := focus (X.U j) c
  DifferentiableAt ℂ q z ∧ q z ∈ X.U j ∧ ceilingP X (q z) ≤ B

open scoped Matrix.Norms.Elementwise in
def HorizontalPair (j : X.patch) (x y : i → ℂ) (g h : GroupGL X) : Prop :=
  ∀ c B r z w, let q := focus (X.U j) c
  (∀ u, dist u z < r → Nice X j c B u) → dist w z < r →
  q z = x → q w = y →
    ‖h.val - g.val - g.val * X.ω.atVec x (fderiv ℂ q z (w-z))‖ ≤
      4*B * (dist w z / r)^2

variable {X} (h : X.Good) {j : X.patch}

include h

open scoped Matrix.Norms.Operator in
lemma through_lens {z c B} (hc : ∀ᶠ u in 𝓝 z, Nice X j c B u) :
    let q := focus (X.U j) c
    let p := X.P j (q z)
    let m := fun v => X.ω.atVec (q z) (fderiv ℂ q z v)
    ∃ L M : (i → ℂ) →L[ℂ] Matrix X.n X.n ℂ,
      HasFDerivAt (fun u => (X.P j (q u)).val) L z ∧
      HasFDerivAt (fun u => (X.P j (q u))⁻¹.val) M z ∧
      (∀ v, L v = p.val * m v) ∧
      (∀ v, M v = -(m v * p⁻¹.val)) := by
  intro q p m
  obtain ⟨d,u,-⟩ := hc.self_of_nhds
  have t : Tendsto q (𝓝 z) (𝓝[X.U j] (q z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨d.continuousAt, hc.mono fun _ n => n.2.1⟩
  obtain ⟨_,a,e,v⟩ := h.P_jet u
  obtain ⟨_,a',e',v'⟩ := h.P_inv_jet u
  refine ⟨_, _, (a.differentiableAt.hasFDerivAt.comp z d.hasFDerivAt).congr_of_eventuallyEq
      (e.symm.comp_tendsto t),
    (a'.differentiableAt.hasFDerivAt.comp z d.hasFDerivAt).congr_of_eventuallyEq
      (e'.symm.comp_tendsto t),
    fun _ => v _, fun _ => v' _⟩

open scoped Matrix.Norms.Elementwise in
lemma p_harmonize (x y) : HorizontalPair X j x y (X.P j x) (X.P j y) := by
  rintro c B r z w q m dw rfl rfl
  have t (u) (hu : u ∈ ball z r) : ∀ᶠ v in 𝓝 u, Nice X j c B v :=
    (isOpen_ball.eventually_mem hu).mono m
  obtain ⟨_,_,d,-,l,-⟩ := through_lens h (t z (mem_ball_self (dist_nonneg.trans_lt dw)))
  rw [← l]
  refine pitch ?_ ?_ d dw
  · intro u hu
    obtain ⟨_,_,k,-⟩ := through_lens h (t u hu)
    exact k.differentiableAt.differentiableWithinAt
  · intro u hu
    obtain ⟨-,k,b⟩ := m u hu
    exact (le_max_left ..).trans ((h.growth j _ k).trans b)

variable (Q : (i → ℂ) → GroupGL X)
  (harm : ∀ x ∈ X.U j, ∀ y ∈ X.U j, HorizontalPair X j x y (Q x) (Q y))

omit h in
open scoped Matrix.Norms.Elementwise in
lemma q_derivative (harm : ∀ x ∈ X.U j, ∀ y ∈ X.U j, HorizontalPair X j x y (Q x) (Q y))
    {z c B} (hc : ∀ᶠ u in 𝓝 z, Nice X j c B u) :
    let q := focus (X.U j) c
    ∀ L : (i → ℂ) →L[ℂ] Matrix X.n X.n ℂ,
      (∀ v, L v = (Q (q z)).val * X.ω.atVec (q z) (fderiv ℂ q z v)) →
        HasFDerivAt (fun u => (Q (q u)).val) L z := by
  intro q L hl
  obtain ⟨r,a,m⟩ := Metric.eventually_nhds_iff.mp hc
  apply derivative_of_pitch (B := B) (r := r)
  filter_upwards [ball_mem_nhds z a] with w hw
  erw [hl]
  exact harm _ hc.self_of_nhds.2.1 _ (m hw).2.1 c B r z w (fun _ x => m x) hw rfl rfl

include harm in
open scoped Matrix.Norms.Operator in
lemma ratio_derivative {z c B} (hc : ∀ᶠ u in 𝓝 z, Nice X j c B u) :
    let q := focus (X.U j) c
    HasFDerivAt (𝕜 := ℂ) (fun u => (Q (q u) * (X.P j (q u))⁻¹).val) 0 z := by
  intro q
  obtain ⟨L,M,-,d,l,m⟩ := through_lens h hc
  let K := (Q (q z)).val • ((X.P j (q z))⁻¹.val • L)
  have k (v) : K v = (Q (q z)).val * X.ω.atVec (q z) (fderiv ℂ q z v) := by
    simp [K,l,q]
  have e : 0 = (Q (q z)).val • M + MulOpposite.op (X.P j (q z))⁻¹.val • K := by
    refine ContinuousLinearMap.ext fun v => ?_
    change 0 = (Q (q z)).val * M v + K v * (X.P j (q z))⁻¹.val
    simp [m,k,mul_assoc,q]
  rw [e]
  exact (q_derivative Q harm hc K k).mul' d

lemma patch_nhds {x} (hx : x ∈ X.U j) : X.U j ∈ 𝓝[X.base] x := by
  rw [nhdsWithin_eq_map_subtype_coe (h.subset_base _ hx)]
  exact (h.isOpen j).mem_nhds hx

lemma patch_focus {x} (hx : x ∈ X.U j) :
    ∃ c, Retracts (X.U j) x (focus (X.U j) c) := by
  obtain ⟨g,hg,e⟩ := h.sector_glass hx
  let r := X.place ∘ g
  have a : AnalyticAt ℂ r x := hg.views X.coord
  have m : ∀ᶠ y in 𝓝 x, y ∈ X.U j → r y = y := by
    filter_upwards [eventually_nhdsWithin_iff.mp e] with y hy hyu
    exact (congrArg _ (hy hyu)).trans (h.section_lift _ _ hyu)
  have t : Tendsto r (𝓝 x) (𝓝[X.base] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, .of_forall fun _ => X.place_mem_base _⟩
    simpa only [ContinuousAt,m.self_of_nhds hx] using a.continuousAt
  exact exists_focus _ x hx r ⟨a, (t.eventually (patch_nhds h hx)).and m⟩

include harm in
open scoped Matrix.Norms.Operator in
lemma harmony : ∃ g, ∀ x ∈ X.U j, Q x = g * X.P j x := by
  let f := fun x => (Q x * (X.P j x)⁻¹).val
  have local_eq (x) (hx : x ∈ X.U j) : ∀ᶠ y in 𝓝[X.U j] x, f x = f y := by
    obtain ⟨c,a,b⟩ := patch_focus h hx
    let q := focus (X.U j) c
    have u : ContinuousAt (ceilingP X ∘ q) x := (show Continuous (ceilingP X)
      by unfold ceilingP; fun_prop).continuousAt.comp a.continuousAt
    obtain ⟨B,hB⟩ := exists_gt (ceilingP X (q x))
    have hc : ∀ᶠ z in 𝓝 x, Nice X j c B z := by
      filter_upwards [a.eventually_analyticAt,b,u.eventually (gt_mem_nhds hB)] with z az bz cz
      exact ⟨az.differentiableAt,bz.1,le_of_lt cz⟩
    obtain ⟨r,p,m⟩ := Metric.eventually_nhds_iff.mp (eventually_eventually_nhds.mpr hc)
    have d (z) (hz : z ∈ ball x r) : HasFDerivAt (𝕜 := ℂ) (f ∘ q) 0 z :=
      ratio_derivative h Q harm (m hz)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [ball_mem_nhds x p,b] with y yr yb yu
    rw [← b.self_of_nhds.2 hx, ← yb.2 yu]
    exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x r).isPreconnected
      (fun z hz => (d z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (d z hz).fderiv) (mem_ball_self p) yr
  rcases (X.U j).eq_empty_or_nonempty with e | ⟨x,hx⟩
  · exact ⟨1,by simp [e]⟩
  refine ⟨Q x * (X.P j x)⁻¹, fun y hy => eq_mul_of_mul_inv_eq (Units.ext ?_)⟩
  exact (h.preconnected j).induction₂ (fun x y => f x = f y) local_eq
    (by grind) (by grind) hy hx

omit h in
open scoped Matrix.Norms.Elementwise in
lemma harmonize_closed (x y) :
    IsClosed {p : GroupGL X × GroupGL X | HorizontalPair X j x y p.1 p.2} := by
  simp only [HorizontalPair,ofPred_forall]
  repeat' refine isClosed_iInter fun _ => ?_
  exact isClosed_le (by fun_prop) continuous_const

variable [ERep i] [Easy i]

lemma can_patch (j : X.patch) : Can (esa (fun x => x ∈ X.U j)) :=
  (can_esa_iff (by eff) (by eff)).mpr (h.sa j)

variable [ERep X.n] [Easy X.n]

lemma can_connection :
    Can (esa (fun p : (i → ℂ) × _ => X.ω.atVec p.1 p.2)) := by
  have : Can (INPUT k a b, esa (fun x => MvPolynomial.eval x (X.ω k a b))) := by
    refine (can_input_finite (by eff)).mpr fun k => (can_input_finite (by eff)).mpr fun a =>
      (can_input_finite (by eff)).mpr fun b => (can_esa_iff (by eff) (by eff)).mpr ?_
    exact SA.mv_eval _ SA.self (fun d => SA.complex_alg
      (IntermediateField.isAlgebraic_iff.mp
        (Algebra.IsAlgebraic.isAlgebraic (⟨_,h.coeff k a b d⟩ : X.H.E))))
  unfold Period.Form.atVec
  unfold Matrix.map
  esa_eff

omit h in
open scoped Matrix.Norms.Elementwise in
@[scoped effect]
lemma can_matrix_norm : Can (esa (fun M : Matrix i i ℂ => ‖M‖)) := by
  change Can (esa (fun M : Matrix i i ℂ => ‖of.symm M‖))
  esa_eff

lemma can_harmonize (j : X.patch) :
    Can (esa (fun p : (i → ℂ) × (i → ℂ) × GroupGL X × GroupGL X =>
      HorizontalPair X j p.1 p.2.1 p.2.2.1 p.2.2.2)) := by
  have := can_patch h j
  have := can_focus _ this
  have := can_connection h
  unfold HorizontalPair Nice ceilingP
  esa_eff

end OAI.AlgebraicGeometry.ZilberPink.Listing
