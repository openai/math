module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Heat.Scalar.Scalar

/-! # Maximum estimate

For the a.e. limit x of a near-minimizing trial, compare with the
sweep y at radius r. In each pane compare x with g, the W patch of y,
and also with the constant center datum b=f(p). For

```
s = dist(x,g)^2     t = dist(x,b)^2
D = dist(g(0), b)    small = 1000 r L²
```

the weak Laplacian estimate and elementary algebra give

```
Δs ≥ 4ρ(t - D² - small)      Δt ≥ -4ρ small.
```

If E is an a.e. upper bound for dist(x,y)², the coupled mean inequality
therefore bounds s+ρt near the center by E+ρ(D²+2 small), up to
arbitrarily small tolerance. By construction y at the center is the
interpolation of g(0) and b at δ=ρ/(1+ρ). The CAT inequality thus gives
`(1+ρ)dist(x,y)² ≤ E+3ρ small` (up to arbitrarily small tolerance) near
each point. Taking essential supremum completes the estimate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real

namespace Modular.Heat
open scoped UpperHalfPlane MatrixGroups

variable {r : ℝ}

lemma jac_bounds (hr : Tiny r) {z} (hz : z ∈ W.disk) :
    jac r z ∈ Icc (4*r^2) (4*r^2 * (1+r)) := by
  let d := ‖(r:ℂ)*z‖^2
  have hd0 : 0 ≤ d := sq_nonneg _
  have hd : d ≤ r/4 := (pow_le_pow_left₀ (norm_nonneg _) (hr.rz_le hz) 2).trans (by
    nlinarith [hr.pos,hr.2])
  have hd' : 0 < 1-d := by linarith [hr.one]
  constructor
  · exact le_div_self (by positivity) (pow_pos hd' _) (pow_le_one₀ hd'.le (by linarith))
  · rw [jac,div_le_iff₀ (pow_pos hd' _),mul_assoc]
    refine le_mul_of_one_le_right (by positivity) (show 1 ≤ (1+r)*(1-d)^2 from ?_)
    nlinarith [hr.pos,hr.one,mul_nonneg hr.pos.le (sq_nonneg d)]

private lemma aux (hr : Tiny r) {L a b c d D : ℝ} (hL : 0 ≤ L)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hD' : D ≤ 3*L) (hcD : c ≤ D + 20*r*L)
    (hdb : d ≤ b + 4*r*L) (hba : b ≤ a + c) :
    d^2 - (D^2 + 1000*r*L^2) ≤ a^2 + b^2 - (1+r)*c^2 := by
  have := hr.pos
  have h : 20*r*L ≤ L := mul_le_of_le_one_left hL (by linarith [hr.2])
  have hc' : c ≤ 4*L := by linarith
  have hd' : d+b ≤ 2*a + 9*L := by linarith
  have hc'' : c^2 ≤ 16*L^2 := by
    apply (pow_le_pow_left₀ hc hc' 2).trans; exact le_of_eq (by ring)
  linear_combination (d+b) * hdb + 4*r*L*hd' +
    (sq_nonneg (a - 4*r*L)) + 16*r*L^2*hr.one.le +
    (c+D)*hcD + 20*r*L*hc' + 20*r*L*hD' + r*hc'' +
    792*r*(sq_nonneg L)

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]

lemma sweep_bound (u : Box X) (hr : Tiny r) (p : ℍ) :
    dist (sweep r u.f p) u.o ≤ u.B :=
  sweep_mem hr u.lip (.closedBall ..) u.bound p

lemma rival_patch (u : Box X) (hr : Tiny r) (p : ℍ) :
    Rival u (patchwork r u.f p) :=
  ⟨patchwork_isDisk hr u.lip p,patchwork_nice hr u.lip p,
    fun _ hz ↦ patchwork_mem hr u.lip (.closedBall ..) u.bound p hz⟩

lemma rival_const (u : Box X) (p : ℍ) :
    Rival u (fun _ ↦ u.f p) :=
  ⟨W.isDisk_const _,fun _ _ ↦ niceAt_const, fun _ _ ↦ u.bound p⟩

lemma patch_D (u : Box X) (hr : Tiny r) (p : ℍ) :
    dist (patchwork r u.f p 0) (u.f p) ≤ 3*u.L :=
  (dist_triangle ..).trans ((add_le_add
    (patchwork_dist hr u.lip p _ (mem_closedBall_self zero_le_one))
    (sweep_move hr u.lip p)).trans (by nlinarith [hr.2,u.L.coe_nonneg]))

namespace Trial
variable {u : Box X} (T : Trial u)

def gap (r : ℝ) (p : ℍ) (g : ℂ → X) (z) := dist (T.x (pane r p z)) (g z)^2

def error (r : ℝ) (p : ℍ) := dist (T.x p) (sweep r u.f p)^2

variable {p : ℍ} {g : ℂ → X}

lemma gap_bound (hg : Rival u g) (z) (hz : z ∈ W.disk) :
    T.gap r p g z ≤ (2*u.B)^2 :=
  pow_le_pow_left₀ dist_nonneg (u.diam (T.bound _) (hg.bound z hz)) _

lemma gap_integrable (hr : Tiny r) (hg : Rival u g) : IntegrableOn (T.gap r p g) W.disk := by
  have hm := (hr.hol p).continuousOn.aemeasurable (μ:=volume) measurableSet_closedBall
  refine (Scalar.disk_integrable_const ((2*u.B)^2)).integrable.mono'
    (((T.measurable.aestronglyMeasurable.comp_aemeasurable hm).dist
      (hg.field.continuousOn.aestronglyMeasurable measurableSet_closedBall)).pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
  rw [gap, Real.norm_of_nonneg (sq_nonneg _)]
  exact T.gap_bound hg z hz

private lemma weak_gap (hr : Tiny r) (hg : Rival u g)
    {D : ℝ} (hD : dist (g 0) (u.f p) ≤ D) (hD' : D ≤ 3 * u.L)
    (hd : ∀ z ∈ W.disk, dist (g z) (g 0) ≤ 16*r*u.L)
    {q : ℂ → ℝ} (hi : IntegrableOn q W.disk)
    (hq : ∀ z, q z ≤ 4 * rho r * (T.gap r p (fun _ ↦ u.f p) z - (D^2 + 1000*r*u.L^2))) :
    Scalar.Weak (T.gap r p g) q := by
  refine ⟨T.gap_integrable hr hg,fun _ hz ↦ ?_⟩
  obtain ⟨k,hk,hz⟩ := exists_cell hr p hz
  refine ⟨_,hk.compact,hk.disk,hz,fun φ hφ ↦ variation hk T hg hφ q
    (IntegrableOn.continuousOn_mul hφ.smooth.continuous.continuousOn
      (hi.mono_set hk.disk) hk.compact) (fun z hz ↦ ?_)⟩
  apply (mul_le_mul_of_nonneg_left (hq z) time_pos.le).trans
  rw [← mul_assoc, show time * (4 * rho r) = 4*r^2 by unfold rho time; ring, gap]
  have hz := hk.disk hz
  let f := u.f (pane r p z)
  let x := T.x (pane r p z)
  have hf : dist f (u.f p) ≤ 4*r*u.L :=
    (u.lip.dist_le_mul ..).trans ((mul_le_mul_of_nonneg_left (pane_move hr p hz)
      u.L.coe_nonneg).trans (mul_comm ..).le)
  have hc : dist f (g z) ≤ D + 20*r*u.L := by
    linear_combination dist_triangle_right f (g z) (u.f p) + dist_triangle (g z) (g 0) (u.f p) +
      hd z hz + hD + hf
  have hx : dist x (u.f p) ≤ dist f x + 4*r*u.L :=
    (dist_triangle ..).trans (add_le_add (dist_comm ..).le hf)
  have hu := aux hr u.L.coe_nonneg dist_nonneg dist_nonneg dist_nonneg
    (dist_nonneg.trans hD) hD' hc hx (by
      simpa only [add_comm] using dist_triangle_right f x (g z) :
      dist f x ≤ dist x (g z) + dist f (g z))
  change _ ≤ jac r z * (dist x (g z)^2 + dist f x^2 - dist f (g z)^2)
  obtain ⟨hl,hh⟩ := jac_bounds hr hz
  linear_combination 4*r^2*hu + (dist x (g z)^2 + dist f x^2)*hl + dist f (g z)^2*hh

private lemma gap_sub (q : ℍ) {y z : X} (hy : dist y u.o ≤ u.B) (hz : dist z u.o ≤ u.B) :
    dist (T.x q) y^2 - dist (T.x q) z^2 ≤ 4*u.B*dist y z := by
  have hy' := u.diam (T.bound q) hy
  have hz' := u.diam (T.bound q) hz
  linear_combination (dist (T.x q) y + dist (T.x q) z)*dist_triangle_right (T.x q) y z +
    dist y z * hy' + dist y z * hz'

private lemma boundary (hr : Tiny r) (p : ℍ) {E}
    (he : ∀ᵐ z, T.error r z ≤ E) (ε) (hε : 0 < ε) :
    ∃ a < (1:ℝ), ∀ᵐ z, z ∈ W.disk → a < ‖z‖ → T.gap r p (patchwork r u.f p) z ≤ E + ε := by
  let g := patchwork r u.f p
  let y := sweep r u.f ∘ pane r p
  have hg : Rival u g := rival_patch u hr p
  have hy : ContinuousOn y W.disk :=
    (sweep_lip hr u.lip).continuous.comp_continuousOn (hr.hol p).continuousOn
  let d z := 4*u.B*dist (g z) (y z)
  have hd : ContinuousOn d W.disk :=
    continuousOn_const.mul (dist_on hg.field.continuousOn hy)
  let K := W.disk ∩ d ⁻¹' Ici ε
  have hk : IsCompact K := (isCompact_closedBall ..).of_isClosed_subset
    (hd.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici) inter_subset_left
  obtain ⟨a,ha,h⟩ : ∃ a < (1:ℝ), ∀ z ∈ K, ‖z‖ ≤ a := by
    rcases K.eq_empty_or_nonempty with hem|hne
    · exact ⟨0,zero_lt_one,by simp [hem]⟩
    obtain ⟨z,hz,h⟩ := hk.exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨_,lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz.1) (fun he ↦ ?_), fun _ hz ↦ h hz⟩
    have he' : g z = y z := patchwork_edge hr u.lip p (show z ∈ sphere 0 1 by simpa)
    exact hε.not_ge (by simpa [d,he'] using (show ε ≤ d z from hz.2))
  refine ⟨a,ha,?_⟩
  filter_upwards [(pane_ae hr p hr.dom (fun z ↦ T.error r z ≤ E)).mp
    (he.mono fun _ h _ ↦ h)] with z he hz hz'
  have hd' : d z ≤ ε := le_of_not_gt (fun h' ↦ hz'.not_ge (h z ⟨hz,h'.le⟩))
  exact (sub_le_iff_le_add'.mp ((T.gap_sub _ (hg.bound z hz) (sweep_bound u hr _)).trans hd')).trans
    (add_le_add (he hz) le_rfl)

lemma delta_mul (hr : Tiny r) : (1+rho r) * delta r = rho r :=
  mul_div_cancel₀ _ (add_pos one_pos hr.rho_pos).ne'

private lemma prox_center (hr : Tiny r) (p : ℍ) (ε) (hε : 0 < ε) :
    let g := patchwork r u.f p
    ∀ᶠ z in 𝓝 (0:ℂ), (1 + rho r) * T.error r (pane r p z) ≤
      T.gap r p g z + rho r * T.gap r p (fun _ ↦ u.f p) z -
        delta r * dist (g 0) (u.f p)^2 + ε := by
  intro g
  let y := sweep r u.f ∘ pane r p
  let b := u.f p
  have hg : Rival u g := rival_patch u hr p
  have hy : ContinuousOn y W.disk :=
    (sweep_lip hr u.lip).continuous.comp_continuousOn (hr.hol p).continuousOn
  have he : y 0 = mix (delta r) (g 0) b := by
    rw [show y 0 = sweep r u.f p by simp [y], sweep_formula hr u.lip p]
  let d z := (1+rho r)*(4*u.B*dist (y z) (y 0)) + 4*u.B*dist (g 0) (g z)
  have hd : ContinuousOn d W.disk :=
    (continuousOn_const.mul (continuousOn_const.mul (dist_on hy continuousOn_const))).add
      (continuousOn_const.mul (dist_on continuousOn_const hg.field.continuousOn))
  have h0 : W.disk ∈ 𝓝 (0:ℂ) := closedBall_mem_nhds _ zero_lt_one
  have h0' := mem_of_mem_nhds h0
  filter_upwards [h0, (hd.continuousAt h0).eventually (ge_mem_nhds (show d 0 < ε by simpa [d]))]
    with z hz (hd' : d z ≤ ε)
  let x := T.x (pane r p z)
  have hρ := hr.rho_pos
  have hc := mul_le_mul_of_nonneg_left (dist_mix_sq_le hr.delta_mem x (g 0) b)
    (show 0 ≤ 1 + rho r by positivity)
  have hδ : (1+rho r)*(1-delta r) = 1 := by rw [mul_sub,mul_one,delta_mul hr]; ring
  rw [← he,mul_sub,mul_add,← mul_assoc, hδ,← mul_assoc _ (delta r),delta_mul hr,
    mul_comm (delta r) _,← mul_assoc,← mul_assoc,hδ] at hc
  have hB z : dist (y z) u.o ≤ u.B := sweep_bound u hr _
  have h₁ := T.gap_sub (pane r p z) (hB z) (hB 0)
  have h₂ := T.gap_sub (pane r p z) (hg.bound _ h0') (hg.bound _ hz)
  dsimp [x] at hc
  dsimp [d] at hd'
  change (1 + rho r) * dist (T.x (pane r p z)) (y z)^2 ≤
    dist (T.x (pane r p z)) (g z)^2 + rho r * dist (T.x (pane r p z)) b^2 -
      delta r * dist (g 0) b^2 + ε
  linear_combination hc + (1+rho r)*h₁ + h₂ + hd'

private lemma local_bound (hr : Tiny r) (p : ℍ) {E}
    (he : ∀ᵐ z, T.error r z ≤ E)
    (ε) (hε : 0 < ε) :
    ∃ U ∈ 𝓝 p, ∀ᵐ z, z ∈ U → (1 + rho r) * T.error r z ≤
      E + rho r * (3000*r*u.L^2) + ε := by
  let g := patchwork r u.f p
  let b := u.f p
  let D := dist (g 0) b
  let s := T.gap r p g
  let t := T.gap r p (fun _ ↦ b)
  let c := 1000*r*u.L^2
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) hr.pos.le) (sq_nonneg _)
  have hρ := hr.rho_pos
  have hg : Rival u g := rival_patch u hr p
  have hD : D ≤ 3*u.L := patch_D u hr p
  have hb := rival_const u p
  have hs : Scalar.Weak s (fun z ↦ 4 * rho r * (t z - (D^2 + c))) := by
    refine T.weak_gap hr hg le_rfl hD ?_ ?_ (fun _ ↦ le_rfl)
    · intro z hz
      have h : ∀ z ∈ W.disk, dist (g z) (sweep r u.f p) ≤ 8*r*u.L :=
        patchwork_dist hr u.lip p
      exact (dist_triangle_right ..).trans ((add_le_add (h z hz)
        (h 0 (mem_closedBall_self zero_le_one))).trans (le_of_eq (by ring)))
    · exact ((T.gap_integrable hr hb).integrable.sub
        (Scalar.disk_integrable_const _).integrable).const_mul _
  have ht : Scalar.Weak t (fun _ ↦ -4 * (rho r * c)) := by
    have := hr.pos
    refine T.weak_gap hr hb (D:=0) (by simp) (by positivity)
      (fun _ _ ↦ by rw [dist_self]; positivity) (Scalar.disk_integrable_const _) (fun z ↦ ?_)
    change -4 * (rho r * c) ≤ 4 * rho r * (t z - (0^2 + c))
    have ht' : 0 ≤ t z := sq_nonneg _
    linear_combination 4 * rho r * ht'
  obtain ⟨U,hU,h⟩ := Scalar.coupled hs ht hρ.le (mul_nonneg hρ.le hc)
    (T.gap_bound hb) (T.boundary hr p he) _ (half_pos hε)
  let V := {z | (1 + rho r) * T.error r (pane r p z) ≤ s z + rho r * t z - delta r * D^2 + ε/2}
  have hV : V ∈ 𝓝 (0:ℂ) := T.prox_center hr p _ (half_pos hε)
  have hd : (0:ℂ) ∈ paneDom r := hr.dom (mem_closedBall_self zero_le_one)
  refine ⟨pane r p '' (paneDom r ∩ (U ∩ V)), ?_,
    (pane_ae hr p inter_subset_left _).mpr (h.mono fun z hz hz' ↦ ?_)⟩
  · have h' := (hr.patch p).image_mem_nhds hd
      (inter_mem (open_paneDom.mem_nhds hd) (inter_mem hU hV))
    simpa only [Tiny.patch_fun,pane_zero] using h'
  · have hdD : delta r * D^2 ≤ c :=
      (mul_le_mul (hr.delta_le.trans hr.rho_le) (pow_le_pow_left₀ dist_nonneg hD 2)
        (sq_nonneg _) hr.pos.le).trans (by
          unfold c
          linear_combination 991 * u.L^2 * hr.pos.le)
    have hc' : rho r * c ≤ c := mul_le_of_le_one_left hc (hr.rho_le.trans hr.one.le)
    have hv : (1 + rho r) * T.error r (pane r p z) ≤
        s z + rho r * t z - delta r * D^2 + ε/2 := hz'.2.2
    rw [show 3000*r*u.L^2 = 3*c by unfold c; ring]
    linear_combination hv + hz hz'.2.1 + rho r * hdD + rho r * hc' -
      D^2 * delta_mul hr

lemma estimate (hr : Tiny r) :
    ∀ᵐ z, dist (T.x z) (sweep r u.f z)^2 ≤ 3000*r*u.L^2 := by
  let E := essSup (T.error r) volume
  have he : ∀ᵐ z, T.error r z ≤ E :=
    ae_le_essSup ⟨(2*u.B)^2,show ∀ᵐ z, T.error r z ≤ (2*u.B)^2 from
      .of_forall fun z ↦ pow_le_pow_left₀ dist_nonneg
        (u.diam (T.bound _) (sweep_bound u hr _)) _⟩
  suffices h : E * (1 + rho r) ≤ E + rho r * (3000*r*u.L^2) by
    refine he.mono fun _ hz ↦ hz.trans ?_
    apply le_of_mul_le_mul_left _ hr.rho_pos
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [← le_div_iff₀ (add_pos one_pos hr.rho_pos)]
  apply essSup_le_of_ae_le _ _ (isCoboundedUnder_le_of_le _ (fun _ ↦ sq_nonneg _))
  choose U hU h using fun p ↦ T.local_bound hr p he ε hε
  obtain ⟨s,hs,hs'⟩ := TopologicalSpace.countable_cover_nhds hU
  filter_upwards [(ae_ball_iff hs).mpr (fun p _ ↦ h p)] with z hz
  obtain ⟨p,hp,hz'⟩ := mem_iUnion₂.mp (hs'.symm.subset (mem_univ z))
  exact (le_div_iff₀' (add_pos one_pos hr.rho_pos)).mpr (hz p hp hz')

end Trial
end Modular.Heat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
