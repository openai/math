module

public import OAI.MathematicalPhysics.NewtonianGravity.Kepler.OrbitBasic
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegPass
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.Join
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.Invariants
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Kepler

open Set Filter Symp
open scoped RealInnerProductSpace Topology

variable {d : ℕ}

/-! ## The single binary as a regularized system -/

section single

private def pair (d : ℕ) (k : ℝ) : RegSys Unit d (V d × V d) where
  proj _ := .id ℝ _
  inj _ := .id ℝ _
  k _ := k
  dom := univ
  h0 z := ‖z.2‖ ^ 2 / 2
  pois := (canon (V d)).inverse

variable {k : ℝ}

private theorem valid_pair (hk : 0 < k) : (pair d k).Valid where
  skew := (isSymp_canon (V d)).inverse_skew
  proj_inj _ _ := rfl
  canonical _ x := (isSymp_canon (V d)).inverse_apply x
  q_inj _ _ _ := rfl
  k_pos _ := hk
  isOpen := isOpen_univ
  dom_add _ _ _ _ := mem_univ _
  analytic z _ := by dsimp only [pair]; cd
  kinetic _ z v _ := by
    change ‖z.2 + v‖ ^ 2 / 2 = ‖z.2‖ ^ 2 / 2 + ⟪z.2, v⟫ + _
    rw [norm_add_sq_real]
    vector

private theorem compat_pair : (pair d k).Compatible (canon (V d)) :=
  ⟨isSymp_canon (V d), rfl⟩

private theorem vec_pair (k : ℝ) {z : V d × V d} (hz : z.1 ≠ 0) :
    (pair d k).vec z = vec k z := by
  have he : (pair d k).H = fun z => energy k z.1 z.2 := by
    ext
    simp [RegSys.H, RegSys.q, pair, energy]
  rw [RegSys.vec, he, (hasFDerivAt_energy k hz).fderiv]
  exact (isSymp_canon (V d)).inverse_apply _

private theorem put_pair (k : ℝ) (x : V d × V d) : (pair d k).put () 0 x = x := by
  simp [RegSys.put, RegSys.rest, pair]

private theorem dom_pair (k : ℝ) {x : Point d} (hx : x.Valid) :
    (pair d k).JoinDom () 0 x :=
  ⟨hx, mem_univ _, fun _ h => (h rfl).elim⟩

private theorem Kjoin_pair (k e : ℝ) (x : Point d) :
    (pair d k).Kjoin () e 0 x = x.K k e := by
  rw [RegSys.Kjoin, put_pair]
  simp [RegSys.Hrest, pair]

private theorem pass_pair {e : ℝ} {g l : V d} (h : Elem k e g l) (s : ℝ) :
    (pair d k).Pass e
      ((pair d k).join () 0 (point k e g l 0))
      ((pair d k).join () 0 (point k e g l s)) (time k e l s) := by
  have hR : (pair d k).Valid := valid_pair h.k_pos
  have hd (s) := dom_pair k (h.valid_point s)
  let f := fun s => (pair d k).join () 0 (point k e g l s)
  have ho (s) : (f s).Ordinary ↔ 0 < rad k e l s := by
    rw [(hd s).ordinary_join_iff hR, h.radius_point]
  have hr (s) (hp : 0 < rad k e l s) :
      (f s).read none = (pos k e g l s, vel k e g l s) := by
    rw [(hd s).read_join hR (by rwa [h.radius_point]), put_pair, h.q_point, h.p_point]
  rw [show time k e l s = time k e l s - time k e l 0 by rw [time_zero, sub_zero]]
  refine RegSys.pass_of_reparam (f := f) ordConnected_univ ?_ ?_ ?_ ?_ ?_ ?_ (mem_univ 0)
    (mem_univ s)
  · exact fun u _ => (hasDerivAt_time k e l u).continuousAt.continuousWithinAt
  · exact (strictMono_time h.k_pos h.gamma_pos).injective.injOn
  · intro u _
    have ha : AnalyticAt ℝ (point k e g l) u :=
      analyticAt_point analyticAt_const analyticAt_const analyticAt_const analyticAt_const
        analyticAt_id h.k_pos h.gamma_pos
    exact (hR.analyticAt_join analyticAt_const ha (hd u)
      (.of_forall h.valid_point)).continuousAt.continuousWithinAt
  · intro u _
    rw [(hd u).good_join_iff hR, Kjoin_pair]
    exact h.K_point _
  · intro u _
    exact nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp
      ((eventually_rad_pos h.k_pos h.gamma_pos u).mono fun v hp => (ho v).mpr hp))
  · intro u _ hu
    have hp := (ho u).mp hu
    refine ⟨_, hp.ne', (hasDerivAt_time k e l u).hasDerivWithinAt, ?_⟩
    have hq : pos k e g l u ≠ 0 := norm_pos_iff.mp (by rwa [h.norm_pos])
    rw [hr u hp, vec_pair k hq]
    have hd' := (hasDerivAt_pos k e g l u).prodMk (h.hasDerivAt_vel hp)
    rw [← h.smul_vel] at hd'
    refine (hd'.congr_of_eventuallyEq (f₁ := fun u => (f u).read none) ?_).hasDerivWithinAt
    filter_upwards [(hasDerivAt_rad k e l u).continuousAt.eventually (lt_mem_nhds hp)]
    exact hr

end single

private theorem pull_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {k : ℝ} {f g : E → Point d} {e T : E → ℝ}
    (hk : 0 < k) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (he : DifferentiableAt ℝ e x) (hT : DifferentiableAt ℝ T x)
    (hv : ∀ᶠ x in 𝓝 x, (f x).Valid) (hw : ∀ᶠ x in 𝓝 x, (g x).Valid)
    (hp : ∀ᶠ x in 𝓝 x,
      (pair d k).Pass (e x) ((pair d k).join () 0 (f x)) ((pair d k).join () 0 (g x)) (T x)) :
    pull (Point.form d) (fderiv ℝ g x) =
      wedge1 (fderiv ℝ T x) (fderiv ℝ e x) + pull (Point.form d) (fderiv ℝ f x) := by
  have hR : (pair d k).Valid := valid_pair hk
  have h₁ := dom_pair k hv.self_of_nhds
  have h₂ := dom_pair k hw.self_of_nhds
  have hz : DifferentiableAt ℝ (fun _ => (0 : V d × V d)) x := differentiableAt_const _
  have h := hR.pull2_pass compat_pair (hR.differentiableAt_join hz hf h₁ hv)
    (hR.differentiableAt_join hz hg h₂ hw) he hT hp
  rw [hR.pull2_join compat_pair hz hf h₁ hv, hR.pull2_join compat_pair hz hg h₂ hw] at h
  ext v w
  replace h := congrArg (fun B : Bil E => B v w) h
  simp only [add_apply] at h ⊢
  vector [h]

/-! ## Pullback on the periapsis section -/

private theorem peri_point {k e : ℝ} {g l : V d} (h : Elem k e g l) :
    let P := point k e g l 0
    P = ((P.1.1, P.L⁻¹ • -l), (0, P.L • g)) := by
  dsimp only
  rw [h.L_point]
  simp only [point, pos_zero, dpos_zero, drad_zero, rad_zero]
  vector [mul_peri h.k_pos h.gamma_pos]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {k : ℝ} {e s : E → ℝ} {g l : E → V d}
variable (he : DifferentiableAt ℝ e x) (hg : DifferentiableAt ℝ g x)
    (hl : DifferentiableAt ℝ l x) (hs : DifferentiableAt ℝ s x)
    (hv : ∀ᶠ x in 𝓝 x, Elem k (e x) (g x) (l x))
include he hg hl hs hv

private theorem diff_point :
    DifferentiableAt ℝ (fun x => point k (e x) (g x) (l x) (s x)) x := by
  have h := hv.self_of_nhds
  have ha : AnalyticAt ℝ
      (fun p : ℝ × V d × V d × ℝ => point k p.1 p.2.1 p.2.2.1 p.2.2.2)
      (e x, g x, l x, s x) :=
    analyticAt_point analyticAt_const (by cd) (by cd) (by cd) (by cd) h.k_pos h.gamma_pos
  exact ha.differentiableAt.comp x (he.prodMk (hg.prodMk (hl.prodMk hs)))

omit hs in
private theorem pull_peri :
    pull (Point.form d) (fderiv ℝ (fun x => point k (e x) (g x) (l x) 0) x) =
      pull (canon (V d)) (fderiv ℝ (fun x => (g x, l x)) x) := by
  let P := fun y => point k (e y) (g y) (l y) 0
  let L := fun y => (P y).L
  have hd : DifferentiableAt ℝ P x := diff_point he hg hl (differentiableAt_const _) hv
  have hp : 0 < L x := (hv.self_of_nhds.valid_point 0).L_pos
  have hL : DifferentiableAt ℝ L x := by
    exact (Point.analyticAt_L (x := P x) analyticAt_id hp).differentiableAt.comp x hd
  have hP : P =ᶠ[𝓝 x] fun y => (((P y).1.1, (L y)⁻¹ • -l y), (0, L y • g y)) :=
    hv.mono fun _ hy => peri_point hy
  have ho : (fun y => ⟪g y, l y⟫) =ᶠ[𝓝 x] fun _ => 0 := hv.mono fun _ hy => hy.orth
  rw [hP.fderiv_eq]
  ext v w
  have hv' := AutoDiff.diffEq ℝ ho v
  have hw' := AutoDiff.diffEq ℝ ho w
  fd [hg, hl] at hv'
  fd [hg, hl] at hw'
  simp only [pull_apply]
  fd [hd, hL, hg, hl]
  · rw [Point.form_apply, canon_apply]
    vector [hp, hv', hw']
  · exact hp.ne'

/-! ## Canonical two-form -/

theorem pull_point :
    pull (Point.form d) (fderiv ℝ (fun x => point k (e x) (g x) (l x) (s x)) x) =
      wedge1 (fderiv ℝ (fun x => time k (e x) (l x) (s x)) x) (fderiv ℝ e x) +
      pull (canon (V d)) (fderiv ℝ (fun x => (g x, l x)) x) := by
  have h := hv.self_of_nhds
  have hT : DifferentiableAt ℝ (fun x => time k (e x) (l x) (s x)) x := by
    have ha : AnalyticAt ℝ (fun p : ℝ × V d × ℝ => time k p.1 p.2.1 p.2.2) (e x, l x, s x) :=
      analyticAt_time analyticAt_const (by cd) (by cd) (by cd) h.k_pos h.gamma_pos
    exact ha.differentiableAt.comp x (he.prodMk (hl.prodMk hs))
  rw [← pull_peri he hg hl hv]
  exact pull_pair h.k_pos (diff_point he hg hl (differentiableAt_const 0) hv)
    (diff_point he hg hl hs hv) he hT (hv.mono fun _ h => h.valid_point _)
    (hv.mono fun _ h => h.valid_point _) (hv.mono fun _ h => pass_pair h _)

theorem pull_pos_vel (hr : 0 < rad k (e x) (l x) (s x)) :
    pull (canon (V d)) (fderiv ℝ (fun x =>
        (pos k (e x) (g x) (l x) (s x), vel k (e x) (g x) (l x) (s x))) x) =
      wedge1 (fderiv ℝ (fun x => time k (e x) (l x) (s x)) x) (fderiv ℝ e x) +
      pull (canon (V d)) (fderiv ℝ (fun x => (g x, l x)) x) := by
  let P := fun y => point k (e y) (g y) (l y) (s y)
  have hp : (fun y => ((P y).q, (P y).p)) =ᶠ[𝓝 x]
      fun y => (pos k (e y) (g y) (l y) (s y), vel k (e y) (g y) (l y) (s y)) :=
    hv.mono fun _ h => Prod.ext (h.q_point _) (h.p_point _)
  rw [← pull_point he hg hl hs hv, ← hp.fderiv_eq]
  exact Point.pull_q_p (diff_point he hg hl hs hv) (hv.mono fun _ h => h.valid_point _)
    (by rwa [hv.self_of_nhds.radius_point])

end OAI.MathematicalPhysics.NewtonianGravity.Kepler
