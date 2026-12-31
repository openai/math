module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.PeelProfile

import OAI.MathematicalPhysics.NewtonianGravity.Two.Sector.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.Two.Watson.Laws
import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.PeelHam
import OAI.MathematicalPhysics.NewtonianGravity.Superpose
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

/-- The calculus and uniqueness laws for `QA`. -/
public theorem qaLaws : QALaws := Watson.laws

namespace Peel

open Filter Set Sector Sector.RealData
open scoped Topology Real OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

/-! ## Analyticity into loops -/

section

variable {E F : Type} [FastBox E] [FastBox F]
local notation "d" => (2 * π)

-- Retract C([0,d]) onto loops by correcting endpoint values.
private def closeUp (f : C(Icc 0 d, F)) (x : ℝ) : F :=
  let g (t) := f (projIcc 0 d Real.two_pi_pos.le t)
  g x + (x / d) • (g 0 - g d)

private def stitched (f : C(Icc 0 d, F)) : Loop F where
  toFun := AddCircle.liftIco d 0 (closeUp f)
  continuous_toFun := by
    apply AddCircle.liftIco_zero_continuous
    · simp [closeUp]
    · apply Continuous.continuousOn
      exact (f.continuous.comp continuous_projIcc).add
        ((continuous_id.div_const _).smul continuous_const)

private lemma eval_stitched (f : C(Icc 0 d, F)) {t : ℝ} (ht : t ∈ Ico 0 d) :
    stitched f t = closeUp f t :=
  AddCircle.liftIco_zero_coe_apply (f := closeUp f) ht

private def stitch : C(Icc 0 d, F) →L[ℝ] Loop F :=
  LinearMap.mkContinuous
    { toFun := stitched
      map_add' := by
        intro f g
        ext t
        obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico t
        simp only [ContinuousMap.add_apply, eval_stitched _ ht, closeUp]
        vector
      map_smul' := by
        intro c f
        ext t
        obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico t
        simp only [ContinuousMap.smul_apply, eval_stitched _ ht, closeUp, RingHom.id_apply]
        vector }
    3 (by
      intro f
      refine ((stitched f).norm_le (by positivity)).mpr (fun t => ?_)
      obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico t
      rw [eval_stitched _ ht]
      let g (x) := f (projIcc 0 d Real.two_pi_pos.le x)
      have h x : ‖g x‖ ≤ ‖f‖ := f.norm_coe_le_norm _
      change ‖g t + (t / d) • (g 0 - g d)‖ ≤ _
      est [ht.1, ht.2, Real.two_pi_pos, h t, h 0, h d])

private lemma eval_stitch (f : C(Icc 0 d, F)) {t : ℝ} (ht : t ∈ Ico 0 d) :
    stitch f t = closeUp f t :=
  eval_stitched f ht

attribute [local irreducible] stitch

/-- Analytic and periodic implies analytic into the loop space. -/
private lemma intoLoops {g : E × ℝ → F}
    (ha : ∀ t, AnalyticAt ℝ g (0, t))
    (hp : ∀ᶠ x in 𝓝 0, Function.Periodic (fun t => g (x, t)) d) :
    ∃ H : E → Loop F, AnalyticAt ℝ H 0 ∧
      ∀ᶠ x in 𝓝 0, ∀ t : ℝ, H x t = g (x, t) := by
  let u : C(Icc 0 d, ℝ) := ⟨_, continuous_subtype_val⟩
  obtain ⟨j, hj, h⟩ := Superpose.exists_param (n := ⊤) (u := u)
    (fun t => (ha (u t)).contDiffAt)
  refine ⟨stitch ∘ j, (stitch.analyticAt _).comp hj.analyticAt, ?_⟩
  filter_upwards [hp, h] with x hper hx t
  obtain ⟨s, hs, he⟩ := AddCircle.eq_coe_Ico (t : Phase)
  have h1 (t) (ht : t ∈ Icc 0 d) : j x (projIcc 0 d Real.two_pi_pos.le t) = g (x, t) := by
    rw [projIcc_of_mem _ ht]
    exact hx ⟨_, ht⟩
  have hp0 : g (x, d) = g (x, 0) := by simpa using hper 0
  change stitch (j x) t = _
  rw [← he, eval_stitch _ hs, closeUp]
  dsimp only
  rw [h1 s (Ico_subset_Icc_self hs), h1 0 ⟨le_rfl, Real.two_pi_pos.le⟩,
    h1 d ⟨Real.two_pi_pos.le, le_rfl⟩, hp0, sub_self, smul_zero, add_zero]
  exact (hper.lift_coe s).symm.trans ((congrArg hper.lift he).trans (hper.lift_coe t))

end

namespace Frame

private abbrev Base (M : Type) := ℝ × M × ℝ
private abbrev VecZ (Z : Type) := Vec (ℝ × Z)
private abbrev Input (M Z : Type) := Par (M × ℝ) × VecZ Z

variable {M Z : Type} [FastBox M] [FastBox Z] (P : Problem M Z)
  {R : Point M Z → ℝ}

/-- Drop clock pair and put action first. -/
private def scan : Ext Z →L[ℝ] VecZ Z where
  toFun x := (x.1.1.2, x.1.1.1, x.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.fst.snd.prodMk (continuous_fst.fst.fst.prodMk continuous_fst.snd)

private def spin (a : ℝ) : VecZ Z := (0, a, 0)

/-! ## Field after finite averaging -/

attribute [local irreducible] Problem.field

private def singular (x : Point M Z) :=
  -P.κ x.m * P.freq x.m x.L / P.D x ^ 2

/-- Effect of finite averaging: except for singular phase rate, a regular
part independent of phase and with no action component, plus a
regular multiple of D^9. -/
private structure Split (R : Point M Z → ℝ) (v : Point M Z → ℝ × Z)
    (w : Point M Z → VecZ Z) (x : Point M Z) : Prop where
  analytic_v : AnalyticAt ℝ v x
  analytic_w : AnalyticAt ℝ w x
  autonomous a b : v (x.add a b) = v x
  deck n b : w (x.deck n b) = w x
  periodic : P.full R (x.add (2 * π) 0) = P.full R x
  diff : P.D x ≠ 0 → DifferentiableAt ℝ (P.full R) x
  eq : P.D x ≠ 0 →
    scan (P.field (P.full R) x) =
      spin (singular P x) + (0, v x) + P.D x ^ 9 • w x

private lemma field_shift {H : Point M Z → ℝ} {ι : Type} {a : ι → ℝ}
    (ha : ∀ᶠ x in P.near, AnalyticAt ℝ H x)
    (hp : ∀ᶠ x in P.near, ∀ i b, H (x.add (a i) b) = H x) :
    ∀ᶠ x in P.near, ∀ i b, P.field H (x.add (a i) b) = P.field H x := by
  filter_upwards [ha, P.add_near ha, P.locally_near hp] with x h h' e i b
  exact P.field_shift _ _ h.differentiableAt (h' _ _).differentiableAt
    (e.mono (fun _ hy => hy i b))

private lemma field_analytic {H : Point M Z → ℝ} {x} (h : AnalyticAt ℝ H x) :
    AnalyticAt ℝ (P.field H) x :=
  (P.contDiffAt_field h.contDiffAt le_top).analyticAt

private lemma field_tail {D S : Point M Z → ℝ} {x}
    (hd : DifferentiableAt ℝ D x) (hs : DifferentiableAt ℝ S x) :
    P.field (fun y => D y ^ 10 * S y) x =
      D x ^ 9 • (D x • P.field S x + (10 * S x) • P.field D x) := by
  have ht : DifferentiableAt ℝ (fun y => D y ^ 10 * S y) x := (hd.pow 10).mul hs
  rw [P.field_eq_clm ht, P.field_eq_clm hs, P.field_eq_clm hd]
  rw [← map_smul, ← map_smul, ← map_add, ← map_smul]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  unfold df
  simp only [smul_apply, add_apply]
  fd lhs [hd, hs]
  vector

private lemma split (h : Averaged P 10 R) :
    ∃ v w, ∀ᶠ x in P.near, Split P R v w x := by
  obtain ⟨Q, S, hQ, hS, auton, hR⟩ := h
  have full_auton : ∀ᶠ x in P.near, ∀ a b, Q (x.add a b) = Q x := by
    filter_upwards [auton, P.add_near hQ.periodic] with x hv hp a b
    have e := hp a 0 0 b
    rw [Point.add_add, Int.cast_zero, mul_zero, add_zero, zero_add, hv] at e
    exact e
  have ad : ∀ᶠ x in P.near, AnalyticAt ℝ P.D x :=
    P.eventually_nice.mono (fun _ hx => hx.cd_D.analyticAt)
  have iid : ∀ᶠ x : Point M Z in P.near, ∀ a b, P.D (x.add a b) = P.D x :=
    Eventually.of_forall P.D_add
  refine ⟨fun x => (scan (P.field Q x)).2, fun x =>
    scan (P.D x • P.field S x + (10 * S x) • P.field P.D x), ?_⟩
  filter_upwards [P.eventually_nice, hQ.analytic, hS.analytic, auton, hS.periodic,
    field_shift P (a := id) hQ.analytic full_auton, field_shift P hS.analytic hS.periodic,
    field_shift P (a := id) ad iid, P.locally_near hR, P.add_near hR]
    with x nice aq as' aut per iq is' id' eq grid
  have adx := nice.cd_D.analyticAt
  let T (y) := P.D y ^ 10 * S y
  have dt : DifferentiableAt ℝ T x :=
    (adx.differentiableAt.pow _).mul as'.differentiableAt
  have he : R =ᶠ[𝓝 x] Q + T := eq
  have dr : DifferentiableAt ℝ R x :=
    (aq.differentiableAt.add dt).congr_of_eventuallyEq he
  have dp (hd) := (nice.cd_pole hd).analyticAt.differentiableAt
  dsimp only [id] at iq id'
  constructor
  · cd [field_analytic P aq]
  · cd [adx, as', field_analytic P as', field_analytic P adx]
  · intro a b
    rw [iq]
  · intro n b
    rw [Point.deck, Pole.D_add, is', per, id']
  · have ps : S (x.add (2 * π) 0) = S x := by simpa using per 1 0
    unfold Problem.full
    rw [Pi.add_apply, Pi.add_apply, grid, Pole.D_add, ps, aut, ← eq.self_of_nhds]
    rfl
  · exact fun hd => (dp hd).add dr
  · intro hd
    have e : scan (P.field Q x) = (0, (scan (P.field Q x)).2) :=
      Prod.ext (P.field_L_zero aq.differentiableAt aut) rfl
    rw [Problem.full, P.field_add (dp hd) dr, P.field_pole nice.L_pos.ne' hd, P.field_congr he,
      P.field_add aq.differentiableAt dt, field_tail P adx.differentiableAt as'.differentiableAt,
      map_add, map_add, map_smul, ← add_assoc, ← e]
    rfl

/-! ## Coordinates

`Base` holds speed and changes in parameters and clock momentum
(minus energy).
`ℓ` is the limiting action; `K` the limiting frequency times κ.
`gap` is D at the limiting action.
We move the phase origin at pole rate there, and zoom into
action values within `gap`-to-the-fourth of `ℓ`.
-/

private def mass (x : Base M) := x.2.1 + P.m₀
private def minusEnergy (x : Base M) := x.2.2 + P.h₀
private def ℓ (x : Base M) := P.action (mass P x) (minusEnergy P x) x.1
private def K (x : Base M) := P.κ (mass P x) * P.freq (mass P x) (ℓ P x)
private def rate (u : Par (M × ℝ)) := -K P u.1 / gap u ^ 2

private def L (z : Input M Z) := ℓ P z.1.1 + gap z.1 ^ 4 * z.2.1

/-- `t` is the phase origin, `τ` the clock value. -/
private def chart (z : Input M Z) (t τ : ℝ) : Point M Z :=
  ((mass P z.1.1, z.1.2), ((z.2.2.1 + t, L P z), z.2.2.2), τ, minusEnergy P z.1.1)

private lemma shift (z) (t τ a b) :
    chart P z (t+a) (τ+b) = (chart P z t τ).add a b :=
  Point.ext rfl rfl (add_assoc _ _ _).symm rfl rfl rfl rfl

private lemma shift_zero (z) (t τ) :
    chart P z t τ = (chart P z 0 0).add t τ := by rw [← shift, zero_add, zero_add]

private lemma m0 : mass P 0 = P.m₀ := zero_add _
private lemma h0 : minusEnergy P 0 = P.h₀ := zero_add _
private lemma ℓ0 : ℓ P 0 = P.L₀ := by rw [ℓ, m0, h0]; rfl
private lemma L0 : L P 0 = P.L₀ := by simp [L, ℓ0]

private lemma K_pos : 0 < K P 0 := by
  rw [K, m0, ℓ0]
  exact mul_pos P.κ_pos (P.freq_pos P.k_pos P.L₀_pos)

private lemma aℓ : AnalyticAt ℝ (ℓ P) 0 := by
  apply ContDiffAt.analyticAt
  refine P.contDiffAt_action ?_ ?_ ?_ ?_ ?_
  · unfold mass
    cd
  · unfold minusEnergy
    cd
  · cd
  · rw [m0]
    exact P.k_analytic.contDiffAt
  · rw [h0]
    exact P.h_pos

private lemma ag (u : Par (M × ℝ)) : AnalyticAt ℝ gap u := by
  unfold gap
  cd

private lemma am : AnalyticAt ℝ (mass P) 0 := by unfold mass; cd

private lemma aK : AnalyticAt ℝ (K P) 0 := by
  unfold K Pole.freq
  cd [P.κ_analytic, P.k_analytic, am P, aℓ P]
  · exact m0 P
  · rw [ℓ0]
    exact pow_ne_zero _ P.L₀_pos.ne'

private lemma aL : AnalyticAt ℝ (L P) 0 := by
  unfold L
  cd [aℓ P, @ag]
  rfl

private lemma achart (t) : AnalyticAt ℝ
    (fun z : Input M Z × ℝ => chart P z.1 z.2 0) (0,t) := by
  unfold chart mass minusEnergy
  cd [aL P]

private lemma near_chart {Q : Point M Z → Prop} (h : ∀ᶠ x in P.near, Q x) :
    ∀ᶠ z in 𝓝 0, ∀ t τ, Q (chart P z t τ) := by
  have ht : Tendsto (fun z => chart P z 0 0) (𝓝 0) P.near :=
    ((achart P 0).continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)).mono_right
      (P.nhds_le_near _ (m0 P) rfl (L0 P) rfl (h0 P))
  filter_upwards [ht.eventually (P.add_near h)] with z hz t τ
  rw [shift_zero]
  exact hz t τ

/-! ### Clearing the pole -/

private lemma secants (m : M) (l s d y : ℝ) (hl : 0 < l) (hs : 0 < s)
    (e : s = l + d^4 * y) :
    P.e m s = P.e m l + d^4 * (P.k m^2 * y * (l+s) / (2 * (l*s)^2)) ∧
    P.freq m s = P.freq m l +
      d^4 * (-(P.k m^2) * y * (l^2 + l*s + s^2) / (l*s)^3) := by
  unfold Pole.e Pole.freq
  constructor <;> vector [hl, hs, e]

private lemma slope_data :
    ∃ E F : Input M Z → ℝ, AnalyticAt ℝ E 0 ∧ AnalyticAt ℝ F 0 ∧
      ∀ᶠ z in 𝓝 0, ∀ t τ,
        P.D (chart P z t τ) = gap z.1 + gap z.1 ^ 4 * E z ∧
        P.κ (mass P z.1.1) * P.freq (mass P z.1.1) (L P z)
          = K P z.1.1 + gap z.1 ^ 4 * F z := by
  let l (z : Input M Z) := ℓ P z.1.1
  let k (z : Input M Z) := P.k (mass P z.1.1)
  have al : AnalyticAt ℝ l 0 := by
    unfold l
    cd [aℓ P]
    rfl
  have ak : AnalyticAt ℝ k 0 := by
    unfold k
    cd [am P, P.k_analytic]
    · rfl
    · exact m0 P
  have h : l 0 * L P 0 ≠ 0 := by
    rw [show l 0 = P.L₀ from ℓ0 P, L0]
    exact mul_ne_zero P.L₀_pos.ne' P.L₀_pos.ne'
  refine ⟨fun z => k z ^ 2 * z.2.1 * (l z + L P z) / (2 * (l z * L P z)^2),
    fun z => P.κ (mass P z.1.1) *
      (-(k z ^ 2) * z.2.1 * (l z ^ 2 + l z * L P z + L P z ^ 2) / (l z * L P z)^3),
    ?_, ?_, ?_⟩
  · cd [al, ak, aL P]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ h)
  · cd [al, ak, aL P, P.κ_analytic, am P]
    · rfl
    · exact m0 P
    · exact pow_ne_zero _ h
  filter_upwards [near_chart P P.eventually_nice] with z hz t τ
  have hk : 0 < P.k (mass P z.1.1) := (hz t τ).k_pos
  have hh : 0 < minusEnergy P z.1.1 := (hz t τ).h_pos
  obtain ⟨he, hf⟩ := secants P (mass P z.1.1) (ℓ P z.1.1) (L P z) (gap z.1) z.2.1
    (P.action_pos hk hh) (hz t τ).L_pos rfl
  have el : P.e (mass P z.1.1) (ℓ P z.1.1) = -(z.1.1.1^2 + 2*minusEnergy P z.1.1) / 2 :=
    P.e_action hk hh
  unfold l k
  constructor
  · change z.1.2^2 / 2 + (P.e (mass P z.1.1) (L P z) + minusEnergy P z.1.1) = _
    rw [he, el]
    vector [show gap z.1 = (z.1.2^2 - z.1.1.1^2) / 2 from rfl]
  · rw [hf, K]
    vector

-- D/gap and the difference in pole phase rates extend analytically.
private lemma clear_pole :
    ∃ r δ : Input M Z → ℝ, AnalyticAt ℝ r 0 ∧ AnalyticAt ℝ δ 0 ∧
      ∀ᶠ z in 𝓝 0, gap z.1 ≠ 0 → ∀ t τ,
        P.D (chart P z t τ) ≠ 0 ∧ P.D (chart P z t τ) = gap z.1 * r z ∧
        singular P (chart P z t τ) = rate P z.1 + δ z := by
  obtain ⟨E, F, aE, aF, h⟩ := slope_data P
  let r (z : Input M Z) : ℝ := 1 + gap z.1 ^ 3 * E z
  have ar : AnalyticAt ℝ r 0 := by unfold r; cd [@ag, aE]
  have hr : r 0 ≠ 0 := by simp [r, gap]
  refine ⟨r, fun z =>
    (K P z.1.1 * gap z.1 * E z * (r z + 1) - gap z.1 ^ 2 * F z) / r z ^ 2, ar, ?_, ?_⟩
  · cd [ar, aE, aF, @ag, aK P]
    · rfl
    · exact pow_ne_zero _ hr
  filter_upwards [h, ar.continuousAt.eventually_ne hr] with z hz hr hg t τ
  obtain ⟨hd, hf⟩ := hz t τ
  have eq : P.D (chart P z t τ) = gap z.1 * r z := by rw [hd]; unfold r; vector
  rw [singular, eq]
  refine ⟨mul_ne_zero hg hr, rfl, ?_⟩
  change -P.κ (mass P z.1.1) * P.freq (mass P z.1.1) (L P z) / _ = _
  rw [neg_mul, hf, rate]
  vector [hg, hr, show r z = 1 + gap z.1 ^ 3 * E z from rfl]

/-! ## Constructing the real system -/

private abbrev Sys (M Z : Type) [FastBox M] [FastBox Z] := System (M × ℝ) (ℝ × Z)

private def embed : VecZ Z →L[ℝ] Ext Z where
  toFun x := (((x.2.1, x.1), x.2.2), 0)
  map_add' _ _ := Prod.ext rfl (zero_add _).symm
  map_smul' _ _ := Prod.ext rfl (smul_zero _).symm
  cont := ((continuous_snd.fst.prodMk continuous_fst).prodMk continuous_snd.snd).prodMk
    continuous_const

/-- Identification of the field in moving frame with the
real system field (and some Hamiltonian conditions). -/
private structure MatchAt (R : Point M Z → ℝ) (S : Sys M Z)
    (u : Par (M × ℝ)) (y : VecZ Z) (t τ : ℝ) : Prop where
  periodic : P.full R ((chart P (u, y) t τ).add (2 * π) 0) = P.full R (chart P (u, y) t τ)
  diff : DifferentiableAt ℝ (P.full R) (chart P (u, y) t τ)
  eq : scan (P.field (P.full R) (chart P (u, y) t τ)) =
    S.field u y t + spin (rate P u)

private structure Matches (R : Point M Z → ℝ) (S : Sys M Z) : Prop where
  form x y : S.ω x y = P.Ω (embed x) (embed y)
  speed x : S.k x = (K P x)⁻¹
  here : ∀ᶠ z : Input M Z in 𝓝 0, gap z.1 ≠ 0 → ∀ t τ, MatchAt P R S z.1 z.2 t τ

private def resize (d r : ℝ) (x : VecZ Z) : VecZ Z :=
  r^9 • (d * x.1, d^5 • x.2)

omit [FastBox M] in
private lemma resize_field (u : Par (M × ℝ)) (a δ r : ℝ) (v : ℝ × Z) (x : VecZ Z) :
    spin (a + δ) + (0, v) + (gap u * r)^9 • x =
      unpack u ((0, v + (δ, 0)) + gap u ^ 4 • resize (gap u) r x) + spin a := by
  unfold unpack spin resize
  vector

private lemma exists_system (h : Averaged P 10 R) : ∃ S, Matches P R S := by
  obtain ⟨v, w, hv⟩ := split P h
  obtain ⟨r, δ, ar, ad, hr⟩ := clear_pole P
  have hsplit := near_chart P hv
  let g (p : Input M Z × ℝ) := resize (gap p.1.1) (r p.1) (w (chart P p.1 p.2 0))
  have ag' (t) : AnalyticAt ℝ g (0, t) := by
    have ac := (hsplit.self_of_nhds t 0).analytic_w
    unfold g resize
    cd [ar, @ag, ac, achart P t]
  have pg : ∀ᶠ z in 𝓝 0, Function.Periodic (fun t => g (z, t)) (2 * π) := by
    filter_upwards [hsplit] with z hz t
    have e := (hz t 0).deck 1 0
    rw [Point.deck, Int.cast_one, mul_one, ← shift, add_zero] at e
    exact congrArg (resize (gap z.1) (r z)) e
  obtain ⟨H, aH, hH⟩ := intoLoops ag' pg
  let S : Sys M Z := {
    k := fun x => (K P x)⁻¹
    f := fun z => v (chart P z 0 0) + (δ z, 0)
    H := H
    ω := P.Ω.bilinearComp embed embed
    pos := inv_pos.mpr (K_pos P)
    analytic_k := (aK P).inv (K_pos P).ne'
    analytic_f := by
      cd [ad, (hsplit.self_of_nhds 0 0).analytic_v, achart P 0]
    analytic_H := aH
    skew := fun x y => P.isSymp.skew (embed x) (embed y) }
  refine ⟨S, fun _ _ => rfl, fun _ => rfl, ?_⟩
  filter_upwards [hsplit, hr, hH] with z hz hr' hj hd t τ
  obtain ⟨hd', e, e'⟩ := hr' hd t τ
  refine ⟨(hz t τ).periodic, (hz t τ).diff hd', ?_⟩
  have ef : S.f z = v (chart P z t τ) + (δ z, 0) := by
    rw [shift_zero, (hz 0 0).autonomous]
  have ew := (hz t 0).deck 0 τ
  rw [Point.deck, Int.cast_zero, mul_zero, ← shift, add_zero, zero_add] at ew
  have ej : S.H z t = resize (gap z.1) (r z) (w (chart P z t τ)) := by
    rw [ew]
    exact hj t
  rw [(hz t τ).eq hd', e, e', System.field, System.G, ef, ej]
  exact resize_field ..

/-! ## Loop exactness -/

variable {S : Sys M Z}

private lemma project (p : Ext Z) (x : VecZ Z) :
    P.Ω p (embed x) = P.Ω (embed (scan p)) (embed x) := by
  rw [P.Ω_apply, P.Ω_apply]
  simp [embed, scan]

private lemma pair_change (v z : VecZ Z) (p : Ext Z) (a)
    (hp : scan p = v + spin a) :
    P.Ω p (embed (z + spin 1)) - a * z.1 = P.Ω (embed v) (embed z) - v.1 := by
  rw [project, hp, P.Ω_apply, P.Ω_apply]
  simp [embed, spin]
  vector

private lemma loop_steps {Y : ℝ → VecZ Z} {t : ℝ} {v} (h : HasDerivAt Y v t)
    (u : Par (M × ℝ)) :
    HasDerivAt (fun s => chart P (u, Y s) s 0)
      (0, embed (unpack u v + spin 1)) t ∧
    HasDerivAt (fun s => (unpack u (Y s)).1) (unpack u v).1 t := by
  constructor
  · unfold chart L
    cd [h]
    simp [embed, unpack, spin]
  · change HasDerivAt (fun s => gap u ^ 4 * (Y s).1) _ _
    cd [h]
    simp [unpack]

variable {P}

-- Potential: Hamiltonian minus phase rate × action offset,
-- evaluated on the loop at fixed parameters and clock.
private lemma Matches.isExact (h : Matches P R S) : S.IsExact := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp h.here
  filter_upwards [Metric.ball_mem_nhds 0 hr] with ⟨u, Y, T⟩ hz hd turn
  have m (t : ℝ) : MatchAt P R S u (Y t) t 0 := by
    refine hb (a := (u, Y t)) ?_ hd t 0
    have hz' := mem_ball_zero_iff.mp hz
    rw [Prod.norm_def, Prod.norm_def (Y, T), max_lt_iff, max_lt_iff] at hz'
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt hz'.1 ((Y.norm_coe_le_norm _).trans_lt hz'.2.1)
  refine ⟨fun t => P.full R (chart P (u, Y t) t 0) - rate P u * (unpack u (Y t)).1, ?_, ?_⟩
  · dsimp only
    rw [AddCircle.coe_period, ← AddCircle.coe_zero, shift_zero, (m 0).periodic]
  · intro t
    obtain ⟨dx, dz⟩ := loop_steps P (turn t) u
    have d := ((m t).diff.hasFDerivAt.comp_hasDerivAt t dx).sub (dz.const_mul (rate P u))
    rw [← P.Ω_field (m t).diff, pair_change P _ _ _ _ (m t).eq, ← h.form] at d
    exact d

/-! ## Escaping trajectories -/

private def offset (P : Problem M Z) (a : EndAux M Z) : M × ℝ :=
  (a.1.1 - P.m₀, a.1.2 - P.h₀)

private def observe (P : Problem M Z) (c ψ : ℝ) (z : Base M × VecZ Z) :=
  (chart P ((z.1, c), z.2) ψ 0).2.1

/-- An `Escaping` trajectory gives a real-system `End`.
Move the phase reference from `u c` to `ψ` by a constant. -/
private lemma Matches.transfer (h : Matches P R S) {δ c w : ℝ}
    {a : EndAux M Z} {f : ℝ → Point M Z} {u : ℝ → ℝ} (ψ : ℝ)
    (hes : Escaping P R c w a f u)
    (hw : 0 ≤ w) (hc : w < c) (hzero : P.D (P.endPoint w w a) = 0)
    (hm : ∀ p ∈ Ioc w c, ∀ y : VecZ Z, ‖y‖ ≤ δ → gap ((w, offset P a), p) ≠ 0 →
      ∀ t τ, MatchAt P R S ((w, offset P a), p) y t τ) :
    ∃ y : ℝ → VecZ Z,
      S.End δ c ψ (w, offset P a) (a.2.1 - (ψ - u c), a.2.2) y ∧
      observe P c ψ ((w, offset P a), y c) = (f c).2.1 := by
  let x := (w, offset P a)
  let b := P.endPoint w w a
  have xm : mass P x = b.m := sub_add_cancel _ _
  have xh : minusEnergy P x = b.h := sub_add_cancel _ _
  have xL : ℓ P x = b.L := by rw [ℓ, xm, xh]; rfl
  have eg p : P.D (b.atP p) = gap (x, p) := by
    change w^2 / 2 + P.gap b = 0 at hzero
    change p^2 / 2 + P.gap b = (p^2 - w^2) / 2
    vector [hzero]
  have hg p (hp : p ∈ Ioc w c) : gap (x, p) ≠ 0 := by
    change (p^2 - w^2) / 2 ≠ 0
    est [hw, hp.1]
  obtain ⟨traj, zlim, θlim, Llim⟩ := hes
  let φ p := u p + (ψ - u c)
  have φc : φ c = ψ := add_sub_cancel _ _
  have dφ p (hp : p ∈ Ioc w c) : HasDerivAt φ (rate P (x, p)) p := by
    rw [rate, K]
    dsimp only
    rw [xm, xL, ← neg_mul, ← eg]
    exact (traj p hp).2.2.2.add_const _
  let y (p) := (((f p).L - b.L)/gap (x, p)^4, (f p).θ - φ p, (f p).z)
  have yL p (hp : p ∈ Ioc w c) : gap (x, p)^4 * (y p).1 = (f p).L - b.L :=
    mul_div_cancel₀ _ (pow_ne_zero _ (hg p hp))
  have e p (hp : p ∈ Ioc w c) :
      chart P ((x, p), y p) (φ p) (f p).t = f p := by
    refine Prod.ext ?_ (Prod.ext (Prod.ext (Prod.ext (sub_add_cancel _ _) ?_) rfl)
      (Prod.ext rfl (xh.trans (traj p hp).2.1.symm)))
    · rw [(traj p hp).1]
      exact Prod.ext xm rfl
    · change ℓ P x + gap (x, p)^4 * (y p).1 = (f p).L
      rw [xL, yL p hp]
      vector
  have obs := e c ⟨hc, le_rfl⟩
  rw [φc] at obs
  refine ⟨y, ⟨?_, ?_, φ, φc, ?_, ?_⟩, congrArg (fun z => z.2.1) obs⟩
  · intro p hp
    have cf := (traj p hp).2.2.1.continuousAt.fst
    have cg : ContinuousAt (fun q => gap (x, q)) p :=
      (ag _).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    exact (((cf.fst.snd.sub continuousAt_const).div (cg.pow 4) (pow_ne_zero _ (hg p hp))).prodMk
      ((cf.fst.fst.sub (dφ p hp).continuousAt).prodMk cf.snd)).continuousWithinAt
  · have tl := Llim.prodMk_nhds ((θlim.sub_const (ψ - u c)).prodMk_nhds zlim)
    refine tl.congr' (Eventually.of_forall (fun p => ?_))
    exact Prod.ext (by dsimp only [y]; rw [← eg])
      (Prod.ext (sub_sub _ _ _) rfl)
  · intro p hp
    have er : (S.v x p)⁻¹ = rate P (x, p) := by
      rw [System.v, h.speed, rate]
      dsimp only
      vector
    exact er.symm ▸ (dφ p hp).hasDerivWithinAt
  · intro p hp hs
    have d := scan.hasFDerivAt.comp_hasDerivAt p (traj p hp).2.2.1
    have dr : HasDerivAt (fun q => (b.L, φ q, (0 : Z))) (spin (rate P (x, p))) p := by
      cd [dφ p hp]
      simp [spin]
    have eq := (hm p hp (y p) hs (hg p hp) (φ p) (f p).t).eq
    rw [e p hp] at eq
    rw [eq] at d
    have dz := d.sub dr
    rw [add_sub_cancel_right] at dz
    refine dz.hasDerivWithinAt.congr_of_mem (fun q hq => ?_) hp
    exact Prod.ext (yL q hq) (Prod.ext rfl (sub_zero _).symm)

-- At the parameter center use the natural phase reference;
-- keep this fixed while varying parameters.
private lemma conclusion [QALaws] (ha : Averaged P 10 R) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (φ : ℝ)
      (f : ℝ × EndAux M Z → ℝ → Point M Z) (u : ℝ × EndAux M Z → ℝ → ℝ),
      AnalyticAt ℝ (fun t => u t c) (0, P.endBase φ) →
      (∀ᶠ t in qaNhds (P.endBase φ), Escaping P R c t.1 t.2 (f t) (u t)) →
      QA 3 (fun t => (f t c).2.1) (P.endBase φ) := by
  obtain ⟨S, h⟩ := exists_system P ha
  obtain ⟨δ, hd, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h.here
  filter_upwards [S.predict h.isExact hd, Ioc_mem_nhdsGT hd] with c pred hc φ f u hu hf
  let a := P.endBase φ
  let ψ := φ + u (0, a) c
  let B (t : ℝ × EndAux M Z) := (offset P t.2, t.2.2.1 - (ψ - u t c), t.2.2.2)
  let X (t : ℝ × EndAux M Z) := (t.1, offset P t.2)
  have b0 : B (0, a) = 0 := by simp [B, ψ, a, offset, Problem.endBase]
  have x0 : X (0, a) = 0 := Prod.ext rfl (congrArg Prod.fst b0)
  have ax : AnalyticAt ℝ X (0, a) := by unfold X offset; cd
  have ab : AnalyticAt ℝ B (0, a) := by unfold B offset; cd [hu]
  obtain ⟨g, q, matchEnd⟩ := pred ψ
  have qv : QA 3 (fun t => (X t, g (t.1, B t))) a :=
    (QA.of_analyticAt (by decide) ax).prodMk
      (QA.comp (g := g) (by rw [b0]; exact q) (QA.of_analyticAt (by decide) ab))
  refine (qv.analytic_comp (g := observe P c ψ) ?_).congr ?_
  · unfold observe
    dsimp only [chart, L]
    cd [aℓ P, @ag]
    exact x0
  have tb : Tendsto (fun t => (t.1, B t)) (qaNhds a) (qaNhds 0) := by
    rw [← b0]
    exact (continuousAt_fst.prodMk ab.continuousAt).continuousWithinAt.tendsto_nhdsWithin
      (fun _ h => h)
  have tx : Tendsto X (qaNhds a) (𝓝 0) :=
    x0 ▸ ax.continuousAt.continuousWithinAt.tendsto
  filter_upwards [tb.eventually matchEnd, tx.eventually (Metric.closedBall_mem_nhds 0 hd), hf,
    self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt.eventually (gt_mem_nhds hc.1)),
    mem_nhdsWithin_of_mem_nhds (P.eventually_D_endPoint φ)] with t mt ht he hw hc' hz
  obtain ⟨y, hy, e⟩ := h.transfer (δ := δ) ψ he hw hc' hz (by
    intro p hp v hv
    refine hr (a := ((X t, p), v)) ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    exact max_le (max_le (mem_closedBall_zero_iff.mp ht)
      (by change ‖p‖ ≤ δ; est [show 0 ≤ t.1 from hw, hp.1, hp.2, hc.2])) hv)
  rw [mt y hy]
  exact e

end Frame

end Peel

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

/-- Sectorial quasianalyticity for the escaping `Peel` cut. -/
public theorem qaEndSpec : Peel.QAEndSpec := by
  have := qaLaws
  intro M Z _ _ _ _ _ _ P R h
  let : FastBox M := {}
  let : FastBox Z := {}
  exact Peel.Frame.conclusion h

end OAI.MathematicalPhysics.NewtonianGravity.Two
