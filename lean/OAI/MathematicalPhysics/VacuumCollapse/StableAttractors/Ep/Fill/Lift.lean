module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.DeepDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineBandTaylor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cavity.Finish
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Nominal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillWedgeDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI

-- end internal

/-!
# Template and supported lift inputs (EFill.1–3)

`deep`: the regular template is suitable for continued use in the deeper
part of the wedge where the clipped field need not satisfy high-order bounds.
This supplies the geometry for EBad.2.

`lift`: extension of the local wave solves across the cavity, with an
incidental cost and respecting past vanishing. Used in interior inversions
(nominal and rough). Here we operate at the level of a single local wave
equation with prescribed forcing.

Implementation: for each job, specialise the propagation on our
regular template. Transport the coefficients to the job on the actual metric,
using agreement in the cavity. See end for API.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

set_option autoImplicit false

open Fourth

-- begin internal

namespace Cavity
open scoped Dominance Price

open Set Filter Topology Cyl ER
open scoped Accelerate

lemma conclude_lift {P : [Epoch] → Prop}
    (h : ∀ [Epoch] [Ladder] [Given], Climate → P) : Usually P :=
  ((conclude h).and climate).mono fun hx => hx.1 hx.2

variable [Epoch] [Ladder] [Given]
  (j : I.Job) {r : ℋ ℝ}

private abbrev wave [Cur] (f : TenF) := j.shape.wave bg f

/-! ## Transfer between settings

`Climate.aux_i` makes the identification of the installed auxiliary
field. Both settings have feedback forces zeroed. Thus the job
uses locally the same coefficients as our regular expressions.
-/

variable (h : Climate)
include h

lemma wave_germs (g : ℋ TenF) :
    Ev (∀ z ∈ D₆, Bad.wave j g =ᶠ[𝓝 z] wave j g) := by
  evt [h.aux_i, freeze_eq, lv60.props] with ha he hp
  intro z hz
  rw [he] at ha
  have hr : rad z < 1 := (tube_mem.mp (hp.small hz)).trans_lt (by norm_num)
  have eq : Region.interior.aux =ᶠ[𝓝 z] bg.a :=
    (continuous_rad.continuousAt.eventually (gt_mem_nhds hr)).mono
      fun x hx => ha (tube_mem.mpr (le_of_lt hx))
  have hd : Region.interior.frozen.data =ᶠ[𝓝 z] bg.data :=
    Frozen.data_congr eq .rfl .rfl
  filter_upwards [input_germ (g := g) .rfl hd] with x hx
  cases j with
  | nominal | red => exact congrArg Inp.eCoeff hx
  | c => exact congrArg Inp.cCoeff hx

lemma wave_null (g : ℋ TenF) : V₆.Null (Bad.wave j g - wave j g) :=
  null_germs fun _ hz => ((wave_germs j h g).and hz).mono fun p => p.1 _ p.2

lemma wave_actual :
    V₆.Band reserve (2*p) fee (Bad.wave j gStar) := by
  refine View.Band.of_null ?_ (wave_null j h _).symm
  cases j with
  | nominal | red => exact star_profile.expr Budget.red
  | c => exact star_profile.expr Budget.cons

lemma wave_template :
    V₆.Band through (2*p) 0 (Bad.wave j template) := by
  refine View.Band.of_null ?_ (wave_null j h _).symm
  cases j with
  | nominal | red => exact top_profile₆.expr pay_eCoeff
  | c => exact top_profile₆.expr pay_cCoeff

lemma wave_agree {D : ℋ Zone} (hd : Overlap D) :
    (V D).Null (Bad.wave j gStar - wave j template) := by
  refine ((wave_null j h _).restrict hd.sub).trans ?_
  cases j with
  | nominal | red => exact hd.expr pay_eCoeff
  | c => exact hd.expr pay_cCoeff

lemma wave_smooth : Ev (COn ⊤ (Bad.wave j gStar) D₆) := by
  evt [wave_germs j h gStar, bg_data, bg_smooth,
    finalG.smooth.smooth, finalG.smooth.temporal] with he hs ha hg ht
  intro z hz
  refine CAt.congr ?_ (he z hz)
  have g := hg z trivial
  have d := hs z hz.1
  cases j with
  | nominal | red => exact Frozen.eWave_cAt g (ht z) d
  | c => exact Frozen.cWave_cAt g (ht z) (ha z hz.1)

variable {γ : ℋ ℝ}

omit h [Epoch] [Ladder] [Given] in
lemma rate (hr : j.Rate γ 1) :
    ∃ c, Cv γ c ∧ 0 ≤ c ∧ (j = .red → 1 ≤ c) := by
  obtain ⟨b, hb⟩ := hr.bounded
  obtain ⟨c, hc, hg⟩ := exists_cv_mem isCompact_Icc (show Ev (γ ∈ Icc 0 b) from hr.nonneg.and hb)
  exact ⟨c, hg, hc.1, fun hj => isClosed_Ici.mem_of_tendsto hg (hr.high hj)⟩

omit h [Epoch] [Ladder] [Given] in
lemma change_stable {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : ℋ Zone} {A B : ℋ (Wave.LinearEq ι)} {n : ℕ}
    (e : Ev (∀ z ∈ D, B =ᶠ[𝓝 z] A)) (h : HFMax.Stable D A n γ) :
    HFMax.Stable D B n γ := by
  obtain ⟨R, c, hr, t, cv, hu⟩ := h.ref
  refine ⟨?_, h.cones, h.order, R, c, hr, ?_, cv, hu⟩
  · evt [e, h.reg] with e h
    refine ⟨h.domain, fun _ hx => CAt.congr (h.smooth _ hx) (e _ hx), ?_, ?_⟩
    · intro x hx
      rw [(e _ hx).eq_of_nhds]
      exact h.good _ hx
    · intro x hx
      rw [(e _ (h.domain.closed.frontier_subset hx)).eq_of_nhds]
      exact h.barrier _ hx
  · intro τ
    obtain ⟨r, he⟩ := t τ
    exact ⟨r, fun x y hx hc =>
      (he x y hx hc).congr ((e.and hx).mono fun h => h.1 _ h.2) .rfl⟩

/-! ## EBad inputs

On level 50. Stability comes in two flavors: for thin propagation we
need to go to lower orders and can afford to boost the growth rate.
Both were anticipated in `Cavity.Reference`.
-/

omit h [Epoch] [Ladder] [Given] in
lemma sub50 : Sublevel 50 := .all (by norm_num)

omit h in
lemma w50 : Ev (wedge 50 ⊆ D₆) :=
  (sub50.wedge_sub.and lv60.sub).mono fun p => p.1.trans p.2

omit h in
lemma s50 : Scene (wedge 50) template :=
  (sub50.chamber le_rfl (by price only)).W

lemma stable_50 {k : ℕ} (hs : HFMax.Stable (wedge 50) (wave j template) k γ) :
    HFMax.Stable (wedge 50) (Bad.wave j template) k γ :=
  change_stable (((wave_germs j h template).and w50).mono fun p _ hx => p.1 _ (p.2 hx)) hs

lemma feedback (hr : j.Rate γ 1) {k : ℕ} (hk : j.order + 20 ≤ k) :
    HFMax.Stable (wedge 50) (Bad.wave j template) k γ := by
  obtain ⟨c, hc, h₀, h₁⟩ := rate j hr
  have hk' : 10 ≤ k := by price only [hk]
  apply stable_50 j h
  cases j
  · change root + 20 ≤ k at hk
    exact s50.stable_red hk' hc (.inl ⟨by price only [hk], h₀⟩)
  · exact s50.stable_red hk' hc (.inr (.inl (h₁ rfl)))
  · exact s50.stable_c hk' hc h₀

lemma thin (hr : j.Rate γ 1) {k : ℕ} (hk : Bad.thinLevel j ≤ k) :
    HFMax.Stable (wedge 50) (Bad.wave j template) k (γ + 1000*κ) := by
  obtain ⟨c, hc, h₀, h₁⟩ := rate j hr
  have hk' : 10 ≤ k := by price only [hk]
  have he : Cv (γ + 1000*κ) (c + 1000*κ) := hc.add cv_const
  apply stable_50 j h
  cases j
  · change max 120 (root - 500) ≤ k at hk
    exact s50.stable_red hk' he (.inr (.inr ⟨by price only [hk], le_add_of_nonneg_left h₀⟩))
  · exact s50.stable_red hk' he (.inr (.inl (by price only [h₁ rfl])))
  · exact s50.stable_c hk' he (by price only [h₀])

omit h in
lemma quiet_overlap : Overlap (Bad.quietZone chart (rimDelta ^ (0.4*α))) where
  sub := by
    refine (View.of_sub ?_).trans (View.of_sub w50)
    apply Ev.all
    intro
    rw [wedge_def]
    exact image_mono fun _ hy => hy.1
  raw x hx := by
    evt [hx, Env.raw.quiet] with hx h
    obtain ⟨y, ⟨hy, h₁, h₂⟩, he⟩ := hx
    rw [← he]
    exact h 50 (by norm_num) y hy h₁ h₂

lemma deep_inputs : Bad.DeepInputs chart 1 where
  lab := geom.mono fun h => ⟨_, h.near, rfl⟩
  domains := .all fun r _ => ⟨wedge_def r, Wpunct_def r⟩
  guards := sub50.safe.mono fun h => ⟨h.2.1.guard, h.1.guard⟩
  temporal := by
    evt [finalG.smooth.temporal, finalT.smooth.temporal] with hg ht
    exact fun x _ => ⟨ht x, hg x⟩
  smooth j := ((wave_smooth j h).and w50).mono fun p _ hx => p.1 _ (p.2 hx)
  actual j := ((wave_actual j h).restrict (View.of_sub w50)).mono
    (by price only) (by price only) (by price only)
  template j := ((wave_template j h).restrict (View.of_sub w50)).mono
    (by price only) (by price only) le_rfl
  agree := by
    refine ⟨rimDelta ^ (0.4*α), .all (Real.rpow_pos_of_pos rimDelta_pos _),
      by dominance only [rimDeltaJump.mag, rimDeltaJump.pos], fun j => ?_⟩
    exact ((wave_null j h _).restrict quiet_overlap.sub).trans
      (wave_agree j h quiet_overlap).symm
  feedback _ _ hr _ hk := feedback _ h hr hk
  thin _ _ hr _ hk := thin _ h hr hk

/-! ## Cavity lift

`Solver.lift` uses our template on the working level of the job. Take
solver order `Job.order + 2`. Consumption:

* At most `202*x` in derivative charges on the actual coefficients
  above their reserve, and hence an additional budget of
  `fee + 202*x` in the residual.
* Need only offer four derivative charges for raising the reserve
  on both the wedge solve and target acceleration.
* Thus an offer of `liftFee x` suffices.
-/

variable {x : ℝ}

omit h [Given] in
lemma order_bounds :
    10 ≤ j.order + 2 ∧ j.order + 2 ≤ through ∧
      j.order + 2 - reserve ≤ 202 := by
  cases j <;> dsimp only [I.Job.order] <;> price only

omit h in
lemma solving (hs : Sublevel r) (hr : j.Rate γ 1) (hx : 2*p ≤ x) :
    Solver r (j.order+2) x γ (wave j template) := by
  have hp := hs.chamber (order_bounds j).1 (order_bounds j).2.1
  have hw : Chamber r (j.order+2) x template := { hp with band := hp.band.widen hx }
  obtain ⟨c, hc, h₀, h₁⟩ := rate j hr
  cases j
  · exact hw.solve_red hc (.inl ⟨Nat.le_succ _, h₀⟩)
  · exact hw.solve_red hc (.inr (h₁ rfl))
  · exact hw.solve_c hc h₀

omit h [Epoch] [Ladder] [Given] in
lemma boost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : View K (X 4)} {f : ℋ (X 4 → E)} {m n : ℕ} {c b : ℝ}
    (hf : v.Band n x c f) (hx : 0 ≤ x) (h : ((m-n : ℕ) : ℝ) ≤ b) :
    v.Band m x (c+b*x) f :=
  (hf.trade m).grow (by
    rw [max_eq_left hx]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h hx))

lemma lift_band (hs : Sublevel r) (hx : 2*p ≤ x) :
    (V (work r)).Band (j.order+2) x (fee + 202*x) (Bad.wave j gStar) := by
  have hw := (wave_actual j h).restrict (View.of_sub hs.work_sub)
  exact boost (hw.widen hx) (by price only [hx]) (by exact_mod_cast (order_bounds j).2.2)

lemma lifts (hr : j.Rate γ 1) : I.Lifts j γ := by
  intro r hs x c hx _ u f ret t hu hf he hp
  have hs' : Sublevel r := .all (by
    simp only [mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with h | h <;> rw [h] <;> norm_num)
  have hx' : 2*p ≤ x := by price only [hx]
  have h0 : 0 ≤ x := by price only [hx]
  obtain ⟨v, hb, hw, hv, ht⟩ := (solving j hs' hr hx').lift hr.nonneg
    (lift_band j h hs' hx') (wave_agree j h hs'.overlap)
    (boost (b := 4) hu h0 (by price only)) (boost hf h0 (by price only)) he
  refine ⟨v, hb.mono (by price only) (by price only) ?_,
    hw, hv, fun b => ht t (hp b).1 (hp b).2⟩
  have : 206*x ≤ Epoch.big 2500000*x :=
    mul_le_mul_of_nonneg_right (by price only) h0
  price only [this, h0]

end Cavity

-- end internal

/-- Deep template properties. -/
public theorem deep : Usually (∃ A : ℝ, Bad.DeepInputs chart A) := /-impl-/
  Cavity.conclude_lift fun h => ⟨1, Cavity.deep_inputs h⟩

/-- Lift a local wave solve in powers from wedge to full working cylinder. -/
public theorem lift : Usually (∃ A : ℝ, ∀ (j : I.Job) (γ : ℋ ℝ),
    j.Rate γ A → I.Lifts j γ) := /-impl-/
  Cavity.conclude_lift fun h => ⟨1, fun j _ => Cavity.lifts j h⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill
