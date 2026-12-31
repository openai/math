module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Permission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineMainAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreePair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.FreqConnector
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Phosphor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.ProbeDamping
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SiteSum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis

/-!
# Leading pole and permission

Reflecting proof (ADS `qscreen`, `iprice`).

We need a unit leading axial component of the *actual*
central connection to divide by when marking the angular frame.
This is a quadratic effect, dominated by the primary site. Here
we get quantitative persistence near the reference packets and
authorize use of the pilot there (as yet without controls).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack Screen Matrix

variable [Request] [Design] [Block] [Loom]

/-! ## The cell contribution to central precession

The weight will only be needed later, for play estimates on the divided
cells. Use a fixed crop (`readZ`) on word sums throughout.
-/

/-- Plain symmetric cells in the pulse regime. -/
structure Haze (U p : ℝ) (u : K) (x : Sheaf) : Prop where
  lo : Vv ≤ U
  hi : U ≤ Bb + Jj
  lower : 10 ≤ p
  upper : p ≤ 10 * Jj
  pos : 0 < u
  scale : ExactPrice U u
  plain : x.Plain
  flip (w) : rflip (x w) = x w
  price : Price (-p) x

def cloud (u : K) (x : Sheaf) (lam : K) : Fin 3 → K :=
  ∫ᶻ w, lam ^ satDeg w • pp u (x w) ∂readZ

theorem cloud_one (u : K) (x : Sheaf) :
    cloud u x 1 = ∫ᶻ w, pp u (x w) ∂readZ := by
  simp only [cloud, one_pow, one_smul]

theorem cloud_zero [PlumeTheory] (u : K) (lam : K) : cloud u 0 lam = 0 := by
  simp only [cloud, Pi.zero_apply, PlumeTheory.pp_zero, smul_zero, integralZ_zero]

theorem price_readZ [GenericTheory] [IntegrationTheory] {B S : Type}
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S]
    [AddCommGroup S] [Module ℝ S] [RepsCart B S] {f : Word → B}
    (hl : LiftsOn f readZ.set) {q} (hp : ∀ w, Price q (f w)) :
    Price q (integralZ readZ f) := by
  simpa only [zero_add] using price_integralZ_finite mass_readZ hl (fun w _ => hp w)

namespace Haze

variable {U p : ℝ} {u : K} {x : Sheaf}

theorem good (h : Haze U p u x) (w) : PulseGood U p u (x w) :=
  ⟨by zprice [h.lower], by zprice [h.upper, h.lo], h.pos, h.scale,
    (h.plain.band w).mono h.lower, h.flip w, h.price w⟩

variable [PulseLaw]

theorem act (h : Haze U p u x) (r φ lam) :
    cloud u (Sheaf.act r φ x) lam = KS3.rotate r *ᵥ cloud u x lam := by
  refine Eq.trans (integralZ_congr ?_) (map_integralZ _ _ (KS3.rotate r).mulVecLin).symm
  intro w _
  simp only [Sheaf.act, PulseLaw.pp_rot_phase (h.good w), map_smul, mulVecLin_apply]

theorem lifts_pp (h : Haze U p u x) :
    LiftsOn (fun w => pp u (x w)) {w | IntWord w} :=
  PulseLaw.pp_lifts (fun w _ => ⟨_, h.hi, h.good w⟩) (.const u) h.plain.lifts

theorem lifts_read (h : Haze U p u x) :
    LiftsOn (fun w => pp u (x w)) readZ.set := h.lifts_pp.mono fun _ => int_readZ

variable [IntegrationTheory]

theorem gridZ [PlumeTheory] (h : Haze U p u x) :
    (∫ᶻ w, pp u (x w) ∂gridZ) = cloud u x 1 := by
  rw [cloud_one]
  exact gridZ_eq_readZ h.lifts_pp (fun w _ hw => h.plain.short (fun e => hw
    (by rw [e, PlumeTheory.pp_zero])))

theorem cloud_price [GenericTheory] (h : Haze U p u x) :
    Price (-U - 10^20 * p) (cloud u x 1) := by
  rw [cloud_one]
  exact price_readZ h.lifts_read fun w => PulseLaw.pp_price (h.good w)

theorem lifts_cloud [GenericTheory] {A R : Type} [Reps A R] {D : Set A}
    {u : A → K} {x : A → Sheaf} {lam : A → K}
    (h : ∀ t ∈ D, ∃ U, Haze U p (u t) (x t)) (hu : LiftsOn u D)
    (hx : Sheaf.Joint x D) (hl : LiftsOn lam D) :
    LiftsOn (fun t => cloud (u t) (x t) (lam t)) D := by
  apply LiftsOn.integralZ_finite
  apply LiftsOn.smul
  · exact liftsOn_pow_satDeg.comp (.pair (hl.comp (.fst .id) fun _ h => h.1) (.snd .id))
      fun _ ht => int_readZ ht.2
  exact PulseLaw.pp_lifts (fun t ht =>
      let ⟨_, ht⟩ := h _ ht.1
      ⟨_, ht.hi, ht.good t.2⟩)
    (hu.comp (.fst .id) fun _ ht => ht.1)
    (hx.comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)))
      fun _ ht => ⟨ht.1, int_readZ ht.2⟩)

theorem arc {u lam : K → K} {x : K → Sheaf}
    (h : ∀ t ∈ delta, Haze U p (u t) (x t))
    (inc : ∀ t ∈ delta, High (10^20 * p) (u t / u 0 - 1))
    (hu : Arc u) (hx : Arc x) (hl : Arc lam) :
    Arc (fun t => cloud (u t) (x t) (lam t)) :=
  arc_integralZ_finite
    (fun w _ => (hl.pow _).smul (PulseLaw.pp_arc (fun t ht => (h t ht).good w) hu inc (hx w)))
    (fun t ht => (liftsOn_pow_satDeg.comp (.pair (.const _) .id) fun _ => int_readZ).smul
      (h t ht).lifts_read)

/-- Lipschitz estimate by an enlarged test arc. -/
theorem lip [GenericTheory] [ArcTheory] [FitTheory]
    (h : Haze U p u x) {v : K} {y : Sheaf} (hy : Haze U p v y)
    {r} (hr : 10^20 * p < r) (hu : Price (U+r) (u-v)) (hx : Price r (x-y)) :
    Price (r - U - 10^21 * p) (cloud u x 1 - cloud v y 1) := by
  let g := mon (r - 10^20*p)
  have hg : ExactPrice (r - 10^20*p) g := .mon _
  let z := g⁻¹ • (x-y)
  let X (t : K) := y + t • z
  let W (t : K) := v + t • (g⁻¹ • (u-v))
  have w₀ : W 0 = v := by unfold W; rw [zero_smul, add_zero]
  have step (t) (ht : t ∈ delta) : High (U + 10^20*p) (W t - v) := by
    unfold W; rw [add_sub_cancel_left]
    zprice [ht, hg, hu]
  have good (t) (ht : t ∈ delta) : Haze U p (W t) (X t) := by
    have pz : Price (10^20*p) z := by unfold z; zprice [hg, hx]
    refine { hy with
      pos := by zprice +sign [hy.pos, hy.scale, hy.lower, step t ht]
      scale := by zprice [hy.scale, hy.lower, step t ht]
      plain := hy.plain.add (((h.plain.sub hy.plain).smul _).smul _)
      flip := fun w => ?_
      price := hy.price.add (((High.price ht).smul pz).mono (by zprice [hy.lower])) }
    change rflip (y w) + t • (g⁻¹ • (rflip (x w)-rflip (y w))) = _
    rw [h.flip, hy.flip]
    rfl
  have a : Arc (fun t => cloud (W t) (X t) 1) := arc good
    (fun t ht => by
      rw [w₀, div_sub_one hy.pos.ne']
      zprice [hy.scale, step t ht])
    (.line ..) (fun w b => Arc.line (y w b) (z w b)) (.const _)
  have := a.price_sub (fun t ht => (good t ht).cloud_price)
    (by zprice [hg, hr]) zero_mem_delta (show Price _ (g - 0) from (sub_zero g).symm ▸ hg.price)
  simp only [W, X, z, zero_smul, add_zero, smul_inv_smul₀ hg.ne_zero, add_sub_cancel] at this
  exact this.mono (by zprice [hy.lower])

end Haze

theorem Haze.axial [PulseLaw] {U p u x} (h : Haze U p u x) {wind}
    (fixed : ∀ θ, Sheaf.turn wind θ x = x) (lam) (j) (hj : j ≠ 2) :
    cloud u x lam j = 0 := by
  have eq : cloud u x lam = (KS3.az K.pi).rotate *ᵥ cloud u x lam := by
    unfold Sheaf.turn at fixed
    simpa only [fixed] using h.act (KS3.az K.pi) (K.pi • wind) lam
  have e := congrFun eq j
  rw [KS3.az_mulVec] at e
  fin_cases j
  · simp at e ⊢
    linarith only [e]
  · simp at e ⊢
    linarith only [e]
  · exact (hj rfl).elim

theorem Haze.phase [FitTheory] {U p u x} (h : Haze U p u x) (φ) :
    Haze U p u (Sheaf.act 1 φ x) :=
  { h with
    plain := h.plain.act ..
    flip := fun w => by
      rw [Sheaf.act_one]
      change KC.phase _ • (rflip (x w)) = _
      rw [h.flip]
    price := Sheaf.price_act h.price _ _ }

theorem lifts_kip [Degree.PairTheory] {x y : Sheaf} (hx : x.Plain) (hy : y.Plain) :
    LiftsOn (fun w => kip2 (x w) (y w)) {w | IntWord w} :=
  (Degree.PairTheory.liftsOn_word_kip2 (P := K) (U := Set.univ)
    (fun _ _ => hx) (fun _ _ => hy) hx.lifts.joint hy.lifts.joint).comp
    (.pair (.const 0) .id) (fun _ h => ⟨Set.mem_univ _, h⟩)

/-! ## Primary core -/

abbrev topScale : ℝ := Bb + Jj
abbrev margin : ℝ := Jj / 10^7

section

variable [Loft]

/-- Comparison primary with winding symmetry. -/
structure Zenith (x : Sheaf) : Prop where
  plain : x.Plain
  flip (w) : rflip (x w) = x w
  fixed (θ) : Sheaf.turn (Loft.wind 0) θ x = x
  near : Price margin (x - Loft.o.X 0)

variable [LoftLaws]

theorem buffer {r} (hr : r ∈ acres) (e) : Loft.tray.Buffered e r :=
  fun i =>
    ⟨acres_tier hr, ⟨_, (LoftLaws.valid i).basic, by cases e <;> simp⟩,
      (LoftLaws.valid i).fits.mono (acres_tier top_mem_acres).2, (LoftLaws.drop i).mono hr.1⟩

theorem wound {p : ℝ} {x : Bank} (h : Tipped p x) (θ) :
    Sheaf.turn (Loft.wind 0) θ (x 0) = x 0 := by
  have e := h 0 θ
  rw [LoftLaws.tilt_zero, priceTilt_zero_iff] at e
  exact sub_eq_zero.mp e

theorem loft_price : Price (-c 40 : ℝ) Loft.o.X := Sh.eye_X.price LoftLaws.regular.price

theorem loft_plain [FitTheory] : Bank.Plain Loft.o.X :=
  LoftLaws.regular.fits.X.plain (buffer base_mem_acres _)

theorem loft_zenith [FitTheory] : Zenith (Loft.o.X 0) :=
  ⟨loft_plain.site 0, (LoftLaws.regular.fits.X.site 0).flip,
   wound LoftLaws.regular.tip, (sub_self (Loft.o.X 0)).symm ▸ Price.zero⟩

variable {x : Sheaf} {u : K} (hu : 0 < u) (hs : ExactPrice topScale u)
include hu hs

theorem Zenith.haze (h : Zenith x) : Haze topScale (c 40) u x :=
  ⟨by zprice [], le_rfl, by zprice [], by zprice [], hu, hs, h.plain, h.flip,
   by zprice [h.near, loft_price 0]⟩

variable [IntegrationTheory] [GenericTheory] [Degree.PairTheory] [PulseLaw] [FitTheory]
  [Tide] [TideDetail] [Damping] [Phosphor]

private theorem loft_exact : ExactPrice (-topScale) (cloud u (Loft.o.X 0) 1 2) := by
  let X : Sheaf := Loft.o.X 0
  let y : Sheaf := fun w => Tide.spin axisZ (X w)
  have hz : Price 0 axisZ := by
    intro j
    by_cases hj : j = 2
    · subst j; rw [axisZ, Pi.single_eq_same]; exact .one
    · rw [axisZ, Pi.single_eq_of_ne hj]; exact .zero
  have h : Haze topScale (c 40) u X := loft_zenith.haze hu hs
  have hy : y.Plain := by
    refine ⟨?_, fun {w} hw => h.plain.short (fun hx => hw ?_),
      fun w => TideDetail.spin_band (by norm_num) (h.plain.band w)⟩
    · exact (TideDetail.spin_lifts (S := {w | IntWord w}) (by norm_num)
        (fun w _ => h.plain.band w) (fun _ _ => hz) (fun w _ => h.price w)
        (.const _) (h.plain.lifts.mono fun _ h => h.1)).mono fun _ h => ⟨h, Set.mem_univ _⟩
    · unfold y
      rw [hx]
      simpa only [zero_smul] using TideDetail.spin_smul 0 axisZ 0
  have hl := (lifts_kip h.plain hy).re
  have e : Phosphor.spin = ∫ᶻ w, (kip2 (X w) (y w)).re ∂readZ :=
    gridZ_eq_readZ hl fun w _ hw => h.plain.short fun hx => hw
      (by unfold X at hx; rw [hx, kip2_zero_left, KC.zero_re])
  have err : Price (eGain * topScale) (Phosphor.spin - u * cloud u X 1 2) := by
    rw [e, cloud_one, integralZ_apply, ← integralZ_const_mul, ← integralZ_sub]
    exact price_readZ
      ((hl.mono fun _ => int_readZ).sub (.mul (.const _) (h.lifts_read.apply 2)))
      (fun w => by
        simpa only [axisZ, single_dotProduct, one_mul] using! Damping.damp_spin (h.good w) hz)
  change ExactPrice _ (cloud u X 1 2)
  unfold eGain at err
  zprice [err, hs, Phosphor.pole]

private theorem Zenith.exact [ArcTheory] (h : Zenith x) :
    ExactPrice (-topScale) (cloud u x 1 2) := by
  have d := (h.haze hu hs).lip (loft_zenith.haze hu hs) (by zprice [])
    (by rw [sub_self]; exact .zero) h.near 2
  rw [Pi.sub_apply] at d
  zprice [d, loft_exact hu hs]

end

/-! ## Full pole -/

variable [Loft] {v : Boat} {C : Tray} {e : Bool} {p : ℝ}

/-- The site's precession vector. -/
def spinSite (v : Boat) (i : Site) : Fin 3 → K := cloud (v.grid.u i) (v.x i) 1

omit [Loft] in
open Ultra in
theorem lifts_cases {A R : Type} [Reps A R] (i : Site) (x y : A) :
    Lifts (fun j => if j = i then x else y) :=
  ⟨fun t => if round t = round (rep i) then rep x else rep y,
    fun _ _ _ h => reads_ite (Site.eq_ev h (.rep i)) (.rep x) (.rep y)⟩

section
variable (hv : v.Port C e p) (hr : v.Ridge)
include hv hr

omit hr [Loft] in
theorem sun_pos : 0 < v.grid.u 0 := (hv.reg.nonneg 0).lt_of_ne hv.primary.symm

variable [FitTheory]

private theorem haze_of (i : Site) {u : K} {U}
    (hp : 0 < u) (hs : ExactPrice U u) (lo : Vv ≤ U) (hi : U ≤ topScale) :
    Haze U (4 * Jj) u (v.x i) :=
  ⟨lo, hi, by zprice [], by zprice [], hp, hs, hv.plain.site i, (hv.tight.site i).flip,
    (hr.size i).mono (by zprice [])⟩

theorem haze {i} (h : v.grid.u i ≠ 0) :
    ∃ U, Haze U (4 * Jj) (v.grid.u i) (v.x i) := by
  by_cases hi : i = 0
  · subst i; exact ⟨_, haze_of hv hr 0 (sun_pos hv) hr.primary (by zprice []) le_rfl⟩
  obtain ⟨U, hu⟩ := exists_exact h
  have hh := hr.ordinary hi h
  exact ⟨U, haze_of hv hr i ((hv.reg.nonneg i).lt_of_ne h.symm) hu
    (by zprice [hu, hh.1]) (by zprice [hu, hh.2])⟩

variable [IntegrationTheory] [PulseLaw] [PlumeTheory] [OptNorm]

theorem ppBank_eq : ppBank v = (2 * K.real qOpt)⁻¹ • integralZ siteZ (spinSite v) := by
  unfold ppBank
  refine congrArg ((2 * K.real qOpt)⁻¹ • ·) (integralZ_congr fun i _ => ?_)
  unfold spinSite
  by_cases hi : v.grid.u i = 0
  · rw [hv.absent i hi]
    simp only [Pi.zero_apply, PlumeTheory.pp_zero, integralZ_zero, cloud_zero]
  obtain ⟨_, hh⟩ := haze hv hr hi
  exact hh.gridZ

variable [GenericTheory]

omit [OptNorm] in
theorem lifts_site : Lifts (spinSite v) := by
  let u (i) := max (v.grid.u i) (v.grid.u 0)
  have eq (i) (hi : v.grid.u i ≠ 0) : u i = v.grid.u i := by
    apply max_eq_left
    by_cases h : i = 0
    · subst i; exact le_rfl
    · zprice +sign [hr.primary, (hr.ordinary h hi).2, hv.reg.nonneg i]
  have hh (i) : ∃ U, Haze U (4 * Jj) (u i) (v.x i) := by
    by_cases hi : v.grid.u i = 0
    · have h : u i = v.grid.u 0 := max_eq_right (hi.trans_le (sun_pos hv).le)
      rw [h]
      exact ⟨_, haze_of hv hr i (sun_pos hv) hr.primary (by zprice []) le_rfl⟩
    rw [eq i hi]
    exact haze hv hr hi
  apply (Haze.lifts_cloud (fun i _ => hh i) (hv.reg.lifts_u.max (.const _))
    (hv.tight.lifts.mono (fun _ h => h.2)) (.const 1)).congr
  intro i _
  dsimp only [spinSite]
  by_cases hi : v.grid.u i = 0
  · rw [hv.absent i hi, cloud_zero, cloud_zero]
  rw [eq i hi]

variable [SiteTheory]

omit [OptNorm] in
private theorem site_tail :
    Price (-Vv - c 84) (integralZ siteZ (spinSite v) - spinSite v 0) := by
  rw [← siteZ_spike 0 (spinSite v 0), ← integralZ_sub]
  refine (price_siteZ (p := -Vv - c 83)
    ((lifts_site hv hr).sub (lifts_cases ..)) ?_).mono (by zprice [])
  intro i
  by_cases h : i = 0
  · subst i; rw [ite_eq_left rfl, sub_self]; exact .zero
  rw [ite_eq_right h, sub_zero]
  by_cases hi : v.grid.u i = 0
  · rw [spinSite, hv.absent i hi, cloud_zero]; exact .zero
  obtain ⟨_, hh⟩ := haze hv hr hi
  exact hh.cloud_price.mono (by zprice [hh.scale, (hr.ordinary h hi).2])

variable [Tidy] [Connector]
variable {k : ℝ} {m : Bool} {l : Echo.Strip} (hb : v.Berth C e p k m l)
include hb

private theorem center_spin :
    Price (-Vv - c 85)
      (mon (-lumen) • centerConn (regular l v.actual v.target) -
        (2 * K.real qOpt)⁻¹ • spinSite v 0) := by
  have pole := Connector.pole hv hb
  refine (pole.mono (by zprice [])).sub_trans ?_
  rw [ppBank_eq hv hr, sub_right_comm, ← smul_sub]
  zprice [site_tail hv hr, hr.rotation, OptNorm.pos]

variable [LoftLaws] [Degree.PairTheory] [Tide] [TideDetail] [Damping] [Phosphor] [ArcTheory]

/-- Axled with a stronger alignment estimate when close enough to
a packet with exact winding symmetry. -/
theorem aligned {x : Sheaf} (hx : Zenith x) {r : ℝ}
    (hlo : margin ≤ r) (hhi : r ≤ 2 * c 88) {φ}
    (hn : Price r (v.x 0 - Sheaf.act 1 φ x)) :
    let A := centerConn (regular l v.actual v.target)
    Axled k A ∧ ∀ j, j ≠ 2 → Price (r - c 46) (A j / A 2) := by
  intro A
  let u := v.grid.u 0
  have hz : Haze topScale (c 40) u x := hx.haze (sun_pos hv) hr.primary
  have hy := hz.phase φ
  have h0 : Haze topScale (c 40) u (v.x 0) :=
    { hz with plain := hv.plain.site 0
              flip := (hv.tight.site 0).flip
              price := by zprice [hn, hy.price, hlo] }
  have phase : cloud u (Sheaf.act 1 φ x) 1 = cloud u x 1 := by
    rw [hz.act, ← hz.act _ 0, Sheaf.act_id]
  have step := h0.lip hy (by zprice [hlo]) (by rw [sub_self]; exact .zero) hn
  rw [phase] at step
  have recenter :
      Price (r - c 46 - topScale) (mon (-lumen) • A - (2 * K.real qOpt)⁻¹ • cloud u x 1) := by
    apply ((center_spin hv hr hb).mono (by zprice [hhi])).sub_trans
    rw [← smul_sub]
    change Price _ ((2 * K.real qOpt)⁻¹ • (cloud u (v.x 0) 1 - cloud u x 1))
    zprice [step, OptNorm.pos]
  have component (j) : Price _ (mon (-lumen) * A j - (2 * K.real qOpt)⁻¹ * cloud u x 1 j) :=
    recenter j
  have scale : ExactPrice (lumen - topScale) (A 2) := by
    have unit : ExactPrice (-topScale) (cloud u x 1 2) := hx.exact (sun_pos hv) hr.primary
    zprice [unit, component 2, OptNorm.pos, hlo]
  have aligned' (j) (hj : j ≠ 2) : Price (r - c 46) (A j / A 2) := by
    have h := component j
    rw [hz.axial hx.fixed _ _ hj, mul_zero, sub_zero] at h
    zprice [h, scale]
  exact ⟨⟨scale.ne_zero, by zprice [scale, hb.min],
     (aligned' 0 (by decide)).mono (by zprice [hlo]),
     (aligned' 1 (by decide)).mono (by zprice [hlo]), scale⟩, aligned'⟩

theorem axled : Axled k (centerConn (regular l v.actual v.target)) := by
  obtain ⟨φ, h⟩ := hr.near
  rw [← Sheaf.act_one] at h
  exact (aligned hv hr hb loft_zenith le_rfl (by zprice []) h).1

end

/-- Authorization without active probing controls. -/
theorem makeMarking [OptNorm] [SecNorm] [Tidy] [Portal] [Tide]
    [IntegrationTheory] [GenericTheory] [ArcTheory] [SiteTheory] [FitTheory] [Degree.PairTheory]
    [HubTheory] [PulseLaw] [PlumeTheory] [Connector]
    [LoftLaws] [TideDetail] [Damping] [Phosphor] : Marking := by
  constructor
  intro v C e p q hv hr hw
  refine ⟨hv, fun h => (nomatch h), ?_⟩
  intro q' hq k lower upper mode extend strip valid
  obtain rfl : q = q' := Option.some.inj hq
  have hb : v.Berth C e p k mode strip := ⟨⟨extend, valid⟩, lower, upper⟩
  exact ⟨hv.door hb, hw, axled hv hr hb, fun _ => smul_zero _, fun _ h => (nomatch h)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Chimes.makeMarking

/-- Price of small shifts in calibration. -/
abbrev pitch : ℝ := c 88

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Chimes
