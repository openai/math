module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPersistence.Screen
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RN.Score
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.WholeSpaceKernelsForViscousPlay
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPersistence.ComparisonEstimates
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPersistence.ML.Limit
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Config
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Link
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RN.Ledger
import OAI.Analysis.IncompressibleFlow.Vorticity.ParabolicChord

/-!
# Chamber persistence

One route into the chamber will be through viscous preparation
(`Ticketed`, see Embers). Here do the chamber calculation
and also a direct launch.

* Identify as actual Taylor coefficients.
* Straight launches, not requiring an echo.
* `brc` uses the PDE theorems, then sharpens
  the result to a comparison with the exact impulse model.
* `calculate` assembles full persistence: nominal estimates,
  impulse model, and the measurable extension of the BRC result.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.ChamberPersistence

open ChamberPackets Set _root_.MeasureTheory Chamber
open ChamberPackets.VX (Schedule Movie Loadout)
open ChamberPackets.RN (Wind)
open scoped ContDiff FastVector

@[expose] public def Calculation (p : CostBounds) : Prop :=
  ∀ {s} {c : Camera p} {f}, RN.Stage s c f → Cargo.Coerces c f →
    (∀ t ∈ s.I, coordDivergence (s.H t) = 0) → Persistent s c f

/-!
## Identification as actual derivatives for a measurable movie

Apply the qualitative two-coefficient theorem `IncompressibleFlow.Vorticity.Chamber.Paths.family`.
An integral-equation solution with smooth data at positive viscosity
(even if only reported through order eight) is successful for this
purpose. Obtain solutions along the chord and identify both vorticity
and velocity coefficients by linearized uniqueness.
-/

section

open Chamber.Paths Chamber.RHS
open scoped Topology FastNormed FastVorticity

variable {s : Schedule} {l : Loadout} {d : RN.Start} {n : Movie}

private lemma motion {w g : Wind} (hL : 0 < s.L)
    (h : Plays s w g) (hg : MeasPer 2 s.L g s.I) :
    Motion 4 s.L s.a s.b w g := by
  refine ⟨h.reg.of_le (by decide), fun x => ⟨⟨hg.meas x, ?_⟩, fun t ht => ?_⟩⟩
  · obtain ⟨C, hC⟩ := hg.bdd
    exact ⟨C, fun t ht => ((hg.slice t ht).norm_le hL x).trans (hC t ht)⟩
  · exact (h.integral t ht x).2

private lemma motions [KernelTheory] (hL : 0 < s.L)
    (ha : Hist s.L s.a s.b l.A) (hb : Hist s.L s.a s.b l.A₁) (hc : Hist s.L s.a s.b l.A₂)
    (hr : Reel s l d n) :
    Motion 4 s.L s.a s.b n.w (rhs₀ s.L l.A n.w) ∧
      Motion 4 s.L s.a s.b n.w₁ (rhs₁ s.L l.A n.w l.A₁ n.w₁) ∧
      Motion 4 s.L s.a s.b n.w₂ (rhs₂ s.L l.A n.w l.A₁ n.w₁ l.A₂ n.w₂) := by
  have j : (4 : ℕ∞ω) ≤ 8 := by decide
  have w := hr.base.reg.of_le j
  have x := hr.first.reg.of_le j
  have y := hr.second.reg.of_le j
  have v := ha.vel hL w
  have v₁ := ha.vel₁ hL w hb x
  have v₂ := ha.vel₂ hL w hb x hc y
  exact ⟨motion hL hr.base (ha.rhs hL v w),
    motion hL hr.first ((ha.rhs hL v x).add (hb.rhs hL v₁ w) hL),
    motion hL hr.second
      ((ha.rhs hL v y).add ((hb.rhs hL v₁ x).add (hc.rhs hL v₂ w) hL) hL)⟩

private lemma hist {A : Chamber.Load} (h : Proper s A) : Hist s.L s.a s.b A := ⟨h.ν, h.σ, h.H⟩

private lemma solenoidal (hL : 0 < s.L) (hab : s.a ≤ s.b) (hr : Reel s l d n)
    (h : CxPer ∞ s.L n.w s.I) (h₁ : CxPer ∞ s.L n.w₁ s.I) (h₂ : CxPer ∞ s.L n.w₂ s.I)
    (r) : coordDivergence (data d r) = 0 := by
  have w : Chamber.ClosedTwo s.L n.w s.I := ⟨h.cxRPer hL isCompact_Icc, hr.base.div⟩
  have x : Chamber.ClosedTwo s.L n.w₁ s.I := ⟨h₁.cxRPer hL isCompact_Icc, hr.first.div⟩
  have y : Chamber.ClosedTwo s.L n.w₂ s.I := ⟨h₂.cxRPer hL isCompact_Icc, hr.second.div⟩
  rw [data, ← hr.begins.base, ← hr.begins.first, ← hr.begins.second]
  exact ((w.add (x.smul (r - 0) hL) hL).add (y.smul ((r - 0) ^ 2) hL) hL).div s.a
    (left_mem_Icc.mpr hab)

private lemma preserves [KernelTheory] {L a b A f}
    (h : Success L a b A f) (hi : coordDivergence f = 0) :
    ∀ t ∈ Icc a b, coordDivergence (A.run L a f t) = 0 := by
  have hv := h.reg.vel h.pos (h.motion.cx.of_le (by decide))
  refine (Chamber.exterior h.pos h.hab h.visc (hv.of_le h.pos (by decide)) .zero
    h.mild.cx h.mild.eqn ?_ (fun _ _ => coordDivergence_op.zero)).1
  rw [chamberSpeed_initial]; exact hi

lemma Reel.actual [Chamber.Families] [KernelTheory] (hr : Reel s l d n) :
    0 < s.L → s.a ≤ s.b → Proper s l.A → Proper s l.A₁ → Proper s l.A₂ →
    (∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ s.I, δ ≤ l.A.ν t) →
    SpatiallyPeriodic ∞ s.L d.u → SpatiallyPeriodic ∞ s.L d.v → SpatiallyPeriodic ∞ s.L d.w →
    Actual s l d n := by
  intro hL hab ha hb hc hν hu hv hw

  have h : Setting s.L s.a s.b l.A :=
    ⟨hL, hab, hist ha, .of_positive ha.ν hν⟩
  obtain ⟨m, m₁, m₂⟩ := motions hL h.reg (hist hb) (hist hc) hr
  obtain ⟨base, e⟩ := m.complete h hr.begins.base hu
  obtain ⟨S, u, v, w, op, hz, form, vort, velocity, fam⟩ :=
    family (s := 0) base (hist hb) (hist hc) hv (hw.smul ((2 : ℝ)⁻¹))
  have e : EqOn n.w (u 0) s.I := by simp only [form, arc_self]; exact e
  -- Coefficients evolve from the same launch.
  obtain ⟨-, b, b₁, b₂, -, i₁, i₂⟩ := fam 0 hz
  rw [arc_self, tangent_self] at b₁ b₂
  rw [tangent_self] at i₁
  have e₁ := h.first_unique m (hist hb) m₁
    (b₁.finite.congr (eqOn_refl ..) (RHS.rhs₁_congr _ _ _ e (eqOn_refl ..)))
    (hr.begins.first.trans i₁.symm)
  have e₂ := h.second_unique m (hist hb) m₁.cx (hist hc) m₂
    (b₂.finite.congr (eqOn_refl ..) (RHS.rhs₂_congr _ _ _ _ e e₁ (eqOn_refl ..)))
    (hr.begins.second.trans i₂.symm)
  have c := b.cx.congr e
  have c₁ := b₁.cx.congr e₁
  have c₂ := b₂.cx.congr e₂
  have near : ∀ᶠ r in 𝓝 (0 : ℝ), Success s.L s.a s.b (path l r) (data d r) :=
    (op.eventually_mem hz).mono fun r h => (fam r h).1
  have run : pathMotion s l d = u := form.symm
  constructor
  · exact fun _ => base.reg.knobs hL hu
  · exact fun _ hk _ hq =>
      Families.smooth hk hL hab (hq.works_iff.mpr ⟨base.regular hk, hν⟩)
  · exact near.mono fun _ h => ⟨h.motion.cx, h.mild.eqn⟩
  · exact near.mono fun r h => preserves h (solenoidal hL hab hr c c₁ c₂ r)
  · exact near.mono fun _ h _ ht _ hi hx he => ((h.adm le_rfl).mono ht).eq hx he hi
  · exact ⟨c, c₁, c₂⟩
  · rw [run]
    exact ⟨e, _, _, _, op, hz, vort, e₁, e₂⟩
  · unfold pathVelocity
    rw [run]
    unfold path
    refine ⟨?_, _, _, _, op, hz, velocity, ?_, ?_⟩
    · rw [arc_self]; exact Chamber.velocity_congr _ _ e
    · rw [arc_self, tangent_self]; exact Chamber.vel₁_congr _ _ _ e e₁
    · rw [arc_self, tangent_self]; exact Chamber.vel₂_congr _ _ _ _ e e₁ e₂

end

open Function Metric
open scoped FastPacket

/-! ## Straight launches

One can launch any model impulse at chamber entry with **any**
registered base, by carrying the exact curl through that registration
(no assertion about perturbing memory earlier in the preparation).
-/

section
variable {p : CostBounds} {s : Schedule} {c : Camera p} {f : Staff} (scene : RN.Model s c f)

private lemma det_floor :
    ∃ ε > 0, ∀ A ∈ closedBall (1 : Mat 3 3 ℝ) (1 / 2), ε ≤ A.det := by
  have h1 : (1 : Mat 3 3 ℝ) ∈ closedBall 1 (1 / 2) := mem_closedBall_self (by norm_num)
  obtain ⟨A, ha, hmin⟩ := (isCompact_closedBall ..).exists_isMinOn ⟨_, h1⟩
    ContinuousLinearMap.continuous_det.continuousOn
  refine ⟨_, ?_, fun _ h => hmin h⟩
  by_contra! h
  obtain ⟨B, hb, hz⟩ := (convex_closedBall ..).isPreconnected.intermediate_value ha h1
    ContinuousLinearMap.continuous_det.continuousOn ⟨h, by rw [mat_det_one]; norm_num⟩
  rw [mem_closedBall, dist_eq_norm] at hb
  let u := Units.ofNearby 1 B (by simp; exact hb.trans_lt (by norm_num))
  have e := u.mul_inv
  change B * _ = _ at e
  change B.det = 0 at hz
  exact zero_ne_one' ℝ (by rw [← mat_det_one, ← e, mat_det_mul, hz, zero_mul])

include scene
variable [p.Ready]

lemma register_periodic {R : Entry.Register} (h : R.Core c (W p) f.launch)
    {v} (hv : Entry.Seal c v) :
    RN.Start.One s.L c R.X v (periodize s.L (carry R.X v)) := by
  have out (x) (hx : Wall.rim 0 * c.wall.D < ‖x‖) : R.X x = x := by
    simp [Entry.Register.X, h.compact 0 x hx]
  have m : Moves (fun _ => R.X) := by
    have gd := h.d.good scene.ok
    obtain ⟨ε, he, floor⟩ := det_floor
    refine ⟨Good.id.add gd, ⟨_, fun _ => out⟩, ε, he, fun t x => floor _ ?_⟩
    have hs : Entry.slot.Ok := by norm_num [Entry.slot, Slot.Ok, Slot.loss]
    rw [mem_closedBall, dist_eq_norm, Entry.Register.X,
      fderiv_add differentiableAt_id (gd.diff t x), fderiv_id]
    change ‖1 + _ - 1‖ ≤ _
    rw [add_sub_cancel_left]
    exact ((h.d.grad.strong scene.ok hs (by decide)).norm_le t x).trans
      (by unfold Entry.tiny; spend [])
  let u := carry R.X v
  have gd := Good.of_contDiff hv.smooth
  have hu : Entry.Seal c u := by
    refine ⟨fun t x hx => ?_, m.divg_carry gd 0 hv.div, (m.good_carry gd).smooth 0⟩
    have ix := m.inv_eq (t := t) (out x hx)
    simp [u, carry, pullTwo, ix, hv.compact t x hx]
  have hr : support u ⊆ closedBall 0 (s.L / 1000) := by
    have hw := work_room scene f.a
    rw [workspace, scene.woven.initial, image_id] at hw
    exact ((Strip.mk (.of_contDiff hu.smooth) hu.compact).work scene 0).trans hw
  change RN.Start.One s.L c R.X v (periodize s.L u)
  refine ⟨?_, per_room scene hr hu.smooth, _, hu, (m.pullTwo_carry 0 v).symm, ?_⟩
  · rw [coordDivergence_periodize scene.pos (tiny_room scene) hr, hu.div, periodize_zero]
  · rw [sub_self]; exact fun _ _ => JetBoundAt.zero.weaken (by spend [])

lemma relaunch {R₀ : Entry.Register} (hR : R₀.Core c (W p) f.launch)
    {u} (hu : RN.Start.One s.L c R₀.X R₀.ξ u) {π} (h : Impulse c π) :
    ∃ R, Registered s c f R ⟨u, periodize s.L (carry R₀.X (curl π)), 0⟩ ∧ Pairs c R 1 π := by
  let R := { R₀ with first := curl π, second := 0 }
  have hw : 0 ≤ Entry.tiny (W p) := by unfold Entry.tiny; positivity
  have hz : Entry.Seal c 0 := ⟨fun _ _ _ => rfl, coordDivergence_op.zero, contDiff_const⟩
  have hp : Strip c (fun _ => π) := ⟨h.price.good scene.ok, h.wall⟩
  have hc : Entry.Seal c (curl π) :=
    ⟨hp.rot.compact, funext fun _ => coordDivergence_curl
      ((hp.good.smooth 0).contDiffAt.of_le (by decide)), hp.rot.good.smooth 0⟩
  have ez : carry R₀.X 0 = 0 := by funext; simp [carry, pullTwo]
  have zs := register_periodic scene hR hz
  rw [ez, periodize_zero] at zs
  refine ⟨R, ?_, ?_⟩
  · exact ⟨⟨hR.d, hR.compact, hR.sealed, hR.close⟩, ⟨hc, h.curl.weaken (by spend [])⟩,
      ⟨hz, .zero' (by spend [])⟩, ⟨hu, register_periodic scene hR hc, zs⟩⟩
  · rw [Pairs, one_smul]
    have cut : Entry.Offcut c (W p) 0 := ⟨.zero' hw, hz.compact⟩
    refine ⟨by spend [], h, 0, 0, ?_, cut, cut⟩
    simp [R]

lemma direct {π} (h : Impulse c π) :
    ∃ R, Registered s c f R (straight s f π) ∧ Pairs c R 1 π := by
  let R : Entry.Register := ⟨0, f.launch, 0, 0⟩
  have hw : 0 ≤ Entry.tiny (W p) := by unfold Entry.tiny; positivity
  have hl : Entry.Seal c f.launch := ⟨scene.launch_kept, scene.woven.closed, scene.woven.launch⟩
  have hR : R.Core c (W p) f.launch := by
    refine ⟨PlusBall.zero.weaken hw, fun _ _ _ => rfl, hl, ?_⟩
    change Ball _ _ _ (fun _ => f.launch - _) _
    rw [sub_self]; exact .zero' hw
  have hx : R.X = id := add_zero _
  have ix : invFun id = (id : R3 → R3) := funext (leftInverse_invFun injective_id)
  simpa only [straight, hx, carry, ix, pullTwo_id] using
    relaunch scene hR (register_periodic scene hR hl) h

end

/-! ## Rough movie and report

Apply the solver and validation theorems.

For the sharper reading of the first variation:
* furnish unit price credentials on the actual input,
* read the resulting report and momentum,
* establish `Relates` for that report with the **exact** impulse model,
  via the impulse parameterization and upgrade.

Up to this point we're before the conversion of the report by gauge change.
-/

variable {p : CostBounds} {s : Schedule} {c : Camera p} {f : Staff} (scene : RN.Model s c f)

section
variable {b : Chamber.Load} {h : Wind} [p.Ready]

include scene

lemma TargetR.cost (hh : TargetR s c f b h) : VX.SpaceCost s c f 0 b.H (p.a 860) := by
  obtain ⟨g, hg, j⟩ := hh.ambient
  refine ⟨h + g, hh.model.regular.add hg scene.pos, fun t ht k =>
    ((hh.model.gevrey t ht k).add (j.gevrey t ht k)).weaken (by unfold VX.small; spend []),
    fun t ht => ?_, fun t ht => ?_, fun t ht x hx => ?_⟩
  · rw [Pi.add_apply, ← sub_sub]
    exact (j.rough t ht).weaken (by unfold VX.small; spend [])
  · rw [Pi.add_apply, ← sub_sub]
    exact (j.outer t ht).weaken (by unfold VX.small; spend [])
  rw [Pi.add_apply, Pi.add_apply, ← sub_sub]
  exact j.tiny t ht x hx

lemma TargetR.breeze (hh : TargetR s c f b h) (hb : b.Reg s.L s.I) :
    VX.Breeze s c f (W p) b b.H := by
  have hc := hh.cost scene
  refine ⟨hc, hh.speed, fun t ht => (hh.visc t ht).trans (by spend []), hb.ambient,
    fun t ht x => ((RN.Audit.space (Nat.zero_le _) scene.pos hc hb.ambient).le t ht x).trans
      (by spend []), fun t _ => ?_⟩
  simp only [sub_self, intervalIntegral.integral_zero]
  exact (JetBoundOn.sup_le (fun _ _ => JetBoundAt.zero) univ_nonempty).trans
    (by unfold VX.small; spend [])

omit scene

/-! ### Relating the report -/

variable [KernelTheory] [KernelLaw p] [ThermalLaw p] [ReturnLaw p]
  (st : Panel s c f) [Z.RatesCZ p] (models : Models s c f)
include st models

lemma relate {π m q} (hπ : Impulse c π)
    (hh : TargetR s c f b h) (hb : b.Reg s.L s.I)
    (hm : RN.Rigorous s c f (W p) π b.H b.H m)
    (hq : RN.Tags s f (W p) m q) :
    Relates p s f q (model c f π h) := by
  have scene := st.toModel
  obtain ⟨n, hn, close⟩ := (I.showPanel st).shadow hπ hh.model
    hb.ambient hh.ambient hm
  have hi := shadow_close scene (models.plays hπ (hh.model.test scene.pos)) hn
    ⟨hm.price.good st.ok, hm.compact⟩ close
  intro t ht y
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
    ((add_le_add (hq t ht y) (hi t y)).trans (by unfold VX.voucherError; spend []))

end

/-! ## Putting the pieces together -/

section
variable [p.Ready]

lemma viscosity_floor {a} (ha : Weather s c f a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ s.I, δ ≤ a.ν t := by
  have hi : VX.small (W p) ≤ 0.5 := by unfold VX.small; spend []
  refine ⟨0.5 / p.V ^ 2, by spend [], fun t ht => (div_le_iff₀ (by spend [])).mpr ?_⟩
  linarith only [(abs_le.mp ((ha.visc t ht).trans hi)).1]

variable [KernelTheory] [KernelFees p] [Z.RatesCZ p]
variable [RN.SolverLaw p]
variable [KernelLaw p] [ThermalLaw p] [ReturnLaw p]

/-- BRC persistence, by two readings of the solver result:
we validate once and retain that one movie throughout; then for
each test we compare its linearized fields via the certified
report delivered by the sharper (unit) reading. -/
lemma brc (st : Panel s c f)
    (exactModel : Models s c f) : ML.Right s c f := by
  intro l R d hl hd
  obtain ⟨n, receipt⟩ := RN.receipt st.toStage st.coerces hl hd
  have rev := receipt.coarse
  refine ⟨n, rev, receipt.begins, captures st hl rev receipt.tails, ?_⟩
  intro r π h pair hh
  have hi := pair.impulse
  have scene := st.toModel
  have hb := (Chamber.linearized_smul rev.quadratic.toLinearized r).reg₁
  obtain ⟨m, q, rig, hq, tags⟩ := receipt.sharpen pair.1 (hh.breeze scene hb) pair.2
  have relation := relate st exactModel hi hh hb rig tags
  have test := hh.model.test scene.pos
  exact overlay st hl rev hh (exactModel.plays hi test) (exactModel.controls hi test)
    hq relation

lemma calculate [Chamber.Families] : Calculation p := by
  intro s c f stage coerces div
  have st := panel stage coerces div
  have ref := st.toReference
  have sc := ref.toModel
  have iv := I.showPanel st
  have m := models sc iv
  refine ⟨ref, stage.propels.jac, m, direct sc, relaunch sc, ?_⟩
  intro l R d hl hd
  obtain ⟨n, hn, fee, read⟩ :=
    ML.passToLimit st m (brc st m) hl hd
  exact ⟨n, hn, hn.actual sc.pos sc.ab hl.base.toProper hl.first.toProper hl.second.toProper
    (viscosity_floor hl.base) hd.physical.base.smooth hd.physical.first.smooth
    hd.physical.second.smooth, fee, read⟩

end

/-- At appropriate prices, every stage passing the coercion and divergence
tests has persistence. -/
public theorem persistence [KernelTheory] [KernelLawTheory] [ReturnLawTheory]
    [RN.SolverLawTheory] [Chamber.Families] : Provided Calculation := by
  have prices := provided_ready.and (kernel_fees.and Z.ratesCZ)
  have impulse := KernelLawTheory.provided.and
    (provided_thermal.and ReturnLawTheory.provided)
  apply (prices.and (impulse.and RN.SolverLawTheory.provided)).mono
  rintro p ⟨⟨_, _, _⟩, ⟨_, _, _⟩, _⟩
  exact calculate

end PressureFeedback.ChamberPersistence

end

end OAI.MathematicalPhysics.NavierStokes
