module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Bleaching.Wash
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.Calculus.JetBounds.LieDerivativeBounds

/-!
# Observation (real evolutions)

Convert bootstrap estimates to the screen prices required for
Purify's projector. In particular:

* Stage-wide velocity and strain-in-chart bound from exterior
  cone, paying the actual bleach factor for non-load cards
  (`watts` is needed on talk).
* Cold edge.
* Splitting the driving field.

After stripping the active self-advection, the parked velocities
have Gevrey jet bounds (from tail BS), up to a residual very small
through order two near our stage. This is why we want the very deep
localization for parked cargos, but never charge spectral precision to
localization of Active.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Phys.Bleaching.Slot

open Filter Set
open scoped Topology ContDiff FastVector

open Purify Purify.Executive Metric LP LocalizedVorticity.Lens

variable {d : Rigging} {r : Slot d}

open scoped Prices

/-- Whole real stroke after bootstrap. -/
structure Flight (r : Slot d) (f : Lamps r) (s : Stack ℝ) (ν : ℝ) (q v : VF ℝ) : Prop
    extends r.Trial s ν q v r.b where
  passed {t} : t ∈ r.c.I → r.Test f s ν q v r.b t

abbrev rig (r : Slot d) (s : Stack ℝ) :=
  r.c.rig r.S d.L s.A.m
abbrev pair (r : Slot d) (s : Stack ℝ) :=
  r.S.pair r.z r.F s.A.m
abbrev sight (r : Slot d) (s : Stack ℝ) (t X) :=
  let w := (r.rig s).vel t ∘ r.place t
  ‖w X‖ + ‖fderiv ℝ w X‖

namespace Flight
variable {f : Lamps r} {s : Stack ℝ} {ν : ℝ} {q v : VF ℝ} {t : ℝ}
variable (h : r.Flight f s ν q v)
include h

lemma rot (ht : t ∈ r.c.I) : curl ((r.rig s).m t) = s.A.w t :=
  h.runs.reg.A.curl_eq _ ht

lemma vel (ht : t ∈ r.c.I) : (r.rig s).vel t = s.A.u d.L t := by
  rw [Projector.vel, h.rot ht]; rfl

lemma collar (ht : t ∈ r.c.I) {x} (lo : d.L / 10 ≤ ‖x‖) (hi : ‖x‖ ≤ d.L / 2) :
    ‖curl ((r.rig s).m t) x‖ ≤ d.p.V ^ (-100 : ℝ) := by
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox h.Lpos x
  rw [h.rot ht, ← (h.runs.reg.A.w.per t ht).perShift x k]
  refine ((h.passed ht).outer_active hk ?_).2.trans (by payfund [h.dust])
  rintro ⟨X, hX, he⟩
  have size := h.place_size t hX
  rw [he, ← perDist_zero_of_mem_perBox hk, (isPer_perDist _ _).perShift,
    perDist_of_dist_le (by simpa using hi), dist_zero_left] at size
  payfund [lo, size, h.ok.length_lower]

lemma pair_ok (ht : t ∈ r.c.I) (X) {c}
    (bx : r.cellRed s.A t X ≤ d.p.a * d.h ^ 3 * c ∧
      r.cellBlue s.A t X ≤ d.p.a * c)
    (j) : ‖(r.pair s t).get j X‖ ≤ c := by
  simp only [cellRed, cellBlue, ofRealMat_real] at bx
  have roll {z : R3} {a : ℝ} (ha : 0 < a) (hz : ‖z‖ ≤ a * c) : ‖a⁻¹ • z‖ ≤ c := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact (inv_mul_le_iff₀ ha).mpr hz
  cases j
  · change ‖(d.p.a * r.z.h ^ 3)⁻¹ • transp (r.D t X) (s.A.m t (r.place t X))‖ ≤ _
    rw [h.pitch]
    exact roll (by payfund [h.hpos]) bx.1
  · change ‖d.p.a⁻¹ • (r.D t X).inverse (curl ((r.rig s).m t) (r.place t X))‖ ≤ _
    rw [h.rot ht]
    exact roll (by payfund []) bx.2

lemma edge (ho : r.c.o ≠ .finish) :
    PairBound (r.pair s r.b) (r.S.dom \ r.B) (cold d.p) := by
  rintro j X ⟨hX, out⟩
  have off : r.place r.b X ∉ r.place r.b '' r.B :=
    fun ⟨_, hy, he⟩ => out (h.inj ho r.b he ▸ hy)
  have tail := (h.passed h.right).exit_active.tail _ (h.place_mem r.b hX) off
  have jac : ‖r.D r.b X‖ ≤ _ ∧ ‖(r.D r.b X).inverse‖ ≤ _ := h.jac h.right hX
  refine h.pair_ok h.right _ ⟨?_, ?_⟩ j
  · refine (dual_cost ..).trans ?_
    payfund [jac.1, tail.1, h.ok.pitch, h.dust]
  · refine (act_cost ..).trans ?_
    payfund [jac.2, tail.2, h.dust]

variable [KernelTheory] [SonarLaw d.p ℝ]

lemma sight_bound (ht : t ∈ r.c.I) {w} (g : r.Focus t w) {X} (hX : X ∈ r.S.dom) :
    r.sight s t X ≤ d.p.tierBudget 202000 * r.amp * r.z.N0 / d.p.V * bleach d.p d.h w := by
  have diff : DifferentiableAt ℝ (r.place t) X :=
    ((h.regular.smooth_place r.F t).contDiffAt (h.stage.domain.mem_nhds hX)).differentiableAt
      (by simp)
  have reg := (h.runs.reg.A.w.biotSavart h.Lpos).contDiff ht
  unfold sight
  rw [h.vel ht]
  dsimp only
  rw [fderiv_comp X _ diff]
  exact (h.passed ht).cell_speed g hX
  exact reg.differentiable (by decide) _

lemma watts (ho : r.c.o = .talk) (ht : t ∈ r.c.I) {w}
    (he : r.S.View d.p r.z.h r.F t w) {X} (hX : X ∈ r.S.dom) :
    r.sight s t X ≤ d.p.D ^ (-0.4 : ℝ) * r.z.N0 / d.p.V * bleach d.p r.z.h w := by
  rw [h.pitch] at he ⊢
  obtain ⟨_, g⟩ := h.focus ht
  refine (h.sight_bound ht g hX).trans ?_
  payfund [g.compare he hX, h.cost_nonload (by simp [ho]), h.pitch, h.hpos, g.ord, he.ordered.pos]

lemma valid (drive : ∃ vel err, (r.rig s).Driven d.p ν vel err) :
    (r.rig s).Valid r.z r.c.o r.c.loading where
  L := ⟨(h.ok.arena full).lo, h.ok.length.trans (by payfund [])⟩
  time := ⟨sub_nonneg.mpr h.lt.le, h.card.time.2⟩
  pose := h.card.pose
  isLoad hf := (h.card.first hf).2
  cart := h.cart
  toRegular := h.card.screen.toRegular
  reg := h.runs.reg.A.m.of_le (by decide)
  crude ht := ((h.runs.reg.A.m.slice _ ht).bcNorm_mono h.Lpos (by decide)).trans
    ((h.passed ht).high.A.1.trans (by payfund []))
  driven := ⟨ν, drive⟩
  bound ht j _ hX := h.pair_ok ht _ ((h.passed ht).cell hX) j
  speed ht _ hX := by
    obtain ⟨_, g⟩ := h.focus ht
    refine (h.sight_bound ht g hX).trans ?_
    payfund [r.charge_saves, h.pitch, h.hpos, g.ord, g.cap.bleach_le]

lemma observe (drive : ∃ vel err, (r.rig s).Driven d.p ν vel err) :
    Observation (r.rig s) r.z r.c.o r.c.loading where
  valid := h.valid drive
  collar _ _ ht _ := h.collar ht
  watts ho _ ht _ he _ := h.watts ho ht he

end Flight

/-! ## Driving field -/

variable {f : Lamps r} {s : Stack ℝ} {ν : ℝ} {q v : VF ℝ} {t : ℝ}

/-- Far-field contribution to a parked velocity. -/
def horizon (d : Rigging) (c : Cargo ℝ) : VF ℝ :=
  c.u d.L - c.u 1

structure Allow (p : TierBudgets) : Prop where
  tail : TailBS.C ≤ p.tierBudget 0
  bs : chamberBSC ≤ p.tierBudget 0
  interp : interpCost 1 ≤ p.tierBudget 0

lemma allow : ∀ᶠ p in funded, Allow p := by
  filter_upwards [pennies TailBS.C, pennies chamberBSC, pennies (interpCost 1)]
    with _ a b c using ⟨a, b, c⟩

variable [KernelTheory]

lemma horizon_reg {c : Cargo ℝ} (hr : r.Good) (hc : c.Reg 4 d.L r.c.I) :
    CxRPer 4 d.L (horizon d c) r.c.I :=
  ((hc.w.biotSavart hr.Lpos).sub (hc.w.lin0 hr.Lpos (BUCLin.biotSavart zero_lt_one))).cxRPer
    hr.Lpos isCompact_Icc

abbrev scale (p : TierBudgets) := (p.tierBudget 229000)⁻¹

namespace Parked

variable {c : Cargo ℝ} (a : r.Parked c t) (hr : r.Good) (h : Allow d.p)
include a hr h

lemma horizon_jet (x) (k) :
    JetBoundAt k 2 (scale d.p) (horizon d c t) x (d.p.V ^ (-1.2 : ℝ)) := by
  have j := TailBS.jetNorm zero_lt_one (hr.ok.arena full).lo
    ((a.reg.m.contDiff (mem_singleton _)).of_le (by decide))
    (x := x) (fun y _ => (a.box y).1) k
  change JetBoundAt _ _ _ (biotSavart d.L _ - biotSavart 1 _) _
    (_ * (1 + Real.log (d.L / 1)) * _) at j
  rw [a.reg.curl_eq t (mem_singleton _), div_one d.L] at j
  refine (j.shrink (by payfund [TailBS.one_le, h.tail])).weaken ?_
  have lo : 1 ≤ d.L := (hr.ok.arena full).lo
  payfund [log_cost d.p 0 lo (by payfund [hr.ok.length]), TailBS.one_le, h.tail]

/-- Near part is tiny through order two away from apron:
  interpolate value bound with crude fourth-order bound. -/
lemma residual {x} (hx : x ∉ r.apron) :
    JetBoundAt 2 1 1 (c.u d.L t - horizon d c t) x (d.p.bond 155800)⁻¹ := by
  have hi : JetBoundOn (2 * 2) 1 1 (c.u 1 t) (closedBall x 1) (d.p.tierBudget 297000) := by
    let w : BUC 4 R3 R3 := (a.reg.w.slice t (mem_singleton _)).buc hr.Lpos
    have hb : ‖w‖ ≤ d.p.tierBudget 296000 := a.high.2
    intro y _
    exact ((BUC.bsCLM zero_lt_one w).jetAt y).weaken
      ((BUC.norm_bsCLM_apply_le ..).trans (by payfund [hb, chamberBSC_pos, h.bs]))
  have lo y (hy : y ∈ closedBall x 1) : ‖c.u 1 t y‖ ≤ TailBS.C * 1 * (2 * frost d.p) := by
    refine TailBS.near_le zero_lt_one fun z hz => a.ice hx (mem_closedBall.mpr ?_)
    exact (dist_triangle _ y _).trans ((add_le_add hz hy).trans (by norm_num))
  rw [horizon, Pi.sub_apply, sub_sub_cancel]
  exact (hi.interp_half zero_lt_one lo).weaken
    (by payfund [TailBS.one_le, h.tail, interpCost_pos 1, h.interp])

end Parked

namespace Flight

/-- Exact split: reference + background + residual. -/
structure Split (r : Slot d) (w g e : VF ℝ) : Prop where
  split : ∀ t ∈ r.c.I, w t = r.F.velocity t + g t + e t
  reg : CxRPer 4 d.L g r.c.I
  regE : CxRPer 4 d.L e r.c.I
  main : ∀ t ∈ r.c.I, ∀ X ∈ r.S.dom, ∀ k,
    JetBoundAt k 2 (scale d.p) (g t) (r.place t X) (d.p.T ^ (-0.98 : ℝ) / d.p.V)
  small : ∀ t ∈ r.c.I, ∀ X ∈ r.S.dom,
    JetBoundAt 2 1 1 (e t) (r.place t X) (d.p.bond 155700)⁻¹

variable (h : r.Flight f s ν q v)
include h

lemma split [SonarLaw d.p ℝ]
    (fee : Allow d.p) (hs : Shine d r.c.I q) :
    ∃ g e, Split r (strip d s v) g e := by
  obtain ⟨b, hb, j⟩ := hs
  refine ⟨b + horizon d s.S + horizon d s.P,
    q - b + (s.S.u d.L - horizon d s.S) + (s.P.u d.L - horizon d s.P),
    ?_⟩
  have rs := horizon_reg h.toGood h.runs.reg.S
  have rp := horizon_reg h.toGood h.runs.reg.P
  refine ⟨?_, (hb.add rs h.Lpos).add rp h.Lpos, ?_, ?_, ?_⟩
  · intro t ht
    have eq := (h.passed ht).strip_eq
    have id : ofRealVec ℝ ∘ d.H t = d.H t := by ext; simp
    rw [overlay, id] at eq
    rw [sub_eq_iff_eq_add.mp eq, h.velocity ht]
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  · have us := (h.runs.reg.S.w.biotSavart h.Lpos).cxRPer h.Lpos isCompact_Icc
    have up := (h.runs.reg.P.w.biotSavart h.Lpos).cxRPer h.Lpos isCompact_Icc
    exact ((h.runs.mantle.reg.sub hb h.Lpos).add (us.sub rs h.Lpos) h.Lpos).add
      (up.sub rp h.Lpos) h.Lpos
  · intro t ht X _ k
    have test := h.passed ht
    have J := ((j t ht).1 k (r.place t X) trivial).shrink (s := scale d.p) (by payfund [])
    exact ((J.add (test.parked_spec.horizon_jet h.toGood fee _ _)).add
      (test.parked_pilot.horizon_jet h.toGood fee _ _)).weaken (by payfund [])
  · intro t ht X hX
    have test := h.passed ht
    have apart : r.place t X ∉ r.apron := h.apart (t := t) ⟨X, hX, rfl⟩
    have J := (j t ht).2 _ (mem_closedBall_zero_iff.mpr
      ((h.place_size t hX).trans (by payfund [])))
    exact ((J.add (test.parked_spec.residual h.toGood fee apart)).add
      (test.parked_pilot.residual h.toGood fee apart)).weaken (by payfund [])

abbrev clean (d : Rigging) (ν : ℝ) := |d.p.V ^ 2 * ν - 1| ≤ d.p.V ^ (-0.001 : ℝ)

omit [KernelTheory] in
/-- Charge the Lie derivative along the residual to projector error. -/
lemma driven {g e} (b : Split r (strip d s v) g e) (visc : clean d ν) :
    (r.rig s).Driven d.p ν g (fun t x => -lieOne (e t) (s.A.m t) x) where
  visc := visc
  reg := b.reg.of_le (by decide)
  jet ht k _ hX := b.main _ ht _ hX k
  err_reg := (b.regE.bil (h.runs.reg.A.m.cxRPer h.Lpos isCompact_Icc) h.Lpos
    BUCBil.lieOne (by decide) (by decide)).neg h.Lpos
  err_tiny {t} ht X hX := by
    have m := ((h.runs.reg.A.m.slice _ ht).jetOn h.Lpos (r.place t X) trivial).weaken
      (h.passed ht).high.A.1
    have j := ((b.small _ ht _ hX).lieOne (k := 1) (m.order (by decide)) zero_lt_one).neg
    refine (add_le_add j.norm_le (j.curl (k := 0) zero_lt_one).norm_le).trans ?_
    norm_num [pdCost]
    payfund []
  impulse := by
    refine HasDtR.congr h.runs.active.m (fun _ _ => rfl) ?_
    intro t ht
    funext x
    have diff : DifferentiableAt ℝ (r.F.velocity t + g t) x := by
      rw [h.velocity ht]
      exact (((h.ok.arena r.session).reg.slice t ht).smooth.differentiable (by simp) x).add
        ((b.reg.slice t ht).smooth.differentiable (by decide) x)
    have add : lieOne ((v - s.A.u d.L) t) (s.A.m t) x =
        lieOne (r.F.velocity t + g t) (s.A.m t) x + lieOne (e t) (s.A.m t) x := by
      rw [← strip, b.split t ht]
      exact lieOne_op.add_left diff
        ((b.regE.slice t ht).smooth.differentiable (by decide) x) _
    dsimp only
    rw [h.vel ht, h.rot ht, add]
    rw [add_comm _ (-lieOne _ _ _), ← add_assoc, ← sub_eq_add_neg, ← sub_add_eq_sub_sub]
    rfl

end Flight

theorem real_law (p : TierBudgets)
    [SonarLaw p ℝ]
    (fee : Allow p) : RealLaw p where
  project {d} he {r} hr {s ν q v} en ru shine visc := by
    subst p
    obtain ⟨f⟩ := hr.lamps
    have trial : r.Trial s ν q v r.b := ⟨hr, en, ru⟩
    have h : r.Flight f s ν q v := ⟨trial, fun ht => trial.tested f ht⟩
    obtain ⟨g, e, b⟩ := h.split fee shine
    exact ⟨h.observe ⟨_, _, h.driven b visc⟩, h.edge⟩

omit [KernelTheory] in
theorem _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Bleaching.Law.eventually
    [ImpulseTheory] (K : Type) [RCLike K] :
    ∀ᶠ p in funded, Law p K := by
  filter_upwards [SonarLaw.eventually K] with p _ using bleach_law p

omit [KernelTheory] in
theorem _root_.OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Bleaching.RealLaw.eventually
    [ImpulseTheory] :
    ∀ᶠ p in funded, RealLaw p := by
  filter_upwards [SonarLaw.eventually ℝ, allow] with p _ fee using real_law p fee

end VorticityPreparation.LayerGeneration.Phys.Bleaching.Slot

end

end OAI.MathematicalPhysics.NavierStokes
