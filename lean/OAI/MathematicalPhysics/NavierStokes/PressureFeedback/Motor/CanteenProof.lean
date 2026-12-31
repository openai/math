module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Canteen
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Press
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.LayerReadouts
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Enter
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Near

/-!
# Canteen pricing

Inputs to layers and stress charges for the Paper III solver.
See `Canteen` for the main interface.

* Deformation input near the reference deformation,
  priced on the restricted patch.
* Pricing compact stress from that patch, even when charged back
  on the full workspace enlarged through time.
* Offers and coupons for a whole tray. This allows for instance
  telescoping through the layers and charging each error at its
  appropriate account radius.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open GaugeSpace SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Motor

open Analysis.AsymptoticField StressInverse MovingDomain Set PressureFeedback NonlinearStack
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise
open Real (exp log)

/-! ## Frame pricing

In K star tests are demanded of position and relative velocity,
*not* of velocity. The reference position obeys the tests. The
relative convention uses that reference vorticity vanishes on the
layer patch. The patch is stable under small movements, so the
correction field on the new motion is curl-free there.
-/

section Frame

variable [Scale] [Params] {I : Type} [Fintype I] [DecidableEq I]
variable {J : ℕ} {w : World I} {d : ProbeBudget} {l : Pantry w} {s : Score w J}

variable {M N : DifferentialLayer.Mat3 w.Sym} {u : Vec} {a p : ℝ}
variable {v : Vec} {b : ℝ}
variable (m : Arena d l) (c : d.Climate)

/-! ### Relative velocity -/

def initial (d : ProbeBudget) : Vec := if d.tier = .K then 0 else MovingDomain.dot d.Y
def coasting (d : ProbeBudget) (v : Vec) := MovingDomain.dot (root d v) - correction d v

section

omit [Params] in
theorem frame_initial (p) :
    MovingDomain.frame (initial d) p = if d.tier =
      .K then 0 else MovingDomain.frame (MovingDomain.dot d.Y) p := by
  unfold initial
  split
  · exact MovingDomain.jacobianWithin_const 0
  · rfl

include c

theorem initial_lineExtensionBound :
    MovingDomain.LineExtensionBound d.eraLedger (initial d) d.tier.G := by
  unfold initial
  split
  · exact (LineExtensionBound.zero _).mono (Real.exp_pos _).le
  · exact c.belt.velocity.restrict c.era_sheet

variable (r : Ride d v b)
include r

omit c in
theorem coasting_K (hk : d.tier = .K) :
    EqOn (coasting d v) (relative d v) d.eraLedger.dom := by
  intro p hp
  rw [coasting, correction, ite_eq_left hk, Pi.sub_apply, r.dot hp, Pi.add_apply,
    add_sub_cancel_left]

omit c in
theorem change_u [HarmonicTransfer.FarApart] :
    MovingDomain.LineExtensionBound d.eraLedger (coasting d v - initial d)
      (b * d.tier.resolution ^ 4) := by
  unfold initial
  split
  · rw [sub_zero]
    exact (r.relative_v.congr (coasting_K r ‹_›)).mono
      (by ratify d.tier [r.relative_v.nonneg])
  · rw [coasting, correction, ite_eq_right ‹_›, sub_zero]
    exact r.velocity

theorem coasting_lit : d.Starry (coasting d v) := by
  by_cases hk : d.tier = .K
  · intro s hs
    have fit := c.layout.epoch.fit hs
    exact (r.lit.2 s hs).congr fit.stable ((coasting_K r hk).mono fit.sub)
  · exact c.starry hk

end

include c in
theorem curl_correction (r : Ride d v b) (h : Matches d s l) :
    ∀ p ∈ w.U ×ˢ w.W, MovingDomain.curlY (root d v) (correction d v) p = 0 := by
  intro p hp
  unfold correction
  split
  · have hp' := h.patch.theater.sub hp
    have hq := c.era_sheet.dom (r.drift.maps hp')
    exact (MovingDomain.curlY_comp (r.drift.Q.regAt hp') (r.drift.Q.det _ hp') (c.move.regAt hq)
      (c.move.reg_dot.regAt (c.move.nhds hq))).trans <|
      h.vacuum ‹_› _ ⟨hp.1, by
        have hx := h.patch.theater.move hp.1 hp.2
          ((r.drift.near.bound c.layout.epoch hp').trans_lt r.wind_ok.lt)
        rwa [add_sub_cancel] at hx⟩
  · exact MovingDomain.curlY_const _

/-! ### Writing frames as angle-independent symbols -/

/-- `M` stores ∇u. The loan will allow pricing by the column test. -/
structure Input (d : ProbeBudget) (u : Vec) (M : DifferentialLayer.Mat3 w.Sym) : Prop where
  filed : MovingDomain.HasLineExtensionBound d.eraLedger u
  lit : d.Starry u
  read : EqOn (fun p => SymbolAlgebra.A.mat (w.here p) M) (aside (MovingDomain.frame u)) w.S

theorem Input.pref {s : Score w J} (h : Input d u M) (hw : w.OK) :
    DifferentialLayer.MPred (s.stack.pref 0) M :=
  fun i j => hw.pref_of_indep
    (hw.indep_of_aside (f := fun p => MovingDomain.frame u p i j)
      (fun _ hp => congrArg (fun m => m i j) (h.read hp)))

include m

theorem field {p : SymbolAlgebra.Pt I} (hp : p ∈ w.S) : (p.1, p.2.1) ∈ d.eraLedger.dom :=
  m.patch.theater.sub ⟨hp.1, hp.2.1⟩

theorem Input.sub {v : Vec} (h : Input d u M) (k : Input d v N) :
    Input d (u - v) (M - N) where
  filed := (h.filed.loan.sub k.filed.loan).filed
  lit _ hs := (h.lit _ hs).sub (k.lit _ hs)
  read := by
    intro p hp
    dsimp only
    have ok := m.patch.theater.epoch.ok
    have hn := ok.open_dom.mem_nhds (field m hp)
    rw [SymbolAlgebra.A.mat_sub, show SymbolAlgebra.A.mat _ _ = _ from h.read hp,
      show SymbolAlgebra.A.mat _ _ = _ from k.read hp]
    exact (MovingDomain.frame_sub ((h.filed.reg ok.sheet).regAt hn)
      ((k.filed.reg ok.sheet).regAt hn)).symm

theorem analytic {F : 𝓡 → Vec} {G : 𝓡 → DifferentialLayer.Mat3 w.Sym}
    (h : ∀ z, ‖z‖ < 1 → Input d (F z) (G z)) (hf : Pulse d.eraLedger.dom F) :
    Disc G :=
  have ok := m.patch.theater.epoch.ok
  m.patch.ok.world.disc_mat_iff.mpr fun _ hp =>
    (hf.frame ok.open_dom (fun z hz => (h z hz).filed.reg ok.sheet) _ (field m hp)).congr
      fun z hz => ((h z hz).read hp).symm

variable [HarmonicTransfer.FarApart]
include c

omit m in
theorem columns (hu : MovingDomain.LineExtensionBound d.eraLedger u a) :
    MovingDomain.LineExtensionBound d.eraLedger (MovingDomain.frame u) (a * d.tier.resolution) :=
  frame_lineExtensionBound c.layout.epoch.ok hu (Real.exp_pos _).le c.cap_asymptoticUnitVec

theorem exp_r {t} (ht : t ∈ w.U) : exp (l.r t) ≤ d.tier.resolution := by
  rw [m.depth t ht]
  split
  · rename_i he
    have hc := c.depth he
    have hu : t ∈ d.eraLedger.clock.dom := m.patch.theater.dom.symm ▸ ht
    rw [Real.exp_log (zero_lt_one.trans_le (hc.lo t hu))]
    exact hc.hi t hu
  · ratify d.tier []

variable [PantryAPI]

theorem write (hu : MovingDomain.HasLineExtensionBound d.eraLedger u) (hu' : d.Starry u) :
    Input d u (w.writeM (aside (MovingDomain.frame u))) :=
  ⟨hu, hu', fun _ => m.patch.ok.world.writeM_apply
    (m.patch.nice_aside (columns c hu.loan).filed)⟩

theorem start_y : Input d d.Y (anchor d w).1 :=
  write m c (c.belt.position.restrict c.era_sheet).filed c.chart_glass.lit

theorem start_v : Input d (initial d) (anchor d w).2 := by
  simp only [initial, anchor]
  split
  · exact ⟨(LineExtensionBound.zero _).filed, fun _ _ => Lit.const _,
      fun _ _ => (SymbolAlgebra.A.mat_zero _).trans (MovingDomain.jacobianWithin_const 0).symm⟩
  · exact write m c (c.belt.velocity.restrict c.era_sheet).filed (c.starry ‹_›)

section
variable (r : Ride d v b)
include r

theorem run_y : Input d (root d v) (motor d w v).1 :=
  write m c ((r.position.add (start_y m c).filed.loan).filed.congr
    (fun _ _ => (sub_add_cancel _ _).symm)) r.lit.1

theorem run_v : Input d (coasting d v) (motor d w v).2 :=
  write m c (((change_u r).add (initial_lineExtensionBound c)).filed.congr
    (fun _ _ => (sub_add_cancel _ _).symm)) (coasting_lit c r)

theorem file_correction : MovingDomain.HasLineExtensionBound d.eraLedger (correction d v) :=
  (((r.velocity.add (c.belt.velocity.restrict c.era_sheet)).sub
      (run_v m c r).filed.loan).filed.congr
    (fun _ _ => by simp [coasting, root]))

end

theorem motor_pulse {v : 𝓡 → Vec}
    (r : ∀ z, ‖z‖ < 1 → Ride d (v z) b)
    (p : PulseCruise d.eraLedger.dom d.launch d.Y v) :
    (Mark.analytic _).defo.ok (motor d w ∘ v) := by
  refine Mark.ana.defo.iff.mpr
    ((analytic m (fun z hz => run_y m c (r z hz)) p.position).prodMk
      (analytic m (fun z hz => run_v m c (r z hz)) ?_))
  by_cases hk : d.tier = .K
  · exact fun _ hp => (p.relative_v _ hp).congr fun z hz =>
      (coasting_K (r z hz) hk hp).symm
  · simp only [coasting, correction, ite_eq_right hk, sub_zero]
    exact p.velocity

/-! ### Cost -/

variable [EpochAPI]

omit c [HarmonicTransfer.FarApart] in
theorem Input.cost (h : Input d u M)
    (ha : MovingDomain.LineExtensionBound d.eraLedger (MovingDomain.frame u) a)
      (hp : ∀ t ∈ w.U, a * exp (l.r t) ≤ exp p) :
    (l.stock.columns 0).B M p := by
  refine m.patch.columns_aside m.tame h.read ha.filed
    (fun _ hs => Lit.of_entry fun i j =>
      ((h.lit _ hs).dirDerivWithin_slice
        (m.patch.theater.epoch.fit hs) h.filed (asymptoticUnitVec j)).apply i)
    (fun t ht j => ((ha.day t).col j).mono ?_)
  rw [Pantry.price, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) ha.nonneg) (hp t ht)
  have := m.patch.ok.nonneg t ht
  unfold Pantry.weight LayerSplice.tilt
  split <;> push_cast <;> linarith

theorem Input.coarse (h : Input d u M)
    (ha : MovingDomain.LineExtensionBound d.eraLedger u a) (hp : a * d.tier.resolution ^ 2 ≤ exp p) :
    (l.stock.columns 0).B M p :=
  h.cost m (columns c ha) fun _ ht => by trop [ha.nonneg, hp, exp_r m c ht]

theorem baseFrame : BaseFrame d l where
  read _ hp := ⟨(start_y m c).read hp, ((start_v m c).read hp).trans (frame_initial _)⟩
  loc := ⟨(start_y m c).pref m.patch.ok.world, (start_v m c).pref m.patch.ok.world⟩
  cost {p} hp :=
    have h : d.tier.G * d.tier.resolution ^ 2 ≤ exp p := by ratify d.tier [hp]
    ⟨(start_y m c).coarse m c (c.belt.position.restrict c.era_sheet) h,
      (start_v m c).coarse m c (initial_lineExtensionBound c) h⟩
  exactK hk hp := by
    refine ⟨(start_y m c).cost m (c.belt.jac.restrict c.era_sheet) (fun t ht => ?_), ?_⟩
    · rw [m.depth t ht, ite_eq_right (by rw [hk]; decide), Real.exp_zero, mul_one]
      exact hp
    · simp only [anchor, ite_eq_left hk]
      exact Gauge.zero _

omit m in
theorem feed (h : Matches d s l) (r : Ride d v b) : Fed d s l v b := by
  let m := h.toArena
  have y := run_y m c r
  have k := run_v m c r
  refine {
    loc := ⟨y.pref h.score.world, k.pref h.score.world⟩
    restore := fun hF hv => {
      nice := m.patch.nice_aside y.filed
      niceP := m.patch.nice_aside (file_correction m c r)
      vol := fun _ hp => hv _ (m.patch.theater.sub hp)
      curl := curl_correction c r h
      F := by rw [Score.tagFrame_one h.d0, Score.tagFrame_one h.d0]; exact hF
    }
    near := ?_ }
  intro p hp
  have hb : b * d.tier.resolution ^ 4 * d.tier.resolution ^ 2 ≤ exp p := by
    ratify d.tier [hp, r.relative_v.nonneg]
  exact ⟨(y.sub m (start_y m c)).coarse m c r.position hb,
    (k.sub m (start_v m c)).coarse m c (change_u r) hb⟩

end Frame

/-!
## Stress cargo

Pricing station stresses (and forces) returned from the stack.
A support marker already in bounds at launch makes the slide
safe, even if we must present on larger slices. In E the slot pricing
also gives a weight for stress (only needed pointwise).
-/

section Cargo

variable [Scale] [Params] {d : ProbeBudget} {a b : ℝ} {v : Vec}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Workspace bill for stress or force: ordinary days, stars, compact
to the launch marker. This last condition everywhere, so `full` works. -/
structure Cargo (d : ProbeBudget) (f : ST → E) (a : ℝ) : Prop where
  loan : MovingDomain.LineExtensionBound d.eraLedger f a
  lit : d.Starry f
  mark : MovingDomain.Inside (d.U ×ˢ univ) (d.U ×ˢ MovingDomain.fibre d.K d.launch) f

structure Dish (d : ProbeBudget) (S : Stress) (a : ℝ) : Prop extends Cargo d S a where
  early : d.tier = .E → ∀ p ∈ d.eraLedger.dom, ‖S p‖ ≤ a / d.depth p.1 ^ 4

variable {f : ST → E} {S T : Stress} (c : d.Climate)

theorem Dish.add (h : Dish d S a) (k : Dish d T b) :
    Dish d (S + T) (max a b) where
  loan := h.loan.add k.loan
  lit _ hs := (h.lit _ hs).add (k.lit _ hs)
  mark := h.mark.add k.mark
  early e p hp := by
    rw [Pi.add_apply, ← max_div_div_right (by positivity)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max (h.early e p hp) (k.early e p hp))

section World
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J : ℕ} {w : World I} {l : Pantry w} {s : Score w J}

variable (m : Matches d s l) {p : ℝ}
include c m

theorem carried {F : SymbolAlgebra.Pt I → E} {n : ℤ} (hn : 0 ≤ n)
    (h : l.Paid d.eraLedger d.stars n n F p)
    (hi : ∀ q : SymbolAlgebra.Pt I, q.1 ∈ w.U → q.2.1 ∉ s.core → F q = 0) :
    Cargo d (mute F) (exp p) where
  loan := Loan.mute (h.loan hn (add_nonneg hn hn))
  lit _ hs := (h.lit _ hs).mute
  mark := by
    have hu : d.U = w.U := m.patch.theater.dom
    intro q hq hne
    exact ⟨hq.1, m.core ⟨hu ▸ c.timing.start,
      not_not.mp fun hx => hne (hi (q.1, q.2, 0) (hu ▸ hq.1) hx)⟩⟩

variable [PantryAPI]

theorem cargo {F} (hi : DifferentialLayer.VPred s.Seal F) (h : l.stock.shift.B F p) :
    Cargo d (mute (w.padV F)) (exp p) :=
  carried c m (n := 1) (by decide) (m.patch.payV m.inset hi h)
    fun _ => Score.seal_padV hi

theorem dish {M} (hi : DifferentialLayer.MPred s.Seal M) (h : l.stock.S.B M p) :
    Dish d (mute (w.padM M)) (exp p) := by
  have paid := m.patch.payM m.inset hi (a := 2) (b := 2) h
  refine ⟨carried c m (by decide : (0 : ℤ) ≤ 2) paid (fun _ => Score.seal_padM hi), ?_⟩
  intro e q hq
  have ht := c.epoch.ok.time hq
  have hw := m.patch.theater.dom ▸ ht
  refine ((paid.day _ hw).bound (x := (q.1, q.2, 0)) (c.epoch.ok.day_mem hq)).trans ?_
  have dep := c.depth e
  unfold Pantry.price Pantry.weight Pantry.q
  rw [m.depth _ hw, ite_eq_left e, m.q0, add_zero, Real.exp_sub]
  push_cast
  trop [Real.exp_log (zero_lt_one.trans_le (dep.lo _ ht))]
end World

section
include c

theorem Cargo.inside (h : Cargo d f a) : MovingDomain.Inside d.D d.K f :=
  fun _ hp hne =>
    (c.layout.increase _ (c.ok.time hp) _ left_mem_uIcc).2
      (h.mark ⟨c.ok.time hp, trivial⟩ hne).2

variable [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

theorem Cargo.full (h : Cargo d f a) : MovingDomain.LineExtensionBound d.L f a :=
  (h.loan.blank c.epoch.ok
    (.prod c.open_U c.open_era (c.layout.inlage.slice d.launch)) h.mark).restrict
    c.ok.blank_sub

theorem Cargo.ship (h : Cargo d f a) : d.Ship f :=
  ⟨(h.full c).filed, h.lit, h.inside c⟩

theorem Cargo.reg (h : Cargo d f a) : RegularOn f d.D :=
  (h.full c).reg c.sheet

variable [HarmonicTransfer.FarApart]

theorem Dish.rough (h : Dish d S a) (e : d.tier = .E) : d.Rough S 0 a where
  alpha := ⟨by trop [h.loan.nonneg], fun _ => rfl⟩
  loan := h.full c
  inside := h.inside c
  late n := (n e).elim
  small hp := by rw [e] at hp; nomatch hp
  weighted _ p hp _ := by
    have hp' : p ∈ d.U ×ˢ d.era :=
      (c.layout.nonK (by rw [e]; decide)).2.1 ▸ hp
    have dep := c.depth e
    rw [zero_smul, add_zero]
    exact (norm_deviator_le _).trans ((h.early e p hp').trans (by
      trop [h.loan.nonneg, dep.lo _ (c.ok.time hp)]))

variable [Return.Baseline] [Motorway] [EpochAPI]

theorem Cargo.slid (h : Cargo d f a) (hv : Mild d v b) :
    Cargo d (slide d v f) a :=
  let r := hv.ride c
  ⟨((r.drift.nearBack.carries c.epoch r.wind_ok.lt).pull h.loan).congr slide_era,
    fun _ hs =>
      let fit := c.epoch.fit hs
      (r.drift.nearBack.lit c.epoch r.wind_ok.lt fit (r.litBack _ hs)
        h.loan.filed (h.lit _ hs)).congr fit.stable (slide_era.mono fit.sub),
    hv.slide_inside c (subset_univ _) h.mark⟩

theorem Dish.slid (h : Dish d S a) (hv : Mild d v b) :
    Dish d (slide d v S) a :=
  ⟨h.toCargo.slid c hv, fun e _ hp => by
    rw [slide_era hp]
    exact h.early e _ ((hv.ride c).drift.mapsBack hp)⟩

/-- Motion of the stress. For its depth-weighted part
we could differentiate on each day separately; instead use an
ordinary bill, with room to absorb all weights. -/
theorem Dish.slip (h : Dish d S a) (hv : Mild d v b) :
    Dish d (slide d v S - S) (a * (b * d.tier.speed)) := by
  have r := hv.ride c
  have k := h.slid c hv
  have loan : MovingDomain.LineExtensionBound d.eraLedger
    (slide d v S - S) (a * (b * d.tier.resolution ^ 2)) :=
    ((r.drift.nearBack.offset c.epoch r.wind_ok.lt).diff h.loan).congr
      fun p hp => congrArg (· - S p) (slide_era hp)
  refine {
    loan := loan.mono (by ratify d.tier [h.loan.nonneg, hv.pos])
    lit := fun _ hs => (k.lit _ hs).sub (h.lit _ hs)
    mark := k.mark.sub h.mark
    early := ?_ }
  intro e p hp
  have dep := c.depth e
  exact (loan.bound hp).trans (by ratify e [h.loan.nonneg, hv.pos, dep.lo _ hp.1, dep.hi _ hp.1])

end

/-! ### Billing -/

/-- Present a stress. In E use a rough stress directly; in the other
cases pay its divergence as ordinary (raw) force. -/
def present (d : ProbeBudget) (S : Stress) : Defect :=
  if d.tier = .E then (0, S, 0, 0, 0) else (-MovingDomain.sdivY d.Y S, 0)

theorem present_zero : present d 0 = 0 := by
  unfold present
  split
  · rfl
  · rw [show MovingDomain.sdivY d.Y 0 = 0 from funext fun _ => MovingDomain.sdivY_const _, neg_zero]
    rfl

variable [Return.Baseline]

theorem present_eq (o : d.Office) (S) :
    d.σ (present d S) = d.stress S := by
  unfold present
  split
  · simpa only [zero_smul, add_zero, show ((0, 0, 0) : Receipt) = 0 from rfl, zero_add]
      using exchange_circle o S 0
  · exact exchange_raw o _

include c

theorem plot_present (o : d.Office) {S : 𝓡 → Stress} (h : Pulse d.D S)
    (hr : ∀ z, ‖z‖ < 1 → RegularOn (S z) d.D) : d.DefectPlot (fun z => present d (S z)) := by
  unfold present
  split
  · exact { o.defect.plot_const 0 with S := h }
  · exact plot_raw o (fun _ hp => (h.sdivY c.op.isOpen hr _ hp).neg)

variable [HarmonicTransfer.FarApart]

omit c in
theorem cost_speed (o : d.Office) {f : Vec} (h : d.Ship f)
    (ha : MovingDomain.LineExtensionBound d.L f a) (hb : a ≤ d.tier.tiny * b) : d.Cost (f, 0) b :=
  cost_raw o {
    loan := ha.mono (by
      have hb' := (nonneg_of_mul_nonneg_right (ha.nonneg.trans hb)
        (by ratify d.tier []))
      ratify d.tier [ha.nonneg, hb, hb'])
    inside := h.inside
    early := fun _ _ _ => (ha.mono hb).day _
    lit := h.lit }

theorem Cargo.cost_force (o : d.Office) {f : Vec} (h : Cargo d f a) :
    d.Cost (f, 0) (d.tier.speed * a) :=
  cost_speed o (h.ship c) (h.full c) (by ratify d.tier [h.loan.nonneg])

variable [EpochAPI]

theorem Dish.cost (o : d.Office) (h : Dish d S a) :
    d.Cost (present d S) (tariff d * a) := by
  unfold present
  split
  · rename_i e
    have he : tariff d = 1 := by ratify e []
    rw [he, one_mul]
    exact cost_circle o (h.rough c e)
  · have he : tariff d = d.tier.speed := by
      unfold tariff
      cases ht : d.tier
      · contradiction
      · rfl
      · rfl
    rw [he]
    exact cost_speed o ((h.ship c).sdivY c).neg (c.sdiv (h.full c)).neg
      (by ratify d.tier [h.loan.nonneg])

end Cargo

/-!
## Account pricing

First do the bookkeeping irrespective of where cargo came from:
`offer` writes out the invoice on a tray minus leader as a Defect,
analytically as a function of candidate, giving an analytic coupon
by smallness of the presentation. Same strategy for `disturbance`,
with analyticity also in an auxiliary variable.
Then read off the API by loading cargo from the symbolic layers.
-/
section Accounts

variable [Scale] {d : ProbeBudget}

variable [Params] [Return.Baseline]

section
variable {X : Type} [AddCommGroup X] [Module 𝓡 X]
variable {c : Account d X} {b : ℝ} (r : c.Road b)

variable [Motorway]

/-- As the candidate varies over an analytic disc, so does slid cargo. -/
theorem Account.Road.pulse_slide {E E₀} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [IsUltrametricDist E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
    (r : c.Road b) {P} (hp : c.Plot P) {f : 𝓡 → ST → E} (h : Pulse d.D f)
    {a} (hf : ∀ z, ‖z‖ < 1 → Cargo d (f z) a) :
    Pulse d.D (fun z => slide d (P z).1.v (f z)) := by
  have ride z hz := r.ride (hp.here z hz)
  intro q hq
  by_cases hx : q.2 ∈ d.era
  · have t := (r.pulse hp).back.near r.climate.epoch (ride 0 (by simp)).wind_ok.lt
      (fun z hz => (ride z hz).drift.nearBack) (f := f)
      (fun _ hy => h _ (r.climate.era_sheet.dom hy)) (fun z hz => (hf z hz).loan.filed) q
      ⟨r.climate.ok.time hq, hx⟩
    exact t.congr fun _ _ => (ite_eq_left hx).symm
  · exact (h q hq).congr fun _ _ => (ite_eq_right hx).symm

variable [EpochAPI] [HarmonicTransfer.FarApart]
include r

theorem offer {A L : Candidate X → Stress} {p q k : ℝ}
    (hi : ∀ x, c.Here x → Dish d (L x) (exp p) ∧ Dish d (A x - L x) (exp q))
    (hA : ∀ P, c.Plot P → Pulse d.D (A ∘ P))
    (hL : ∀ P, c.Plot P → Pulse d.D (L ∘ P))
    (hq : tariff d * exp q ≤ k / 2) (hp : b * d.tier.speed ^ 2 * exp p ≤ k / 2)
    (hk : k ≤ c.radius) :
    c.Offer (fun x => slide d x.1.v (A x)) L k := by
  let B (x : Candidate X) := slide d x.1.v (A x)
  have ha x (hx : c.Here x) : Dish d (A x) (max (exp q) (exp p)) := by
    simpa using (hi x hx).2.add (hi x hx).1
  have reg x (hx : c.Here x) : RegularOn (B x) d.D :=
    ((ha x hx).slid r.climate (r.calm hx)).reg r.climate
  have regL x hx := (hi x hx).1.reg r.climate
  have hk0 : 0 ≤ k / 2 := (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le).trans hq
  have cost x (hx : c.Here x) : d.Cost (present d (B x - L x)) (k / 2) := by
    -- slide(A) − L = slide(A − L) + (slide(L) − L)
    have slip := (hi x hx).1.slip r.climate (r.calm hx)
    have paid := (hi x hx).2.slid r.climate (r.calm hx)
    rw [slide_sub] at paid
    have add := paid.add slip
    rw [sub_add_sub_cancel] at add
    exact r.office.defect.mono (add.cost r.climate r.office)
      (by ratify d.tier [hp, hq, hk0, r.mild.pos])
  have eq x (hx : c.Here x) :
      d.stress (B x) - d.stress (L x) = d.σ (present d (B x - L x)) := by
    rw [present_eq r.office, r.office.stress_sub (reg x hx) (regL x hx)]
  refine {
    actual := reg
    listed := ⟨⟨_, fun x hx => (hi x hx).1.full r.climate⟩, hL⟩
    coupon := .of_small r.toOK ?_
      (fun x hx => r.office.defect.mono (cost x hx) (by gcongr)) eq
    covered := fun x hx => ⟨_, r.office.defect.mono (cost x hx) (by linarith), eq x hx⟩ }
  intro P hP
  have hb := r.pulse_slide hP (hA P hP) (fun z hz => (ha _ (hP.here z hz)).toCargo)
  exact plot_present r.climate r.office
    (fun _ hp => (hb _ hp).sub (hL P hP _ hp))
    (fun z hz => (reg _ (hP.here z hz)).sub (regL _ (hP.here z hz)))

theorem disturbance {F : 𝓡 → Candidate X → Vec} {S : 𝓡 → Candidate X → Stress} {p : ℝ}
    (h : ∀ z, ‖z‖ < 1 → ∀ x, c.Here x →
      Cargo d (F z x) (exp p) ∧ Dish d (S z x) (exp p))
    (hp : ∀ Z, Disc Z → (∀ z, ‖z‖ < 1 → ‖Z z‖ < 1) → ∀ P, c.Plot P →
      Pulse d.D (fun z => F (Z z) (P z)) ∧ Pulse d.D (fun z => S (Z z) (P z)))
    (hz : ∀ x, c.Here x → F 0 x = 0 ∧ S 0 x = 0)
    (hk : d.tier.speed * exp p ≤ c.radius / 2) :
    c.Disturbance (fun z x =>
      d.raw (slide d x.1.v (F z x)) + d.stress (slide d x.1.v (S z x))) := by
  apply Account.Disturbance.add r.toOK
  · refine .of_small r.toOK ?_ (fun _ _ => exchange_raw r.office _) ?_ ?_
    · intro z hn x hx
      exact r.office.defect.mono
        (((h z hn x hx).1.slid r.climate (r.calm hx)).cost_force r.climate r.office) hk
    · intro Z hZ hu P hP
      exact plot_raw r.office <| r.pulse_slide hP (hp Z hZ hu P hP).1
        (fun z hn => (h _ (hu z hn) _ (hP.here z hn)).1)
    · intro x hx
      rw [(hz x hx).1, slide_zero]; rfl
  · have hs z hn x hx := (h z hn x hx).2.slid r.climate (r.calm hx)
    refine .of_small r.toOK ?_ (fun _ _ => present_eq r.office _) ?_ ?_
    · intro z hn x hx
      exact r.office.defect.mono ((hs z hn x hx).cost r.climate r.office)
        ((by ratify d.tier [] : tariff d * exp p ≤ _).trans hk)
    · intro Z hZ hu P hP
      exact plot_present r.climate r.office
        (r.pulse_slide hP (hp Z hZ hu P hP).2
          (fun z hn => (h _ (hu z hn) _ (hP.here z hn)).2.toCargo))
        (fun z hn => (hs _ (hu z hn) _ (hP.here z hn)).reg r.climate)
    · intro x hx
      rw [(hz x hx).2, slide_zero, present_zero]

end

variable {I : Type} [Fintype I] [DecidableEq I]
variable {J : ℕ} {w : World I} {l : Pantry w} {s : Score w J}

omit [Params] [Return.Baseline] in
theorem pad_pulse {A : 𝓡 → DifferentialLayer.Mat3 w.Sym} (h : (Mark.analytic _).mat.ok A) :
    Pulse d.D (fun z => mute (w.padM (A z))) :=
  fun _ _ => Asymptotic.Disc.padM (Mark.ana.mat.iff.mp h) _

variable [PantryAPI]

omit [Return.Baseline] in
theorem portions (c : d.Climate) (m : Matches d s l)
    {A L p q} (h : Item s l A L p q) :
    Dish d (mute (w.padM L)) (exp p) ∧
    Dish d (mute (w.padM A) - mute (w.padM L)) (exp q) := by
  have hi : DifferentialLayer.MPred s.Seal A := fun i j => (h.loc i j).2
  have hj : DifferentialLayer.MPred s.Seal L := fun i j => (h.locL i j).2
  have hk : DifferentialLayer.MPred s.Seal (A - L) := by
    intro i j r hr hx
    change (A i j) _ - (L i j) _ = 0
    rw [hi i j r hr hx, hj i j r hr hx, sub_self]
  refine ⟨dish c m hj h.cost, ?_⟩
  have := dish c m hk h.error
  rw [w.padM_sub] at this
  exact this

theorem service [EpochAPI] [Motorway] [HarmonicTransfer.FarApart]
    (m : Matches d s l) (c : d.Climate) : Service d s l where
  base := baseFrame m.toArena c
  feed hv := feed c m (hv.ride c)
  pulse h hp := motor_pulse m.toArena c (fun z hz => (h z hz).ride c) (Motorway.pulse h hp c)
  loan hi h := (dish c m hi h).full c
  slid hi h hv := ((dish c m hi h).slid c hv).full c
  force hi h := (cargo c m hi h).full c
  rough e hi h := (dish c m hi h).rough c e
  offer r h hA hL := offer r (fun x hx => portions c m (h x hx))
    (fun P hP => pad_pulse (hA P hP)) (fun P hP => pad_pulse (hL P hP))
  disturbance r h hp h0 hk := by
    refine disturbance r ?_ ?_ ?_ hk
    · intro z hz x hx
      obtain ⟨hi, hf, hj, hs⟩ := h z hz x hx
      exact ⟨cargo c m hi hf, dish c m hj hs⟩
    · intro Z hZ hu P hP
      obtain ⟨hf, hs⟩ := hp Z hZ hu P hP
      exact ⟨fun _ _ => Asymptotic.Disc.padV (Mark.ana.vec.iff.mp hf) _, pad_pulse hs⟩
    · intro x hx
      rw [(h0 x hx).1, (h0 x hx).2, w.padV_zero, w.padM_zero]
      exact ⟨rfl, rfl⟩

/-- Coverage of a stress, through plots (fixed sliding). For K seeding. -/
public theorem Matches.disc [EpochAPI] [Motorway] [HarmonicTransfer.FarApart]
    (m : Matches d s l) (c : d.Climate) (o : d.Office)
    {v b p} (hv : Mild d v b) {S : 𝓡 → DifferentialLayer.Mat3 w.Sym}
    (h : ∀ z, ‖z‖ < 1 → DifferentialLayer.MPred s.Seal (S z) ∧ l.stock.S.B (S z) p)
    (mark : (Mark.analytic _).mat.ok S) :
    ∃ e : DifferentialLayer.Mat3 w.Sym → Defect,
      (∀ x, d.σ (e x) = d.stress (slide d v (mute (w.padM x)))) ∧
      d.DefectPlot (e ∘ S) ∧
      (∀ z, ‖z‖ < 1 → d.Cost (e (S z)) (tariff d * exp p)) := by
  have slid z hz := (dish c m (h z hz).1 (h z hz).2).slid c hv
  refine ⟨_, fun _ => present_eq o _, ?_, fun z hz => (slid z hz).cost c o⟩
  refine plot_present c o ?_ fun z hz => (slid z hz).reg c
  intro q _
  simp only [slide]
  split <;> exact Asymptotic.Disc.padM (Mark.ana.mat.iff.mp mark) _

end Accounts

open Return

public theorem canteen [EpochAPI] [PantryAPI] :
    WStep (HarmonicTransfer.FarApart Motorway) (: Canteen) := by
  apply Filter.Eventually.of_forall
  intros
  exact ⟨fun m c => baseFrame m c, service⟩

end PressureFeedback.Motor

end

end OAI.MathematicalPhysics.NavierStokes
