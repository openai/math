module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Basic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Bleaching.Trial

/-!
# Physical bounds read from loose diagnostics

Including velocity bounds: in particular `bent_cost` (dangerous
active strain in replay coordinates), `cell_speed` (view-dependent
estimate on stage), and separation gains `self_far` and `Parked.far`.
Finally price the active source for replay.
-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Phys.Bleaching.Slot

open Filter Set
open scoped Topology ContDiff FastVector

open Purify Purify.Executive Metric LP LocalizedVorticity.Lens

variable {K : Type} [RCLike K] {d : Rigging} {r : Slot d}

open scoped Prices

variable {f : Lamps r} {s : Stack K} {ν : K} {q v : VF K} {b t : ℝ}

/-- Prices for Active. M = peak physical impulse price;
B = label vorticity price with room for geometric factors. -/
abbrev M (r : Slot d) (w : Depth) :=
  d.p.tierBudget 201000 * r.amp * d.p.a * d.h ^ 2 / w.d
abbrev brunt (r : Slot d) :=
  d.p.tierBudget 201000 * r.amp * d.p.a * d.h
abbrev ash (r : Slot d) := d.p.tierBudget 255000 * r.ε

lemma Focus.M_floor {w} (g : r.Focus t w) : (d.p.tierBudget 299000)⁻¹ ≤ r.M w :=
  by payfund [g.ord, g.ok.pitch]

lemma Focus.brunt_floor {w} (g : r.Focus t w) :
    (d.p.tierBudget 299000)⁻¹ ≤ w.m * r.brunt :=
  by payfund [g.ord, g.ok.pitch]

lemma Focus.M_cap {w} (g : r.Focus t w) :
    r.M w ≤ d.p.E ^ (-24 : ℝ) / d.p.V :=
  by payfund [g.ord, g.ok.pitch, g.cap.bleach_le]

lemma Focus.brunt_cap {w} (g : r.Focus t w) :
    w.m * r.brunt ≤ d.p.E ^ (-24 : ℝ) :=
  by payfund [g.ord, g.ok.pitch, g.cap.span]

lemma charge_saves (r : Slot d) :
    d.p.tierBudget 221000 * r.amp ≤ temp d.p r.c.loading := by
  unfold amp charge temp
  split <;> payfund []

lemma Good.cost_nonload (h : r.Good) (ho : r.c.o ≠ .scrub) :
    r.amp = d.p.D ^ (-0.073 : ℝ) := by
  unfold amp charge
  split
  · exact (ho (h.card.first ‹_›).2).elim
  · rfl

private lemma Signal.cold (h : r.Good) (ht : t ∈ r.c.I)
    {c : Cargo K} {χ} {a e z} (ha : r.Signal c χ a e false t)
    (he : 0 ≤ e) (hz : d.p.tierBudget 255000 * e ≤ z) {x} (hx : χ t x ≤ 0) :
    c.Box t x z z := by
  obtain ⟨w, g⟩ := h.focus ht
  have m := ha.m.chill x (hx.trans (by norm_num))
  have y := ha.w.chill x (hx.trans (by norm_num))
  have cost := r.lab_cost c t x
  constructor
  · payfund [m, cost.1, g.norms x, g.crude, g.ord, he, hz]
  · payfund [y, cost.2, g.norms x, g.crude, g.ord, he, hz]

namespace Test
variable (h : r.Test f s ν q v b t)
include h

lemma cell {X} (hX : X ∈ r.S.dom) :
    r.cellRed s.A t X ≤ d.p.a * d.h ^ 3 * temp d.p r.c.loading ∧
    r.cellBlue s.A t X ≤ d.p.a * temp d.p r.c.loading := by
  have cost := h.cell_cost s.A t hX
  constructor
  · payfund [cost.1, h.alert.active.m.live (r.place t X), r.charge_saves, h.hpos]
  · payfund [cost.2, h.alert.active.w.live (r.place t X), r.charge_saves, h.hpos]

lemma cold_active {x} (hx : f.active t x ≤ 0) : s.A.Box t x r.ash r.ash :=
  h.alert.active.cold h.toGood h.now (by payfund [h.dust]) le_rfl hx

lemma off_active {x} (hx : x ∈ r.apron) : s.A.Box t x r.ash r.ash := by
  obtain ⟨w, g⟩ := h.eye
  exact h.cold_active (le_of_not_gt fun hf => (f.at_hot g hf).2 hx)

lemma outer_active {x} (hx : x ∈ perBox d.L) (ho : x ∉ r.OnStage t) :
    s.A.Box t x r.ash r.ash :=
  h.cold_active (le_of_not_gt fun hf => ho (f.stage h.toGood h.now hx hf))

lemma exit_active : Active d s.A t r.B (r.place t) (temp d.p r.c.loading) r.ash where
  m _ hX := (h.cell (h.warm.inside hX)).1
  w _ hX := (h.cell (h.warm.inside hX)).2
  tail _ hx ho := h.cold_active (le_of_not_gt fun hf => ho (f.at_active h.now hx hf))

/-- Global lab bounds: use stage prices where hot and weak tail elsewhere. -/
lemma live_active {w} (g : r.Focus t w) (x) : s.A.Box t x (r.M w) (w.m * r.brunt) := by
  by_cases hx : f.active t x ≤ 0
  · exact (h.cold_active hx).relax (by payfund [h.dust, g.M_floor])
      (by payfund [h.dust, g.brunt_floor])
  · have cost := r.lab_cost s.A t x
    constructor
    · payfund [cost.1, h.alert.active.m.live x, (f.at_hot g (not_le.mp hx)).1, g.ord, h.hpos]
    · payfund [cost.2, h.alert.active.w.live x, g.norms x, g.ord, h.hpos]

lemma mild (x) : s.A.Box t x (d.p.E ^ (-20 : ℝ) / d.p.V) (d.p.E ^ (-20 : ℝ)) := by
  obtain ⟨w, g⟩ := h.eye
  exact (h.live_active g x).relax (by payfund [g.M_cap]) (by payfund [g.brunt_cap])

lemma rest_active (ho : r.c.o = .finish) (ht : r.F t = id) (x) :
    Tray d s.A t x (d.p.D ^ (-0.08 : ℝ)) := by
  have cost := r.lab_cost s.A t x
  rw [(rest ht x).1, (rest ht x).2, norm_one] at cost
  have charge := h.cost_nonload (by simp [ho])
  constructor
  · payfund [cost.1, h.alert.active.m.live x, charge, h.hpos]
  · payfund [cost.2, h.alert.active.w.live x, charge, h.hpos]

lemma cold_pilot {x} (hp : f.pilot t x ≤ 0) :
    s.P.Box t x (frost d.p) (frost d.p) :=
  h.alert.pilot.cold h.toGood h.now (by payfund []) (by payfund []) hp

lemma rest_pilot (ht : r.F t = id) {x} (hx : x ∈ perBox d.L) (ho : x ∉ lodge d.p) :
    s.P.Box t x (frost d.p) (frost d.p) :=
  h.cold_pilot (le_of_not_gt fun hf => ho (by simpa [ht] using (f.at_pilot h.now hx hf).2))

lemma tray (x) : Tray d s.P t x (d.p.D ^ (-0.08 : ℝ)) := by
  by_cases hp : f.pilot t x ≤ 0
  · exact (h.cold_pilot hp).relax (by payfund [h.ok.pitch]) (by payfund [h.ok.pitch])
  have costs := h.aproned t (park_apron (f.parked h.toGood h.now (not_le.mp hp)))
  have lab := r.lab_cost s.P t x
  constructor
  · payfund [lab.1, h.alert.pilot.m.live x, costs, h.hpos]
  · payfund [lab.2, h.alert.pilot.w.live x, costs, h.hpos]

end Test

/-- Common prices for parked cargos. -/
abbrev deepM (p : TierBudgets) := p.V ^ (-1.31 : ℝ)
abbrev deepW (p : TierBudgets) := p.V ^ (-0.63 : ℝ)

namespace Test
variable (h : r.Test f s ν q v b t)
include h

lemma spec_box (x) : s.S.Box t x (deepM d.p) (deepW d.p) :=
  ⟨(h.alert.m.live x).trans (by payfund []),
    (h.alert.w.live x).trans (by payfund [])⟩

lemma pilot_box (x) : s.P.Box t x (deepM d.p) (deepW d.p) :=
  (h.tray x).relax (by payfund [h.ok.pitch]) (by payfund [h.ok.pitch])

lemma low : s.Low t 1 :=
  ⟨fun x => (h.mild x).relax (by payfund []) (by payfund []),
   fun x => (h.spec_box x).relax (by payfund []) (by payfund []),
   fun x => (h.pilot_box x).relax (by payfund []) (by payfund [])⟩

lemma high : s.High t 4 (d.p.tierBudget 296000) :=
  (h.runs.high t h.time (fun _ hu => (h.back hu).low)).1

lemma past_high {u} (hu : u ∈ Icc start t) :
    s.S.High u 4 (d.p.tierBudget 296000) :=
  (h.runs.high t h.time (fun _ hu => (h.back hu).low)).2 u hu

private lemma sound [SonarLaw d.p K] {c : Cargo K} (hc : c.Reg 4 d.L (Icc r.a b))
    (hi : c.High t 4 (d.p.tierBudget 296000)) {M W} (hs : ∀ x, c.Box t x M W)
    (hm : (d.p.tierBudget 299000)⁻¹ ≤ M) :
    SonarAt d.p d.L (c.w t) M d.L := by
  refine SonarLaw.read (m := c.m t) ⟨⟨by payfund [h.ok.length_lower],
      by payfund [h.ok.length]⟩, (hc.m.slice t h.time).of_le (by decide), hc.curl_eq _ h.time,
      ?_, fun x => (hs x).1, hm⟩ _ ⟨by payfund [h.ok.length_lower], le_rfl⟩
  exact ((hc.w.slice t h.time).bcNorm_mono h.Lpos (by decide)).trans
    (hi.2.trans (by payfund []))

lemma hot_spec {x} (hx : 0 < d.sfire t x) : x ∈ r.park := by
  obtain ⟨X, hX⟩ := h.torch.label t (h.sub h.now) hx
  exact h.at_storage h.now hX

end Test

/-- Common parked hypothesis to estimate velocities. -/
structure Parked (r : Slot d) (c : Cargo K) (t : ℝ) : Prop where
  reg : c.Reg 4 d.L {t}
  high : c.High t 4 (d.p.tierBudget 296000)
  box (x : R3) : c.Box t x (deepM d.p) (deepW d.p)
  tail {x : R3} : x ∉ r.park → ‖c.w t x‖ ≤ 2 * frost d.p
  sound : SonarAt d.p d.L (c.w t) (deepM d.p) d.L

namespace Test
variable [SonarLaw d.p K]
variable (h : r.Test f s ν q v b t)
include h

private lemma parked {c : Cargo K} (hc : c.Reg 4 d.L (Icc r.a b))
    (hi : c.High t 4 (d.p.tierBudget 296000)) (hs : ∀ x, c.Box t x (deepM d.p) (deepW d.p))
    (tail : ∀ x ∉ r.park, ‖c.w t x‖ ≤ 2 * frost d.p) : r.Parked c t :=
  let sub : {t} ⊆ Icc r.a b := singleton_subset_iff.mpr h.time
  ⟨⟨hc.m.mono sub, hc.w.mono sub, fun _ hu => hc.curl_eq _ (sub hu)⟩,
    hi, hs, tail _, h.sound hc hi hs (by payfund [])⟩

lemma parked_spec : r.Parked s.S t :=
  h.parked h.runs.reg.S h.high.S h.spec_box fun x hx =>
    h.alert.w.chill x ((le_of_not_gt (fun hz => hx (h.hot_spec hz))).trans (by norm_num))

lemma parked_pilot : r.Parked s.P t :=
  h.parked h.runs.reg.P h.high.P h.pilot_box fun _ hx =>
    (h.cold_pilot (le_of_not_gt fun hp => hx (f.parked h.toGood h.now hp))).2.trans (by payfund [])

lemma sound_active {w} (g : r.Focus t w) :
    SonarAt d.p d.L (s.A.w t) (r.M w) d.L :=
  h.sound h.runs.reg.A h.high.A (h.live_active g) g.M_floor

lemma speed {w} (g : r.Focus t w) (x) :
    ‖s.A.u d.L t x‖ ≤ d.p.tierBudget 1 * r.M w :=
  (h.sound_active g).sup x

lemma self_speed (x) : ‖s.A.u d.L t x‖ ≤ d.p.E ^ (-20 : ℝ) / d.p.V := by
  obtain ⟨w, g⟩ := h.eye
  payfund [h.speed g x, g.M_cap, g.ord, h.hpos]

lemma self_grad (x) :
    ‖fderiv ℝ (s.A.u d.L t) x‖ ≤ d.p.E ^ (-20 : ℝ) := by
  obtain ⟨w, g⟩ := h.eye
  exact ((h.sound_active g).grad g.brunt_floor (fun x => (h.live_active g x).2) x).trans
    (by payfund [g.brunt_cap, g.ord, h.hpos])

lemma self_far {x} (hx : x ∈ r.park) :
    ‖fderiv ℝ (s.A.u d.L t) x‖ ≤ d.p.E ^ (-20 : ℝ) / d.p.V := by
  obtain ⟨w, g⟩ := h.eye
  exact ((h.sound_active g).far (d := 1) ⟨by payfund [], le_rfl⟩
    (fun _ hy => (h.off_active (park_ball hx
      (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 4) hy))).2)).trans
    (by payfund [g.M_cap, g.ord, h.hpos, h.dust])

/-- Active strain probe at a point with forward stamp l. -/
lemma bent {w x l n} (j : r.Stamp t w x l n) (hx : x ∈ perBox d.L) :
    ‖(fderiv ℝ (s.A.u d.L t) x).comp (r.fwd t x)‖ ≤
      d.p.tierBudget 114000 * l * (r.M w + w.e * r.brunt) := by
  refine j.bent hx (h.sound_active j.toFocus)
    (by payfund [j.ord, h.hpos]) (by payfund [h.hpos])
    (fun y => (h.live_active j.toFocus y).2) ?_ ?_
  · intro y _
    exact (h.alert.active.w.live y).trans (by payfund [h.hpos])
  · intro y hy ho
    exact (h.outer_active hy ho).2.trans
      (by payfund [h.ok.pitch, h.dust, j.ord, j.crude])

lemma bent_cost {x} (hx : x ∈ perBox d.L) :
    ‖r.bwd t x‖ * ‖(fderiv ℝ (s.A.u d.L t) x).comp (r.fwd t x)‖ ≤
      d.p.E ^ (-20 : ℝ) := by
  obtain ⟨w, g⟩ := h.eye
  obtain ⟨l, n, j⟩ := g.stamp x
  payfund [h.bent j hx, j.norm_bwd, j.costs, g.ord, h.ok.pitch,
    g.cap.span, g.cap.bleach_le]

lemma cell_speed {w} (g : r.Focus t w) {X} (hX : X ∈ r.S.dom) :
    ‖s.A.u d.L t (r.place t X)‖ +
    ‖(fderiv ℝ (s.A.u d.L t) (r.place t X)).comp (r.D t X)‖ ≤
      d.p.tierBudget 202000 * r.amp * r.z.N0 / d.p.V * bleach d.p d.h w := by
  obtain ⟨l, n, j⟩ := g.stamp (r.place t X)
  rw [h.D_place t hX]
  refine (add_le_add (h.speed g _) (((fderiv ℝ (s.A.u d.L t) (r.place t X)).comp
    (r.fwd t (r.place t X))).opNorm_comp_le _)).trans ?_
  payfund [h.bent j (h.place_mem t hX), h.stage.jac hX,
    h.pitch, h.ok.pitch, j.costs, g.ord, g.cap.span]

end Test

namespace Parked
variable {c : Cargo K} (a : r.Parked c t)
include a

lemma speed (x) : ‖c.u d.L t x‖ ≤ d.p.V ^ (-1.3 : ℝ) :=
  (a.sound.sup x).trans (by payfund [])

lemma grad (x) :
    ‖fderiv ℝ (c.u d.L t) x‖ ≤ d.p.V ^ (-0.6 : ℝ) :=
  (a.sound.grad (by payfund []) (fun y => (a.box y).2) x).trans (by payfund [])

lemma ice {x} (hx : x ∉ r.apron) {y} (hy : y ∈ closedBall x 4) :
    ‖c.w t y‖ ≤ 2 * frost d.p :=
  a.tail (fun h => hx (park_ball h (mem_closedBall_comm.mp hy)))

lemma far {x} (hx : x ∉ r.apron) :
    ‖fderiv ℝ (c.u d.L t) x‖ ≤ d.p.V ^ (-1.3 : ℝ) :=
  (a.sound.far (d := 1) ⟨by payfund [], le_rfl⟩
    (fun _ hy => a.ice hx (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 4) hy))).trans
    (by payfund [])

lemma bent {w} (g : r.Focus t w) (x) :
    (‖r.bwd t x‖ * ‖r.fwd t x‖) * ‖fderiv ℝ (c.u d.L t) x‖ ≤ d.p.V ^ (-0.2 : ℝ) := by
  by_cases hx : x ∈ r.apron
  · payfund [g.aproned t hx, a.grad x]
  · payfund [g.product x, a.far hx]

end Parked

/-- Active source (in the Cartan gauge). -/
def source (d : Rigging) (s : Stack K) : VF K :=
  fun t x => cross (s.A.u d.L t x) (s.A.w t x)

abbrev sourceCost (r : Slot d) (s : Stack K) (t x) :=
  ‖ofRealMat K (transp (r.fwd t x)) (source d s t x)‖

lemma source_estimate (r : Slot d) (s : Stack K) (t x) :
    r.sourceCost s t x ≤ ‖r.bwd t x‖ * ‖s.A.u d.L t x‖ * r.blueEye s.A t x := by
  rw [sourceCost, source, resolve_cross]
  refine (norm_cross_le ..).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact act_cost ..

namespace Test
variable [SonarLaw d.p K]
variable (h : r.Test f s ν q v b t)
include h

/-- Cold vorticity → cold source (needs the wider margin). -/
lemma source_chill {x} (hx : f.active t x ≤ 0.7) :
    r.sourceCost s t x ≤ bid d.p (pale d r.ε) := by
  obtain ⟨w, g⟩ := h.eye
  have hw := h.alert.active.w.chill x (hx.trans (by norm_num))
  refine (r.source_estimate ..).trans ?_
  payfund [hw, h.self_speed x, g.norms x, g.crude, g.ord, h.dust]

lemma source_live (x) : r.sourceCost s t x ≤ bid d.p (red d r.amp) := by
  by_cases hx : 0 < f.active t x
  · obtain ⟨w, g⟩ := h.eye
    refine (r.source_estimate ..).trans ?_
    payfund [h.speed g x, h.alert.active.w.live x, (f.at_hot g hx).1,
      g.cap.bleach_le, g.ord, h.ok.pitch]
  · exact (h.source_chill ((not_lt.mp hx).trans (by norm_num))).trans
      (by payfund [h.dust, h.ok.pitch])

lemma quit (hs : Storage d s.S v t) : r.Leave s v t where
  storage := hs
  active := h.exit_active
  mild := h.mild
  self x := (h.self_speed x).trans (by payfund [])
  pilot := h.tray
  parked ho ht x := ⟨h.rest_active ho ht x, h.rest_pilot ht⟩

end Test

end VorticityPreparation.LayerGeneration.Phys.Bleaching.Slot

end

end OAI.MathematicalPhysics.NavierStokes
