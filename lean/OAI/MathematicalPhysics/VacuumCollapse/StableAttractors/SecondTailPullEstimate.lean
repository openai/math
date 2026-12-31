module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Pull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEWaveAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Aligned -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMotionBound -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym

-- internal

/-!
# Dressing the tail

Bounds for the aligned tensor. In an augmented solution the regularity
upgrade is naturally for the lab components composed with the alignment
map. Here we attach the two Jacobians (dress); this preserves all-orders
wedge estimates, including the tail order if we also dress the explicit
cusp being subtracted. And likewise after differentiation.

* Global chart and chart variation estimates.
* `dressed` and `dressed_line`: two levels (base and variation) of
  wedge bounds with the dress factors.
* Frozen wave settings pulled along the alignment map, and exact
  acceleration equation on the tube.

Used in `Arena` (base properties on the deck), and to initialize/adjust the trench in [V] K.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
noncomputable section

section
namespace Tail.Pull

open Wedge ER Set Filter Topology Gauge Cyl
open scoped Accelerate

variable {G : Gauge} {k : ℕ∞} {z : ℋ (X 4)}

/-! ## Uniform periodic bounds -/

open Aug

variable {c : Source.Config} {p : Play c} {x : ℋ (Run c ℝ)} {m : ℋ ℝ}

section
variable (h : p.Charts k) (hL : 0 < p.L)
include h hL

-- begin internal

private theorem pose_bounds (t : ℋ ℝ) :
    G.Sym k p.pose t 1 1 ∧ G.Safe {v | Source.Pose.Valid v} (p.pose t) := by
  obtain ⟨u, hc⟩ := time_jet_limit hL (Ev.all h.pose_per)
    (fun _ u => CvJet.fixed (h.pose_reg u)) t
  exact ⟨hc.sym.of_ordinary, hc.val.safe (Source.Pose.isOpen_valid.mem_nhds (h.pose_valid u))⟩

-- end internal

theorem drift_phi : G.Drift k p.phi z 1 1 := /-impl-/ by
  obtain ⟨hp, hs⟩ := pose_bounds (G := G) h hL (z 0)
  exact (Source.chart_drift hp hs).1

theorem sym_linPhi (hx : G.Sym k x.slots (z 0) 1 m) :
    G.Sym k (p.linPhi x) z 1 m := /-impl-/ by
  obtain ⟨hp, hs⟩ := pose_bounds (G := G) h hL (z 0)
  refine (Play.displace_cost Dom.refl hp hs hx).congr ?_
  exact Ev.all (Eventually.of_forall fun _ => Play.linPhi_eq _ (h.pose_valid _))

end

/-! ## Wedge bounds -/

/-- Dress components (already composed) as a pulled tensor. -/
@[expose] def dress (p : Play c) (g : TenF) (y : X 4) : Ten ℝ :=
  bi (jac p.phi y) (jac p.phi y) (g y)

/-- First-order dressing (e.g., `Spot.formula`). -/
@[expose] def dDress (p : Play c) (x : Run c ℝ) (g dg : TenF) (y : X 4) : Ten ℝ :=
  (2 : ℝ) • bi (jac (p.linPhi x) y) (jac p.phi y) (g y) +
    bi (jac p.phi y) (jac p.phi y) (dg y)

variable {D : Drum} {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)} {r : ℝ}

variable [c.Ready] {s : Station c}
variable (hs : s.Deck D)
include hs

-- begin internal

omit hs in
private theorem ws_bi (hd : D.Sound) (hr : 0 ≤ r)
    {a b : ℋ (X 4 → Mat 4)} {g : ℋ TenF} {u v : ℋ (ℝ → ℝ)}
    (ha : WSmooth G D I u r a) (hb : WSmooth G D I v r b)
    (hg : WSmooth G D I w r g) :
    WSmooth G D I (u*v*w) r (fun y => bi (a y) (b y) (g y)) :=
  (ha.bilin hb (Ev.all hd) hr bi).bilin hg (Ev.all hd) hr (ContinuousLinearMap.id _ _)

private theorem ws_jac : WSmooth G D I 1 r (jac s.orbit.phi) :=
  WSmooth.of_regular fun _ _ => (drift_phi hs.charts hs.good.pos).along_jac le_top

omit hs [c.Ready] in
private theorem order_nonneg : 0 ≤ order c := by unfold order Source.Config.α; positivity

private theorem ws_dress (hr : 0 ≤ r) {g : ℋ TenF} (hg : WSmooth G D univ 1 r g) :
    WSmooth G D I 1 r (dress s.orbit g) := by
  have h := ws_bi hs.sound hr (ws_jac hs) (ws_jac hs) hg
  rw [one_mul, one_mul] at h
  exact h.mono (Ev.all fun _ => trivial)

-- end internal

/-- Two decay orders: pullback itself; pullback minus dressed cusp. -/
theorem dressed :
    WSmooth G D I 1 (Source.m s.v) s.orbit.pull ∧
    WSmooth G D I 1 (order c) (s.orbit.pull - dress s.orbit s.orbit.cusp) := /-impl-/ by
  have e : s.orbit.pull = dress s.orbit s.orbit.G := funext (pull_bi _)
  have f : dress s.orbit s.orbit.G - dress s.orbit s.orbit.cusp = dress s.orbit s.orbit.tail :=
    funext fun y => (map_sub (bi _ _) _ _).symm
  rw [e, f]
  exact ⟨ws_dress hs hs.good.source.m_positive.le (hs.clear G).smooth,
    ws_dress hs order_nonneg (hs.clear G).tail⟩

omit hs [c.Ready] in
theorem uncompose {g : TenF} {y : X 4}
    (ch : p.Charts k) (h : CAt k (g ∘ p.phi) y) :
    CAt k g (p.phi y) := /-impl-/ by
  rw [← ch.psi_phi y] at h
  simpa only [Function.comp_apply, ch.phi_psi] using (ch.psi_reg _).thenPost h

variable {u : ℋ (Feed ℝ)}
variable (hx : LinClear G s.v D (s.deckPlay D) I w u x)
include hx

-- begin internal

/-! To recognize the formula near points of the punctured wedge, recover
low regularity in lab coordinates from that of reparametrized fields. -/

private theorem line_spot (hz : Ev (z 0 ∈ I ∧ z ∈ D.wedge ∧ z ∈ D.punct)) :
    Ev (Spot 2 s.orbit x z) := by
  have hxg : UCAt ⊤ (x.g ∘ s.orbit.phi) z :=
    hx.lab.ucAt (Ev.all hs.sound) hz
  have hxs := hx.slots (z 0) (hz.mono fun h => h.1)
  have hp := hs.good.solves
  evt [hz, hxs.uc 2 le_top, hxg 2 le_top] with hz hxs hxg
  exact ⟨hp.charts.pose_valid _, (hs.slots _ trivial).lower le_top, hxs,
    (hp.sol.reg.g _ ⟨_, ⟨hz.2.1.1.1, trivial⟩, rfl⟩).lower c.two_W,
    uncompose (hs.charts.lower le_top) hxg⟩

private theorem ws_dress_line (hi : Ev (Past I)) (hr : 0 ≤ r)
    {g dg f : ℋ TenF}
    (hg : WSmooth G D univ 1 r g) (hdg : WSmooth G D I w r dg)
    (hf : Ev (∀ y, Spot 2 s.orbit x y → f y = dDress s.orbit x g dg y)) :
    WSmooth G D I w r f := by
  have hv : WSmooth G D I w r (jac (s.orbit.linPhi x)) :=
    WSmooth.of_regular fun _ hz =>
      (sym_linPhi hs.charts hs.good.pos (hx.slots _ (hz.mono fun h => h.1))).drift.along_jac le_top
  have h : WSmooth G D I w r (dDress s.orbit x g dg) := by
    have ha := ws_bi hs.sound hr hv (ws_jac hs) (hg.mono (Ev.all fun _ => trivial))
    have hb := ws_bi hs.sound hr (ws_jac hs) (ws_jac hs) hdg
    simp only [mul_one] at ha
    simp only [one_mul] at hb
    unfold dDress
    simp_rw [two_smul]
    exact (ha.add ha).add hb
  refine h.congr (hs.nominal G).tidy hi ?_ ?_
  · refine Ev.forall_iff.mpr fun y => ?_
    simp only [Ev.imp_iff]
    intro ht hw hp
    exact (hf.and (line_spot hs hx (ht.and (hw.and hp)))).mono fun h => (h.1 _ h.2).symm
  · intro y hy
    exact (h.ucAt (Ev.all hs.sound) hy).congr
      ((hf.and (line_spot hs hx hy)).mono fun h =>
        (h.2.ev (by decide)).mono fun _ => h.1 _)

-- end internal

/-- Preserve the two decay orders under linearized dressing. -/
theorem dressed_line (hi : Ev (Past I)) :
    WSmooth G D I w (Source.m s.v) (s.orbit.linPull x) ∧
    WSmooth G D I w (order c) (s.orbit.linPull x -
      dDress s.orbit x s.orbit.cusp (s.orbit.linCusp u x)) := /-impl-/ by
  constructor
  · exact ws_dress_line hs hx hi hs.good.source.m_positive.le (hs.clear G).smooth hx.smooth
      (Ev.all fun _ h => h.formula le_rfl)
  · refine ws_dress_line hs hx hi order_nonneg (g := s.orbit.tail)
      (dg := s.orbit.linTail u x) (hs.clear G).tail hx.tail (Ev.all fun y h => ?_)
    simp only [Pi.sub_apply, dDress, Play.tail, Play.linTail,
      h.formula le_rfl, map_sub, smul_sub]
    abel

end Tail.Pull
end

/-! ## Smooth pulled settings and acceleration on the tube -/

namespace Station

open Wedge ER Set Filter Cyl Aug Tail
open scoped Accelerate

variable {c : Source.Config} [c.Ready] {s : Station c} {D : Drum}

/-- Smooth auxiliary data and the equation itself. Even at the
axis (by a low-order pullback calculation there). -/
theorem Deck.tube_ice (hs : s.Deck D) {z} (hz : z ∈ tube 1) :
    CAt ⊤ s.orbit.ice.a z ∧ CAt ⊤ s.orbit.ice.data z ∧ s.orbit.ice.F s.orbit.pull z = 0 := /-impl-/ by
  have ch := hs.charts
  have hc : Ray.ChartAt ⊤ s.orbit.phi z := ch.phi_chart le_top z
  -- Smoothness of the settings frozen at s.orbit.g and their pullback.
  obtain ⟨_, _, he⟩ := (hs.good.bg.piece .inner).seamed
  have hr := hs.good.host.settings.base
  have hφ := (ch.phi_tube (by norm_num)).mpr hz
  have ha : CAt ⊤ s.orbit.frozen.a (s.orbit.phi z) := he.a_reg hr _ _ hφ
  have hf : CAt ⊤ s.orbit.frozen.f (s.orbit.phi z) := he.f_reg hr _ _ hφ
  have hl : CAt ⊤ s.orbit.frozen.lam (s.orbit.phi z) := by
    have e : s.orbit.frozen.lam = 0 := hs.good.host.settings.periodic.rep_lam _
    rw [e]
    exact CAt.const _
  have ha' := cAt_pullAux hc.reg hc.det ha
  refine ⟨ha', Frozen.data_cAt ha' (hc.reg.thenPost hl) (cAt_pullTen hc.reg hf), ?_⟩
  -- The equation is coordinate covariant in the presence of the frozen input.
  have hy : s.orbit.phi z ∈ s.orbit.lab univ := ⟨z, ⟨hz, trivial⟩, rfl⟩
  have sol := hs.good.solves.sol
  have hw : s.orbit.frozen.F s.orbit.g (s.orbit.phi z) = 0 := sol.wave hy
  unfold Play.ice Play.pull
  rw [F_pull (hc.reg.lower le_top) hc.det hc.jac_time ((sol.reg.g _ hy).lower c.two_W)
      (sol.ok.temporal _ hy).lorentz.det (ha.lower le_top), pullTen_eq, hw, map_zero]

theorem Deck.full_ice (hs : s.Deck D) : COn ⊤ s.orbit.ice.data (tube 1) := /-impl-/
  fun _ hz => (hs.tube_ice hz).2.1

end Station

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
