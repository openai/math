module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Needle
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Screen.Scope
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.PrefixEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Delivery

import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.TubeAmbient
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Algebra


open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-! ## Funding the lamps

The purifier needs rigs at a fixed set of costs, with room to
vary the seat (for final heat at a torus port, the seat itself
must be quite small). Any sufficiently funded station gives raw
geometric capabilities: it can deploy our command schedules
in a common budget also usable by external replays.
-/

@[expose] public noncomputable section

open Set Metric
open VorticityPreparation.LocalizedVorticity Lens

namespace VorticityPreparation.LayerGeneration.Purify.Light

abbrev arena (p : TierBudgets) := p.tierBudget 60000
abbrev input (p : TierBudgets) := p.tierBudget 90000
abbrev rate (p : TierBudgets) := p.tierBudget 97500

/-- Raw lease for a seat; use with the excursion lemmas for the rig.
Since we're not deriving packet frame guarantees through this kit,
it's enough to validate geometric operations with *some* cell. -/
structure Lease (p : TierBudgets) (b : Booth) (seat : ℝ) (r : Rig) : Prop where
  ready : ∃ cell, r.Good cell
  does : r.Does (input p) (rate p)
  size : r.seat = seat
  slot {a z P F} :
    r.Seal P F → P ≤ p.tierBudget 99000 → (p.tierBudget 99000)⁻¹ ≤ z - a →
    (b.budget seat).Event a z (F.slot a z)

/-- A booth for ascent with purification capabilities. -/
structure House (p : TierBudgets) (b : Booth) : Prop extends Aperture p b where
  lease {seat} : seat ∈ Icc 1 (arena p) → ∃ r, Lease p b seat r

/-- From the station prices, obtain the house by leasing at every seat;
this also provides the elementary capability of the aperture. -/
theorem House.of_station {p : TierBudgets} {b : Booth}
    (booth : b.Good)
    (length : 100 * b.W ≤ b.L)
    (harmonic : b.r = p.tierBudget 79000)
    (support : b.W = p.tierBudget 81000)
    (radial : b.H = p.tierBudget 85000)
    (payment : b.P = p.tierBudget 100000)
    {s : Station} (admits : b.Admits s) (station : s.Good)
    (command : input p ≤ s.N)
    (response : s.cost ≤ rate p)
    (fee : s.P = p.tierBudget 100000)
    (radius : arena p < s.r ∧ arena p < s.W) :
    House p b := by
  have lease {t} (ht : t ∈ Icc 1 (arena p)) : ∃ r, Lease p b t r := by
    let r := s.rig 0 t (Station.room 0 t) 0 0 0
    let c : Cell := { L := s.L, V := 1, h := 1, E := 1, N := 1 }
    have room : t + ‖(0 : R3)‖ < s.r := by rw [norm_zero, add_zero]; exact ht.2.trans_lt radius.1
    have space : Station.room 0 t ≤ 10 * s.W := by
      simp only [Station.room, norm_zero, mul_zero, add_zero]
      linarith only [ht.1, ht.2, radius.2]
    have g : r.Good c := station.valid rfl ht.1 room le_rfl space (fun _ hx => hx.elim)
    refine ⟨r, ⟨c, g⟩, station.does command response room, rfl, ?_⟩
    intro a z P F pack price dur
    have e : r.pay.P = p.tierBudget 100000 := fee
    exact EventAPI.promote admits (PotentialSynthesis.BasicOn_subset_HarmOn _) (EventAPI.slot g pack
      (by rw [e]; payfund [price]) (by rw [e]; payfund [price, dur]))
  refine ⟨⟨booth, length, harmonic, support, radial, payment, ?_⟩, lease⟩
  intro F a z move sup bound dur
  obtain ⟨r, l⟩ := lease (right_mem_Icc.mpr (by payfund []))
  obtain ⟨pack, cost, e⟩ := l.does.act move (l.size.symm ▸ sup) (bound.mono (by payfund []))
  refine ⟨_, l.slot pack (by payfund []) dur, ?_, ?_⟩
  · funext x; rw [Motion.slot_apply, div_self (by payfund [dur]), e]
  · intro t
    exact (cost.mono (by payfund [])).freeze _

open Analysis.AsymptoticField

/-- Scaling conditions for winding and marker quadrature. -/
structure Sun [Scale] (p : RepresentativeSequence TierBudgets) : Prop where
  reserve : (1 : RepresentativeSequence ℝ) ≺ (fun i => (p i).tierBudget 0)
  power : ∃ s : ℝ, 0 < s ∧ Ev i, rate (p i) = scalePower s i
  poly : PolyGrowth (fun i => (p i).V)

def slotLen (p : TierBudgets) := Icc (p.tierBudget 97000)⁻¹ (1 : ℝ)

end VorticityPreparation.LayerGeneration.Purify.Light
end

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify.Iris

open Set Metric Filter
open scoped ContDiff Topology FastVector
open LocalizedVorticity LocalizedVorticity.Lens VortexWinding Light Screen

/-! ## Purifier screen through a winding

A circuit is a winding in a circular tube, equipped with alignment data.
Each snapshot meets the screen geometry demand. This is also true
for any periodic projection of that snapshot (possibly in new labels
after a change of frame).
-/

section Screens

/-- Extra room for derivative estimates and power counting. -/
abbrev fee (p : TierBudgets) := rate p ^ 1000

/-- Strong geometry in the whole space. -/
structure Frame (p : TierBudgets) (S : Screen) (h : ℝ) (F : Motion) (t : ℝ) (q : Depth) : Prop
    extends q.Ordered where
  reg : S.Regular h
  prop : Proper q.axes
  angle : ∃ l n, q.Angle (rate p ^ 100) (S.label '' S.dom) F t l n
  distance : ∀ X ∈ S.dom, ‖S.label X‖ ≤ arena p
  jet : ∀ X ∈ S.dom, Shot h q ((rate p ^ 100)⁻¹) (S.place F t) X (rate p ^ 100)

variable {p : TierBudgets} {b : Booth} {S : Screen} {h : ℝ} {F G : Motion} {t s : ℝ} {q : Depth}

namespace Frame

variable (f : Frame p S h F t q) {X : R3}
include f

lemma det_R (hx : X ∈ S.dom) : (S.R h q F t X).det = 1 :=
  (f.reg.det_R _ _ hx f.toOrdered).trans f.prop

private lemma jac0 (hx : X ∈ S.dom) :
    Shot h q (fee p)⁻¹ (S.R h q F t) X (rate p ^ 300) := by
  exact ((f.jet X hx).dev_shot f.reg.pos f.toOrdered (by payfund [])).mono
    (by payfund []) (by payfund [])

lemma jac (hx : X ∈ S.dom) : Shot h q (fee p)⁻¹ (S.R h q F t) X (fee p) :=
  (f.jac0 hx).mono le_rfl (by payfund [])

lemma inv (hx : X ∈ S.dom) :
    Shot h q (fee p)⁻¹ (fun y => (S.R h q F t y).inverse) X (fee p) := by
  apply Shot.congr (f := fun y => adjug (S.R h q F t y))
  · exact fun k => (f.jac0 hx k).adjug3.weaken (by payfund [])
  · filter_upwards [f.reg.domain.mem_nhds hx] with y hy
    exact inverse_eq_adjug_of_det (f.det_R hy)

end Frame

/-- Geometry depends only on the pose. -/
lemma Frame.congr (f : Frame p S h F t q) (e : G s = F t) : Frame p S h G s q where
  toOrdered := f.toOrdered
  reg := f.reg
  prop := f.prop
  angle := by
    obtain ⟨l, n, a⟩ := f.angle
    exact ⟨l, n, a.toOrdered, a.toRates, a.proper, a.large, fun _ => (a.warp _).congr e.symm,
      fun _ _ hy => (a.cone _ _ hy).congr e.symm⟩
  distance := f.distance
  jet := by simp only [place, e]; exact f.jet

/-- A projection to periodic poses. -/
abbrev Projects (p : TierBudgets) (F G : Motion) : Prop :=
  ∀ t, Tiling F t G t (closedBall 0 (p.tierBudget 81000))

section
variable (H : House p b)
include H

lemma room : b.W < b.L / 2 := by payfund [H.length, H.supp]
lemma pos_L : 0 < b.L := by payfund [H.length, H.supp]

lemma projects (hf : F.SupportedIn (closedBall 0 b.W)) (hg : F.IsPeriodization G b.L) :
    Projects p F G := by
  intro t
  rw [← H.support]
  exact .period (by payfund [H.support]) H.length hf hg t

lemma tiles {seat a z} (ev : (b.budget seat).Event a z F) : Projects p F (F.per b.L) :=
  projects H ev.supp (ev.supp.periodization (pos_L H) (room H))

end

namespace Frame

variable (f : Frame p S h F t q) (g : Projects p F G)
include f

lemma covered : S.label '' S.dom ⊆ closedBall 0 (p.tierBudget 81000) := by
  rintro _ ⟨X, hX, rfl⟩
  exact mem_closedBall_zero_iff.mpr ((f.distance X hX).trans (by payfund []))

include g

lemma eq_D : EqOn (S.D G t) (S.D F t) S.dom := by
  intro X hx
  apply EventuallyEq.fderiv_eq
  filter_upwards [f.reg.domain.mem_nhds hx] with y hy
  exact (g t).eqOn (f.covered (mem_image_of_mem S.label hy))

lemma eq_var {X} (hx : X ∈ S.dom) : S.var p G t X = S.var p F t X := by
  simp only [var, Y, f.eq_D g hx]

/-- Transfer geometry to a periodic pose; for the cone transfer use
that distances to every point on the screen do not decrease. -/
lemma view : S.View p h G t q := by
  have eq {X} (hx : X ∈ S.dom) : S.R h q G t =ᶠ[𝓝 X] S.R h q F t := by
    filter_upwards [f.reg.domain.mem_nhds hx] with y hy
    simp only [R, f.eq_D g hy]
  refine ⟨f.toOrdered, f.prop, ?_, ?_, ?_⟩
  · exact fun _ hx => ((f.jac hx).congr (eq hx)).mono (by payfund []) (by payfund [])
  · exact fun _ hx => ((f.inv hx).congr ((eq hx).fun_comp
      ContinuousLinearMap.inverse)).mono (by payfund []) (by payfund [])
  intro x
  obtain ⟨a, tile, core⟩ : ∃ a, Tile F t G t x a (closedBall 0 (p.tierBudget 81000)) ∧
      (x ∈ S.label '' S.dom → a = 0) := by
    by_cases hx : x ∈ S.label '' S.dom
    · exact ⟨0, (g t).core _ (f.covered hx), fun _ => rfl⟩
    · obtain ⟨a, tile⟩ := (g t).all x
      exact ⟨a, tile, fun hy => (hx hy).elim⟩
  obtain ⟨l, n, b⟩ := f.angle
  have w := b.warp (a + x)
  refine ⟨_, _, b.forward _, b.back _, b.pair _, (tile.warp w).mono (by payfund []), ?_, ?_⟩
  · intro hx
    rw [core hx, zero_add]
    apply mul_right_cancel₀ (b.warp x).pos_n.ne'
    rw [b.pair, b.active x hx, div_eq_mul_inv]
  · intro X hx v
    have hy := mem_image_of_mem S.label hx
    rw [tile.replica.D, ((g t).core _ (f.covered hy)).replica.D, zero_add]
    exact (b.cone _ _ hy v).trans (by payfund [w.pos_l, tile.far _ (f.covered hy)])

end Frame

/-! ### The circuit -/

abbrev Spindle := Spool Single

/-- A screen that can be fed in a particular orientation. -/
structure Sheet (p : TierBudgets) (S : Screen) (h δ : ℝ) (O : Axes) : Prop
    extends S.Regular h where
  proper : Proper O
  small : ∀ X ∈ S.dom, ‖S.label X‖ ≤ arena p
  port {X} : X ∈ S.dom → ∀ σ, Lens.port δ O σ (h • X) ∈ ctube 1 1
  convex : Convex ℝ S.dom
  origin : 0 ∈ S.dom
  axis : ∀ X ∈ S.dom, O.symm X 2 • aim O 2 ∈ S.dom

def Hit (S : Screen) (h δ : ℝ) (O : Axes) (σ : ℝ) (e : R3 → R3) : Prop :=
  ∀ X ∈ S.dom, e (S.label X) = δ • volumeCoordinates (Lens.port δ O σ (h • X))

/-- A winding circuit ready for entrances at a leased seat. -/
structure Circuit (p : TierBudgets) (b : Booth) (seat : ℝ) (d : Spindle) (r : Rig) : Prop
    extends Lease p b seat r, d.Ready, d.Armed r where
  rate_eq : d.Q = rate p
  overhead_le : d.P ≤ p.tierBudget 0

/-- Through entrance `E`, this spindle will see the screen. -/
structure Entrance (p : TierBudgets) (S : Screen) (h : ℝ) (d : Spindle) (r : Rig)
    (O : Axes) (σ : ℝ) (E : Motion) : Prop extends
    Sheet p S h d.δ O, Win r d.Q E where
  hit : Hit S h d.δ O σ (E 1)

namespace Circuit

variable {d : Spindle} {r : Rig} {O : Axes} {σ : ℝ} {E : Motion}
variable {seat : ℝ} (c : Circuit p b seat d r) (e : Entrance p S h d r O σ E)
include c e

/-- Geometry at a snapshot by lens prefix geometry. -/
lemma frame {j} (hj : j ≤ d.J) (snap : d.Snapshot E j (F t)) :
    Frame p S h F t (d.depth j O) where
  toOrdered := c.ordered ..
  reg := e.toRegular
  prop := e.proper
  angle := by
    rw [← c.rate_eq]
    refine ⟨_, _, c.seated e.proper e.bound ?_ hj snap⟩
    rintro _ ⟨X, hx, rfl⟩
    exact ⟨_, e.port hx σ, by rw [Spool.place, e.hit X hx, inv_smul_smul₀ c.dil.ne']⟩
  distance := e.small
  jet X hx k := by
    rw [← c.rate_eq]
    let L := lift h (d.depth j O)
    refine c.stretch hj snap (O := O) (σ := σ) (y := h • X)
      (f := fun v => S.label (X + L v)) ?_
    have lim : Tendsto (fun v => X + L v) (𝓝 0) (𝓝 X) := by
      have g : Continuous (fun v => X + L v) := continuous_const.add L.continuous
      simpa using g.tendsto 0
    filter_upwards [lim.eventually (e.domain.mem_nhds hx)] with v hv
    have eq : h • X + (d.depth j O).stretch v = h • (X + L v) := by
      unfold L
      rw [smul_add, lift, smul_apply, smul_inv_smul₀ e.pos.ne']
    rw [eq]
    exact ⟨e.port hv σ, e.hit _ hv⟩

lemma wound (j) (X) (hx : X ∈ S.dom) :
    d.wound E j (S.label X) = d.δ • d.w.chart j (Lens.port d.δ O σ (h • X)) :=
  c.wound_chart (e.port hx σ) (e.hit X hx) _

end Circuit

/-! ### Arming -/

/-- Room on the lease to wind the circular tube of this scale. -/
structure Girth (p : TierBudgets) (seat δ : ℝ) : Prop where
  ok : seat ∈ Icc 1 (arena p)
  pos : 0 < δ
  lower : (arena p)⁻¹ ≤ δ
  upper : δ * p.tierBudget 1 ≤ seat

/-- Ability to run the circuit in orientation `O`. The unlocking
moves are entrances to request from the synthesis rig. -/
structure Key (p : TierBudgets) (S : Screen) (seat h δ : ℝ) (O : Axes) : Prop
    extends Sheet p S h δ O where
  unlock (σ : ℝ) : ∃ E : Motion, E.IsMove ∧ E.SupportedIn (closedBall 0 seat) ∧
    E.Bound (input p) ∧ Hit S h δ O σ (E 1)

variable {d : Spindle} {seat : ℝ} {r : Rig}

namespace Circuit

variable (c : Circuit p b seat d r)
include c

lemma request (m : F.IsMove) (s : F.SupportedIn (closedBall 0 seat)) (f : F.Bound (input p)) :
    ∃ G, Win r d.Q G ∧ G 1 = F 1 := by
  rw [c.rate_eq]
  exact ⟨_, c.does.take m (c.size.symm ▸ s) f⟩

lemma enter {O} (k : Key p S seat h d.δ O) (σ) : ∃ E, Entrance p S h d r O σ E := by
  obtain ⟨_, m, s, f, hit⟩ := k.unlock σ
  obtain ⟨_, w, e⟩ := c.request m s f
  exact ⟨_, k.toSheet, w, e.symm ▸ hit⟩

end Circuit

end Screens

/-! ## Cartesian and bent tube entrances

A quarter-turn and longitude shift inside the standard circular tube
is isotopic to inclusion through volume embeddings; extend to ambient.
This gives the oriented entrance from the bent tube. We also use it
for a transverse translation at the tip of a deep winding.
-/

section Dock

open Real

lemma axisY_symm (x : R3) : axisY.symm x = !₂[x 1, -x 0, x 2] := by
  apply axisY.injective
  rw [axisY.apply_symm_apply, axisY_apply]
  exact Clasp.vec_ext (neg_neg _).symm rfl rfl

/-! ### Turning in a solid torus -/

section

/-- Roll the meridians by a quarter turn and shift longitude. -/
def Roller (C : ℝ) : Prop :=
  ∀ σ : ℝ, ∃ F : Motion, F.IsMove ∧ F.SupportedIn (closedBall 0 C) ∧ F.Bound C ∧
    ∀ x ∈ ctube 0.7 0.7, F 1 (volumeCoordinates x) = volumeCoordinates (axisY.symm x + σ • unitVec 2)

private def roll (t σ : ℝ) (x : R3) : R3 := Coil.spinZ t x + σ • unitVec 2

private lemma safe (t σ) {x} (hx : x ∈ tube 1 1) : -π < roll t σ x 1 := by
  simp [roll, Coil.spinZ_apply]
  refine (neg_le_neg two_le_pi).trans_lt (abs_lt.mp ((abs_add_le ..).trans_lt ?_)).1
  rw [abs_mul, abs_mul, ← one_add_one_eq_two]
  exact add_lt_add ((mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans_lt hx.1)
    ((mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans_lt hx.2)

private lemma vol (t σ) : TubeVolume 1 1 (volumeCoordinates ∘ roll t σ) := by
  intro x hx
  have d : HasFDerivAt (roll t σ) ((Coil.spinZ t : Mat 3 3)) x :=
    ((Coil.spinZ t : Mat 3 3)).hasFDerivAt.add_const _
  rw [((differentiableAt_volumeCoordinates (safe t σ hx)).hasFDerivAt.comp x d).fderiv]
  exact (LinearMap.det_comp _ _).trans
    ((congrArg₂ (·*·) (det_volumeCoordinates (safe t σ hx)) (Coil.det_spinZ t)).trans (one_mul _))

private lemma roll_rel (t σ) {x y} : Rel (roll t σ x) (roll t σ y) ↔ Rel x y := by
  have fix (k) : Coil.spinZ t (period k) = period k := by
    rw [Coil.spinZ_apply]; simp [period]
  exact exists_congr fun k => by
    rw [roll, roll, add_right_comm, add_left_inj, ← fix k, ← map_add,
      (Coil.spinZ t).injective.eq_iff, fix]

private lemma roll_periodic (t σ) : TubePeriodic (volumeCoordinates ∘ roll t σ) := by
  intro x y h
  exact periodic_volumeCoordinates ((roll_rel t σ).mpr h)

private lemma gev {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {t σ : Z → ℝ}
    {x : Z → R3} {z} (hz : x z ∈ tube 1 1) (ht : GevreyAt t z)
      (hs : GevreyAt σ z) (hx : GevreyAt x z) :
    GevreyAt (fun y => volumeCoordinates (roll (t y) (σ y) (x y))) z := by
  refine GevreyAt.post (f := fun y => roll (t y) (σ y) (x y)) ?_ (gAt_volumeCoordinates (safe _ _ hz))
  simp only [roll, Coil.spinZ_apply]
  fun_prop

private lemma chart (t σ) : TubeChart 1 1 (volumeCoordinates ∘ roll t σ) where
  gev _ hx := gev (x := id) hx (by fun_prop) (by fun_prop) (by fun_prop)
  det x hx := (vol t σ x hx).symm ▸ zero_lt_one
  eq x hx y hy := (volumeCoordinates_eq_volumeCoordinates (safe t σ hx)
    (safe t σ hy)).trans (roll_rel t σ)

lemma roller : ∃ C ≥ 1, Roller C := by
  have id0 : volumeCoordinates ∘ roll 0 0 = volumeCoordinates := by
    funext x
    simp [roll, Coil.spinZ_zero]
  let t : ℝ := -(1 / 4)
  obtain ⟨S, hS, B, hB, g⟩ := tube_transfer_family
    (F := fun p : ℝ × ℝ => volumeCoordinates ∘ roll p.1 p.2)
    (A := {t} ×ˢ Icc 0 1) (a := 0.7) (b := 0.7) (a' := 1) (b' := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isCompact_singleton.prod isCompact_Icc) id0
    (fun _ hz => gev hz.2 gevreyAt_fst.fst gevreyAt_fst.snd gevreyAt_snd)
    (fun _ => roll_periodic ..) (fun _ => chart ..) (fun _ _ => vol _ _)
  obtain ⟨r, hr⟩ := hS.isBounded.subset_closedBall 0
  refine ⟨max r B, hB.trans (le_max_right ..), fun σ => ?_⟩
  obtain ⟨_, m, -, s, b, e⟩ := g (t, Int.fract σ)
    ⟨rfl, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨_, m, s.mono (hr.trans (closedBall_subset_closedBall (le_max_left ..))),
    b.mono (le_max_right ..), fun x hx => ?_⟩
  rw [e x hx, Function.comp_apply, roll, show Coil.spinZ t = axisY.symm from Coil.spinZ_neg _]
  have u : (⌊σ⌋ : ℝ) • (unitVec 2 : R3) = period ⌊σ⌋ := by
    ext i; fin_cases i <;> simp [unitVec]
  rw [Int.fract, sub_smul, ← add_sub_assoc, u,
    sub_eq_add_neg, ← period_neg, volumeCoordinates_add_period]

end

/-! ### Key inventory -/

/-- Entrances available. -/
structure Docks (p : TierBudgets) : Prop where
  roller : ∃ C ∈ Icc 1 (p.tierBudget 0), Roller C
  door : ∃ C ∈ Icc 1 (p.tierBudget 0), Doorway C

open Analysis.AsymptoticField in
lemma cushion [Scale] {p} (h : Sun p) (C : ℝ) : Ev i, C ≤ (p i).tierBudget 0 := by
  filter_upwards [((Growth.const C).trans_smaller h.reserve).lt] with i hi
  rw [Real.norm_eq_abs, abs_of_pos ((p i).pos _)] at hi
  exact (le_abs_self _).trans hi.le

open Analysis.AsymptoticField in
lemma docks [Scale] {p} (h : Sun p) :
    Ev i, Docks (p i) := by
  obtain ⟨C, c, k⟩ := roller
  obtain ⟨D, d, g⟩ := doorway
  filter_upwards [cushion h C, cushion h D] with i hc hd
  exact ⟨⟨C, ⟨c, hc⟩, k⟩, ⟨D, ⟨d, hd⟩, g⟩⟩

abbrev cartSeat (p : TierBudgets) := p.tierBudget 45000
abbrev portSeat (p : TierBudgets) := p.tierBudget 33000
abbrev cartRange (p : TierBudgets) := Icc (p.tierBudget 41500) (p.tierBudget 43000)
abbrev portRange (p : TierBudgets) := Icc (p.tierBudget 30500)⁻¹ (p.tierBudget 30500)

variable {p : TierBudgets} {δ h : ℝ} {O : Axes}

lemma girth_cart (hd : δ ∈ cartRange p) : Girth p (cartSeat p) δ := by
  constructor
  · exact ⟨by payfund [], by payfund []⟩
  all_goals payfund [hd.1, hd.2]

lemma girth_port (hd : δ ∈ portRange p) : Girth p (portSeat p) δ := by
  constructor
  · exact ⟨by payfund [], by payfund []⟩
  all_goals payfund [hd.1, hd.2]

lemma cart_norm (hh : 0 < h) {X} (hx : X ∈ (cart p h).dom) :
    ‖h • X‖ ≤ p.tierBudget 41000 := by
  rw [norm_smul, Real.norm_of_nonneg hh.le]
  payfund [hh, mem_ball_zero_iff.mp hx]

lemma sheet_cart (hh : 0 < h) (hd : δ ∈ cartRange p) (o : Proper O) :
    Sheet p (cart p h) h δ O where
  toRegular := regular_cart p hh
  proper := o
  small _ hx := (cart_norm hh hx).trans (by payfund [])
  port hx _ := port_mem (girth_cart hd).pos _ _ ((cart_norm hh hx).trans (by payfund [hd.1]))
  convex := convex_ball ..
  origin := mem_ball_self (by payfund [hh])
  axis X hx := by
    refine mem_ball_zero_iff.mpr (lt_of_le_of_lt ?_ (mem_ball_zero_iff.mp hx))
    rw [norm_smul, aim, O.norm_map, norm_unitVec, mul_one]
    exact (PiLp.norm_apply_le _ _).trans_eq (O.symm.norm_map X)

private lemma Docks.aperture (k : Docks p) (hd : δ ∈ cartRange p)
    (o : Proper O) (σ) : ∃ E : Motion, E.IsMove ∧ E.SupportedIn (closedBall 0 (cartSeat p)) ∧
    E.Bound (input p) ∧ ∀ x, ‖x‖ ≤ δ / 4 → E 1 x = δ • volumeCoordinates (Lens.port δ O σ x) := by
  obtain ⟨_, c, g⟩ := k.door
  obtain ⟨_, m, s, b, e⟩ := g (by payfund [hd.1] : 1 ≤ δ) o σ
  exact ⟨_, m, s.mono ((ball_subset_ball (by payfund [hd.1, hd.2, c.2])).trans
    ball_subset_closedBall), b.mono (by payfund [hd.1, hd.2, c.2]), e⟩

/-- From a Cartesian ball. -/
lemma Docks.key_cart (k : Docks p) (hh : 0 < h) (hd : δ ∈ cartRange p) (o : Proper O) :
    Key p (cart p h) (cartSeat p) h δ O := by
  refine ⟨sheet_cart hh hd o, fun σ => ?_⟩
  obtain ⟨_, m, s, b, e⟩ := k.aperture hd o σ
  exact ⟨_, m, s, b, fun _ hx => e _ ((cart_norm hh hx).trans (by payfund [hd.1]))⟩

/-- Reserve placement on a bigger ball, not just the screen. -/
lemma Circuit.placed {b d r} (c : Circuit p b (cartSeat p) d r) (k : Docks p) (hh : 0 < h)
    (hd : d.δ ∈ cartRange p) (o : Proper O) (σ) :
    ∃ E, Entrance p (cart p h) h d r O σ E ∧ d.Placed O σ E := by
  obtain ⟨_, m, s, w, hit⟩ := k.aperture hd o σ
  obtain ⟨_, g, e⟩ := c.request m s w
  rw [← e] at hit
  exact ⟨_, ⟨sheet_cart hh hd o, g, fun _ hx =>
    hit _ ((cart_norm hh hx).trans (by payfund [hd.1]))⟩, o, g.bound, hit⟩

/-! ### Bent tube -/

local notation "bent" => Purify.port

variable {F : Motion}

private lemma pi_lt {x} (hx : x ∈ tube 0.25 0.25) : -π < x 1 :=
  tube_radius (le_trans (by norm_num) two_le_pi) hx

lemma regular_port (hh : 0 < h) (hd : 0 < δ) : (bent h δ F).Regular h := by
  let L : Mat 3 3 := (h / δ) • 1
  refine ⟨hh, isOpen_tube.preimage L.continuous, ?_, ?_⟩
  · intro x hx
    have a := (gAt_volumeCoordinates (pi_lt (x := L x) hx)).contDiffAt.comp x L.contDiff.contDiffAt
    exact ((F.smooth_at 1).contDiffAt.comp x (a.const_smul δ)).contDiffWithinAt
  · intro x hx
    have y := pi_lt (x := L x) hx
    have d := (((differentiableAt_volumeCoordinates y).hasFDerivAt.comp x L.hasFDerivAt).const_smul δ)
    have j := (F.diff 1 _).hasFDerivAt.comp x d
    change HasFDerivAt (bent h δ F).label
      (F.D 1 _ * (δ • (fderiv ℝ volumeCoordinates (L x) * L))) x at j
    rw [j.fderiv, mat_det_mul, F.det_D, one_mul, mat_det_smul, mat_det_mul, det_volumeCoordinates y,
      one_mul]
    unfold L
    rw [mat_det_smul, mat_det_one, mul_one, ← mul_pow, mul_div_cancel₀ _ hd.ne']

private lemma tube_convex : Convex ℝ (tube 0.25 0.25) := by
  let proj (i : Fin 3) : R3 →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap
  have c : Convex ℝ {y : ℝ | |y| < 0.25} := by
    simp only [abs_lt]
    exact convex_Ioo _ _
  exact (c.linear_preimage (proj 0)).inter (c.linear_preimage (proj 1))

private lemma volumeCoordinates_small {x} (hx : x ∈ tube 0.25 0.25) : ‖volumeCoordinates x‖ ≤ 2 :=
  (norm_lt_two_of_mem_disk (volumeCoordinates_mem_disk
    (ctube_mono (by norm_num) (by norm_num) (tube_subset_ctube hx)))).le

private lemma port_eq (σ : ℝ) (X : R3) :
    Lens.port δ axisY σ (h • X) = axisY.symm ((h / δ) • X) + σ • unitVec 2 := by
  rw [Lens.port, map_smul, smul_smul, map_smul, ← div_eq_inv_mul]

lemma axisY_on {w} {x} (hx : x ∈ ctube w w) (σ : ℝ) :
    axisY.symm x + σ • unitVec 2 ∈ ctube w w := by
  simp [axisY_symm, mem_ctube, hx.1, hx.2]

private lemma sheet_port (hh : 0 < h) (hd : δ ∈ portRange p)
    (s : F.SupportedIn (closedBall 0 (p.tierBudget 31000))) :
    Sheet p (bent h δ F) h δ axisY where
  toRegular := regular_port hh (girth_port hd).pos
  proper := det_axisY
  small X hx := by
    apply mem_closedBall_zero_iff.mp
    apply (s.mono (closedBall_subset_closedBall (by payfund []))).mapsTo 1
    rw [mem_closedBall_zero_iff, norm_smul]
    payfund [hd.1, hd.2, volumeCoordinates_small hx]
  port hx σ := by
    rw [port_eq]
    exact ctube_mono (by norm_num) (by norm_num) (axisY_on (tube_subset_ctube hx) σ)
  convex := tube_convex.linear_preimage ((h / δ) • (LinearMap.id : R3 →ₗ[ℝ] R3))
  origin := by
    change (h / δ) • (0 : R3) ∈ tube _ _
    rw [smul_zero, mem_tube]
    norm_num
  axis X _ := by
    rw [aim_y_two]
    change (h / δ) • _ ∈ tube _ _
    simp [mem_tube]; norm_num

/-- From a bent tube. Undo the bend, then use a roll. -/
lemma Docks.key_port (k : Docks p) (hh : 0 < h) (hd : δ ∈ portRange p)
    (m : F.IsMove) (b : F.Bound (p.tierBudget 31000))
    (s : F.SupportedIn (closedBall 0 (p.tierBudget 31000))) :
    Key p (bent h δ F) (portSeat p) h δ axisY := by
  refine ⟨sheet_port hh hd s, fun σ => ?_⟩
  obtain ⟨_, c, r⟩ := k.roller
  obtain ⟨G, gm, gs, gb, e⟩ := r σ
  have pos := (girth_port hd).pos
  have bound : (G.dilate δ).Bound (p.tierBudget 31000) :=
    (gb.dilate (Q := p.tierBudget 30500) (by payfund []) pos.ne'
      (by payfund [hd.1, hd.2]) (by payfund [hd.1])).mono (by payfund [c.2])
  refine ⟨_, m.symm.trans (gm.dilate δ), ?_, (b.symm.trans bound).mono (by payfund []), ?_⟩
  · exact (s.symm.mono (closedBall_subset_closedBall (by payfund []))).trans
      ((gs.dilate_closedBall pos.le).mono
        (closedBall_subset_closedBall (by payfund [hd.1, hd.2, c.2])))
  · intro X hx
    rw [Motion.trans_apply]
    change G.dilate δ 1 (F.symm 1 (F 1 _)) = _
    rw [F.symm_apply_apply, G.dilate_apply pos.ne', inv_smul_smul₀ pos.ne',
      e _ (ctube_mono (by norm_num) (by norm_num) (tube_subset_ctube hx)), port_eq]

end Dock

end VorticityPreparation.LayerGeneration.Purify.Iris

end

end OAI.MathematicalPhysics.NavierStokes
