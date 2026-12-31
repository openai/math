module

public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching.Estate.Couple
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Geometry
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Play
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching.Mill
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Near
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StabilityOfProbeSpectra
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Reading off the waves

Finish coupling the waves back to the hull. Provides `ForgeOK` as used
by `Couple`.

* From `Mill` we have an apron solver run depending on the root motion
  and the slot launches. Pad the leaf displacement, the increment to
  its deformation frame, and the stress on the root (all supported in
  solver core). We can then read through the full label domain outside
  the solver world. This gives a player for deep service, subject to
  balance of the root motion against that stress.
* Also provide for analytic and probe-graded families through the entire
  solver and readout. At fixed schedule choose pivots once across the forge.
  Their right inverses are continuous-linear and shift equivariant, so can
  use solver mark property with both analytic and prism marks. The auxiliary
  fitted label can then use the inversion oracle of `Geometry`.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open GaugeSpace OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.LayerMatching

open Analysis.AsymptoticField Set
open PressureFeedback NonlinearStack
open scoped FastCol Asymptotic.FastAngles Matrix Matrix.Norms.Elementwise

open MovingDomain DifferentialLayer SymbolAlgebra
open Real (exp exp_pos exp_le_exp)
open Estate
open PressureFeedback.Geo (scale rod)

section

variable [Scale]
variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
variable {E : Estate} {b : Banner I J} {t : Terms J}

local notation "ST" => 𝓡 × AsymptoticVector3
local notation "𝕎" => E.pocket b
local notation "sc" => E.score b

namespace Mill

local notation "metal" => tender E.gain
local notation "ap" => Score.stack sc

section
variable {j : Node J} {c : Cast I J} {Y : ST → AsymptoticVector3}

/-- Stress symbol to physical root stress. -/
def phys (S : DifferentialLayer.Mat3 (𝕎).Sym) := mute ((sc).stressAt S)

/-- Read an actual run. -/
def sigma (z : DifferentialLayer.Run (𝕎).Sym J) := phys ((ap).stress z 0)

def layer (j : Node J) (Y : ST → AsymptoticVector3)
    (z : DifferentialLayer.Run (𝕎).Sym J) := (sc).lay z Y j

def layerBar (j : Node J) (Y : ST → AsymptoticVector3)
    (z : DifferentialLayer.Run (𝕎).Sym J) : Pt I → AsymptoticMatrix3 :=
  aside (E.bar Y) + (𝕎).padM ((z.F j).1 - (z.F 0).1)

def leaf (j : Node J) (a : Hull) (z : DifferentialLayer.Run (𝕎).Sym J) : Player I where
  h := a
  Y := layer j (E.root a) z
  F := layerBar j (E.root a) z
  q p := E.pick (p.1, layer j (E.root a) z p)

/-! ## Reading through the full label domain -/

variable (h : Schedule E b t)
include h

theorem stage : Glue.Stage sc E.Ω E.core :=
  let ⟨_, _, w⟩ := h.pass.warrant
  ⟨h.estate.open_U, w.open_W, h.pass.sub, fun _ hp => ⟨hp.1, h.pass.support hp.2⟩, w.inset⟩

theorem pad {f} (l : (ap).compactAt j f) :
    Played E b j ((𝕎).pad f) := by
  have tag : b.Tag univ ((𝕎).pad f) := h.world.tag_pad l.1.2 rfl
  exact {
    toNice := h.world.nice_pad (stage h).openW (stage h).inset _ l.2
    early := fun t _ x _ θ θ' => h.world.early_pad l.1.1 (t, x, θ') θ
    gated := fun t _ x _ => tag.gate t x trivial
  }

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]

omit h in
theorem rows {f : Pt I → Fin 3 → X}
    (hf : ∀ i, Played E b j (fun p => f p i)) : Played E b j f where
  toNice := .pi (fun i => (hf i).toNice)
  early _ ht _ hx _ _ e := funext fun i => (hf i).early _ ht _ hx _ _ e
  gated _ ht _ hx _ _ _ g := funext fun i => (hf i).gated _ ht _ hx _ _ _ g

variable [ModelVectorSpace X X₀]

omit h in
theorem scale_field (r : 𝓡) {f : Pt I → X}
    (hf : Played E b j f) : Played E b j (fun p => r • f p) where
  toNice := .smul (.const r) hf.toNice
  early _ ht _ hx _ _ e := congrArg _ (hf.early _ ht _ hx _ _ e)
  gated _ ht _ hx _ _ _ g := congrArg _ (hf.gated _ ht _ hx _ _ _ g)

theorem layer_field [FiniteDimensional 𝓡 X] {g : ST → X} {A} {f}
    (l : MovingDomain.LineExtensionBound E.L g A)
      (hf : Played E b j f) : Played E b j (aside g + f) where
  toNice := ((h.estate.jet_of l).nice_aside (l.reg h.estate.ledger.sheet)).add hf.toNice
  early _ ht _ hx _ _ e := congrArg (_ + ·) (hf.early _ ht _ hx _ _ e)
  gated _ ht _ hx _ _ _ g := congrArg (_ + ·) (hf.gated _ ht _ hx _ _ _ g)

end

theorem padV {f} (l : DifferentialLayer.VPred ((ap).compactAt j) f) :
    Played E b j ((𝕎).padV f) :=
  rows (fun k => pad h (l k))

theorem padM {f} (l : DifferentialLayer.MPred ((ap).compactAt j) f) :
    Played E b j ((𝕎).padM f) :=
  rows (fun i => padV h (l i))

/-! ## Stress ball -/

open ContinuousLinearMap in
theorem mute_lineExtensionBound {f : Pt I → AsymptoticMatrix3} {A : ℝ} (ha : 0 ≤ A)
    (n : (E.stage b).Nice f) (c : ∀ p, ‖f p‖ ≤ A) :
    MovingDomain.LineExtensionBound E.L (mute f) A := by
  let L : (ST) →L[𝓡] Pt I := (fst ..).prod ((snd ..).prod 0)
  have a : MapsTo L E.dom (E.stage b).S := fun _ hp => ⟨hp.1, hp.2, trivial⟩
  have k : MapsTo L E.dirs (E.stage b).dirs := by
    intro v hv
    refine ⟨hv.1, ?_⟩
    change ‖(E.dx * v.2, b.da * 0)‖ ≤ 1
    simpa [Prod.norm_def] using! hv.2
  refine h.estate.of_jet ha (n.reg.comp (RegularOn.id.clm L) a) fun p hp =>
    (n.rebind (h.estate.stage h.pass) (fun p _ => c p) (a hp)).comp_linear L k

theorem norm_base : ‖(sc).d0‖ = E.d := Geo.norm_rod h.estate.d

theorem phys_ball {S} (l : DifferentialLayer.MPred ((ap).compactAt 0) S) {r : ℝ} (hr : 0 ≤ r)
    (c : ‖S‖ ≤ r * (budget E / E.d ^ 2)) :
    E.Ball (phys S) (r * E.window) := by
  have n : (E.stage b).Nice ((sc).stressAt S) :=
    (scale_field _ (padM h l)).toNice
  refine ⟨mute_lineExtensionBound h (by unfold window; positivity) n (fun p => ?_), ?_⟩
  · rw [Score.stressAt, norm_smul, norm_inv, norm_pow, norm_base h]
    unfold window
    unfold budget at c
    trop [((𝕎).norm_padM_le S p).trans c, hr, h.estate.d, lin% h.estate.p]
  · intro p hp nz
    by_contra k
    apply nz
    have hx : p.2 ∉ (sc).core := fun hx => k ((stage h).core ⟨hp.1, hx⟩)
    rw [phys, mute, Score.stressAt,
      Score.seal_padM (s := sc) (p := (p.1, p.2, 0)) (fun i j => (l i j).2) hp.1 hx, smul_zero]

namespace Casting

variable {z : DifferentialLayer.Run (E.pocket b).Sym J} (s : Casting t j c Y z)
include s

theorem stress_loc : DifferentialLayer.MPred ((ap).compactAt 0) ((ap).stress z 0) :=
  Stack.Structure.stress_loc h.setup.toStructure s.weave.region 0

theorem ball : E.Ball (sigma z) E.window := by
  rw [← one_mul E.window]
  exact phys_ball h (s.stress_loc h) zero_le_one (by rw [one_mul]; exact s.stress)

omit h in
theorem zero (hj : j = 0) : sigma z = 0 := by
  rw [sigma, phys, ← hj, Score.stressAt_last s.weave.toDone]
  rfl

theorem upgrade_ball {k z'} (s' : Casting t k c Y z') (r : Relative E b j k z z') :
    E.Ball (sigma z' - sigma z) (‖b.ell j‖ ^ 2 * E.window) := by
  have sub : sigma z' - sigma z = phys ((ap).stress z' 0 - (ap).stress z 0) := by
    funext p
    simp only [Pi.sub_apply, sigma, phys, mute, Score.stressAt, World.padM_sub, smul_sub]
  rw [sub]
  exact phys_ball h ((Stack.Structure.compact_inv h.setup.toStructure 0).subM
    (s'.stress_loc h) (s.stress_loc h))
    (sq_nonneg _) r.stress

/-! ## Layer position and frame -/

theorem played : Played E b j (layer j Y z) :=
  layer_field h (s.berth.loan h.estate)
    (scale_field _ (padV h (s.weave.offset_loc j le_rfl).1))

theorem played_frame : Played E b j (layerBar j Y z) :=
  layer_field h (s.berth.bar h.estate) (padM h (s.weave.F_loc (Fin.zero_le j) le_rfl).1)

theorem target {p} (hp : p ∈ (E.stage b).S) :
    E.Target (p.1, p.2.1) (layer j Y z p) := by
  have hx : (p.1, p.2.1) ∈ E.dom := ⟨hp.1, hp.2.1⟩
  refine ⟨hx, ?_⟩
  rw [layer, Score.lay, Pi.add_apply, aside, add_sub_right_comm]
  refine um_add
    ((s.berth.y.bound hx).trans ?_) ?_
  · unfold buffer; trop [lin% h.estate.p, h.estate.d]
  · rw [Score.physical, norm_smul, norm_inv, norm_base h]
    have c := ((𝕎).norm_padV_le _ p).trans s.shift
    unfold budget at c
    unfold buffer
    trop [c, h.estate.d, lin% h.estate.p]

theorem y {p} (hp : p ∈ (E.stage b).S) :
    ‖layer j Y z p - aside E.S p‖ ≤ E.fee / E.d ^ 2 :=
  (s.target h hp).near.trans (by unfold buffer fee; trop [h.estate.d, lin% h.estate.p])

theorem frame_cost {p} (hp : p ∈ (E.stage b).S) :
    ‖layerBar j Y z p - aside (E.bar E.S) p‖ ≤ E.buffer / E.d := by
  have hx : (p.1, p.2.1) ∈ E.dom := ⟨hp.1, hp.2.1⟩
  rw [layerBar, Pi.add_apply, add_sub_right_comm]
  refine um_add
    (((s.berth.change h.estate).bound hx).trans ?_)
    ((((𝕎).norm_padM_le _ p).trans s.frame).trans ?_)
  · unfold buffer; trop [lin% h.estate.p, h.estate.d]
  · unfold budget buffer; trop [lin% h.estate.p, h.estate.d]

omit s in
theorem upgrade_y {k z'} (r : Relative E b j k z z') (Y) (p) :
    ‖layer k Y z' p - layer j Y z p‖ ≤ ‖b.ell j‖ * (E.fee / E.d ^ 2) := by
  rw [layer, layer, ← Pi.sub_apply, Score.lay_sub, Score.physical, norm_smul, norm_inv,
    norm_base h, Prod.fst_sub]
  have k := ((𝕎).norm_padV_le _ p).trans r.shift
  unfold budget at k
  unfold fee
  trop [k, h.estate.d, lin% h.estate.p]

theorem aligns : (sc).Root z Y 0 := h.rack_root s.berth s.root

open Filter Topology in
theorem frame_sample (β) :
    EqOn (sample b.theta β (layerBar j Y z))
      (E.bar (sample b.theta β (layer j Y z))) E.dom := by
  intro p hp
  let q := (p.1, p.2, b.theta p.2 + β)
  change E.bar Y p + (𝕎).padM _ q = _
  by_cases a : p.2 ∈ (𝕎).W
  · have m := s.weave.frame_lay h.score (s.aligns h) le_rfl β (p := p) ⟨hp.1, a⟩
    rw [jac_scale] at m
    refine Eq.trans ?_ m.symm
    rw [(𝕎).padM_apply _ (show q.2.1 ∈ (𝕎).W from a), A.mat_sub, s.root]
    have hq : q ∈ (𝕎).S := ⟨hp.1, a, trivial⟩
    rw [h.read₁ s.berth hq]
    exact add_sub_cancel _ _
  · have hx : p.2 ∉ (sc).core := fun c => a ((stage h).inset.sub c)
    have near : sample b.theta β (layer j Y z) =ᶠ[𝓝 p] Y := by
      have o := h.world.open_U.prod (h.score.core_closed (stage h).inset).isOpen_compl
      refine (o.eventually_mem (x := p) ⟨hp.1, hx⟩).mono ?_
      intro p hp
      exact s.weave.lay_off le_rfl Y (p := (p.1, p.2, _)) hp.1 hp.2
    rw [(𝕎).padM_of_notMem _ (show q.2.1 ∉ (𝕎).W from a), add_zero,
      Estate.bar, Estate.bar, MovingDomain.frame_congr near]

theorem close [Geo.CollarTheory] (β) :
    E.Close (sample b.theta β (layer j Y z)) := by
  have a {p} (hp : p ∈ E.dom) : (p.1, p.2, b.theta p.2 + β) ∈ (E.stage b).S := ⟨hp.1, hp.2, trivial⟩
  apply h.estate.close
  · exact s.weave.sample_lay h.score (stage h).openW (stage h).inset le_rfl
      s.berth.move.reg (fun _ hp => ⟨hp.1, trivial⟩) β
  · exact fun p hp => (s.target h (a hp)).near
  · intro p hp
    rw [← s.frame_sample h β hp]
    exact s.frame_cost h (a hp)

end Casting

/-! ## Restoring Euler -/

omit h in
theorem range_slice (Y : ST → AsymptoticVector3) {τ} (ht : τ ∈ E.U) :
    MovingDomain.fibre (MovingDomain.along Y '' E.dom) τ = MovingDomain.freeze Y τ '' E.Ω := by
  rw [MovingDomain.fibre_image, Estate.dom, MovingDomain.fibre_prod_of_mem ht]

variable [Geo.CollarTheory] [NearlyInternal.ColKernelTheory]
  {a : Hull} {z : DifferentialLayer.Run (E.pocket b).Sym J}

theorem restore (s : Casting t j c (E.root a) z) (d : E.Docked c.π a)
    (m : E.Balance c.π a (sigma z)) (β) :
    E.Pose (potential b j c β) a (sample b.theta β (layer j (E.root a) z)) := by
  have p : Glue.Played sc z E.Ω E.core E.H (E.root a) (SupplementaryPaths.dz c.π) j 0 β := by
    refine h.score.play s.weave s.announced.load (s.aligns h) ?_ (stage h) le_rfl β
    rw [Pi.zero_apply, Score.physical_zero]
    exact m
  have e := p.euler s.weave.toDone
  rw [Score.physical_zero] at e
  refine {
    euler := e
    launch := by
      have l := p.active.2
      rw [Estate.score, s.announced.total h.world.start] at l
      exact l
    start := fun x hx => (p.start hx).trans (d.start _ hx)
    image := ?_
    exterior := ?_
    passive := fun _ hp => p.quiet.outside ⟨hp.1, fun hc => hp.2 ((stage h).core hc)⟩
    close := s.close h β
  }
  · intro τ ht
    rw [← d.image ht, ← range_slice _ ht, ← range_slice _ ht]
    exact congrArg (fun T => MovingDomain.fibre T τ) p.quiet.image
  · intro τ y ht hy
    refine (p.quiet.exterior ?_).trans (d.wind ht _)
    intro hx
    apply hy
    rw [← d.image ht, ← range_slice _ ht]
    change (τ, y) ∈ MovingDomain.along (E.root a) '' E.dom
    refine image_mono ?_ hx
    exact fun p hp => ⟨hp.1, h.pass.sub ((stage h).inset.sub hp.2)⟩

theorem earned (s : Casting t j c (E.root a) z) (d : E.Docked c.π a)
    (m : E.Balance c.π a (sigma z)) (st : j = 0 → EqOn c.π 0 E.Ω → E.Still a) :
    Earned E b j c (leaf j a z) := by
  have price := h.estate.pick_price h.pass (s.played h) (fun _ hp => s.target h hp)
  have hit {p} (hp : p ∈ (E.stage b).S) := h.estate.pick_hit (s.target h hp)
  refine {
    kept := d.kept
    pose := restore h s d m
    frame := s.frame_sample h
    playedY := s.played h
    playedF := s.played_frame h
    quiet := fun _ hp => s.weave.lay_off le_rfl _ hp.1
    empty := ?_
    still := st
    regQ := price.1
    in_Ω := fun _ hp => (hit hp).mem
    position := fun _ hp => (hit hp).hit.symm
    displacement := price.2
  }
  rintro rfl
  exact fun p _ => congrFun (Score.lay_zero ..) p

end

/-! ## The forge protocol -/

open Motor
variable {L : Alloy E b} {j : Node J}

def forge (L : Alloy E b) : Estate.Forge I J where
  stress j c a := sigma (melt L j c (E.root a))
  play j c a := leaf j a (melt L j c (E.root a))

variable (h : Schedule E b t)
include h

theorem fire [SolverTheory] [CellTheory] [NearlyInternal.ColKernelTheory] [Geo.CollarTheory]
    (u : Mounted t L) {c a} (v : Valid E b j c) (d : E.Docked c.π a) :
    E.Firing b (forge L) j c a := by
  have s := casting h u v d.berth
  refine ⟨rfl, s.ball h, s.zero, earned h s d, fun _ hp => s.y h hp, ?_⟩
  intro k jk v'
  have r := extend h u jk v' d.berth
  exact ⟨s.upgrade_ball h (casting h u v' d.berth) r, fun p _ => Casting.upgrade_y h r _ p⟩

/-! ## Moving the inputs -/

variable {c : 𝓡 → Cast I J} {Y : 𝓡 → ST → AsymptoticVector3}

theorem rack_disc (d : ∀ z, ‖z‖ < 1 → Berth E (Y z)) (p : Pulse E.dom Y) :
    (Mark.analytic (𝕎).Sym).defo.ok (fun z => E.rack b (Y z)) := by
  have o := h.estate.region.isOpen
  have r z hz := (d z hz).move.reg
  have q : Pulse E.dom (MovingDomain.dot ∘ Y) := fun x hx =>
    Disc.cd ((o.eventually_mem hx).mono (fun y hy => p y hy))
      (fun z hz => (r z hz).regAt (o.mem_nhds hx)) _
  constructor <;> refine Mark.ana.mat.mpr (h.world.disc_mat_iff.mpr (fun x hx => ?_))
  · exact ((p.frame o r _ (h.base hx)).matMul (Disc.const _)).congr
      fun z hz => (h.read₁ (d z hz) hx).symm
  · exact ((q.frame o (fun z hz => (r z hz).timeDot o) _ (h.base hx)).matMul (.const _)).congr
      fun z hz => (h.read₂ (d z hz) hx).symm

theorem chord_disc (v : Trial E b j c) (i : Slot J) (hi : i.succ ≤ j) :
    Disc (fun z => (𝕎).printZ ((c z).m i)) :=
  h.world.disc_iff.mpr fun p hp => (v.m i hi p.2 hp.2).congr fun z hz =>
    ((h.pass.fits h.estate).printZ ((v.valid z hz).loud.voices i hi).toNice hp).symm

/-- Need the mark only on the two symbols that are charged on shortening. -/
structure Marked (m : Mark (𝕎).Sym) (j : Node J)
    (z : 𝓡 → DifferentialLayer.Run (𝕎).Sym J) : Prop where
  stress : m.mat.ok (fun x => (ap).stress (z x) 0)
  shift : m.vec.ok (fun x => (Glue.offset ap (z x) j).1)

theorem transfer [SolverTheory] (u : Mounted t L)
    (v : Trial E b j c) (d : ∀ z, ‖z‖ < 1 → Berth E (Y z))
    {m : Mark (𝕎).Sym} (law : m.Laws) (cell : ∀ i, m.CellOK ((ap).cell i))
    (pivot : ∀ i f, m.state.ok f → m.knob.ok (fun z => L i (f z)))
    (pure : m.defo.ok (fun _ => E.rack b E.S))
    (rack : m.defo.ok (fun z => E.rack b (Y z)))
    (voice : ∀ i : Slot J, i.succ ≤ j → m.ok (fun z => (𝕎).printZ ((c z).m i))) :
    Marked m j (fun z => melt L j (c z) (Y z)) := by
  have fam : Family m ap metal (fun z => batch L (c z) (Y z)) j := by
    refine ⟨cell, rack, fun _ _ => pure, fun _ _ => law.knob.zero, fun i hi => ⟨?_, law.state.zero⟩,
      fun i _ _ _ hf _ => pivot i _ hf⟩
    intro a
    change m.ok (fun z => intone E b ((c z).m i) a)
    by_cases ha : a = 2
    · simp only [intone, ha, Pi.single_eq_same]
      exact law.smul _ (voice i hi)
    · simp only [intone, Pi.single_eq_of_ne ha]
      exact law.zero
  have r z hz := ready h u (v.valid z hz) (d z hz)
  have mk := h.setup.facts.marked r fam
  constructor
  · intro a b
    simp only [Stack.stress, h.setup.ell_eq, ← map_pow, Matrix.smul_apply,
      smul_eq_mul, ← Algebra.smul_def]
    exact law.smul _ (mk.2.1 0 a b)
  · exact (h.setup.offset_mark (fun z hz => (h.setup.facts.yield (r z hz)).weave h.setup)
      cell mk le_rfl).1

theorem transfer_disc [SolverTheory] (u : Mounted t L)
    (v : Trial E b j c) (d : ∀ z, ‖z‖ < 1 → Berth E (Y z)) (p : Pulse E.dom Y) :
    Marked (Mark.analytic (𝕎).Sym) j (fun z => melt L j (c z) (Y z)) :=
  transfer h u v d Mark.laws_analytic (fun i => (h.setup.cell i).analytic)
    (fun i _ hf => Mark.ana.knob.mpr ((Mark.ana.state.mp hf).map (L i)))
    (rack_disc h (fun _ _ => h.estate.pure) (fun _ _ => Disc.const _))
    (rack_disc h d p) (chord_disc h v)

variable {k : I}

theorem chord_marked (v : Shaded E b j k c) (i : Slot J) (hi : i.succ ≤ j) :
    ((𝕎).prism k).ok (fun z => (𝕎).printZ ((c z).m i)) :=
  ⟨chord_disc h v.toTrial i hi, fun τ ht x hx θ =>
    Asymptotic.Prism.congr (v.shade i hi x hx θ) (fun z hz ξ =>
      ((h.pass.fits h.estate).printZ ((v.valid z hz).loud.voices i hi).toNice
        (p := (τ, x, θ + Pi.single k ξ)) ⟨ht, hx, trivial⟩).symm)⟩

theorem rack_congr {Y Z} (d : Berth E Y) (d' : Berth E Z) (a : EqOn Y Z E.dom) :
    E.rack b Y = E.rack b Z := by
  have g {F G} (c : EqOn F G E.dom) {p} (hp : p ∈ E.dom) :
      E.bar F p = E.bar G p := by
    rw [Estate.bar, Estate.bar,
      MovingDomain.frame_congr (c.eventuallyEq_of_mem (h.estate.region.isOpen.mem_nhds hp))]
  apply Prod.ext <;> refine h.world.mat_ext fun p hp => ?_
  · rw [h.read₁ d hp, h.read₁ d' hp]
    exact g a (h.base hp)
  · rw [h.read₂ d hp, h.read₂ d' hp]
    exact g (MovingDomain.dot_eqOn h.estate.region.isOpen a) (h.base hp)

theorem prism_even {f : 𝓡 → (𝕎).Sym} (g : ∀ z, ‖z‖ < 1 → (ap).pref 0 (f z)) :
    ((𝕎).prism k).ok f ↔ Disc f ∧ ∀ z, ‖z‖ < 1 → f (-z) = f z :=
  Asymptotic.Prism.ok_even k h.world fun z hz => (g z hz).1 k (Fin.zero_le _)

theorem rack_marked (d : ∀ z, ‖z‖ < 1 → Berth E (Y z))
    (p : Pulse E.dom Y) (e : Par E.dom Y) :
    ((𝕎).prism k).defo.ok (fun z => E.rack b (Y z)) := by
  have neg z hz := rack_congr h (d (-z) (by simpa using hz)) (d z hz) (e z hz)
  have mk := rack_disc h d p
  constructor
  · intro i j
    exact (prism_even h (fun z _ => (h.rack_pref (Y z)).1 i j)).mpr
      ⟨mk.1 i j, fun z hz => by rw [neg z hz]⟩
  · intro i j
    exact (prism_even h (fun z _ => (h.rack_pref (Y z)).2 i j)).mpr
      ⟨mk.2 i j, fun z hz => by rw [neg z hz]⟩

theorem transfer_prism [SolverTheory] (u : Mounted t L)
    (v : Shaded E b j k c) (d : ∀ z, ‖z‖ < 1 → Berth E (Y z))
    (p : Pulse E.dom Y) (e : Par E.dom Y) :
    Marked ((𝕎).prism k) j (fun z => melt L j (c z) (Y z)) :=
  transfer h u v.toTrial d (Asymptotic.Prism.laws k) (Asymptotic.Prism.ok_cell k h.score)
    (fun i _ => Asymptotic.Prism.ok_back k h.world (L i) (fun _ => (u i).shift _))
    (rack_marked h (fun _ _ => h.estate.pure) (fun _ _ => Disc.const _) (fun _ _ _ _ => rfl))
    (rack_marked h d p e) (chord_marked h v)

/-! ## To the physical outputs -/

variable {a : 𝓡 → Hull} {z : 𝓡 → DifferentialLayer.Run (E.pocket b).Sym J}

theorem to_disc (p : E.Plot a)
    (s : ∀ x, ‖x‖ < 1 → Casting t j (c x) (E.root (a x)) (z x))
    (m : Marked (Mark.analytic (𝕎).Sym) j z) :
    Pulse E.dom (sigma ∘ z) ∧ Recital E b (fun x => leaf j (a x) (z x)) := by
  have pos {q} (hq : q ∈ (E.stage b).S) :
      Disc (fun x => layer j (E.root (a x)) (z x) q) :=
    (p.root (q.1, q.2.1) ⟨hq.1, hq.2.1⟩).add
      ((Disc.const (sc).d0⁻¹).smul (Asymptotic.Disc.padV (Mark.ana.vec.mp m.shift) q))
  refine ⟨?_, p, fun q hq => pos hq, ?_⟩
  · exact fun q _ =>
      (Disc.const ((sc).d0 ^ 2)⁻¹).smul
        (Asymptotic.Disc.padM (Mark.ana.mat.mp m.stress) (q.1, q.2, 0))
  intro q hq
  have k : (q.1, q.2.1) ∈ E.dom := ⟨hq.1, hq.2.1⟩
  exact h.estate.pick_disc (q := fun _ => (q.1, q.2.1)) k (fun _ _ => by simp [speed_zero])
    (fun x hx => (s x hx).target h hq) (Disc.const _) (pos hq)

theorem to_prism (p : E.Plot a)
    (s : ∀ x, ‖x‖ < 1 → Casting t j (c x) (E.root (a x)) (z x))
    (w : Par E.dom (fun x => (a x).w)) (e : Par E.dom (E.root ∘ a))
    (m : Marked ((𝕎).prism k) j z) :
    Par E.dom (sigma ∘ z) ∧ Tinted E k (fun x => leaf j (a x) (z x)) := by
  constructor
  · intro x hx
    have m₂ : (ap).stress (z (-x)) 0 = (ap).stress (z x) 0 := Matrix.ext fun i l =>
      ((prism_even h (k := k) (fun y hy => ((s y hy).stress_loc h i l).1)).mp
        (m.stress i l)).2 x hx
    intro q _
    simp only [Function.comp_apply, sigma, m₂]
  have pos (τ) (ht : τ ∈ E.U) (q) (hq : q ∈ E.Ω) (θ : I → 𝓡) :
      OK.Hued (fun x ξ => layer j (E.root (a x)) (z x) (τ, q, θ + Pi.single k ξ)) := by
    intro i
    have base : Asymptotic.Prism (fun x _ => E.root (a x) (τ, q) i) :=
      Asymptotic.Prism.even.mpr ⟨(p.root _ ⟨ht, hq⟩).apply i,
        fun x hx => congrFun (e x hx (show (τ, q) ∈ E.dom from ⟨ht, hq⟩)) i⟩
    exact Asymptotic.Prism.add base
      (Asymptotic.Prism.mul (Asymptotic.Prism.const (sc).d0⁻¹)
        (Asymptotic.Prism.pad (m.shift i) ht q θ))
  have picked (τ) (ht : τ ∈ E.U) (q) (hq : q ∈ E.Ω) (θ : I → 𝓡) :=
    h.estate.pick_prism (show (τ, q) ∈ E.dom from ⟨ht, hq⟩)
      (fun x hx ξ => (s x hx).target h (p := (τ, q, _)) ⟨ht, hq, trivial⟩) (pos τ ht q hq θ)
  exact ⟨w, pos, fun τ ht q hq θ => (picked τ ht q hq θ).1,
    fun τ ht q hq θ => (picked τ ht q hq θ).2⟩

/-! ## Conclusion -/

theorem protocol [SolverTheory] [CellTheory] [NearlyInternal.ColKernelTheory] [Geo.CollarTheory]
    (u : Mounted t L) : E.ForgeOK b (forge L) where
  fire := fire h u
  same := by
    intro _ _ _ g
    constructor <;> funext a <;> simp only [forge, same g]
  flare := by
    intro j c a v dock p
    have d x hx := (dock x hx).berth
    have s x hx := casting h u (v.valid x hx) (d x hx)
    have out := to_disc h p s (transfer_disc h u v d p.root)
    exact ⟨out.1, out.2, fun shade w e =>
      to_prism h p s w e (transfer_prism h u shade d p.root e)⟩

end Mill

end

public theorem serviceTheory [CabinTheory] [Geo.CollarTheory]
    [SolverTheory] [CellTheory] [NearlyInternal.ColKernelTheory] : ServiceTheory where
  offer e p := by
    obtain ⟨t, h⟩ := p.schedule e
    obtain ⟨L, u⟩ := Mill.mount h
    exact (Mill.protocol h u).service e p

end PressureFeedback.LayerMatching

end

end OAI.MathematicalPhysics.NavierStokes
