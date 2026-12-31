module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.LeafOps
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Flight
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.Show
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Structure
public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.LayerNaturality
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.BasicFacts


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-! ## Skimming positions and leaf constraints -/

public section
namespace PressureFeedback.Relay

open Analysis.AsymptoticField Set
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale]

namespace Deck

variable {g : Deck} {t : 𝓡}

lemma skim_span (ht : t ≤ g.stop) : (g.skim t).span ⊆ g.span :=
  Icc_subset_Icc_right ht

lemma skim_sea (ht : t ≤ g.stop) (b) : (g.skim t).sea b ⊆ g.sea b :=
  (g.skim t).sea_subset (skim_span ht) le_rfl

lemma skim_zone (ht : t ≤ g.stop) : (g.skim t).zone ⊆ g.zone :=
  prod_mono (skim_span ht) Subset.rfl

lemma skim_area (ht : t ≤ g.stop) (b) : (g.skim t).area b ⊆ g.area b :=
  prod_mono (skim_sea ht b) Subset.rfl

lemma skim_labels (ht : t ≤ g.stop) (b) : (g.skim t).labels b ⊆ g.labels b :=
  prod_mono (skim_sea ht b) Subset.rfl

end Deck

open Deck
variable {g : Deck} {t : 𝓡} {b h : ℝ}

lemma Desk.Le.skim {f C} (hf : g.Le f C) (ht : t ≤ g.stop) :
    (g.skim t).Le f C :=
  fun z hz => hf z (skim_zone ht hz)

lemma Notice.skim {p Y m v} (n : Notice g.toDesk p Y m v) (ht : t ≤ g.stop) :
    Notice (g.skim t).toDesk p Y m v where
  velocity t' ht' := n.velocity t' (skim_span ht ht')
  exterior t' ht' := n.exterior t' (skim_span ht ht')

variable [Params]
section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

lemma Desk.Speed.skim {f : Tx → E} (hf : g.Speed b f) (ht : t ≤ g.stop) :
    (g.skim t).Speed b f where
  reg := hf.reg.mono (skim_area ht b)
  jet := hf.jet.imp fun _ hc z hz => hc z (skim_area ht b hz)

lemma Deck.Symbol.skim {f : Pt → E} (hf : g.Symbol b h f) (ht : t ≤ g.stop) :
    (g.skim t).Symbol b h f where
  reg := hf.reg.mono (skim_labels ht b)
  jet := hf.jet.imp fun _ hc z hz => hc z (skim_labels ht b hz)
  periodic i z hz := hf.periodic i z (skim_labels ht b hz)
  quiet t' ht' := hf.quiet t' (skim_sea ht b ht')

end

lemma Deck.Vector.skim {f} (hf : g.Vector b h f) (ht : t ≤ g.stop) :
    (g.skim t).Vector b h f where
  toSymbol := hf.toSymbol.skim ht
  tame z hz := hf.tame z (skim_labels ht b hz)

lemma Candidate.skim {p l} (hc : Candidate g b h p l) (ht : t ≤ g.stop) :
    Candidate (g.skim t) b h p l where
  k := hc.k.skim ht
  a := hc.a.skim ht
  core z hz := hc.core z (skim_labels ht b hz)
  div θ t' ht' := hc.div θ t' (skim_sea ht b ht')
  curl θ t' ht' := hc.curl θ t' (skim_sea ht b ht')
  note := hc.note.skim ht

variable {e : Ship}

lemma Ship.Yard.skim (hy : e.Yard g) (t : 𝓡) :
    e.Yard (g.skim t) :=
  { hy with }

lemma Ship.Pose.skim (hp : e.Pose g b) (ht : t ≤ g.stop) :
    e.Pose (g.skim t) b where
  cy := hp.cy.skim ht
  ry := hp.ry.skim ht
  cy_le := hp.cy_le.skim ht
  vel_le := hp.vel_le.skim ht
  tiny := hp.tiny.skim ht
  tiny_vel := hp.tiny_vel.skim ht
  place t' ht' := hp.place t' (skim_sea ht b ht')
  vol z hz := hp.vol z (skim_area ht b hz)
  leaf := hp.leaf.skim ht
  F := hp.F.skim ht
  B := hp.B.skim ht
  jac β := (hp.jac β).mono (skim_area ht b)
  det z hz := hp.det z (skim_labels ht b hz)
  spin β := (hp.spin β).mono (skim_area ht b)
  flux z hz := hp.flux z (skim_labels ht b hz)
  supported := hp.supported
  agree t' ht' := hp.agree t' (skim_sea ht b ht')

end PressureFeedback.Relay

/-! ## Rise weight -/

namespace PressureFeedback.ShearAmplifier

open Analysis.AsymptoticField
open Real (exp)
open scoped FastCol Estimates

variable [Scale] [p : Params] [Separated p]

/-- Stability of the log weight, paying one scale of slack from the shear. -/
lemma norm_rise_eq {t f s g : 𝓡} (h : ‖(t - f) - (s - g)‖ ≤ exp (-p.B 701)) :
    ‖rise f t‖ = ‖rise g s‖ := by
  apply norm_rise_congr; trop [h]

end PressureFeedback.ShearAmplifier

namespace PressureFeedback.Relay.Ship

open Analysis.AsymptoticField PressureFeedback Set
open Real (exp)
open scoped FastCol

variable [Scale] [p : Params] (e : Ship)

lemma rise_range (x t) : e.rise t x ∈ Icc 0 Expo.gain :=
  ⟨Real.log_nonneg (ShearAmplifier.one_le_norm_rise ..),
    (Real.log_le_iff_le_exp (zero_lt_one.trans_le (ShearAmplifier.one_le_norm_rise ..))).mpr
      (ShearAmplifier.norm_rise_le ..)⟩

lemma rise_mono (x) : Monotone (fun t => e.rise t x) :=
  fun _ _ h => Real.log_le_log (zero_lt_one.trans_le (ShearAmplifier.one_le_norm_rise ..))
    (ShearAmplifier.monotone_norm_rise _ h)

lemma rise_time [Separated p] (x) {s t} (h : ‖s - t‖ ≤ exp (-boom)) : e.rise s x = e.rise t x :=
  congrArg Real.log (ShearAmplifier.norm_rise_eq (by
    rw [sub_sub_sub_cancel_right]
    exact h.trans (by trop [])))

end PressureFeedback.Relay.Ship

end

/-!
## Floor for wave calculations

The full workspace for pressure response, with a flight through the
apertures. Absolute deformation. Its score has solo gates even on the
final slot, for the move at zero probe mode. (For stability we can
drop the gates.)

`Cast` specifies the floor obtained by transferring from the original
aperture flight, defined in sectors. See `Rudder.RudderCasting` for the
transfer. Casting on a short watch still remembers the full situation
(`g` always means the deck, `stop` the observed duration), so the
transfer invariants concern the sector apertures throughout the
relevant overlap.

Here:
* `Board` describes the common workspace for analysis on a watch.
  All symbols use rates admitting temporal extrapolation.
* `Depot` specifies aperture data needed in the original sector
  workspace.
* `Overlap.rel` gives locality on overlaps, including locality of
  Taylor series rebasings of the motion (a cell relation, so usable
  also through the center's and seed's calculations without
  Taylor series).
* `Floor`, `Cast`: what the workspace, recast flight and overlap
  provide to response calculations (`SeedResponse`, `Vertical`, `ShearAmplifier`).
  The floor alone is useful even on an adjusted deck with different
  prices, as in the vertical estimates.
-/

@[expose] public noncomputable section
namespace PressureFeedback.Relay

open Analysis.AsymptoticField Set PressureFeedback SymbolAlgebra NonlinearStack DifferentialLayer
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

section Geometry

variable [Scale]

section
variable [Params]

/-- Last slot index. -/
abbrev last : Slot 16 := Fin.last _

/-- Log probe wavenumber (inverse wavelength in cell conventions). -/
abbrev pitch := FinalInsertion.Master.toll last.castSucc

/-- Rise in normalized coordinates. -/
def Ship.boost (e : Ship) (w : World Index) : FirstVariation.Rise :=
  fun t x => e.rise (t + w.start) (w.dx⁻¹ * x)

/-- Full or early duration (only the time matters here). -/
def watch (g : Deck) (t : 𝓡) : Watch := ⟨g.start, t⟩

/-- Arranged workspace through `stop`, at log temporal rate `b`. -/
structure Board (e : Ship) (g : Deck) (b : ℝ) (stop : 𝓡) (w : World Index) : Prop where
  world : w.OK
  W : w.W = g.W
  start : w.start = g.start
  U : w.U = (watch g stop).sea b
  full : (watch g stop).full b
  bt : w.bt = b
  dx (j) : ‖w.dx j‖ = exp (if j = 2 then vert else horiz)
  da (i) : ‖w.da i‖ = exp (Deck.angleRate i)
  dirs : w.dirs = Deck.cap b vert
  boost : A.GoodWeight w.box (e.boost w)

section Extrapolation
variable {e : Ship} {g : Deck} {b : ℝ} {w : World Index} {stop : 𝓡}

lemma Board.span (h : Board e g b stop w) : (watch g stop).span ⊆ w.U :=
  h.U.symm ▸ (watch g stop).span_subset_sea b

lemma Board.stop_mem (h : Board e g b stop w) : stop ∈ w.U :=
  h.span ⟨h.full.1.le, le_rfl⟩

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Through one temporal cap. -/
structure Beat (w : World Index) (f : 𝓡 → E) : Prop where
  reg : RegularOn f w.U
  jet : ∃ C, ∀ t ∈ w.U, JetBound (Metric.closedBall 0 (exp (-w.bt))) f t C

variable [ModelVectorSpace E E₀]

omit [Params] in
lemma Beat.of_nice {w' : World Index} {f : Relay.Pt → E} (hf : w'.Nice f)
    {x} (hx : x.1 ∈ w'.W) (times : w.U ⊆ w'.U) (widths : w.dirs ⊆ w'.dirs) :
    Beat w (fun t => f (t, x)) where
  reg := hf.reg.comp (.prod .id (.const _)) (fun _ ht => ⟨times ht, hx, trivial⟩)
  jet := by
    apply hf.jet.imp
    intro C j t ht
    refine (j (t, x) ⟨times ht, hx, trivial⟩).comp (f := fun s => (s, x)) ?_
    refine ((PositiveOrderJetBound.id (Metric.mem_closedBall_self (Real.exp_pos _).le) subset_rfl)
      |>.prod (.const x (mem_singleton 0))).mono ?_
    rintro ⟨u, z⟩ ⟨hu, rfl⟩
    exact widths ⟨by simpa using hu, by simp [World.cap]⟩

namespace Board

variable (h : Board e g b stop w) {f : 𝓡 → E}
include h

lemma extrapolate (hf : Beat w f) {A : ℝ} {t} (ht : t ∈ w.U)
    (ha : ∀ s ∈ (watch g stop).span, ‖s - t‖ < exp (-b) → ‖f s‖ ≤ A) :
    ‖f t‖ ≤ A := by
  obtain ⟨r, _, j⟩ := hf
  rw [h.U] at ht j r
  rw [h.bt] at j
  obtain ⟨v, hv, k⟩ := ht
  refine h.full.extrapolate r j hv (fun s hs hs' => ha s hs ?_) _ k
  rw [← sub_add_sub_cancel s v]
  rw [norm_sub_rev] at k
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hs' k)

lemma unique {u : 𝓡 → E} (hf : Beat w f) (hu : Beat w u)
    (he : EqOn f u (watch g stop).span) : EqOn f u w.U := by
  obtain ⟨_, j⟩ := hf.jet
  obtain ⟨_, k⟩ := hu.jet
  have hd : Beat w (f - u) := ⟨hf.reg.sub hu.reg, _, fun t ht => (j t ht).sub (k t ht)⟩
  intro t ht
  have hz : ‖(f - u) t‖ ≤ 0 :=
    h.extrapolate hd ht (fun s hs _ => by simp [he hs])
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)

end Board
end Extrapolation

section Depot
/-! ### The original workspace -/

variable (e : Ship) (g : Deck) {w : World Index}

/-- The chamber includes the watch and lane labels; also a cutoff to it. -/
structure Within (w : World Index) : Prop where
  start : w.start = g.start
  times : g.span ⊆ w.U
  lanes : g.lanes ⊆ w.W
  dx (j) : ‖w.dx j‖ ≤ exp (if j = 2 then vert else horiz)
  da (i) : ‖w.da i‖ ≤ exp (Deck.angleRate i)
  margin : ∃ φ : AsymptoticVector3 → 𝓡, RegularOn φ g.W ∧
    (∀ x ∈ g.W, JetBound {y | (0, y) ∈ dirs 0 vert} φ x 1) ∧
    (∀ x ∈ g.lanes, φ x = 1) ∧ (∀ x ∈ g.W \ w.W, φ x = 0)

/-- Apertures in sectors. The score here uses the gates for the solo
calculation (final zero probe mode). -/
structure Depot (s : Score w 16) (f : Flight w 16) : Prop where
  room : Within g w
  ok : s.OK
  slot : s.slot = FinalInsertion.Master.slot
  ell : s.ell = FinalInsertion.Master.ell
  d0 : s.d0 = 1
  grad (i) (x) : x.1 ∈ g.lanes → ∀ t ∈ w.U,
    w.pathV x (s.phase.grad i) t = e.reed.grad i x.1
  active (i) (x) : x.1 ∈ w.W → x.1 ∈ g.W → s.Active i x → x.1 ∈ g.lanes
  quiet (x) : x.1 ∈ w.W → ∀ a, x ∈ s.gate last (Pi.single probe a)
  path : f.Path s
  ticket : f.Ticket
  root (x) : x.1 ∈ g.lanes → ∀ t ∈ g.span,
    w.pathM x (f.F 0).1 t = MovingDomain.frame e.CY (t, x.1)
  B (x) : x.1 ∈ g.lanes → ∀ t ∈ g.span,
    w.pathM x (DifferentialLayer.beta (f.F 0)) t = spin e.CY (t, x.1)

end Depot
end

/-! ### Agreement on an open spatial overlap

Equalities on the overlap form a cell relation if carrier gradients
agree there. Thus the full Taylor operations respect it.
-/

section
open Filter

variable {w w' : World Index} {s : Score w 16} {s' : Score w' 16}

def area (w : World Index) (D : Set AsymptoticVector3) : Set Relay.Pt :=
  w.U ×ˢ D ×ˢ univ

/-- Agree at spacetime points of the first world. -/
def Same (D : Set AsymptoticVector3) (a : w.Sym) (b : w'.Sym) :=
  ∀ q ∈ area w D, a (w.here q) = b (w'.here q)

variable {D : Set AsymptoticVector3}

lemma sameV {u : DifferentialLayer.Vec w.Sym} {v : DifferentialLayer.Vec w'.Sym} :
    DifferentialLayer.VRel (Same D) u v ↔
    ∀ q ∈ area w D, A.vec (w.here q) u = A.vec (w'.here q) v :=
  ⟨fun h q hq => funext fun j => h j q hq, fun h j q hq => congrFun (h q hq) j⟩

structure Overlap (s : Score w 16) (s' : Score w' 16) (D : Set AsymptoticVector3) : Prop where
  ok : s.OK
  ok' : s'.OK
  loc : D ⊆ w.W
  sub : D ⊆ w'.W
  times : w.U ⊆ w'.U
  region : IsOpen D
  launch : w.start = w'.start
  same_slot : s.slot = s'.slot
  same_ell : s.ell = s'.ell
  diag : s.diag = s'.diag
  grad k : DifferentialLayer.VRel (Same D) (s.phase.grad k) (s'.phase.grad k)

namespace Overlap

variable (h : Overlap s s' D)
include h
variable {a : w.Sym} {b : w'.Sym}

lemma first : area w D ⊆ w.S :=
  fun _ hp => ⟨hp.1, h.loc hp.2.1, trivial⟩

lemma second : area w D ⊆ w'.S :=
  fun _ hp => ⟨h.times hp.1, h.sub hp.2.1, trivial⟩

lemma angles (i) : s.angles i = s'.angles i := by simp [Score.angles, h.same_slot]

lemma dirDerivWithin_eq (he : Same D a b) {q} (hq : q ∈ area w D) (v) :
    dirDerivWithin univ v (a ∘ w.here) q = dirDerivWithin univ v (b ∘ w'.here) q := by
  have ho : IsOpen (area w D) := h.ok.world.open_U.prod (h.region.prod isOpen_univ)
  exact dirDerivWithin_congr_near (eventually_of_mem (ho.mem_nhds hq) (fun z hz => he z hz)) _

lemma same_dx (he : Same D a b) (j) : Same D (w.dxLabel j a) (w'.dxLabel j b) := by
  intro q hq
  rw [h.ok.world.dxLabel _ _ (h.first hq), h.ok'.world.dxLabel _ _ (h.second hq)]
  exact h.dirDerivWithin_eq he hq _

lemma same_da (he : Same D a b) (k) : Same D (w.daAngle k a) (w'.daAngle k b) := by
  intro q hq
  rw [h.ok.world.daAngle _ _ (h.first hq), h.ok'.world.daAngle _ _ (h.second hq)]
  exact h.dirDerivWithin_eq he hq _

lemma same_full (he : Same D a b) (j) : Same D (s.stack.dx j a) (s'.stack.dx j b) := by
  intro q hq
  simp only [Score.stack, Score.full_phase, Phase.d_apply,
    A.smul_apply, A.add_apply, A.sum_apply, A.mul_apply,
    h.diag, h.same_dx he j _ hq, h.grad _ _ _ hq, h.same_da he _ _ hq]

lemma avg (he : Same D a b) (k) : Same D (A.avg k a) (A.avg k b) := by
  intro q hq
  rw [h.ok.world.avg _ _ (h.first hq), h.ok'.world.avg _ _ (h.second hq)]
  exact intervalIntegral_congr fun _ _ => he _ (by simpa [ea, area] using hq)

lemma same_wave (k) : DifferentialLayer.VRel (Same D) (s.wave k) (s'.wave k) :=
  fun _ _ hq => by simp only [Score.wave, A.smul_apply,
    h.same_slot, h.same_ell, h.diag, h.grad k _ _ hq]

lemma rel (i) : (s.cell i).Rel0 (s'.cell i) (Same D) where
  zero _ _ := rfl
  add _ _ _ _ hv hu q hq := congrArg₂ (· + ·) (hv q hq) (hu q hq)
  neg _ _ hv q hq := congrArg Neg.neg (hv q hq)
  mul _ _ _ _ hv hu q hq := congrArg₂ (· * ·) (hv q hq) (hu q hq)
  rat _ _ _ hv q hq := by rw [A.rat_smul_apply, A.rat_smul_apply, hv q hq]
  closed := by
    simp only [Same, ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq ((A.continuous_apply _).comp continuous_fst)
        ((A.continuous_apply _).comp continuous_snd)
  d j _ _ he q hq := by
    simp only [Score.cell, Score.partials_apply, A.smul_apply, A.add_apply,
      A.sum_apply, A.mul_apply, h.same_slot, h.same_ell, h.diag,
      h.same_dx he j _ hq, h.grad _ _ _ hq, h.same_da he _ _ hq]
  b _ _ _ he q hq := by
    simp only [Score.cell, Score.fast_apply, A.sum_apply, A.mul_apply,
      h.angles, h.same_wave _ _ _ hq, h.same_da he _ _ hq]
  dt a b he q hq := by
    change A.dt a _ = A.dt b _
    rw [h.ok.world.dt _ (h.first hq), h.ok'.world.dt _ (h.second hq)]
    exact h.dirDerivWithin_eq he hq _
  prim a b he q hq := by
    change A.prim a _ = A.prim b _
    rw [h.ok.world.prim _ (h.first hq), h.ok'.world.prim _ (h.second hq), ← h.launch]
    exact intervalIntegral_congr fun _ ht => he _
      ⟨h.ok.world.ord.uIcc_subset h.ok.start hq.1 ht, hq.2⟩
  init a b he q hq := by
    change A.start a _ = A.start b _
    rw [h.ok.world.initial _ (h.first hq), h.ok'.world.initial _ (h.second hq), ← h.launch]
    exact he _ ⟨h.ok.start, hq.2⟩
  avg a b he := by
    rw [s.avg_eq, s'.avg_eq, h.angles]
    generalize (s'.angles i).toList = l
    induction l with
    | nil => exact he
    | cons _ _ ih => exact h.avg ih _

lemma osc {u : DifferentialLayer.Vec w.Sym} {u' : DifferentialLayer.Vec w'.Sym}
    (a : DifferentialLayer.VRel (Same D) u u') :
    DifferentialLayer.VRel (Same D) (A.osc probe ∘ u) (A.osc probe ∘ u') :=
  fun j => (h.rel 0).sub (a j) (h.avg (a j) probe)

end Overlap

end

/-! ### The recast flight -/

variable [Params]
variable {w w' : World Index} (e : Ship) (g : Deck) (b : ℝ) (stop : 𝓡)

/-- Agreement of aperture velocities and ticking data. -/
structure MatchesLane (f' : Flight w' 16) (f : Flight w 16) (x : Venue Index) : Prop where
  v (i) : EqOn (w.pathV x (f.v i)) (w'.pathV x (f'.v i)) w.U
  k (i) : (f.stroke i x).k = (f'.stroke i x).k
  n (i) : EqOn (f.stroke i x).n (f'.stroke i x).n w.U

structure Floor (s : Score w 16) (f : Flight w 16) : Prop
    extends board : Board e g b stop w where
  ready : f.Ready s probe
  slot : s.slot = FinalInsertion.Master.slot
  ell : s.ell = FinalInsertion.Master.ell
  normal {x} : x ∈ g.lanes → ∀ i θ, ∀ {t}, t ∈ w.U →
    w.pathV (x, θ) (s.wave i) t = e.reed.normal i (x 2)

/-- The bridge from the old (primed) flight, over the lanes. -/
structure Cast (s' : Score w' 16) (f' : Flight w' 16)
    (s : Score w 16) (f : Flight w 16) : Prop extends
    floor : Floor e g b stop s f, overlap : Overlap s s' g.lanes where
  widths : w.dirs ⊆ w'.dirs
  cutover {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
      [ModelVectorSpace E E₀] {old new : Relay.Pt → E} :
    w'.Nice old →
    EqOn new old (w.S ∩ w'.S) →
    (∀ q ∈ w.S, q.2.1 ∉ g.lanes → new q = 0) → w.Nice new
  F (x) : x.1 ∈ g.lanes → ∀ j,
    EqOn (w.pathM x (f.F j).1) (w'.pathM x (f'.F j).1) w.U
  B (x) : x.1 ∈ g.lanes → ∀ j,
    EqOn (w.pathM x (DifferentialLayer.beta (f.F j)))
      (w'.pathM x (DifferentialLayer.beta (f'.F j))) w.U
  matchesLane (x) : x.1 ∈ g.lanes → MatchesLane f' f x
  gate (x) : x.1 ∈ g.lanes → ∀ i a, x ∈ s.gate i a ↔ x ∈ s'.gate i a

variable {e g b stop} {s' : Score w' 16} {s : Score w 16} {f' : Flight w' 16} {f : Flight w 16}

lemma Cast.lanes (h : Cast e g b stop s' f' s f) : g.lanes ⊆ g.W :=
  h.W ▸ h.loc

end Geometry

open Filter

section Manifest

/-!
## Manifest of a flight

The nominal data for replay: the actual layered motion over the
original (sector) workspace, and proximity to the leading apertures
and the seed.

* Work with positions in absolute coordinates at each node.
* Use only the motion, not its (possibly relative) frame.
* Use no pressure information; the geometrical gauges of
  incompressibility and mean-zero suffice.
-/

variable [Scale] [p : Params]

variable (e : Ship) (g : Deck) {w : World Index}
  (s : Score w 16)
  (f : Flight w 16)
  (seed : DifferentialLayer.Vec w.Sym)
  (y : Node 16 → DifferentialLayer.Vec w.Sym)
  (v : Slot 16 → DifferentialLayer.Vec w.Sym)

namespace Rudder

/-- Lifts by the full Taylor operations. -/
structure Lift : Prop where
  node (j) : DifferentialLayer.VPred (s.Early j) (y j)
  lift (i : Slot 16) :
    s.stack.ei i.castSucc • y i.succ =
      (s.cell i).lift (s.stack.ei i.castSucc • y i.castSucc) (v i)
  converges (i) : (s.cell i).Converges ((s.cell i).h (v i))

/-- Lifts comprising an actual motion. -/
structure Layered : Prop extends Lift s y v where
  vol (j) : (DifferentialLayer.jacobian s.stack.dx (y j)).det = 1
  voice (i : Slot 16) : DifferentialLayer.VPred (s.Early i.succ) (v i)
  sane (i) : DifferentialLayer.VPred (w.Sane probe) (v i)
  push (i) : (s.cell i).push ((s.cell i).h (v i)) ∘ v i = 0
  near (i) : ‖v i - f.v i‖ ≤ exp (- p.B 817.7)

end Rudder

/-- The layered motion over the original sector. -/
structure Manifest : Prop extends Rudder.Layered s f y v where
  root (x) : x.1 ∈ g.lanes → ∀ t ∈ g.span,
    w.pathV x (y 0) t = e.RY (t, x.1)
  leaf (x) : x.1 ∈ g.lanes → ∀ t ∈ g.span,
    w.pathV x (y (Fin.last _)) t = g.leaf (t, x)
  support (i) (x) : x.1 ∈ w.W → x.1 ∈ g.W \ g.lanes →
    ∀ t ∈ w.U, w.pathV x (v i) t = 0
  osc : ∃ r, DifferentialLayer.VPred (A.Indep probe) r ∧
    ‖v last - r - seed‖ ≤ exp (FirstVariation.logSeed pitch - p.B 817.7)

end Manifest

section Keys

/-!
## Requirements on a cast

* Keys to the velocity pivots, needed in the angle lanes,
  possibly at unoccupied apertures or on blank slots
* Full response play for the given law

These are the special-purpose ingredients to be supplied on top of
the single-angle apertures. Stated for any floor obtained by casting,
so we don't depend here on details of how to cast.
-/

variable [Scale] [param : Params] {w w' : World Index}

section
variable (e : Ship) (g : Deck) (stop : 𝓡) (s : Score w 16) (f : Flight w 16)

abbrev keyFee := exp (param.B 812.9)

/-- Slot 1, two angles. -/
def WeakKey : Prop :=
  ∀ x ∈ g.lanes,
    let i : Slot 16 := 1
    Ordinary w x (s.cell i) (f.F i.castSucc) (f.v i) stop keyFee (fun _ => True)

/-- Probe-independent pivots, single-angle slots (incl. final zero mode).
Flat beta condition. -/
def SoloKey : Prop :=
  ∀ x ∈ g.lanes, ∀ k, k ≠ probe → s.slot k ≠ 1 → f.Flat s (s.slot k) k x

/-- Resonant pivot, final slot. -/
def EchoKey : Prop :=
  ∀ x ∈ g.lanes, Resonant w x (s.cell last) (f.F last.succ)
    probe (fun t => exp (e.rise t x)) stop keyFee

structure Keys : Prop where
  weak : WeakKey g stop s f
  solo : SoloKey g s f
  echo : EchoKey e g stop s f

end

variable (e : Ship) (g : Deck) (b : ℝ)

/-- Matches the play to a call; also matches its nominal
seed velocity with the one in the original preparation. -/
structure Offers (seed : DifferentialLayer.Vec w'.Sym)
    (s : Score w 16) (f : Flight w 16) (p : SeedResponse.Play w 16) (c : Call) : Prop where
  plays : SeedResponse.Plays p s f
  stop : p.stop = g.stop
  probe : p.probe = probe
  lanes : p.lanes = g.lanes
  k : p.k = pitch
  rise : p.rise = e.boost w
  price : p.price ≤ c.price
  seed (x) : x.1 ∈ g.lanes →
    EqOn (w.pathV x p.seed.state.1) (w'.pathV x seed) g.span
  pulse (x) : x.1 ∈ g.W → ∀ t ∈ g.span,
    c.pulse (t, x) = s.ell last.castSucc • w.pathV x p.pulse t
  stress (M S) : NearlyInternalOn M g.zone →
    (∀ x ∈ g.W, ∃ h, EqOn h (fun t => M (t, x)) g.span ∧
      EqOn (p.ring x h) (fun t => S (t, x)) g.span) → c.law M S

variable (s' : Score w' 16) (f' : Flight w' 16)

/-- Ability to respond to a call (full duration). -/
def Answers (seed : DifferentialLayer.Vec w'.Sym) (c : Call) : Prop :=
  ∀ {w : World Index} {s : Score w 16} {f},
    Cast e g b g.stop s' f' s f → ∃ p, Offers e g seed s f p c

/-- Probe key, through the given stop and for any cast. -/
def Admits (e : Ship) (g : Deck) (s' : Score w' 16) (f' : Flight w' 16)
    (b : ℝ) (stop : 𝓡) : Prop :=
  ∀ {w : World Index} {s : Score w 16} {f},
    Cast e g b stop s' f' s f → EchoKey e g stop s f

end Keys

/-! ## The forward comparison -/

variable [Scale] [param : Params]

/-- Tiny pulse (for moderately priced test). -/
def Nudge (g : Deck) (c : Call) : Prop :=
  c.price ≤ exp (param.B 814) →
    ∀ t ∈ g.span, ∀ x ∈ g.W, ∀ θ, ‖c.pulse (t, x, θ)‖ ≤ exp (-param.B 899)

section

variable (e : Ship) (g : Deck) (b : ℝ)
variable {w' : World Index} (s' : Score w' 16) (f' : Flight w' 16)

structure Voyage (seed : DifferentialLayer.Vec w'.Sym) : Prop where
  clearance : e.Clearance g b
  whole :
    ∃ (w : World Index) (s : Score w 16) (f : Flight w 16),
      Cast e g b g.stop s' f' s f ∧
      (Keys e g g.stop s f →
        ∀ h c, Offers e g seed s f h c → 0 ≤ c.price →
          Nudge g c ∧ Low g b e.CY c)
  short :
    ∃ (w : World Index) (s : Score w 16) (f : Flight w 16),
      Cast e g b e.early s' f' s f ∧
      (Keys e g e.early s f →
        let d := g.skim e.early
        Low d b e.CY (Call.hush d.toDesk))

end

end PressureFeedback.Relay

namespace PressureFeedback.Relay.Helm

open Analysis.AsymptoticField Filter

/-- Two pressure-free coercivity certificates to be deduced later
(after vertical-frequency analysis and the pressure estimates).
Compare `Voyage` (low response comparisons). -/
class Twin [Scale] [Params] [Helm] : Prop where
  bare : ∀ᶠ b in atTop, ∀ᶠ h in atTop, Bare deck b h
  high : ∀ᶠ h in atTop, High deck (fun x => ship.focus (x 2)) h

end PressureFeedback.Relay.Helm

end

end OAI.MathematicalPhysics.NavierStokes
