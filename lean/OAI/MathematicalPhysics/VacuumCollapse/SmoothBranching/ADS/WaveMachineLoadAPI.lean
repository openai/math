module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineHubFreight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Stick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

/-!
# Wall load

See ADS qpackwall, qecho and the station construction.

On one side, packet banks of profiles indexed by site and word.
On the other, wall signals depending on torus phases in a
spectrally sparse way. We load a bank onto the wall (`Grid.send`).
Adjoint to this is extraction of a packet-model obstruction from
a wall signal (`Grid.extract`). Neither includes the physical amplitude.
Although the formulas only need a Grid, the actual theory is relative
to a Plan, which says in detail which packets are admissible (canopy,
frequency rows, tier, tube restrictions, etc.), and correspondingly
which signals are admissible (through Echo's "face" of the palette).

This file: contract `Wave.LoadTheory`.

* At any valid plan: see `Plan.Valid.load`, returning `Load.Berth`.
  * Sending and extraction, landing in the correct spaces and
    (for sending) intertwining the infinitesimal actions. Pairing duality.
    A probe against any positive oscillator, for the leading
    cubic calculation.
  * Closing estimates, including a bound via extraction:
    a tiny extracted obstruction implies a tiny signal.
  * Extraction for phase, reindexing, ghost/site deletion.
  * Price of changes upon tiny grid adjustment.
* When the plan varies in a `Family`:
  `Family.Route.send`, `Family.Route.extract`. These preserve in
  particular analyticity along the motions following marks.
* Unconditional linearity: `Grid.wave_add`, etc. (for send
  and extract we have linearity under the admissibility hypotheses).

So packet and signal variables can be related *exactly* over
the fixed-width zoom field, including when moving the geometry.
(We need adjointness and injectivity, not an isomorphism here.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Echo Wave Wave.Lab Pack

variable [Request] [Design] [Block] [Loom]

namespace Wave

/-- Price loss in load operations at a configuration of cost k. -/
abbrev Load.loss (k : ℝ) : ℝ := 10 ^ 50 * k

/-- Wave installed from one site-word, positive frequencies, with the
square root weight. -/
def Grid.board (g : Grid) (X : Bank) (i : Site) (w : Word) : WallOsc :=
  K.sqrt (g.u i) • inst (g.q i) (g.u i) (X i w)

/-- Infinitesimal detuning operator in packet coordinates. This
is the full generator including time; for the rotation + phase part
in self-adjoint convention compare `Sheaf.detune`. -/
def Bank.detune (g : Grid) (σ : Speed) (X : Bank) : Bank :=
  σ.d0 • Bank.rTime g X - Bank.rTurn σ.Ω X + Bank.rPhase σ.ν X

/-- A motion of a grid, with rephasing f either following the marks
or trivial with tiny changes. -/
structure Grid.Ride (g : K → Grid) (f : K → K → K) : Prop where
  gap : GapArc g
  move : Box.Follow g f ∨
    ((∀ t ∈ delta, f t = id) ∧
      (∀ t ∈ delta, ∀ i, Price 20 (((g t).q i - (g 0).q i) / (g 0).u i)))

end Wave

namespace Echo

/-- Admissible packet bank. -/
abbrev Plan.Cargo (P : Plan) (X : Bank) : Prop :=
  Bank.MatchGrid P.g P.c P.ext P.p X

/-- Admissible wall signal. Like `Plan.Signal` without a cost estimate. -/
structure Plan.Tender (P : Plan) (k : ℝ) (Λ : WallTen) : Prop where
  face : P.Face k Λ
  signal : SignalW Λ

theorem Plan.Valid.cargo {P : Plan} {k : ℝ} {X : Bank} (h : P.Valid k)
    (tight : Bank.Tight P.c P.ext P.p X) (absent : ∀ i, P.g.u i = 0 → X i = 0) : P.Cargo X :=
  ⟨h.tier, h.grid, absent, tight⟩

theorem Plan.Signal.tender {P : Plan} {k a : ℝ} {Λ : WallTen} (h : P.Signal k a Λ) :
    P.Tender k Λ :=
  ⟨h.face, h.signal⟩

theorem Plan.Tender.withPrice {P : Plan} {k a : ℝ} {Λ : WallTen} (h : P.Tender k Λ)
    (h' : Price a Λ) : P.Signal k a Λ :=
  ⟨h.signal, h.face, h'⟩

namespace Family

variable {X R : Type} [Reps X R]

/-- Admissibility conditions on a family: the basic Echo conditions
and also those for packet motion on this grid. -/
structure Route (F : Family X) : Prop extends F.Valid where
  grid : Grid.Joint (fun t => (F.plan t).g) F.dom
  ride {μ f} : F.paths μ f → Grid.Ride (fun t => (F.plan (μ t)).g) f

/-- Admissible packet family. (Signal counterpart: `Family.Signal`.) -/
structure Sails (F : Family X) (a : ℝ) (x : X → Bank) : Prop where
  cargo (t) : t ∈ F.dom → (F.plan t).Cargo (x t)
  price (t) : t ∈ F.dom → Price a (x t)
  joint : Bank.Joint x F.dom
  arc {μ f} : F.paths μ f → Arc (fun t => x (μ t))

end Family
end Echo

namespace Wave

namespace Load

/-- Single-site installed waves, and synthesis. -/
structure Charted (P : Plan) (k : ℝ) (X : Bank) : Prop where
  lifts : LiftsOn (fun p : Site × Word × Sp => P.g.board X p.1 p.2.1 p.2.2) {p | IntWord p.2.1}
  pos (i w) : Pos (P.g.board X i w)
  band (i w) : Band (loss k) (P.g.board X i w)
  price {a} : Price a X → Price (a - loss k) (P.g.board X)
  zero {i w} : X i w = 0 → P.g.board X i w = 0

  wave_input (z) : Phase.Input (fun i w => P.g.board X i w z)
  wave_render (θ z) :
    P.g.wave X θ z = Phase.render (fun i w => P.g.board X i w z) θ
  kip_input {y : WallOsc} : SoftZ y → Phase.Input (fun i w => kip2 y (P.g.board X i w))
  kip_render {y : WallOsc} : SoftZ y → ∀ θ,
    kip2 y (P.g.wave X θ) = Phase.render (fun i w => kip2 y (P.g.board X i w)) θ
  grav_input (τ) : Phase.Input (fun i w => kGraviton (P.g.board X i w) τ)
  grav_render (θ τ) :
    kGraviton (P.g.wave X θ) τ = Phase.render (fun i w => kGraviton (P.g.board X i w) τ) θ
  wall_input (τ) : Phase.Input (fun i w => Grav.kWall (P.g.board X i w) τ)
  wall_render (θ τ) :
    Grav.kWall (P.g.wave X θ) τ = Phase.render (fun i w => Grav.kWall (P.g.board X i w) τ) θ

/-- Free wave data. -/
structure Waving (k : ℝ) (x : Phase → WallOsc) : Prop where
  wave_pos (θ) : Pos (x θ)
  wave_band (q : ℝ) : loss k ≤ q → ∀ θ, Band q (x θ)
  even (θ) : winvert (x θ) = x θ
  per : Phase.Per x
  order : Phase.Order 1 x
  wave_lifts : Lifts (Function.uncurry x)
  wave_hol (q : ℝ) : 0 ≤ q → ∀ θ z, Hol (fun φ => x φ z) (disc q θ)

/-- Linearity and closure for signals. -/
structure TenderLaws (P : Plan) (k : ℝ) : Prop where
  tender_zero : P.Tender k 0
  tender_add {Λ Γ} : P.Tender k Λ → P.Tender k Γ → P.Tender k (Λ + Γ)
  tender_sub {Λ Γ} : P.Tender k Λ → P.Tender k Γ → P.Tender k (Λ - Γ)
  tender_neg {Λ} : P.Tender k Λ → P.Tender k (-Λ)
  tender_smul {Λ} : P.Tender k Λ → ∀ b : K, P.Tender k (b • Λ)
  tender_priced {Λ} : P.Tender k Λ → ∃ a, Price a Λ
  tender_convs {Λ : ℕ → WallTen} {Γ} :
    (∀ n, P.Tender k (Λ n)) → Convs Λ Γ → P.Tender k Γ

/-- Synthesis: installation, summation, signal. -/
structure SendLaws (P : Plan) (k : ℝ) : Prop where
  charted {X} : P.Cargo X → Charted P k X
  wave {X} : P.Cargo X → Waving k (P.g.wave X)
  wave_price {X a} : P.Cargo X → Price a X → Price (a - loss k) (P.g.wave X)

  send {X} : P.Cargo X → P.Tender k (P.g.send X)
  send_price {X a} : P.Cargo X → Price a X → Price (a - loss k) (P.g.send X)
  send_zero : P.g.send 0 = 0
  send_add {X Y} : P.Cargo X → P.Cargo Y → P.g.send (X + Y) = P.g.send X + P.g.send Y
  send_sub {X Y} : P.Cargo X → P.Cargo Y → P.g.send (X - Y) = P.g.send X - P.g.send Y
  send_neg {X} : P.Cargo X → P.g.send (-X) = -P.g.send X
  send_smul {X} : P.Cargo X → ∀ b : K, P.g.send (b • X) = b • P.g.send X
  send_inj {X Y} : P.Cargo X → P.Cargo Y → P.g.send X = P.g.send Y → X = Y

/-- Extraction and pairing identities. -/
structure ExtractLaws (P : Plan) (k : ℝ) : Prop where
  extract {Λ} : P.Tender k Λ → P.Cargo (P.g.extract Λ)
  extract_price {Λ a} : P.Tender k Λ → Price a Λ → Price (a - loss k) (P.g.extract Λ)
  of_extract_price {Λ a} :
    P.Tender k Λ → Price a (P.g.extract Λ) → Price (a - loss k) Λ
  extract_zero : P.g.extract 0 = 0
  extract_add {Λ Γ} : P.Tender k Λ → P.Tender k Γ →
    P.g.extract (Λ + Γ) = P.g.extract Λ + P.g.extract Γ
  extract_sub {Λ Γ} : P.Tender k Λ → P.Tender k Γ →
    P.g.extract (Λ - Γ) = P.g.extract Λ - P.g.extract Γ
  extract_neg {Λ} : P.Tender k Λ → P.g.extract (-Λ) = -P.g.extract Λ
  extract_smul {Λ} : P.Tender k Λ → ∀ b : K, P.g.extract (b • Λ) = b • P.g.extract Λ
  extract_inj {Λ Γ} : P.Tender k Λ → P.Tender k Γ → P.g.extract Λ = P.g.extract Γ → Λ = Γ

  probe {Λ} : P.Tender k Λ → ∀ θ {y}, Pos y →
    kip2 y (P.g.wave (P.g.divU (P.g.extract Λ)) θ) =
      wwip (Grav.kWall y) (fun p => (Λ θ p).map KC.ofK)
  pair {Λ X} : P.Tender k Λ → P.Cargo X →
    Bank.pair (P.g.extract Λ) X = pairW Λ (P.g.send X)

/-- The infinitesimal intertwining laws. -/
structure ActionLaws (P : Plan) : Prop where
  send_rTime {X} : P.Cargo X → P.g.send (Bank.rTime P.g X) = -wTime (P.g.send X)
  send_rPhase {X} : P.Cargo X → ∀ φ,
    P.g.send (Bank.rPhase φ X) = dPhase φ (P.g.send X)
  send_rTurn {X} : P.Cargo X → ∀ b,
    P.g.send (Bank.rTurn b X) = -wAxle b (P.g.send X)
  detune {X} : P.Cargo X → ∀ σ, P.Cargo (Bank.detune P.g σ X)
  send_detune {X} : P.Cargo X → ∀ σ,
    P.g.send (Bank.detune P.g σ X) =
      (-σ.d0) • wTime (P.g.send X) + wAxle σ.Ω (P.g.send X) + dPhase σ.ν (P.g.send X)
  wave_kg {X} : P.Cargo X → ∀ σ,
    P.g.wave (P.g.divU (Boat.kg ⟨P.g, σ, X⟩)) = KC.I • P.g.wave (Bank.detune P.g σ X)

/-- Arc calculus at fixed plan. -/
structure VariationLaws (P : Plan) (k : ℝ) : Prop where
  arc_send {X : K → Bank} : (∀ t ∈ delta, P.Cargo (X t)) → Arc X →
    Arc (fun t => P.g.send (X t))
  arc_extract {Λ : K → WallTen} : (∀ t ∈ delta, P.Tender k (Λ t)) → Arc Λ →
    Arc (fun t => P.g.extract (Λ t))
  tender_dif {Λ : K → WallTen} : (∀ t ∈ delta, P.Tender k (Λ t)) → Arc Λ →
    P.Tender k (fun θ p => difZ (fun t => Λ t θ p) 0 1)
  dif_send {X : K → Bank} : (∀ t ∈ delta, P.Cargo (X t)) → Arc X →
    (fun θ p => difZ (fun t => P.g.send (X t) θ p) 0 1) = P.g.send (difZ X 0 1)
  dif_extract {Λ : K → WallTen} : (∀ t ∈ delta, P.Tender k (Λ t)) → Arc Λ →
    difZ (fun t => P.g.extract (Λ t)) 0 1 =
      P.g.extract (fun θ p => difZ (fun t => Λ t θ p) 0 1)

/-- Phases, reindexing and deletion of sites. -/
structure VacancyLaws (P : Plan) (k : ℝ) : Prop where
  wave_phase {X} : P.Cargo X → ∀ φ θ, P.g.wave (Bank.phase φ X) θ = P.g.wave X (θ + φ)
  extract_phase {Q : Plan} {k'} : Q.Valid k' → Q.g = P.g →
    ∀ φ {Λ}, P.Tender k Λ → Q.Tender k' (fun θ => Λ (θ + φ)) →
    Q.g.extract (fun θ => Λ (θ + φ)) = Bank.phase φ (P.g.extract Λ)

  wave_reindex (e : Site ≃ Site) (he : Lifts e) {Q : Plan} {k'} : Q.Valid k' →
    (∀ i, Q.g.u i = P.g.u (e i)) → (∀ i, Q.g.q i = P.g.q (e i)) →
    ∀ {X Y}, P.Cargo X → Q.Cargo Y → (∀ i, Y i = X (e i)) →
    ∀ θ, Q.g.wave Y (Phase.reindex e he θ) = P.g.wave X θ
  extract_reindex (e : Site ≃ Site) (he : Lifts e) {Q : Plan} {k'} : Q.Valid k' →
    (∀ i, Q.g.u i = P.g.u (e i)) → (∀ i, Q.g.q i = P.g.q (e i)) →
    ∀ {Λ Γ}, P.Tender k Λ → Q.Tender k' Γ →
    (∀ θ, Γ (Phase.reindex e he θ) = Λ θ) →
    ∀ i, Q.g.extract Γ i = P.g.extract Λ (e i)

  wave_ghost {Q : Plan} {k'} : Q.Valid k' →
    (∀ i, Q.g.u i ≠ 0 → Q.g.u i = P.g.u i ∧ Q.g.q i = P.g.q i) →
    ∀ {X}, P.Cargo X → Q.Cargo X →
    ∀ {θ θ' : Phase}, (∀ i, Q.g.u i ≠ 0 → θ' i = θ i) → Q.g.wave X θ' = P.g.wave X θ
  extract_ghost {Q : Plan} {k'} : Q.Valid k' →
    (∀ i, Q.g.u i ≠ 0 → Q.g.u i = P.g.u i ∧ Q.g.q i = P.g.q i) →
    ∀ {Λ}, P.Tender k Λ → Q.Tender k' Λ →
    Q.g.extract Λ = P.g.extract Λ

/-- Comparing two plans under a tiny shift of grid. -/
structure Relock (P Q : Plan) (k r : ℝ) : Prop where
  valid : Q.Valid k
  refines : Q.Refines P
  refines_rev : P.Refines Q
  cargo (X) : Q.Cargo X ↔ P.Cargo X
  tender (Λ) : Q.Tender k Λ ↔ P.Tender k Λ
  send_diff {X a} : P.Cargo X → Price a X →
    Price (r + a - loss k) (Q.g.send X - P.g.send X)
  extract_diff {Λ a} : P.Tender k Λ → Price a Λ →
    Price (r + a - loss k) (Q.g.extract Λ - P.g.extract Λ)

/-- Packet and signal laws at a fixed plan.
(Not to be confused with `Boat.Berth`, which gives hypotheses for
a good plan.) -/
structure Berth (P : Plan) (k : ℝ) : Prop
    extends TenderLaws P k, SendLaws P k, ExtractLaws P k,
      ActionLaws P, VariationLaws P k, VacancyLaws P k where
  relock {g' : Grid} {r} : g'.Reg k → 100 * k ≤ r →
    Price r (g'.q - P.g.q) → Price r (g'.u - P.g.u) →
    Relock P { P with g := g' } k r

end Load

/-- Wall load and extraction, including motion following marks.

Obtain the single-plan laws by `h.load` for `h : P.Valid k`.
The motion laws are exported under `Family.Route`. -/
class LoadTheory : Prop where
  load {P : Plan} {k} : P.Valid k → Load.Berth P k

  send {X R : Type} [Reps X R] {F : Family X} : F.Route →
    ∀ {a x}, F.Sails a x →
    F.Signal (a - Load.loss F.k) (fun t => (F.plan t).g.send (x t))
  extract {X R : Type} [Reps X R] {F : Family X} : F.Route →
    ∀ {a Λ}, F.Signal a Λ →
    F.Sails (a - Load.loss F.k) (fun t => (F.plan t).g.extract (Λ t))

  wave_joint {X R : Type} [Reps X R] {F : Family X} : F.Route →
    ∀ {a x}, F.Sails a x →
    LiftsOn (fun p : X × Phase × Sp => (F.plan p.1).g.wave (x p.1) p.2.1 p.2.2)
      (F.dom ×ˢ Set.univ)

  wave_zero (g : Grid) : g.wave 0 = 0
  wave_add (g : Grid) (X Y : Bank) : g.wave (X + Y) = g.wave X + g.wave Y
  wave_sub (g : Grid) (X Y : Bank) : g.wave (X - Y) = g.wave X - g.wave Y
  wave_neg (g : Grid) (X : Bank) : g.wave (-X) = -g.wave X
  wave_smul (g : Grid) (a : K) (X : Bank) : g.wave (a • X) = a • g.wave X
  wave_csmul (g : Grid) (a : KC) (X : Bank) : g.wave (a • X) = a • g.wave X

namespace Grid

export Wave.LoadTheory (wave_zero wave_add wave_sub wave_neg wave_smul wave_csmul)

variable (g : Grid)

theorem divU_zero : g.divU 0 = 0 :=
  funext fun _ => smul_zero _

theorem divU_add (X Y : Bank) : g.divU (X + Y) = g.divU X + g.divU Y :=
  funext fun _ => smul_add _ _ _

theorem divU_sub (X Y : Bank) : g.divU (X - Y) = g.divU X - g.divU Y :=
  funext fun _ => smul_sub _ _ _

theorem divU_neg (X : Bank) : g.divU (-X) = -g.divU X :=
  funext fun _ => smul_neg _ _

theorem divU_smul (a : K) (X : Bank) : g.divU (a • X) = a • g.divU X :=
  funext fun i => smul_comm (g.u i)⁻¹ a (X i)

theorem divU_csmul (a : KC) (X : Bank) : g.divU (a • X) = a • g.divU X :=
  funext fun i => smul_comm (g.u i)⁻¹ a (X i)

end Grid

namespace Load.Berth

variable {P : Plan} {k : ℝ}

theorem send_phase (h : Berth P k) {X} (hx : P.Cargo X) (φ θ : Phase) :
    P.g.send (Bank.phase φ X) θ = P.g.send X (θ + φ) :=
  congrArg Grav.kWallReal (h.wave_phase hx φ θ)

theorem send_reindex (h : Berth P k) (e : Site ≃ Site) (he : Lifts e)
    {Q : Plan} {k'} (h' : Q.Valid k')
    (hu : ∀ i, Q.g.u i = P.g.u (e i)) (hq : ∀ i, Q.g.q i = P.g.q (e i))
    {X Y} (hx : P.Cargo X) (hy : Q.Cargo Y) (hr : ∀ i, Y i = X (e i)) (θ) :
    Q.g.send Y (Phase.reindex e he θ) = P.g.send X θ :=
  congrArg Grav.kWallReal (h.wave_reindex e he h' hu hq hx hy hr θ)

theorem send_ghost (h : Berth P k) {Q : Plan} {k'} (h' : Q.Valid k')
    (hg : ∀ i, Q.g.u i ≠ 0 → Q.g.u i = P.g.u i ∧ Q.g.q i = P.g.q i)
    {X} (hx : P.Cargo X) (hx' : Q.Cargo X)
    {θ θ' : Phase} (hθ : ∀ i, Q.g.u i ≠ 0 → θ' i = θ i) :
    Q.g.send X θ' = P.g.send X θ :=
  congrArg Grav.kWallReal (h.wave_ghost h' hg hx hx' hθ)

end Load.Berth
end Wave

namespace Echo.Plan.Valid
export Wave.LoadTheory (load)
end Echo.Plan.Valid

namespace Echo.Family.Route
export Wave.LoadTheory (send extract wave_joint)
end Echo.Family.Route

/-! ## Singleton and curve wrappers -/

namespace Echo.Family

variable {k a : ℝ}

theorem route_singleton {P : Plan} : (singleton P k).Route ↔ P.Valid k :=
  ⟨fun h => valid_singleton.mp h.toValid, fun h =>
    ⟨valid_singleton.mpr h,
     ⟨h.reg.lifts_q.comp (.snd .id) (fun _ _ => Set.mem_univ _),
      h.reg.lifts_u.comp (.snd .id) (fun _ _ => Set.mem_univ _)⟩, fun h => h.elim⟩⟩

theorem sails_singleton {P : Plan} {x : Bank} :
    (singleton P k).Sails a (fun _ => x) ↔ P.Cargo x ∧ Price a x :=
  ⟨fun h => ⟨h.cargo () (Set.mem_univ ()), h.price () (Set.mem_univ ())⟩, fun h =>
    ⟨fun _ _ => h.1, fun _ _ => h.2, h.1.tight.lifts.comp (.snd .id) (fun _ ht => ht.2),
     fun h => h.elim⟩⟩

variable {P : K → Plan} {f : K → K → K}

theorem route_curve :
    (curve k P f).Route ↔ (curve k P f).Valid ∧ Grid.Ride (fun t => (P t).g) f := by
  refine ⟨fun h => ⟨h.toValid, h.ride curve_path⟩, ?_⟩
  rintro ⟨h, hr⟩
  exact ⟨h,
    ⟨Stick.liftsOn_delta (fun _ => id) (fun _ ht => (h.plan _ ht).reg.lifts_q.restrict _),
     Stick.liftsOn_delta (fun _ => id) (fun _ ht => (h.plan _ ht).reg.lifts_u.restrict _)⟩,
    by rintro _ _ ⟨rfl, rfl⟩; exact hr⟩

theorem sails_curve {x : Stick → Bank} :
    (curve k P f).Sails a x ↔
      (∀ t ∈ delta, (P t).Cargo (x ⟨t⟩)) ∧
      (∀ t ∈ delta, Price a (x ⟨t⟩)) ∧
      Arc (fun t => x ⟨t⟩) := by
  refine ⟨fun h => ⟨fun t => h.cargo ⟨t⟩, fun t => h.price ⟨t⟩, h.arc curve_path⟩, ?_⟩
  rintro ⟨h, p, s⟩
  exact ⟨fun _ => h _, fun _ => p _,
    Stick.liftsOn_delta (fun _ m => m.1) (fun _ ht => (h _ ht).tight.lifts.mono fun _ m => m.2),
    by rintro _ _ ⟨rfl, rfl⟩; exact s⟩

theorem signal_curve_tender {Λ : Stick → WallTen} :
    (curve k P f).Signal a Λ ↔
      (∀ t ∈ delta, (P t).Tender k (Λ ⟨t⟩)) ∧
      (∀ t ∈ delta, Price a (Λ ⟨t⟩)) ∧
      (∀ θ x, Arc (fun t => Λ ⟨t⟩ θ (Box.turnW (f t) x))) := by
  refine ⟨fun h => ⟨fun t ht => (h.eval ⟨t⟩ ht).tender, fun t => h.face.price ⟨t⟩,
    h.face.arc curve_path⟩, ?_⟩
  rintro ⟨h, p, s⟩
  exact ⟨fun _ ht => (h _ ht).signal, face_curve.mpr ⟨fun _ ht => (h _ ht).face, p, s⟩⟩

end Echo.Family

namespace Wave

/-! ## Label sums -/

section
variable [IntegrationTheory] [GenericTheory] [SiteTheory]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

/-- Interchange an integral and a label sum. -/
theorem swap_iw {α R : Type} [Reps α R] {μ : MeasureZ α} [μ.Finite]
    {f : α → Site → Word → B}
    (lift : LiftsOn (fun p : α × Site × Word => f p.1 p.2.1 p.2.2)
      {p | p.1 ∈ μ.set ∧ IntWord p.2.2})
    {r : ℝ} (supp : ∀ t ∈ μ.set, ∀ i w, IntWord w → f t i w ≠ 0 → Price r w) :
    (∫ᶻ t, (∫ᶻ i, (∫ᶻ w, f t i w ∂gridZ) ∂siteZ) ∂μ) =
      ∫ᶻ i, (∫ᶻ w, (∫ᶻ t, f t i w ∂μ) ∂gridZ) ∂siteZ := by
  let ν := gridBoxZ (fun _ => -mon (r - 1) : Word) (fun _ => mon (r - 1))
  have hsub : ν.set ⊆ gridZ.set := fun _ h => h.1
  have hbox : ∀ t ∈ μ.set, ∀ i, ∀ w ∈ gridZ.set, f t i w ≠ 0 → w ∈ ν.set := by
    intro t ht i w hw h
    have he := supp t ht i w (gridZ_word.mp hw) h
    have hb (j) := abs_le.mp ((he j).high (sub_one_lt r)).abs_lt_mon.le
    exact ⟨hw, fun j => (hb j.1).1, fun j => (hb j.1).2⟩
  refine (integralZ_swap_finite ?_).trans (integralZ_congr fun i _ => ?_)
  · exact LiftsOn.integralZ (f := fun p : α × Site => f p.1 p.2)
      (lift.comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)))
        (fun _ h => ⟨h.1.1, gridZ_word.mp h.2⟩))
      ⟨_, ν.compact_set, hsub, fun _ h => hbox _ h.1 _⟩
  · exact integralZ_swap
      (lift.comp (.pair (.fst .id) (.pair (.const i) (.snd .id)))
        (fun _ h => ⟨h.1, gridZ_word.mp h.2⟩))
      ⟨_, μ.compact_set.prod ν.compact_set, fun _ h => ⟨h.1, hsub h.2⟩,
        fun _ h hn => ⟨h.1, hbox _ h.1 i _ h.2 hn⟩⟩

namespace Phase
variable [TorusTheory] [Module KC B] [IsScalarTower K KC B]

/-- Diagonal evaluation of a phase-dependent label array. -/
theorem render_diagonal {f : Phase → Site → Word → B}
    (lift : LiftsOn (fun p : Phase × Site × Word => f p.1 p.2.1 p.2.2) {p | IntWord p.2.2})
    {r : ℝ} (supp : ∀ θ i w, IntWord w → f θ i w ≠ 0 → Price r w) :
    (∫ᶻ θ, render (f θ) θ ∂haar) =
      ∫ᶻ i, (∫ᶻ w, coeff (fun θ => f θ i w) (-single i w) ∂gridZ) ∂siteZ := by
  simp only [render, coeff, neg_neg]
  refine swap_iw ?_ (r := r) ?_
  · refine LiftsOn.csmul ?_ (lift.mono fun _ h => h.2)
    exact lifts_wave.comp (.pair
      (lifts_single.comp (.snd .id) (fun _ _ => Set.mem_univ _)) (.fst .id))
      (fun _ _ => Set.mem_univ _)
  · exact fun θ _ i w hw hn => supp θ i w hw (fun e => hn (by rw [e, smul_zero]))

end Phase
end

end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
