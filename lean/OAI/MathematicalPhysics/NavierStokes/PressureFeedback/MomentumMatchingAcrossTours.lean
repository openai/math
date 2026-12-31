module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Recipe
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cast.CastPrice

/-!
# Final cut

Through the two tours. Joining the individual momenta (in the *original*
labels, even on passive sectors) and placing in the new sleeve. Culminates
in the schedule (Paper III RJ.p, Paper IV RC and GI).
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.ChamberPackets.Cast

open Hyperfinite hiding Ang
open Set MovingDomain Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

open Cadence
open FinalInsertion FinalInsertion.Gallery FinalInsertion.Nominal
open Cargo (PacketField fee)
open VX VX.Theater
open LayerGeneration
open Real (exp)

set_option autoImplicit false

open Runway
open Relay.Helm (Fitted)

/-! ### Bar in a viewport

Pull through a prescribed deck camera (actual or virtual). -/

section
variable [Scale] [pr : Params] [FinalInsertion.Stage]

theorem via_offset (x : AsymptoticVector3) (θ : FinalInsertion.Ang) :
    ∃ β, θ = Stage.reed.phase x + β :=
  ⟨_, (add_sub_cancel _ _).symm⟩

section

structure Viewport (p : Cargo.Placement) (Y : FinalInsertion.Ang → Vec) : Prop where
  view (β) : seat β p.Y = Y β
  lens (β) : seat β p.F = MovingDomain.frame (Y β)

wvariable Onscreen

theorem camera : Viewport scene.actual sleeve := ⟨Onscreen.actual, Onscreen.frame⟩

theorem projection : Viewport scene.virtual (fun β => seat β picture.Y) :=
  ⟨fun _ => by rw [Onscreen.virtual], Onscreen.leaf⟩

wvariable Floor

variable {p : Cargo.Placement} {Y : FinalInsertion.Ang → Vec}
variable {k : PacketField} {U : Set 𝓡} {h : Vec} {β : FinalInsertion.Ang}

namespace Viewport

variable (w : Viewport p Y) (v : Bar U arena ink (flux β) (Y β) (seat β k) h)
include w v

/-- Relay's physical payload agrees with our larger-room impulse. -/
theorem mass {t} (ht : t ∈ U) : MovingDomain.freeze (Cargo.mass scene p k β) t =
    MovingDomain.freeze (impulse arena (Y β) (seat β k)) t := by
  funext y
  unfold Cargo.mass Relay.Deck.sect
  rw [Onscreen.W, Onscreen.phase]
  change MovingDomain.put workspace (MovingDomain.freeze (seat β p.Y) t)
    (fun x => (seat β p.F (t, x))⁻¹ᵀ *ᵥ seat β k (t, x)) y = _
  rw [w.view, w.lens]
  exact congrFun ((v.place ht).put_restrict Floor.seats Floor.room
    (fun _ hx e => Floor.inner (Floor.bright (v.sent_inside_freeze ht hx e)))) y

theorem self {t} (ht : t ∈ U) (x) : seat β (Cargo.selfVel scene p k) (t, x) =
    beam arena (Y β) (seat β k) (MovingDomain.along (Y β) (t, x)) := by
  simp only [seat, Cargo.selfVel, watch, Onscreen.phase, add_sub_cancel_left,
    Cargo.emit, w.mass v ht]
  rw [← w.view]
  rfl

/-- The requested integral law on active labels. -/
theorem motion {s t} (sub : uIcc s t ⊆ U) {x} (hx : x ∈ scene.active)
    {V : PacketField} (vel : ∀ u ∈ uIcc s t, seat β V (u, x) =
      seat β (Cargo.selfVel scene p k) (u, x) + h (MovingDomain.along (Y β) (u, x))) :
    let θ := Stage.reed.phase x + β
    k (t, x, θ) = k (s, x, θ) + intervalIntegral s t fun u =>
      ((p.F (u, x, θ))⁻¹ *ᵥ V (u, x, θ)) ⨯₃ scene.actual.η (x, θ) := by
  dsimp only
  rw [Onscreen.flux, ← sub_eq_iff_eq_add']
  symm
  have a (u) (hu : u ∈ uIcc s t) : (u, x) ∈ U ×ˢ arena := ⟨sub hu, inside hx⟩
  refine intervalIntegral_eq_sub
    (v.reg.ni.comp (NearlyInternalOn.id.prod (.const x)) (fun _ => a _)) fun u hu => ?_
  change HasDerivWithinAt _ (((seat β p.F (u, x))⁻¹ *ᵥ seat β V (u, x)) ⨯₃ _) _ _
  rw [w.lens, vel u hu, w.self v (sub hu)]
  have d := (v.reg.regAt (v.move.nhds (a u hu))).hasDerivAt_dot
  rw [v.law _ (a u hu)] at d
  exact d.hasDerivWithinAt

end Viewport

theorem blank (v : ∀ β, Bar U arena ink (flux β) (Y β) (seat β k) h)
    {t} (ht : t ∈ U) (x) (hx : x ∈ scene.g.W \ scene.active) (θ) :
    k (t, x, θ) = 0 := by
  obtain ⟨β, rfl⟩ := via_offset x θ
  by_contra hn
  exact hx.2 (Onscreen.active.symm.subset (Floor.bright
    ((v β).inside (p := (t, x)) ⟨ht, hall hx.1⟩ hn).2))

theorem Band.vector (hk : Band U k) {s t} (hu : ∀ᶠ b in atTop, (scene.stage s t).sea b ⊆ U) :
    ∀ᶠ b in atTop, (scene.stage s t).Vector b (pr.B 880) k := by
  obtain ⟨C, j⟩ := hk.jet
  filter_upwards [hu, j] with b sub i
  have e : (scene.stage s t).labels b ⊆ seats U :=
    prod_mono sub (prod_mono hall Subset.rfl)
  refine ⟨⟨hk.reg.mono e, ⟨C, fun z hz => i z (e hz)⟩, fun a z hz => hk.period a z (e hz),
    fun _ ht _ hx => hk.quiet _ (sub ht) _ ?_⟩, fun z hz a => (hk a).tune z (e hz)⟩
  exact ⟨hall hx.1, fun h => hx.2 (Onscreen.lanes.symm.subset (Floor.holo h))⟩

end

/-! ### Projectionists

Join **through** the seats. -/

variable [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]
  [Act] [Encore] [HarmonicTransfer.Material.Farm]
variable [LaunchLabels.Address] [Marker] [Nominal] [FinalInsertion.Room] [Gates]

def reel (m : Show) (ψ : Shape) (D : Roles) : PacketField :=
  VV.route.join (castLeg m ψ D) 0

wvariable Floor Runway Release
variable {m : Show} {i : ℕ}

section
omit [FinalInsertion.Room] [Gates]

omit [Runway] in
theorem take_frame (hi : i ≤ nodeV) (β) {t} (ht : t ∈ m.cut i) {x} (hx : x ∈ ink) :
    MovingDomain.frame (sleeve β) (t, x) = MovingDomain.frame (seat β (m.leg i).Y) (t, x) :=
  MovingDomain.frame_congr ((Release.take m hi β).eventuallyEq_of_mem
    (((m.cut_open _).isOpen.prod Floor.box.isOpen).mem_nhds ⟨ht, Floor.bright hx⟩))

theorem safe (β) {t} (ht : t ∈ m.session) {x} (hx : x ∈ FinalInsertion.active) :
    Repinning.Safe t (sleeve β (t, x)) := by
  obtain ⟨j, g, k⟩ := m.session_cover ht
  rw [Release.take m g β ⟨k, hx⟩]
  exact Release.safe _ (m.watch g) (t, x, Stage.reed.phase x + β)
    ⟨m.in_slot g k, Floor.room (Floor.inner hx), trivial⟩

end

namespace Runs

variable {ψ : Shape} {D : Roles} {h : Vec}
variable (r : Runs m ψ D h)
include r

theorem agreement : VV.route.MatchFrom (arena ×ˢ univ) (castLeg m ψ D) 0 := by
  rintro i - hi t ht ⟨x, θ⟩ ⟨hx, -⟩
  obtain ⟨β, rfl⟩ := via_offset x θ
  change seat β (castLeg m ψ D i) (t, x) = seat β (castLeg m ψ D (i + 1)) (t, x)
  obtain ⟨a, b⟩ := m.both hi ht
  by_cases e : x ∈ ink
  · have f : seat β (D i) (t, x) = _ := r.match_leg hi t ht x e _
    rw [spool_eq, spool_eq, spool, spool,
      ← take_frame hi.le β a e, ← take_frame hi β b e, f]
    rfl
  · have z {j} (k : j ≤ nodeV) (h : t ∈ m.cut j) : seat β (castLeg m ψ D j) (t, x) = 0 :=
      not_not.mp fun g => e ((r.bar k β).inside ⟨m.in_slot k h, hx⟩ g).2
    exact (z hi.le a).trans (z hi b).symm

theorem cut (hi : i ≤ nodeV) :
    EqOn (reel m ψ D) (castLeg m ψ D i) (seats (m.cut i)) :=
  (timed.join_patch r.agreement i.zero_le hi).mono (prod_mono inter_subset_left Subset.rfl)

theorem cut_seat (hi : i ≤ nodeV) (β) :
    EqOn (seat β (reel m ψ D)) (seat β (castLeg m ψ D i)) (m.cut i ×ˢ arena) :=
  fun _ hp => r.cut hi ⟨hp.1, hp.2, trivial⟩

section
wvariable Dancers

theorem patch (hi : i ≤ nodeV) (β) :
    Bar (m.cut i) arena ink (flux β) (sleeve β) (seat β (reel m ψ D)) h ∧
    ∀ t ∈ m.cut i, MovingDomain.freeze (impulse arena (sleeve β) (seat β (reel m ψ D))) t =
      MovingDomain.freeze (impulse arena (seat β (m.leg i).Y) (seat β (castLeg m ψ D i))) t :=
  (r.bar hi β).patch Floor.ink (m.cut_open _) (m.in_slot hi)
    ((Dancers.place β).mono ((m.cut_open i).prod Floor.stage)
      (prod_mono ((m.cut_subset hi).trans inter_subset_left) Subset.rfl))
    ((Release.take m hi β).mono (prod_mono Subset.rfl Floor.bright))
    (r.cut_seat hi β)

/-- Over all sealed positions. -/
theorem actual (β) : Bar m.session arena ink (flux β) (sleeve β) (seat β (reel m ψ D)) h := by
  have g : MovingDomain.Move (m.session ×ˢ arena) (sleeve β) :=
    (Dancers.place β).mono (m.session_open.prod Floor.stage)
      (prod_mono inter_subset_left Subset.rfl)
  apply Bar.cover (fun i : Fin (nodeV + 1) => m.cut i) m.session_open g
  · intro _ ht
    obtain ⟨i, k, a⟩ := m.session_cover ht
    exact mem_iUnion.mpr ⟨⟨i, Nat.lt_succ_of_le k⟩, a⟩
  · exact fun i => (r.patch (Nat.le_of_lt_succ i.2) β).1

end

wvariable Flood Scripted HarmonicTransfer.FarApart

theorem price_cut (hi : i ≤ nodeV) (β) {t} (ht : t ∈ m.cut i) {x} (hx : x ∈ ink)
    (g : nodeF ≤ i ∨ ‖MovingDomain.frame (sleeve β) (t, x)‖ ≤ fee 898) :
    ‖seat β (reel m ψ D) (t, x)‖ ≤ m.ticket * fee 899 ∧
    ‖MovingDomain.worldForm (sleeve β) (seat β (reel m ψ D)) (t, x)‖ ≤ m.ticket * fee 899 := by
  rw [MovingDomain.worldForm, r.cut_seat hi β ⟨ht, Floor.stalls.sub hx⟩, take_frame hi β ht hx]
  exact r.label_price hi β _ ⟨m.in_slot hi ht, Floor.stalls.sub hx⟩
    (by rwa [← take_frame hi β ht hx])

end Runs

/-! ### Season

The rated pieces. Prepare actual labels + ambient across the joined rough
period. -/

end

namespace Show
wvariable Runway GridOK

abbrev Index := Icc nodeF nodeV

theorem from_noon (m : Show) (t) (ht : t ∈ m.eve nodeF) : ∃ i : Index, t ∈ m.cut i :=
  let ⟨i, l, g, h⟩ := m.cover_from GridOK.fv.le ht
  ⟨⟨i, l, g⟩, h⟩

theorem run_sub (m : Show) : m.eve nodeF ⊆ m.session :=
  fun _ ht =>
    let ⟨i, h⟩ := m.from_noon _ ht
    m.cut_subset i.2.2 h

wvariable Matinee Fitted

abbrev season (m : Show) := Icc scene.enter m.last

omit [Runway] in
theorem season_sub (m : Show) : m.season ⊆ m.eve nodeF := span_subset m.era.2

theorem in_session (m : Show) : m.season ⊆ m.session :=
  m.season_sub.trans m.run_sub

omit [Runway] in
theorem enter (m : Show) : scene.enter ∈ m.season := left_mem_Icc.mpr m.era.1

end Show

section
wvariable Onscreen GridOK Matinee Fitted Floor Runway Release

def Weather (m : Show) (h H : Vec) : Prop :=
  ∀ t ∈ m.season, ∀ y, Repinning.Safe t y → H (t, y) = h (t, y)

variable {m : Show} {ψ : Shape} {D : Roles} {h H : Vec}

abbrev chairs (I : Set 𝓡) : Set Pt := I ×ˢ scene.active ×ˢ univ

theorem Weather.eq (w : Weather m h H) :
    EqOn (Cargo.pull scene.actual H) (Cargo.pull scene.actual h) (chairs m.season) := by
  rintro ⟨t, x, θ⟩ ht
  apply w _ ht.1
  obtain ⟨β, rfl⟩ := via_offset x θ
  change Repinning.Safe _ (seat β scene.actual.Y (t, x))
  rw [Onscreen.actual]
  exact safe β (m.in_session ht.1) (Onscreen.active.subset ht.2.1)

namespace Runs
variable (r : Runs m ψ D h)
include r

theorem ambient (w : Weather m h H) : Cargo.Invitation.Readable scene m.season H := by
  have active : OpenRep (scene.active ×ˢ univ : Set Cargo.XA) :=
    (Onscreen.active.symm ▸ Floor.box).prod .univ
  let cut := fun i : Show.Index => chairs (m.cut i)
  have air (i : Show.Index) := r.air i.2.2
  have sub (i : Show.Index) : cut i ⊆ seats (m.leg i).slot :=
    prod_mono (m.in_slot i.2.2) (prod_mono inside Subset.rfl)
  have e (i : Show.Index) :
      EqOn (Cargo.pull scene.actual h) (pull (m.leg i) h) (cut i) := by
    rintro ⟨t, x, θ⟩ hx
    obtain ⟨β, rfl⟩ := via_offset x θ
    change h (t, seat β scene.actual.Y (t, x)) = _
    rw [Onscreen.actual, Release.take m i.2.2 β ⟨hx.1, Onscreen.active.subset hx.2.1⟩]
    rfl
  -- Glue just on the active labels; for time regularity use genuine
  -- incident first so the equality works on open cuts even at endpoints.
  constructor
  · refine ((regularOn_iUnion (fun i : Show.Index => (m.cut_open i).prod active)
      (fun i => ((air i).reg.mono (sub i)).congr (e i))).mono ?_).congr w.eq
    intro _ hz
    obtain ⟨i, t⟩ := m.from_noon _ (m.season_sub hz.1)
    exact mem_iUnion.mpr ⟨i, t, hz.2⟩
  · choose c j using fun i => (air i).jet
    obtain ⟨C, H⟩ := Finite.exists_le c
    refine ⟨C, fun t ht x hx θ => ?_⟩
    obtain ⟨i, s⟩ := m.from_noon t (m.season_sub ht)
    obtain ⟨_, k⟩ := (j i).exists
    refine (((k (t, x, θ) (sub i ⟨s, hx, trivial⟩)).comp
      (Cargo.hops_map t (x, θ))).mono (H i)).congr ?_
    exact mem_of_superset (active.isOpen.mem_nhds ⟨hx, trivial⟩)
      fun y hy => (w.eq ⟨ht, hy⟩).trans (e i ⟨s, hy⟩)

wvariable Flood Scripted Dancers HarmonicTransfer.FarApart

theorem role (w : Weather m h H) :
    Cargo.Invitation.Role scene m.last (reel m ψ D) H where
  reg := by
    have band : Band (m.eve nodeF) (reel m ψ D) :=
      Band.glue _ m.from_noon (fun _ => openSeats (m.cut_open _) Floor.stage) fun i =>
        have g := i.2.2
        ((r.heard g i.2.1).1.mono (m.in_slot g)).congr
          (openSeats (m.cut_open _) Floor.stage).isOpen (r.cut g)
    have e := m.era.2
    obtain ⟨_, g, v⟩ := (e.and (band.vector e)).exists
    exact ⟨_, _, v.toSymbol, fun _ ht => blank r.actual (m.run_sub (g ht))⟩
  ambient := r.ambient w
  law t ht x hx θ := by
    obtain ⟨β, rfl⟩ := via_offset x θ
    have d : uIcc scene.enter t ⊆ m.season := ordConnected_Icc.uIcc_subset m.enter ht
    refine camera.motion (r.actual β) (d.trans m.in_session) hx ?_
    intro u hu
    change _ + Cargo.pull scene.actual H (u, x, _) = _
    rw [w.eq ⟨d hu, hx, trivial⟩, ← Onscreen.actual]
    rfl

end Runs

end

/-! ### Replay

For **both** performances, virtual playback gets the probe spectrum.
This is where it matters that we sample in the virtual camera,
with just a bias relabel (or none for station) compared to the
original K leg, and **not** in the final camera (where the
passive relabel may further chop rough widths).
-/

section
wvariable Floor Turn

/-- A small observation: the bias is invisible where it could affect
angle seating. -/
theorem affected {x} (hne : σ x ≠ x) : σ x ∉ angle := by
  intro h
  have e : σ (σ x) = σ x := Turn.here (Floor.bright ⟨h.1, Or.inl h.2⟩)
  have z : σ x 2 = x 2 := add_zero _
  unfold σ at z
  rw [σ, VV.shift, z] at e
  exact hne (add_right_cancel (b := mk3 (Handoff.bias (x 2)) 0) e)

theorem Band.turn {I f} (h : Band I f) :
    Band I (fun z => f (z.1, σ z.2.1, z.2.2)) := by
  have s : MapsTo (fun z => (z.1, σ z.2.1, z.2.2)) (seats I) (seats I) :=
    fun _ hz => ⟨hz.1, Turn.stays hz.2.1, trivial⟩
  obtain ⟨_, j⟩ := h.jet
  obtain ⟨_, g⟩ := j.exists
  refine .mk (h.reg.comp (RegularOn.id.fst.prod
    ((Turn.reg.comp RegularOn.id.snd.fst (fun _ hz => hz.2.1)).prod RegularOn.id.snd.snd)) s)
    (fun _ hz => (g _ (s hz)).comp (f := fun z : Pt => (z.1, σ z.2.1, z.2.2))
      (Turn.lift hz.2.1 _)) ?_
    (fun _ hz i => (h i).tune _ (s hz)) ?_
  · intro i z hz
    simpa only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_zero] using h.period i _ (s hz)
  · intro t ht x hx
    refine h.quiet _ ht (σ x) ?_
    by_cases e : σ x = x
    · rwa [e]
    exact ⟨Turn.stays hx.1, affected e⟩

end

namespace Show

wvariable Turn

def lens : Show → AsymptoticVector3 → AsymptoticVector3
  | .short => σ
  | .long => id

variable (m : Show)

theorem fixed {x} (hx : x ∈ FinalInsertion.active) : m.lens x = x := by
  cases m
  · exact Turn.here hx
  · rfl

theorem replay (β) {z} (hz : z ∈ (m.leg nodeV).slot ×ˢ arena) :
    seat β picture.Y z = seat β (m.leg nodeV).Y (z.1, m.lens z.2) := by
  cases m
  · rw [last_slot] at hz
    exact Turn.replay β hz
  · rw [station]; rfl

wvariable Floor

theorem band {I f} (h : Band I f) :
    Band I (fun z => f (z.1, m.lens z.2.1, z.2.2)) := by
  cases m
  · exact h.turn
  · exact h

/-- Seat follows offset even through the lens change. -/
theorem follow {I f} (h : Band I f) (β) {z : Stage} (hz : z ∈ I ×ˢ arena) :
    f (z.1, m.lens z.2, Stage.reed.phase z.2 + β) =
      seat β f (z.1, m.lens z.2) := by
  by_cases e : m.lens z.2 = z.2
  · rw [e]; rfl
  cases m
  · exact h.quiet _ hz.1 _ ⟨Turn.stays hz.2, affected e⟩ _ _
  · exact (e rfl).elim

end Show

namespace Runs
wvariable Runway Release Flood Scripted Turn Floor Onscreen GridOK HarmonicTransfer.FarApart
variable {m : Show} {ψ : Shape} {D : Roles} {h : Vec} {k : PacketField}

theorem script (r : Runs m ψ D h) {s t : 𝓡} {U : Set 𝓡} (op : OpenRep U)
    (sea : ∀ᶠ b in atTop, (scene.stage s t).sea b ⊆ U)
    (sub : U ⊆ (m.leg nodeV).slot)
    (rep : EqOn k (castLeg m ψ D nodeV) (seats U)) :
    Cargo.Invitation.Script scene s t k ∧
    ∀ β, Bar U arena ink (flux β) (seat β picture.Y) (seat β k) h := by
  have same β : EqOn (seat β picture.Y) (seat β (m.leg nodeV).Y) (U ×ˢ ink) := by
    intro z hz
    rw [m.replay β ⟨sub hz.1, Floor.stalls.sub hz.2⟩, m.fixed (Floor.bright hz.2)]
  have station : U ⊆ FinalInsertion.span := by
    rw [m.slot le_rfl, VV.route.station] at sub
    exact sub.trans inter_subset_left
  have copy β : EqOn (seat β k) (seat β (castLeg m ψ D nodeV)) (U ×ˢ arena) :=
    fun _ hz => rep ⟨hz.1, hz.2, trivial⟩
  have b β := (r.bar le_rfl β).patch Floor.ink op sub
      ((Release.station β).mono (op.prod Floor.stage) (prod_mono station Subset.rfl))
      (same β) (copy β)
  have bar β := (b β).1
  have bill := r.heard le_rfl GridOK.fv.le
  have o := (openSeats op Floor.stage).isOpen
  have beam' := bill.2.mono sub
  have self : Band U (Cargo.selfVel scene scene.virtual k) := by
    refine (m.band beam').congr o ?_
    rintro ⟨u, x, θ⟩ ⟨hu, hx, -⟩
    obtain ⟨β, rfl⟩ := via_offset x θ
    have z : (u, x) ∈ U ×ˢ arena := ⟨hu, hx⟩
    -- Same physical impulse gives same beam. Need `follow` to pay
    -- in symbols without also moving the angle by the phase change.
    refine (projection.self (bar β) hu x).trans (Eq.trans ?_ (m.follow beam' β z).symm)
    have e := (b β).2 u hu
    rw [pulledBeam, seat_unseat]
    exact congrArg₂ (fun f y => NearlyInternal.cLeray f y) e (m.replay β (z := (u, x)) ⟨sub hu, hx⟩)
  have voice := (bill.1.mono sub).congr o rep
  obtain ⟨_, g, v, w⟩ := (sea.and ((voice.vector sea).and (self.vector sea))).exists
  exact ⟨⟨_, _, v, w, fun _ ht => blank bar (g ht)⟩, bar⟩

wvariable Matinee Fitted Dancers

theorem known (r : Runs .long ψ D h) {H} (w : Weather .long h H) :
    Cargo.Invitation.Known scene (reel .long ψ D) H where
  role := r.role w
  script := (r.script (Show.long.cut_open _) Show.long.overlap_cut
    (Show.long.in_slot le_rfl) (r.cut le_rfl)).1

end Runs

section
variable [p : Params]
wvariable HarmonicTransfer.FarApart

theorem tiny_price : Show.short.ticket * fee 899 ≤ fee 900 ^ (-0.49 : ℝ) := by
  unfold Show.ticket
  tfast

end

namespace Runs

open Show (short long)
wvariable Runway GridOK Matinee Fitted

wvariable Release Flood Scripted Turn Floor Onscreen HarmonicTransfer.FarApart Dancers

theorem actor {ψ D} (r : Runs short ψ D 0) :
    Cargo.Invitation.Actor scene (reel short ψ D) (castLeg short ψ D nodeV) (sing ψ) := by
  obtain ⟨s, b⟩ := r.script (Leg.open_slot _) short.final_sea Subset.rfl (fun _ _ => rfl)
  refine ⟨r.role (fun _ _ _ _ => rfl), ?_, s, ?_, ?_, ?_⟩
  · intro x hx θ
    obtain ⟨β, rfl⟩ := via_offset x θ
    by_cases h : reel short ψ D (scene.enter, x, Stage.reed.phase x + β) = 0
    · rw [h, norm_zero]
      exact Real.rpow_nonneg (Real.exp_nonneg _) _
    have a := ((r.actual β).inside (p := (scene.enter, x))
      ⟨short.in_session short.enter, inside hx⟩ h).2
    obtain ⟨i, t⟩ := short.from_noon _ (short.season_sub short.enter)
    exact (r.price_cut i.2.2 β t a (.inl i.2.1)).1.trans tiny_price
  · exact fun t ht x hx θ =>
      r.cut le_rfl ⟨span_subset short.overlap_cut ht, inside hx, trivial⟩
  · intro _ _ x hx θ
    obtain ⟨β, rfl⟩ := via_offset x θ
    change _ = seat β (castLeg short ψ D nodeV) (scene.g.start, x)
    rw [show scene.g.start = _ from Fitted.start, spool_eq]
    exact ((r.spun le_rfl β).start (hall hx)).symm
  · intro t ht x hx θ
    obtain ⟨β, rfl⟩ := via_offset x θ
    refine projection.motion (b β) (Subset.trans ?_ (span_subset short.final_sea)) hx
      (fun _ _ => (add_zero _).symm)
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2

end Runs

/-! ### Booking for warm launch -/

open Show (short long)
open View Spotlight

section
wvariable View.Scene Runway

theorem first_cut (m : Show) : S.s ∈ m.cut 0 := by
  rw [Scene.s, ← timed.laws.start_zero]
  have h := m.start (Nat.zero_le _)
  rw [m.slot (Nat.zero_le _), ← VV.route.self] at h
  exact h

end

section
wvariable GridOK Runway Release Floor FinalInsertion.Room Gates

def wick (m : Show) (ψ : Shape) (D : Roles) : Impulse :=
  MovingDomain.freeze (impulse arena action (seat 0 (reel m ψ D)))

namespace Runs
variable {m : Show} {ψ : Shape} {D : Roles} {h : Vec}
variable (r : Runs m ψ D h)
include r

wvariable Dancers

section
wvariable Flame Review LiveSound

omit [GridOK] in
/-- Physical momentum law throughout the show; only the velocity of
placements matters and only agreement with the incident on the safe region. -/
theorem eqn {t} (ht : t ∈ m.session) (u : Field)
    (rides : ∀ x ∈ arena, u (action (t, x)) = MovingDomain.dot action (t, x))
    (v : Field) (sv : ∀ y, Repinning.Safe t y → v y = h (t, y)) (y) :
    let g := wick m ψ D
    dirDerivWithin univ 1 (g · y) t + dirDerivWithin univ (u y)
      (g t) y + (jacobianWithin univ u y)ᵀ *ᵥ g t y =
      (NearlyInternal.cLeray (g t) y + v y) ⨯₃ fire.w t y := by
  intro g
  rw [Flame.same]
  refine (r.actual 0).eqn ht (v := NearlyInternal.cLeray (g t) + v) rides ?_
    (LiveSound.cover ht.1) ?_ y
  · intro x hx
    rw [LiveSound.flux ht.1 hx, carried, Review.flux]
    rfl
  · exact fun _ hx => congrArg (_ + ·) (sv _ (safe 0 ht (Floor.bright hx)))

wvariable Ignitable View.Scene

theorem lit : Carries ψ (wick m ψ D) where
  reg :=
    let ⟨_, _, e, g⟩ := m.collar
    ⟨_, _, e, (r.actual 0).reg_impulse.mono (prod_mono g Subset.rfl)⟩
  through ht _ hx := (r.actual 0).locate (m.warm ht) hx
  start x hx := by
    have t := first_cut m
    have y := Floor.stalls.sub hx
    have k := Nat.zero_le nodeV
    refine ((r.actual 0).read (p := (S.s, x)) ⟨m.cut_subset k t, y⟩).trans ?_
    rw [r.cut_seat k 0 ⟨t, y⟩, Scene.s, ← timed.laws.start_zero, spool_eq]
    exact (r.spun k 0).start y
  eqn {t} ht y := by
    have rides := Ignitable.rides ht
    exact (add_zero (NearlyInternal.cLeray (wick m ψ D t) y)) ▸ r.eqn
      (m.warm ht) _ (fun x hx => (rides x hx).symm)
      (fun _ => 0) (fun _ _ => (r.silent ⟨short.warm ht, trivial⟩).symm) y

end

wvariable Onscreen Matinee Fitted

theorem mass {t} (ht : t ∈ m.season) (y) : wick m ψ D t y =
    Cargo.mass scene scene.actual (reel m ψ D) 0 (t, y) :=
  congrFun (camera.mass (r.actual 0) (m.in_session ht)).symm y

wvariable View.Scene

/-- Stitch warm to era. Used in issuing both kinds of column. -/
theorem stitch (y) : wick m ψ D S.f y =
    Cargo.mass scene scene.actual (reel m ψ D) 0 (scene.enter, y) := by
  rw [Scene.f, show _ = scene.enter from Matinee.enter.symm]
  exact r.mass m.enter y

end Runs
end

section
open LocalProgram

wvariable View.Scene GridOK Floor Runway Release Flood
  Scripted Dancers Ignitable HarmonicTransfer.FarApart

theorem sale {ψ D} (r : Runs short ψ D 0) (t) (ht : t ∈ S.I) (g : ‖S.R t‖ ≤ fee 897)
    (y) : ‖wick short ψ D t y‖ ≤ fee 900 ^ (-0.49 : ℝ) := by
  by_cases e : wick short ψ D t y = 0
  · rw [e, norm_zero]
    exact Real.rpow_nonneg (Real.exp_nonneg _) _
  have a := short.warm ht
  obtain ⟨x, hx, rfl⟩ := (r.actual 0).locate a e
  obtain ⟨i, k, h⟩ := short.session_cover a
  change ‖impulse _ (sleeve 0) _ (MovingDomain.along (sleeve 0) (t, x))‖ ≤ _
  rw [(r.actual 0).impulse_apply ⟨a, Floor.stalls.sub hx⟩]
  exact (r.price_cut k 0 h hx (.inr (Ignitable.dim t ht g x hx))).2.trans tiny_price

wvariable ShearAmplifier.Apt.Sponsored Parts Issuable Flame Review LiveSound
  Turn Onscreen Matinee Fitted

theorem headliner : Headliner where
  offer {β} h := by
    obtain ⟨f, g, e⟩ := ShearAmplifier.Apt.Sponsored.spark h
    obtain ⟨D, r⟩ := Parts.act g
    obtain ⟨l, u, w⟩ := Ignitable.lights r.letter r.lit
    unfold pulse
    rw [e]
    exact ⟨(Issuable.faint r.letter.toScript).trans_lt (by tfast),
      _, _, _, ⟨l, u, w, r.actor, r.stitch⟩, sale r⟩

end

open PressureFeedback
open ReturnCalibration hiding Tender
open Coupon

section
variable [p : Params]
wvariable HarmonicTransfer.Return.Baseline GridOK Matinee Fitted AmbientField.TrajectoryColumnBounds.Plane

theorem line_weather (c) : Weather long (line c) (cue c) := by
  intro t ht y s
  exact AmbientField.TrajectoryColumnBounds.Plane.sight c (air ht) s.here (clearance_of_safe s)

wvariable HarmonicTransfer.FarApart Patrons Floor Runway
  Release Flood Scripted Turn Onscreen Tender Ignitable
  Dancers Flame Review LiveSound View.Scene

theorem schedule : Schedule where
  cold := Patrons.cold
  feature c := by
    obtain ⟨D, r, e⟩ := Patrons.take c
    obtain ⟨l, u, f⟩ := Ignitable.lights r.letter r.lit
    let g := wick long (letter c) D
    have b := r.actual 0
    have w := line_weather c
    have sub : (LaunchDepth.Track.screen t2) 0 ⊆ long.session := fun _ h => ⟨h, trivial⟩
    have signal {t} (ht : t ∈ (LaunchDepth.Track.screen t2) 0) :
        estimate c t = SupplementaryPaths.light₂ 0 t • NearlyInternal.cLeray (g t) := by
      obtain ⟨i, hi, k⟩ := long.session_cover (sub ht)
      unfold g wick
      rw [e i hi t k, (r.patch hi 0).2 t k]
      rfl
    exact ⟨burn _ g, reel long (letter c) D, {
      column := by
        rw [Tender.bid]
        exact ⟨l, u, f, r.known w, r.stitch⟩
      reg := b.reg_impulse.mono (prod_mono sub Subset.rfl)
      places ht := fun _ hx => image_mono Floor.stalls.sub (b.locate (sub ht) hx)
      support ht hy := by
        obtain ⟨x, hx, rfl⟩ := b.locate (sub ht) hy
        exact (safe 0 (sub ht) (Floor.bright hx)).here
      emission := signal
      through := r.mass
      late ht := (signal (stageScreen ht)).trans (by rw [stageLit ht, one_smul]; rfl)
      jet ht := by
        obtain ⟨i, h⟩ := long.from_noon _ (long.season_sub ht)
        change ∀ y, JetBound _ (wick _ _ _ _) y _
        unfold wick
        rw [(r.patch i.2.2 0).2 _ h]
        exact r.jet i.2.2 i.2.1 (long.in_slot i.2.2 h) _
      eqn {t} ht u rides v src :=
        r.eqn (long.in_session ht) u rides v (by
          rcases src with rfl | rfl
          · exact fun _ _ => rfl
          · exact w t ht)
    }⟩

end

public theorem scheduleStep :
    WStep (GridOK Matinee Fitted View.Scene Release Turn Onscreen Floor Runway Flood Scripted
      Parts Patrons Dancers Review LiveSound Tender Ignitable Flame Issuable
      ShearAmplifier.Apt.Sponsored AmbientField.TrajectoryColumnBounds.Plane HarmonicTransfer.FarApart)
      (Headliner : Schedule) := by
  filter_upwards
  intros
  exact ⟨headliner, schedule⟩

end PressureFeedback.ChamberPackets.Cast

/-!
## Install the trigger

Link the pressure knobs to the mint and the solver, giving the NI-linear
meter law and the associated actuator columns to sharp response analysis.
-/

namespace PressureFeedback.Actuator

open Analysis.AsymptoticField PressureFeedback ChamberPackets Cast VX Tests RegularStages
open LayerGeneration FinalInsertion.Gallery
open scoped FastCol

open LocalProgram Panelist PressureCalendar ShearAmplifier.Apt

public theorem install :
    WStep (HarmonicTransfer.FarApart Headliner Issuable Writes Sponsored Launch Tests.Priced KnobLaw)
      (Trigger TriggerLaw : Ignites) := by
  filter_upwards
  intros
  let trg : Trigger := ⟨fun u => Register.encode (knob (speaker u))⟩
  have ok {u : U} (hu : ‖u‖ ≤ 1) : Script (knob (speaker u)) := by
    obtain ⟨_, m, e⟩ := Sponsored.spark (plays_speaker hu)
    rw [e]
    exact (Writes.fire m).toScript
  have h : Ignites := ⟨fun hu => Headliner.offer (plays_speaker hu)⟩
  refine ⟨trg, ⟨?_, fun _ hu => (h.column hu).1.le, ?_⟩, h⟩
  · exact Issuable.family (fun _ hu => ok hu) ((KnobLaw.ni ni_speaker).mono (Set.subset_univ _))
  intro u v hu hv a b g
  have each (u) : NearlyInternal (speaker u) :=
    NearlyInternalOn.comp (f := fun t => (u, t)) ni_speaker
      (.prod (.const u) .id) (Set.mapsTo_univ ..)
  have d := ok g
  change Register.encode (knob (speaker _)) = _
  rw [speaker_add, KnobLaw.add (each _) (each _), speaker_smul, speaker_smul,
    KnobLaw.smul a (each _), KnobLaw.smul b (each _)] at d ⊢
  exact Issuable.linear (ok hu) (ok hv) a b d

end PressureFeedback.Actuator

end

end OAI.MathematicalPhysics.NavierStokes
