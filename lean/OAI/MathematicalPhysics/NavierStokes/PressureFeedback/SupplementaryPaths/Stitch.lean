module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Journey
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Rules
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Accounting
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WaveMatch.LocalVorticitySolutionGiven
import OAI.Analysis.AsymptoticField.IncidentVelocity

/-!
# Stitching complete journeys

* From an already assembled Journey get a hop on each leg or
  short band, so we can use exact local replay.
* Assembly: conversely stitch given a cast whose neighbors match
  through collars. On each screen glue the Euler evolutions of a
  finite open cover of patches; relaunch from the initial piece.
* Neighbor match via pitch. Thus with a pattern the matching
  hypothesis is automatic (through that depth).
* Split: emission exact formula with coupons.

This is done at fixed workspace and compact curl-support allowance,
as one can always grow to a common allowance; hops can also be
trimmed to smaller workspaces covering the spin (`LaunchedMotion.trim`).
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace PressureFeedback.SupplementaryPaths

open Analysis.AsymptoticField Set MovingDomain
open scoped FastCol

variable [Scale]

/-!
## Comparison on a leg

Use the Match guarantee to replay or compare hops:

* on the same band by two runs, even on different label domains,
  yielding same motion on the intersection and identical self fields;
* along adjacent launches, yielding `Meet` through the collar, so
  motions agree there on the intersection within the active set S.

Caller supplies the working track, hop laws and pattern.
For same-band comparison only the spin support and smallness
parts of pattern are needed. Both motions must cover the launch curl.
-/

section
open WaveMatch LaunchDepth
open scoped Matrix

variable [p : Params]
variable {c : LaunchDepth.Track} {i : ℕ} {R : ℕ → ℝ} {G : Placement} {S : Set AsymptoticVector3}
variable {P : AsymptoticVector3 → 𝓡} {Ω K Ω' K' : Set AsymptoticVector3} {Y Y' : Motion}

variable {U : Set 𝓡}

omit p in
theorem LaunchedMotion.launches {τ g H f} (a : LaunchedMotion U Ω K τ g P Y H f) (h : Holds Ω P) :
    Launches (U ×ˢ Ω) Y τ P :=
  ⟨a.starts, by rw [fibre_prod_of_mem a.start]; exact h⟩

namespace Hop

variable (a : Hop c i U Ω K G P Y)
include a

theorem flight : Flight c i U (U ×ˢ Ω) Y :=
  ⟨_, _, _, _, Inlage.prod a.time a.op a.inset, a.euler, Subset.rfl,
    fun p hp _ => ⟨rfl, rfl, a.size p hp⟩⟩

theorem traj {x} (hx : x ∈ Ω) :
    CTraj (wind c i (vort (U ×ˢ Ω) Y)) (fun t => Y (t, x)) U :=
  a.flight.trajectory (fun _ ht => ⟨ht, hx⟩)

variable (e : Tested c R G S)
include e

theorem small (hi : i ≤ c.m) (q : Pattern S (R i) P) (h : Holds Ω P) :
    ∀ x, ‖vort (U ×ˢ Ω) Y (c.start i) x‖ ≤ (cost c)⁻¹ ^ 8 := by
  have pos : 0 < cost c := zero_lt_one.trans e.cost_gt
  apply (a.launches h).bounded (by positivity)
  intro x hx
  have f : frame Y (c.start i, x) = jacobianWithin univ (G i) x :=
    jacobianWithin_congr <| a.anchor.eventuallyEq_of_mem (a.op.isOpen.mem_nhds (h hx))
  rw [f]
  exact e.column hi x (q.holds hx) _ (spin_up P x) (q.small x)

/-- Replay on a local band. Only the anchor on launch curl needs
to agree, then any two labels with the same initial position give
the same trajectory. -/
theorem replay_anchor (l : Local c i U) (o : U.OrdConnected) {G' : Placement}
    (b : Hop c i U Ω' K' G' P Y') (q : Pattern S (R i) P)
    (h : Holds Ω P) (h' : Holds Ω' P)
    (meet : EqOn (G i) (G' i) (Function.support (spin P))) :
    EqOn (aura Ω Y) (aura Ω' Y') U ∧
      ∀ t ∈ U, ∀ x ∈ Ω, ∀ x' ∈ Ω', G i x = G' i x' → Y (t, x) = Y' (t, x') := by
  have hi : i ≤ c.m := l.elim (·.1) (fun k => k.1.le)
  have init := (a.launches h).agree (b.launches h')
    (fun _ x => (a.anchor (h x)).trans ((meet x).trans (b.anchor (h' x)).symm))
  obtain ⟨same, replay⟩ := e.same a.time.isOpen o l
    a.flight.solution b.flight.solution a.start init (a.small e hi q h)
  constructor
  · intro t ht
    rw [aura_eq ht, aura_eq ht, same ht]
  intro t ht x hx x' hx' sync
  exact replay _ _ (a.traj hx) (b.traj hx')
    ((a.anchor hx).trans (sync.trans (b.anchor hx').symm)) (a.size _ ⟨a.start, hx⟩) ht

/-- Replay on a local band. -/
theorem replay (l : Local c i U) (o : U.OrdConnected)
    (b : Hop c i U Ω' K' G P Y') (q : Pattern S (R i) P)
    (h : Holds Ω P) (h' : Holds Ω' P) :
    EqOn (aura Ω Y) (aura Ω' Y') U ∧ EqOn Y Y' (U ×ˢ (Ω ∩ Ω')) := by
  obtain ⟨g, f⟩ := a.replay_anchor e l o b q h h' (fun _ _ => rfl)
  exact ⟨g, fun _ p => f _ p.1 _ p.2.1 _ p.2.2 rfl⟩

end Hop

/-- Replay on pair band. -/
theorem Hop.replay_pair
    (a : Hop c i (Track.pairBand c i) Ω K G P Y) (b : Hop c i (Track.pairBand c i) Ω' K' G P Y')
    (e : Tested c R G S) (hi : i < c.m) (q : Pattern S (R i) P)
    (h : Holds Ω P) (h' : Holds Ω' P) :
    EqOn (aura Ω Y) (aura Ω' Y') (Track.pairBand c i) ∧
      EqOn Y Y' (Track.pairBand c i ×ˢ (Ω ∩ Ω')) :=
  a.replay e (.inr ⟨hi, Subset.rfl⟩) (Track.ord_pairBand c _) b q h h'

/-- Replay on short band. -/
theorem Hop.replay_short
    (a : Hop c i (Track.shortBand c i) Ω K G P Y) (b : Hop c i (Track.shortBand c i) Ω' K' G P Y')
    (e : Tested c R G S) (hi : i ≤ c.m) (q : Pattern S (R i) P)
    (h : Holds Ω P) (h' : Holds Ω' P) :
    EqOn (aura Ω Y) (aura Ω' Y') (Track.shortBand c i) ∧
      EqOn Y Y' (Track.shortBand c i ×ˢ (Ω ∩ Ω')) :=
  a.replay e (.inl ⟨hi, Subset.rfl⟩) (Track.ord_shortBand c _) b q h h'

/-- Match on adjacent bands at their overlap collar. -/
theorem Hop.neighbor
    (a : Hop c i (Track.pairBand c i) Ω K G P Y)
    (b : Hop c (i + 1) (Track.shortBand c (i + 1)) Ω' K' G P Y')
    (e : Tested c R G S) (hi : i < c.m)
    (q : Pattern S (R (i + 1)) P) (h : Holds Ω P) (h' : Holds Ω' P)
    {t} (ht : ‖t - c.gate (i + 1)‖ < Cadence.collar) :
    Meet c i (vort (Track.pairBand c i ×ˢ Ω) Y) (vort (Track.shortBand c (i + 1) ×ˢ Ω') Y') t ∧
      ∀ x ∈ S, x ∈ Ω → x ∈ Ω' → Y (t, x) = Y' (t, x) := by
  obtain ⟨A, cov, w, loc⟩ := e.pairs hi q.deep
  obtain ⟨H, D, h₁, h₂, s, pitch⟩ := q.pitch
  have cp : 0 < cost c := zero_lt_one.trans e.cost_gt
  have dp : 0 ≤ R (i + 1) := (Real.exp_pos _).le.trans q.deep
  have m := e.adjacent hi a.flight.solution b.flight.solution
    (w D s) h₁ h₂ pitch
    (fun x => (q.small x).trans (div_le_div_of_nonneg_left dp (by positivity) e.fee))
    ((a.launches h).sends (w D s) pitch.supp
      fun k x hx u => (a.anchor (h u)).trans (loc k x hx).2.2)
    ((b.launches h').sends (w D s) pitch.supp
      fun k x hx u => (b.anchor (h' u)).trans (loc k x hx).2.1)
    t ht
  refine ⟨m, fun x hx f g => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, x ∈ A.zone k := by
    rw [← cov] at hx
    rcases hx with z | z <;> exact ⟨_, z⟩
  obtain ⟨u, v, w⟩ := loc k x hk
  exact m.trajectory k u (a.traj f) (b.traj g)
    ((a.anchor f).trans w) ((b.anchor g).trans v)

end

/-! ## Assembly -/

section
open LaunchDepth Ports Repinning WaveMatch

variable [Params]
variable {r : Roll} {Ω K : Set AsymptoticVector3} {G : Placement} {P : AsymptoticVector3 → 𝓡}
  {Y : ℕ → Motion} {Z f : Motion}
variable {W ε : ℝ} {i : ℕ}
variable (h : r.OK W ε)
include h

theorem Roll.OK.short_hop (hi : i ≤ r.k)
    (a : Hop r.c i (if i < r.k then (Track.pairBand r.c) i else (Track.shortBand r.c) i) Ω K G P Z) :
    Hop r.c i (Track.shortBand r.c i) Ω K G P Z := by
  split at a
  · next hil =>
    rw [← Roll.leg hil] at a
    exact a.cut (h.short_piece hi) (Track.open_shortBand r.c i) (h.start_short hi)
  · exact a

variable [Base] {x : Pack}

/-- Assemble a single tour: only need pieces along this launch path. -/
theorem Roll.OK.tour (hi : i ≤ r.k) (w : Wake r x)
    (piece : ∀ j, i ≤ j → j ≤ r.k →
      LaunchedMotion (r.piece j) Ω K (r.c.start j) (G j) P (Y j) (x.shorter r.c j) f)
    (m : r.MatchFrom Ω Y i) :
    Tour r.c i Ω K G P (r.join Y i) x f := by
  have init := piece i le_rfl hi
  refine init.relaunch (Track.open_screen r.c i) (h.piece_screen init.start)
    (fun _ hp => h.join_piece m hi ⟨hp.1.1, hp.2⟩) ?_ ?_
  · apply euler_glue init.op (Track.open_screen r.c i) _ (h.cover_patch hi)
    rintro ⟨j, a, b⟩
    exact (piece j a b).patch Roll.patch_piece (r.open_patch i j) (h.join_patch m a b)
      (w.patch h a b) fun _ _ => rfl
  · intro p hp
    obtain ⟨j, a, b, c⟩ := h.cover hi hp.1
    rw [h.join_patch m a b ⟨c, hp.2⟩]
    exact (piece j a b).size p ⟨Roll.patch_piece c, hp.2⟩

/-! ### Leg and short-band hops; piece reformulation -/

theorem Wake.early_iff (w : Wake r x) (hi : i ≤ r.k) (l : Late r Ω f)
    {U : Set 𝓡} {j} (hj : j ≤ r.k) (s : U ⊆ (Track.path r.c) i ∩ (Track.toGate r.c) j) :
    LaunchedMotion U Ω K (r.c.start i) (G i) P Z (x.shorter r.c i) f ↔
      Hop r.c i U Ω K G P Z :=
  have sub := s.trans (inter_subset_inter_right _ (h.route.to_mono hj h.le))
  have amb : EqOn (x.shorter r.c i) (WaveMatch.ambient r.c i) U := (w.prog hi).mono sub
  have late : EqOn f 0 (U ×ˢ Ω) := fun _ hp => l ⟨(sub hp.1).2, hp.2⟩
  ⟨fun a => a.congr (fun _ _ => rfl) amb.symm late.symm,
    fun a => a.congr (fun _ _ => rfl) amb late⟩

theorem Wake.leg_iff (w : Wake r x) (hi : i < r.k) (l : Late r Ω f) :
    LaunchedMotion (r.piece i) Ω K (r.c.start i) (G i) P Z (x.shorter r.c i) f ↔
      Hop r.c i (Track.pairBand r.c i) Ω K G P Z := by
  rw [Roll.leg hi]
  exact w.early_iff h hi.le l hi (h.route.pair (h.le_m hi)).subset

namespace Cast

variable (ys : Cast r Ω K G P Y x f)
include ys

/-- Give the piece the full forcing and incidence. -/
theorem piece (hi : i ≤ r.k) :
    LaunchedMotion (r.piece i) Ω K (r.c.start i) (G i) P (Y i) (x.shorter r.c i) f := by
  rcases hi.eq_or_lt with rfl | hi
  · rw [r.station]
    exact ys.station
  exact (ys.wake.leg_iff h hi ys.late).mpr (ys.leg hi)

theorem short (hi : i ≤ r.k) : Hop r.c i (Track.shortBand r.c i) Ω K G P (Y i) :=
  (ys.wake.early_iff h hi ys.late hi (h.route.short (h.le_m hi)).subset).mp
    ((ys.piece h hi).cut (h.short_piece hi) (Track.open_shortBand r.c i) (h.start_short hi))

theorem join (m : r.MatchFrom Ω Y 0) :
    Journey r Ω K G P (r.join Y) x f where
  holds := ys.holds
  wake := ys.wake
  late := ys.late
  tour hi := h.tour hi ys.wake (fun _ _ => ys.piece h) (m.mono (Nat.zero_le _))
  sync := h.sync m

theorem match_neighbors {R : ℕ → ℝ} {S : Set AsymptoticVector3} {d : ℝ}
    (e : Tested r.c R G S) (q : Pattern S d P) (s : Ω ⊆ S)
    (depth : ∀ j ≤ r.k, d ≤ R j) :
    r.MatchFrom Ω Y 0 := by
  intro i _ hi t ht x hx
  exact ((ys.leg hi).neighbor (ys.short h hi) e (hi.trans_le h.le)
    (q.mono (depth _ hi)) ys.holds ys.holds ht).2 x (s hx) hx hx

end Cast

namespace Journey
variable (ys : Journey r Ω K G P Y x f)
include ys

theorem cast : Cast r Ω K G P Y x f where
  holds := ys.holds
  wake := ys.wake
  late := ys.late
  station := ys.tour le_rfl
  leg hi := (ys.wake.leg_iff h hi ys.late).mp
    ((ys.tour hi.le).cut h.piece_screen (r.open_piece _) (h.start_piece hi.le))

theorem short (hi : i ≤ r.k) : Hop r.c i (Track.shortBand r.c i) Ω K G P (Y i) :=
  (ys.cast h).short h hi

end Journey
end

/-!
## Splitting deployment bills

Deployment emission equals the sum of a station emission and
the coupons of all earlier legs. Indeed a coupon is a difference
of charges, by suffix synchrony. Telescope.
-/

open Repinning Ports Cadence

variable {U : Set 𝓡} {Ω K : Set AsymptoticVector3} {τ : 𝓡}
  {g : AsymptoticVector3 → AsymptoticVector3} {P : AsymptoticVector3 → 𝓡}
  {Z f : Motion} {H : Stream} {w : 𝓡 → 𝓡}

theorem dim_eqOn {b b' : Stream} (e : ∀ t ∈ U, w t ≠ 0 → b t = b' t) :
    EqOn (dim w b) (dim w b') U := by
  intro t ht
  rw [dim, dim]
  by_cases h : w t = 0
  · rw [h, zero_smul, zero_smul]
  rw [e t ht h]

variable [Params]

theorem visible_dim {b : Stream} (h : ∀ t ∈ hours, w t ≠ 0 → Regular (b t)) :
    Visible (dim w b) := by
  apply Visible.of_regular
  intro t ht
  rw [dim]
  by_cases e : w t = 0
  · rw [e, zero_smul]
    exact RegularOn.const _
  exact (RegularOn.const _).smul (h t ht e)

section
variable [NearlyInternal.ColKernelTheory]

theorem LaunchedMotion.visible (h : LaunchedMotion U Ω K τ g P Z H f)
    (s : ∀ t ∈ hours, w t ≠ 0 → t ∈ U) :
    Visible (beam Ω Z w) :=
  visible_dim fun t ht e => (h.euler.velocity_prod (s t ht e)).regular_glow

theorem Journey.visible [Base] {x : Pack} {r : Roll} {G : Placement} {Y : ℕ → Motion}
    {χ : Light} {W ε}
    (ys : Journey r Ω K G P Y x f) (h : r.OK W ε) (l : Lighting r.c χ) :
    Visible (deployed χ Ω Y) :=
  (ys.tour (Nat.zero_le _)).visible fun _ ht e => ⟨ht, l.path h.laws (Nat.zero_le _) e⟩

end

variable [HarmonicTransfer.Return.Baseline] [HarmFrame]

theorem emit_hours {a b : Stream} (h : EqOn a b hours) : emit a = emit b :=
  emit_congr fun _ ht _ _ => congrFun (h ht) _

theorem charge_congr {Ω' : Set AsymptoticVector3} {Z' : Motion}
    (e : ∀ t ∈ hours, w t ≠ 0 → aura Ω Z t = aura Ω' Z' t) :
    charge Ω Z w = charge Ω' Z' w :=
  emit_hours (dim_eqOn e)

variable [Base] [NearlyInternal.ColKernelTheory]
variable {r : Roll} {W ε : ℝ} {G : Placement} {Y : ℕ → Motion} {x : Pack} {χ : Light}

/-- The exact split of deployment cost. -/
theorem Journey.split (h : r.OK W ε) (l : Lighting r.c χ) (ys : Journey r Ω K G P Y x f) :
    Split r.k (emit (deployed χ Ω Y)) (charge Ω (Y r.k) (χ r.k)) (coupon χ Ω Y) := by
  let b i := beam Ω (Y i) (χ i)
  have v i (hi : i ≤ r.k) : Visible (b i) :=
    (ys.tour hi).visible fun _ ht e => ⟨ht, l.path h.laws (h.le_m hi) e⟩
  have step i (hi : i < r.k) :
      coupon χ Ω Y i = emit (b i) - emit (b (i + 1)) := by
    rw [← emit_sub (v _ hi.le) (v _ hi)]
    apply emit_hours
    -- Next lamp sees the same aura by suffix synchrony.
    have eq : EqOn (beam Ω (Y i) (χ (i + 1))) (b (i + 1)) hours :=
      dim_eqOn fun t ht e =>
        (ys.tour hi).aura_eqOn
          (inter_subset_inter_right _ (h.enter le_rfl hi))
          (hours_openRep.inter (LaunchDepth.Track.open_suffixBand r.c _)).isOpen
          (ys.sync _ _ (Nat.le_succ i) hi)
          ⟨ht, subset_thicken (Real.exp_pos _) (l.rise_after i e)⟩
    intro t ht
    rw [Pi.sub_apply, ← eq ht]
    exact sub_smul ..
  change emit (b 0) = emit (b r.k) + extras _ _
  rw [extras_congr step, extras, Finset.sum_range_sub' (fun i => emit (b i)), add_sub_cancel]

end PressureFeedback.SupplementaryPaths

end

end OAI.MathematicalPhysics.NavierStokes
