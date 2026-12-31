module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.BeamStamp
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.BeamFilm
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

/-!
# Pieces into raw data

The phase and wave solvers construct pieces of a solution on each
sleeve. The pieces can be built independently, without yet handling
echoes. Here we assemble pieces with the required channel twist into
admissible data.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.EAlg SmoothBranching.EAlg
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

set_option genInjectivity false
set_option genSizeOf false

variable {θ : Turf}

/-! ## Phase -/

structure PhaseBit (B : Board θ) (pin : Bool) (β : Budget) (z : Hy ℂ)
    (i : Fin B.count) (s : Half) (v : Hy Scalar) (f : Hy (Label → ℝ)) : Prop where
  limit : Stamp β univ 1 f
  sleeve : Stamp β (B.sleeve i s 12) (B.rayFee z B.beamGain)
    (fun y => v y - f (Label.unpack y))
  trim : Ev (∀ l, 11 ≤ B.fleet.size l → f l = 0)
  support : Ev (∀ y ∈ B.sleeve i s 12, 11 ≤ B.fleet.size (Label.unpack y) → v y = 0)
  pinned : Ev (s = .out ∨ pin = true ∨ ‖z‖ ≠ 1 → f = 0)

def weavePhase (B : Board θ) (z : ℂ) (v : Duo (B.Pieces ℝ))
    (f : Duo (Fin B.count → Half → Label → ℝ)) : Duo (PhRaw B.count) :=
  fun j => (B.stitch z v j, fun i => f j i .back)

lemma Globe.weavePhase_ok {B : Board θ} (G : B.Globe)
    {pin : Bool} {β : Budget} {z : Hy ℂ} (hz : Ev (z ≠ 0))
    {v : Hy (Duo (B.Pieces ℝ))} {f : Hy (Duo (Fin B.count → Half → Label → ℝ))}
    (h : ∀ j i s, B.PhaseBit pin β z i s (v j i s) (f j i s)) :
    (B.phaseRaw pin z).Ok β 1 (B.weavePhase z v f) := by
  refine phase_ok.mpr
    ⟨fun j => ⟨?_, fun i => (h j i _).limit, ?_⟩, hz.mono fun hz => G.stitch_repeats _ _ hz⟩
  · have hs : Ev (∀ j i s, ∀ y ∈ B.sleeve i s 12,
          11 ≤ B.fleet.size (Label.unpack y) → v j i s y = 0) := by
      exact eventually_all.mpr fun j => eventually_all.mpr fun i =>
        eventually_all.mpr fun s => (h j i s).support
    filter_upwards [hs, eventually_all.mpr (fun i => (h j i .back).trim),
      eventually_all.mpr (fun i => (h j i .back).pinned)] with _ hs ht hp
    exact ⟨fun _ hn => G.stitch_support z v (fun hy hle j => hs j _ _ _ hy hle) hn j, ht,
      fun hf => funext fun i => hp i (.inr hf)⟩
  · intro i s
    refine (h j i s).sleeve.congr G.isOpen_sleeve ?_
    filter_upwards [(h j i s).pinned] with _ hf
    intro y hy
    cases s with
    | back => simp [phaseTail, weavePhase, G.stitch_map _ _ hy]
    | out => simp [phaseTail, weavePhase, G.stitch_map _ _ hy, hf (.inl rfl)]

/-! ## Amplitude -/

structure AmpBit (B : Board θ) (k n : ℕ) (β : Budget) (z : Hy ℂ)
    (i : Fin B.count) (s : Half) (v : Hy Carrier) : Prop where
  sleeve : Stamp β (padded (B.sleeve i s 12)) (B.rayFeeA z B.beamRemainder) v
  support (c : ℝ) : 0 < c → Ev (∀ y ∈ B.sleeve i s 12,
    c ≤ B.fleet.size (Label.unpack y) → ∀ t, v (y, t) = 0)
  musical : Ev (∀ y ∈ B.sleeve i s 12, Musical k n (fun t => v (y, t)))

structure SignalBit (B : Board θ) (silent : Bool) (k n : ℕ) (β : Budget) (z : Hy ℂ)
    (f : Hy (Label × ℝ → V 2)) : Prop where
  stamp : Stamp β univ 1 f
  support (c : ℝ) : 0 < c → Ev (∀ l, c ≤ B.fleet.size l → ∀ t, f (l, t) = 0)
  mute : Ev (silent = true ∨ z ≠ 1 → f = 0)
  musical : Ev (∀ l, Musical k n (fun t => f (l, t)))

variable {B : Board θ} {k n : ℕ} {silent : Bool} {β : Budget} {z : Hy ℂ}

lemma AmpBit.mono {i s v} (h : B.AmpBit k n β z i s v) {d} (hd : k ≤ d) :
    B.AmpBit d n β z i s v :=
  ⟨h.sleeve, h.support, h.musical.mono fun h _ hy => (h _ hy).mono hd⟩

lemma SignalBit.zero : B.SignalBit silent k n β z 0 :=
  ⟨.zero, fun _ _ => .of_forall fun _ _ _ => rfl, .of_forall fun _ => rfl,
    .of_forall fun _ => .zero⟩

abbrev Swatches (B : Board θ) := Fin B.count → Half → Carrier

def spread (B : Board θ) (v : Duo B.Swatches) : Duo (B.Pieces (ℝ → Ten ℝ)) :=
  fun j i s y t => v j i s (y, t)

def weave (B : Board θ) (z : ℂ) (v : Duo B.Swatches) : Duo Carrier :=
  fun j w => B.stitch z (B.spread v) j w.1 w.2

lemma Globe.weave_map (G : B.Globe) (z : ℂ) (v : Duo B.Swatches)
    {i s y} (hy : y ∈ B.sleeve i s 12) (j t) :
    B.weave z v j (B.fleet.map i y, t) = v j i s (y, t) :=
  congrFun (G.stitch_map z (B.spread v) hy j) t

lemma Globe.weave_repeats (G : B.Globe) {z : ℂ} (hz : z ≠ 0) (v : Duo B.Swatches) :
    Repeats z (tx B.P 0, 0) (padded B.E) (B.weave z v) := by
  rintro ⟨x, t⟩ hx j
  rw [Prod.mk_add_mk, add_zero]
  exact congrFun (G.stitch_repeats z (B.spread v) hz x hx j) t

structure SongRange (k n : ℕ) {c : ℕ} (a : AmpRaw c) : Prop where
  field (x) : Musical k n (fun t => a.1 (x, t))
  signal (i l) : Musical k n (fun t => a.2 i (l, t))

lemma SongRange.tuned {c} {a : AmpRaw c} (h : SongRange k n a) : AmpTuned k a :=
  ⟨fun x => (h.field x).trig, fun i l => (h.signal i l).trig⟩

lemma SongRange.mirror {c} {a : AmpRaw c} (h : SongRange k n a) :
    AmpMirror a ((-1 : ℝ) ^ n • a) :=
  ⟨fun x => (h.field x).parity, fun i l => (h.signal i l).parity⟩

private lemma to_chime {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (h : Musical k n f) : Chime f :=
  ⟨h.trig.periodic, h.trig.continuous, h.mean⟩

private lemma stable : Screen.Stable (Musical (E := Ten ℝ) k n) :=
  ⟨.zero, fun h g => h.add g, fun c _ h => h.const_smul c⟩

private lemma ev3 {X Y Z : Type} [Finite X] [Finite Y] [Finite Z]
    {p : Hy (X → Y → Z → Prop)} (h : ∀ x y z, Ev (p x y z)) :
    Ev (∀ x y z, p x y z) :=
  eventually_all.mpr fun x => eventually_all.mpr fun y => eventually_all.mpr (h x y)

lemma Globe.weave_ok (G : B.Globe) (hz : Ev (z ≠ 0))
    {v : Hy (Duo B.Swatches)} {f : Hy (Duo B.Signal)}
    (hv : ∀ j i s, B.AmpBit k n β z i s (v j i s))
    (hf : ∀ j i, B.SignalBit silent k n β z (f j i)) :
    (B.ampRaw silent z).Ok β 1 (fun j => (B.weave z v j, f j)) ∧
      ∀ j, Ev (SongRange k n (B.weave z v j, f j)) := by
  have hr (j) : Ev (SongRange k n (B.weave z v j, f j)) := by
    filter_upwards [ev3 (fun j i s => (hv j i s).musical),
      eventually_all.mpr fun i => (hf j i).musical] with _ h h'
    exact ⟨G.stitch_preserves z (B.spread v) stable (fun hy j => h j _ _ _ hy) j, h'⟩
  have hd (j) (c : ℝ) (hc : 0 < c) : Ev (B.Duty c (B.weave z v j, f j)) := by
    filter_upwards [ev3 (fun j i s => (hv j i s).support c hc),
      eventually_all.mpr fun i => (hf j i).support c hc] with _ h h'
    exact ⟨fun _ hn t => congrFun (G.stitch_support z (B.spread v)
      (fun hy hle j => funext (h j _ _ _ hy hle)) hn j) t, h'⟩
  refine ⟨amp_ok.mpr ⟨?_, hz.mono (fun hz => G.weave_repeats hz v), hd⟩, hr⟩
  intro j
  refine ⟨?_, fun i => (hf j i).stamp, ?_⟩
  · filter_upwards [hr j, hd j 1 one_pos, eventually_all.mpr fun i => (hf j i).mute]
      with _ h hd hm
    exact ⟨hd, fun ht => funext fun i => hm i ht, fun x => to_chime (h.field x),
      fun i l => to_chime (h.signal i l)⟩
  · intro i s
    exact (hv j i s).sleeve.congr (G.isOpen_sleeve.preimage continuous_fst)
      (.of_forall fun hx => G.weave_map z v hx j _)

lemma ampBit_bound {v : Hy (Duo B.Swatches)}
    (h : ∀ j i s, ∃ k, B.AmpBit k n β z i s (v j i s)) :
    ∃ k, ∀ j i s, B.AmpBit k n β z i s (v j i s) := by
  choose m hm using h
  let w (p : Bool × Fin B.count × Half) := m p.1 p.2.1 p.2.2
  obtain ⟨k, hk⟩ := (finite_range w).bddAbove
  exact ⟨k, fun j i s => (hm j i s).mono (hk ⟨(j,i,s), rfl⟩)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
