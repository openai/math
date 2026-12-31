module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Altimeter
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Crew
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools.SpoolsWarp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Loaf
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.View

/-!
# The band: modifications at all cutoffs with common shader

We will have three separate bands (the representation, the
positive Tate power, the negative). This file sets up common
assumptions for climate, and tracks how the various movements
sound to peek.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc


open ENV

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

variable (K) in
structure Theater (p : ℕ) where
  A : Stage K
  D : Finset (Place ℚ)
  T : Zoom A.E

variable (s : Theater K p)

abbrev Theater.g : Gazette K s.A.E p := ⟨s.A.spools.warp p,s.D⟩

abbrev Theater.bed := s.A.P.bed s.A.b

structure Theater.Base : Prop where
  pin : (rat p).toPlace ∈ s.D
  arch : archPin ∈ s.D
  pos (x) : 0 < s.A.b x
  climate (I : Type) [Fintype I] (U) : Climate p (s.g.box I) U
  loaf : Loaf (s.g.W.F 1)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- One family of modifications. -/
structure Band (S : Shader p I) where
  staff : ENV.Staff s.g.W I
  coat : Coat S staff

variable {s} {S : Shader p I}
namespace Band

variable (b : Band s S)

structure Plays (ρ : AbsGal ℚ →* Matrix I I ℤ_[p]) : Prop extends s.Base where
  crew : b.coat.Crew ρ s.D
  repair (x a c) : ∃ r, (b.staff.patch x a c).Repair p (s.bed.bump x r)
  chord (x a c m) : ((b.staff.patch x a c).F m).Chord

abbrev hall (x) (a c : ℝ) : s.g.Room I x where
  Y := b.staff.patch x a c
  rent := b.coat.cost a c
  probe := b.coat.probe x a c

abbrev rise (x a c) := (b.staff.raise x 0 0 a c).putR (b.staff.light x)

abbrev fall (x a c) := (b.staff.bare x).putR (b.staff.raise x a c 0 0)

theorem look_empty (x a c m) :
    (b.hall x a c).look m ∅ = (b.coat.peek x a c m).whisper hush := by
  unfold Hall.look Hall.peek
  rw [Probe.peekAt_empty]

namespace Plays

variable {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {b} (h : b.Plays ρ)
include h

theorem lit (x a c) : (b.hall x a c).Lit where
  good := (h.crew.ok x a c).good
  rent := by
    let C := b.coat.c * S.radius a c
    exact ⟨max C 0,fun m => mul_le_mul (le_max_left C 0)
      (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg m) (le_max_right ..)⟩
  climate _ hx := Climate.of_patch (h.repair x a c).choose_spec h.pos hx

theorem rent (x) {a c r} (hr : 0 ≤ r) (ha : a ≤ r) (hc : c ≤ r) :
    (b.hall x a c).rent 1 ≤ b.coat.c * r := by
  change S.cost _ _ _ _ ≤ _
  rw [Shader.cost,Nat.cast_one,mul_one]
  exact mul_le_mul_of_nonneg_left (radius_le S hr ha hc) h.crew.pos.le

theorem look_raise (x) {a c a' c'} (u : S.Step a c a' c') (m) :
    ((b.hall x a' c').look m ∅).comp
      (((b.staff.raise x a c a' c').op m).whisper hush) = (b.hall x a c).look m ∅ := by
  rw [look_empty,look_empty,← hush_putR]
  exact (h.crew.raise x u m).hush rfl


theorem raise_view (x) {a c a' c'} (u : S.Step a c a' c') (m) :
    View (b.hall x a c) (b.hall x a' c') ((b.staff.raise x a c a' c').op m)
      (Ghost.id hush _ _) := by
  unfold View
  rw [Ghost.id_comp]
  exact h.look_raise x u m

theorem rise_view (x) {a c} (u : S.Step 0 0 a c) :
    (b.hall x a c).Raise (b.rise x a c) := by
  intro m
  apply (h.lit x a c).through
  unfold rise
  rw [Warp.CoOp.putR_op,hush_putR,← Ghost.assoc,h.look_raise x u m,
    (h.lit ..).look_hid,look_empty,← hush_putR,← Ghost.whisper_id]
  exact (h.crew.light x m).hush rfl

theorem fall_view (x) {a c} (u : S.Step a c 0 0) :
    (b.hall x a c).Drop (b.fall x a c) := by
  intro m
  unfold fall
  rw [Warp.CoOp.putR_op,hush_putR, (h.crew.bare x m).hush rfl,←look_empty,h.look_raise x u m]

theorem move_view {x y e ax cx ay cy l k bound fee}
    (hp : b.coat.Price s.D x y e ax cx ay cy l k bound fee)
    {m} {d : Paint K} (nn : 0 ≤ d) (unary : d.2 = 0)
    {V : Matrix I I ((s.g.W.F m).Op (s.g.W.F m) {seam x y e} d)}
    (hv : Armor.Tinted m ρ V) :
    View (b.hall y ay cy) (b.hall x ax cx)
      ((b.staff.move x y e ax cx ay cy fee).op m)
      ((((s.g.W.F m).powSpokes I).block ((s.g.W.F m).powSpokes I) V).whisper hush) :=
  View.of_match (h.crew.move hp nn hv) (hp.oars.snd.trans unary.symm)

end Plays
end Band

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
