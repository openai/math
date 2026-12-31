module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Bow
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Tie
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Seated
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Strong
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed.Brewery
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.Deckhouse
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat.Crew.RaiseLace

/-!
# Café to theater

Café bounds give theater baselines and plays. Decoder rules of
Seated give pitch, steep and pluck on singleton Tate bands; raised
pullback gives clip pull.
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

open ENV Gazette

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

variable {s : Theater K p}
  {I : Type} [Fintype I] [DecidableEq I] {S : Shader p I}
  {x y z : ℕ}

/-- Stage conditions for the Archive supply construction. -/
structure Theater.Open (s : Theater K p) : Prop where
  primed : s.A.Primed
  chord (U) : (s.A.F U).Chord
  strong : Armor.Strong s.A
  pin : (rat p).toPlace ∈ s.D
  arch : archPin ∈ s.D

namespace Theater.Open
variable (ok : s.Open)
include ok

private theorem house : House s.g.W p s.bed :=
  ok.primed.house p ok.chord

theorem base : s.Base where
  pin := ok.pin
  arch := ok.arch
  pos := ok.primed.pos
  climate I _ U := Climate.of_repair (ok.house.pow I).toRepair ok.primed.pos U
  loaf := loaf_primed ok.primed _

variable {b : Band s S} {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}

theorem plays (crew : b.coat.Crew ρ s.D) : b.Plays ρ where
  toBase := ok.base
  crew := crew
  repair x a c := ⟨_, (crew.house ok.house x a c).toRepair⟩
  chord x a c := (crew.house ok.house x a c).chord

variable {k : ℕ} {χ : AbsGal ℚ →* Matrix Unit Unit ℤ_[p]} {t : s.g.Medium MonoT}

theorem drum {a : Up s k} (crew : a.coat.Crew χ s.D)
    (sd : Armor.Sound χ s.D) (vt : s.g.Tarnish χ (s.g.small t)) :
    Drum a χ t where
  toPlays := ok.plays crew
  tarnish := vt
  sound := sd
  clips m := ok.strong.clips_digit p m
  spark _ := ok.strong.spark _

theorem pull {b : Down s k} (crew : b.coat.Crew χ s.D)
    {L} (hp : Balcony x z L) (r) (hr : 0 < r) (d e m) :
    ((b.clip x r).restore L d e m).Pull := by
  obtain ⟨_,tr,_⟩ := hp.tree
  have silent (v) := ((crew.house ok.house x 0 v).silent tr m).radReg p x
  apply pull_clip (ok.plays crew)
  exact crew.raise_lace x ⟨fun _ => le_rfl,fun _ => hr.le⟩ m (silent _) (silent _) _

end Theater.Open

theorem mono_glide {A : Type*} [CommRing A] {R : Type} [Ring R] {X : DC R}
    (φ : A →+* DC.End X) (M : Matrix Unit Unit A) (v : Unit → X) :
    glide φ M v () = (φ (M () ())).f (v ()) := by
  simp [glide,DC.matVec]

variable {L : Shader p Unit} {k : ℕ}
  {χ : AbsGal ℚ →* Matrix Unit Unit ℤ_[p]} {g : s.Light}

theorem Band.steep {b : Band s L} (h : b.coat.Seated χ s.D g) :
    b.Steep g := by
  intro y m x j hy d hr
  refine ⟨L.steep χ 0 m () (),.inr (fun u => Subtype.ext ?_)⟩
  have e := congrFun (h.light_cap y m hy d u.val) ()
  rw [mono_glide] at e
  exact e.symm

theorem Band.pitch {b : Band s L} (h : b.coat.Seated χ s.D g)
    {y m j} (hy : Guard s y m x j)
    {a c a' c'} (st : L.Step a c a' c') {t} (scale : L.rise a c a' c' = t • 1)
    (d) (hr : Reachable s y m x j d) (u) :
    b.lens y a' c' m hy d (b.step y a c a' c' m x j d u) =
      actor g y hr t (b.lens y a c m hy d u) := by
  have e := congrFun (h.raise_cap y st m hy d u.val) ()
  rw [mono_glide,scale,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at e
  exact Subtype.ext e

theorem Up.pitch {b : Up s k} (h : b.coat.Seated χ s.D g) : b.Pitch g :=
  fun _ _ hr _ _ _ hy =>
    Band.pitch h hy ⟨fun _ => hr.le,fun _ => le_rfl⟩ (Shader.rise_plus ..)

theorem Down.pitch {b : Down s k} (h : b.coat.Seated χ s.D g) : b.Pitch g :=
  fun y _ hr m j d => Band.pitch h (Fabric.capGuard_one _ _ _)
    ⟨fun _ => le_rfl,fun _ => hr.le⟩ (Shader.rise_minus ..) d (here s y m j d)

theorem Up.pluck {b : Up s k} (h : b.coat.Seated χ s.D g) : b.Pluck g := by
  intro x z H v r l h' c f price m j i hz d e pay t u w _ _ _ start
  have hx : Band.Guard s x m x j := Fabric.capGuard_one _ _ _
  have cap := h.commute price pay m i (.inr rfl) hz hx (.inr rfl) hx t
    (z := w.val) (z' := u.val) (funext fun | () => congrArg Subtype.val start)
  exact Subtype.ext (congrFun cap ())

variable {τ : AbsGal ℚ →* Matrix Unit Unit ℤ_[p]}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {t : s.g.Medium MonoT}

theorem Theater.Open.encore [ForestTheorem] (ok : s.Open)
    {b : Band s S} {a : Up s k} {d : Down s k} {u : Rib d.staff b.staff}
    (hk : 0 < k) (gl : Aglow s.A g)
    (hb : b.coat.Crew ρ s.D) (ha : a.coat.Seated χ s.D g)
    (hd : d.coat.Seated τ s.D g) (sd : Armor.Sound χ s.D)
    (inj : u.Injected d.coat b.coat)
    (vt : s.g.Tarnish χ (s.g.small t)) :
    b.Encore ρ t := by
  apply (ok.plays hb).encore inj
  intro x z j hp r hr
  have plays := ok.plays hd.toCrew
  have drum := ok.drum ha.toCrew sd vt
  exact erased drum plays hk gl hp
    ((Down.pitch hd).restore plays (Band.steep hd) x j)
    (drum.strike (Up.pitch ha) (Up.pluck ha) ok.house.chord (Band.steep ha) hp.1 j)
    (ok.pull hd.toCrew hp) hr

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
