module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Mixer
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Mic
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Rider
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.TestAct.TestWarp

/-!
# Atlas from a fit venue

Assume our venue has the testability and other properties in Fit. Then
on our edge channel (any fee), we can install an atlas for the two
extended light actions by partitioning into aligned clips; any test
there supplies the spot data via Mic. This will be used:
* on a full edge at fee 0, no further requirements, to give damping
* on a dotted edge at fee 0, requiring clean alignment at cells
* on a paid channel, requiring the panel is lit and transfer formulas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab

open Studio CMP Local BKF
open scoped LiftChain

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R] {U : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Channel

structure Cast (B : BandSet U p ι) (b : Board) (e : Edge B.J)
    (w : Win) (a : ℝ) : Prop where
  rider : Rider p b
  fit : (B.view e w).Fit (b.start e) (b.stop e) a

namespace Cast

open Pan

variable {B : BandSet U p ι} {b : Board} {e : Edge B.J} {w : Win}
  {a : ℝ} (k : Cast B b e w a)

abbrev pair := k.fit.toPairGood
abbrev y := listen _ k.pair

variable (d : Paint K)

abbrev mesh := stereo B.g (k.y d)
abbrev leftAmp := let _ := k; amp B.g (row (B.view e w) d).sees
abbrev rightAmp := amp B.g (k.y d)

lemma shineX_eq :
    shineX (k.mesh d) = (elec p _).comp (k.leftAmp d) :=
  current_elec _

lemma shineY_eq :
    shineY (k.mesh d) = (elec p _).comp (k.rightAmp d) :=
  current_elec _

lemma zeroBeam (I J : Gap p) (h : ∀ i, ¬Could (b.start e) (b.stop e) I J i) :
    beam (k.mesh d) I J = 0 := by
  have z : k.leftAmp d I.zone.ind * k.rightAmp d J.zone.ind = 0 :=
    LiftChain.hom_ext _ fun n => k.fit.gap n d I J h
  rw [beam, shineX_eq, shineY_eq, RingHom.comp_apply,
    RingHom.comp_apply _ (k.rightAmp d), ← map_mul, z, map_zero]

variable (c : Clip p) (t : TestAct (B.view e w) a c.x.gap c.y.gap c.i)

abbrev over (n) := k.fit.overCap n d

abbrev playTest := t.warpCap (k.over d)

lemma test_pass :
    t.toTrial.Pass c.x.gap c.y.gap c.i (k.leftAmp d) (k.rightAmp d) (k.playTest d c t) := by
  have p n := t.capPass (k.over d n)
  exact {
    uv a b := LiftChain.hom_ext _ fun n => (p n).uv a b
    left a b := LiftChain.hom_ext _ fun n => (p n).left a b
    right a b := LiftChain.hom_ext _ fun n => (p n).right a b
    one := LiftChain.hom_ext _ fun n => (p n).one
    x a := LiftChain.hom_ext _ fun n => (p n).x a
    y a := LiftChain.hom_ext _ fun n => (p n).y a
  }

abbrev pick : Mic (k.mesh d) a c where
  q := t.toTrial
  act := (elec p _).toNonUnitalRingHom.comp (k.playTest d c t)
  pass := by rw [shineX_eq, shineY_eq]; exact (k.test_pass d c t).map _

variable (cuts : Finset ℝ)

abbrev Good (b : Board) (e : Edge B.J) :=
  Clip.Good (b.start e) (b.stop e) (b.center e) cuts (p := p)

lemma assemble (P : Spot p (row (B.view e w) d).signal → Prop)
    (h : ∀ c, Good cuts b e c → ∀ t, P (k.pick d c t).spot) :
    ∃ A : Atlas (k.mesh d), ∀ i, P (A.atSpot i) := by
  refine Clip.assemble _ P cuts (k.rider.lo e) (k.rider.hi e) (k.rider.short e)
    (k.zeroBeam d) (fun c ok => ?_)
  obtain ⟨t⟩ := k.fit.testable _ _ _ ok.aligned
  exact ⟨_, (k.pick d c t).ok, h c ok t, (k.pick d c t).proj⟩

lemma atlas : Nonempty (Atlas (k.mesh d)) :=
  (k.assemble d ∅ (fun _ => True) (by simp)).nonempty

lemma lit
    (g : Good (Mic.fullCuts b) b e c)
    (hj : B.J.card = 4) (le : p * a ≤ b.C) :
    (k.pick d c t).spot.Lit (panel p b) :=
  (k.pick d c t).lit e k.rider.placed k.rider.toReady hj k.rider.reach g k.fit.pos.le le

lemma dots (he : e.step = 1) (le : p * a ≤ b.a) {i} (hi : 2*b.m ≤ i) :
    ∃ A : Atlas (k.mesh d), ∀ j, (A.atSpot j).Previous k.rider.walk i := by
  have lag : b.center e = b.L := by simp [Board.center, he]
  refine k.assemble d (Mic.dotCuts b i) (fun s => s.Previous _ i) (fun c g t => ?_)
  apply Mic.previous _ k.rider.placed k.rider.toReady (l := b.start e) (u := b.stop e)
    hi _ k.fit.pos.le le
  rwa [← lag]

end Cast

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
