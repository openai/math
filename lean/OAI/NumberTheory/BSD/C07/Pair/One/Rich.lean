module

public import OAI.NumberTheory.BSD.C07.Pair.One.Input
public import OAI.NumberTheory.BSD.C07.Pair.BoxLaw

/-!
# Horizontally enriched pairs

Global (box with frequency slot) analogue of `DiagSystem`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07

open HeckeWeil.AR

section

variable {G : Type*} {L : Type*} [RankLat L] {L' : Type*} [RankLat L']

def withAge (slot : Box → L) (I : Band) (t : ℝ) : L :=
  if h : 0 < t then slot ⟨I, t, h⟩ else ⊥

namespace Coupling

/-- Diagonal with depths tested using only whole-band age prefixes. -/
def plainDiag (slot : Box → L) (p : Coupling L G) (I : Band) (cap T : ℝ) : L :=
  ⨆ (g : G) (t : ℝ) (_ : 0 ≤ t) (_ : t ≤ cap)
    (b : ℝ) (_ : 0 ≤ b) (c : ℝ) (_ : 0 ≤ c) (_ : t + b + c / I.lower ≤ T),
    withAge slot I t ⊓ p.rect g b c

def GlobalUpper (B : Box) (slot : Box → L) (p : Coupling L G) : Prop :=
  ∀ (I : Band), I ≤ B.band → ∀ (u cap T : ℝ), 0 ≤ u → u ≤ cap → cap ≤ B.h →
    T - u ≤ p.v.width →
    gap (p.plainDiag slot I cap T) (withAge slot I u) ≤
      len (withAge slot I B.h) * (p.v.width * I.upper + p.h.width) /
        (B.h * p.v.width * p.h.width) *
        ((max (T - u) 0 ^ 2 - max (T - cap) 0 ^ 2) / 2)

structure GlobalFits (B : Box) (slot : Box → L) (p : Coupling L G) : Prop where
  law : BoxLaw B slot
  vh : p.v.Comm p.h
  stable {b} (hb : b ≤ B) : p.Stable (slot b)

structure ShortensBox (B : Box) (slot : Box → L) (p : Coupling L G)
    (slot' : Box → L') (p' : Coupling L' G)
    (g : G) (d : ℝ) (f : L → L') : Prop extends p.Shortens p' g d f where
  map_slot {b} (hb : b ≤ B) : f (slot b) = slot' b

structure AppendsTrialBox (B : Box) (slot : Box → L) (p : Coupling L G)
    (slot' : Box → L') (q : Coupling L' G) (Y : Panel L' G)
    (w : ℝ) (f : L → L') : Prop extends p.Appends ⟨q.v, Y⟩ w f where
  width : q.h.width = w
  map_slot {b} (hb : b ≤ B) : f (slot b) = slot' b
  vy : q.v.Comm Y
  xy : q.h.Comm Y
  stable {b} (hb : b ≤ B) : Y.Stable (slot' b)
  direct (I : Band) (hI : I ≤ B.band)
    (u t : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ B.h) :
    DirectAt ⟨q.h, Y⟩ (withAge slot' I u) (withAge slot' I t)

end Coupling

end

universe u

structure PairSystem (G : Type*) (B : Box) where
  valid {L : Type u} [RankLat L] (slot : Box → L) (p : Coupling L G) : Prop
  fits {L} [RankLat L] {slot : Box → L} {p : Coupling L G} (h : valid slot p) :
    p.GlobalFits B slot
  upper {L} [RankLat L] {slot : Box → L} {p : Coupling L G} (h : valid slot p) :
    p.GlobalUpper B slot
  widen {L} [RankLat L] {slot : Box → L} {p : Coupling L G} (h : valid slot p)
    (d : ℚ) (hd : 0 < d) :
    ∃ (L' : Type u) (_ : RankLat L') (slot' : Box → L') (q : Coupling L' G),
      valid slot' q ∧ ∀ g, ∃ f, q.ShortensBox B slot' slot p g d f
  narrow {L} [RankLat L] {slot : Box → L} {p : Coupling L G} (h : valid slot p)
    (d : ℚ) (hd : 0 < d) (hd' : (d : ℝ) < p.h.width) :
    ∃ (L' : Type u) (_ : RankLat L') (slot' : Box → L') (q : Coupling L' G),
      valid slot' q ∧ ∀ g, ∃ f, p.ShortensBox B slot slot' q g d f
  trial {L} [RankLat L] {slot : Box → L} {p : Coupling L G} (h : valid slot p)
    (w : ℚ) (hw : 0 < w) :
    ∃ (L' : Type u) (_ : RankLat L') (slot' : Box → L') (q : Coupling L' G), ∃ Y f,
      valid slot' q ∧ p.AppendsTrialBox B slot slot' q Y w f

variable {G : Type*} {L : Type*} [RankLat L]

/-- A paired panel that can be placed in the global width-change and
horizontal-testing system. Unlike in a frequency fibre, the vertical
width is still in slot, not physical, units. -/
def PairRich (B : Box) (slot : Box → L) (p : Coupling L G) : Prop :=
  ∃ S : PairSystem G B, S.valid slot p

variable {B : Box} {slot : Box → L} {p : Coupling L G}

theorem PairRich.fits (h : PairRich B slot p) : p.GlobalFits B slot :=
  let ⟨S, h⟩ := h; S.fits h

theorem PairRich.upper (h : PairRich B slot p) : p.GlobalUpper B slot :=
  let ⟨S, h⟩ := h; S.upper h

end OAI.NumberTheory.BSD.C07
