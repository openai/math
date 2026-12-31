module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Housing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Tuning
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Beam.Lodge
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ShrinkLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.RoundLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Scalary.ScalaryIso
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Crossing to and from a resized lodging

The big Era slot and cache slot are coming from two layouts.
Use literal resize for the Stitch bridge, and allow the actual ferry to
be any enhanced maps representing the same DMaps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

open _root_.CategoryTheory DG LatticeModifications Supply Emission Sweep Stitch Mountain UpperHalfPlane
open scoped Ac

abbrev ferry {X C : Dial} (s : Enh X.C C.C) (b : Enh C.C X.C) : Bridge X C :=
  ⟨DMap.mk s,DMap.mk b⟩

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I : Type} {S : Theme I}
  {x : Years K S} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ}
  {a b : x.Layouts} {F : Face} {m : S.Records} {ν : ∀ i, (x i).bench.S.Move}

local notation "small" => (x.resize a)
local notation "large" => (x.resize b)
local notation "down" => (x.shrink U a b Seal.Mode.direct F m ν)
local notation "up" => (x.enlarge U a b Seal.Mode.direct F m)

lemma home_down [ShrinkLaw] (h : x.Shrinks U a b p s F m ν)
    (w : Beam F) {t v} (hv : v ∈ w.home large U m t) :
    (down).obj v ∈ w.home small U m t := by
  obtain ⟨c,k,⟨i⟩⟩ := hv
  obtain ⟨r⟩ := (h.valid .direct).points.gen
  exact ⟨⟨c.val,h.twirls.grown c.property⟩,k,⟨(down).h.mapIso i ≪≫ Graph.Rep.isoAt r (c,0)⟩⟩

variable [EnlargeLaw] [ShrinkLaw] [RoundLaw] [DayLaw]
  {w : Beam F} {W : Type}

local notation "bigDial" => (w.dial (Years.venue large U Seal.Mode.direct F m))
local notation "cacheDial" => (w.dial (Years.venue small U Seal.Mode.direct F m))

theorem fits_ferry
    (h : x.Shrinks U a b p s F m ν)
    (hw : w.Positive)
    {q : ℍ → Price (bigDial).C.triCat} (hq : q = (bigDial).price)
    {send : Enh (bigDial).C (cacheDial).C} (hs : DMap.mk send = down)
    {back : Enh (cacheDial).C (bigDial).C} (hb : DMap.mk back = up)
    {fee : W → ((bigDial).C.Obj → ℝ)} (charge : ∀ t, IsCharge (C := (bigDial).C.triCat) (fee t)) :
    Bridge.Fits (X := { bigDial with price := q }) (C := cacheDial)
      ⟨fee,w.home large U m⟩
      ⟨fun t v => fee t ((up).obj v), w.home small U m⟩ (ferry send back) := by
  subst q
  unfold ferry
  rw [hs,hb]
  obtain ⟨_,sm⟩ := h.small
  obtain ⟨_,lg⟩ := h.large
  obtain ⟨_,bs⟩ := (sm.lights .direct).staffed.bound
  obtain ⟨_,bl⟩ := (lg.lights .direct).staffed.bound
  let k := h.valid .direct
  constructor
  · intro z
    exact k.points.shows bl bs (hw.slice z) (.self (hw.slice z))
  · intro z
    exact (EnlargeLaw.points h.enlarges .direct).shows bs bl (hw.slice z) (.self (hw.slice z))
  · exact fun _ _ => rfl
  · intro t v
    obtain ⟨i⟩ := k.back v
    exact (charge t).iso i
  · exact (Scalary.id _).of_arrows (DMap.exact _) fun f =>
      (RoundLaw.thereBack h .direct).arrow f
  · exact fun _ _ hv => ⟨_,home_down h w hv,⟨Iso.refl _⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Till
