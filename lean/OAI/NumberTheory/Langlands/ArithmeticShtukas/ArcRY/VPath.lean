module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY.Passage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VTraj.Pace
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs

/-!
# Vertical crossings at a duration
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

namespace ArcRY

open VTraj Nub Cyc Filter
open scoped _root_.Topology

variable {I N : Type} [Fintype N]

def vCross (p : Nat.Primes) (x y : N) (U : UFrame I) (ν : I → Multiplier)
    (a : N) (w : Ix p N I → Widths) : Passage p y U (frame p x U ν) :=
  ⟨after p x U ν, fun j => ⟨
    lag j,
    fun e => cond e (z j) ⟨_, good_base p (lag j a)⟩,
    w j⟩⟩

variable (p : Nat.Primes) (x y : N) (U : UFrame I) (ν c d : I → Multiplier)

/-- Horizontal EP with separated lags versus vertical EP. -/
abbrev longTrip := vCross p x y U ν y (Widths.broad ∘ W c)

/-- Horizontal EP with y tied to x versus vertical EP. -/
abbrev thinTrip := vCross p x y U ν x (fun j => Widths.thin (W c j) (d (root j)).val)

lemma vCross_sprawls (a) (w : Ix p N I → Widths) (eq : ∀ j, (w j).W = W c j) :
    (vCross p x y U ν a w).Sprawls where
  escape := .of_forall fun i => ((pace p x U ν i).sound y).escape
  deep e := .of_forall fun i => by
    have h := ((pace p x U ν i).sound y).high
    cases e
    · exact ⟨h.high,(tendsto_v_base p).comp ((pace p x U ν i).escapes.high a)⟩
    · exact h
  pos j := (W_pos c j).trans_eq (eq j).symm
  wide := .of_forall fun i => (tendsto_W p x U ν c i).congr (fun j => (eq j).symm)

variable [DecidableEq N]

lemma long_valid : (longTrip p x y U ν c).Valid :=
  (vCross_sprawls p x y U ν c _ _ (fun _ => rfl)).broad fun _ => rfl

lemma thin_valid (hd : Tendsto (fun i => (d i).val) U.f (𝓝 0))
    (eq : ∀ i, (d i).val = (ν i).val * (c i).val) :
    (thinTrip p x y U ν c d).Valid := by
  let r := thinTrip p x y U ν c d
  have h : r.Sprawls := vCross_sprawls p x y U ν c _ _ (fun _ => rfl)
  refine ⟨h,?_,Widths.smooth_thin _ (hd.comp r.leg.tendsto)
    (.of_forall fun _ => (d _).2)⟩
  have hpace := Pace.of_branch (after p x U ν) (.of_forall (pace p x U ν))
  filter_upwards [tendsto_atTop.mp h.mines 1,
    tendsto_atTop.mp (r.leg.limits h.wide) 1, hpace.contact] with j hm hw hc
  refine (r.band j).thin (W:=W c j) (Q:=Q ν j) hm hw (d (root j)).2
    ((W_eq c ν j (eq _)).trans (mul_comm ..)) hc.2.symm ?_
  have t : 3 * (r.band j).mine ≤ v (base p (lag j x)) := (r.band j).mine_le_val false
  linarith [hc.1,(r.band j).mine_pos]

end ArcRY

open ArcRY Supply Nub Cyc

namespace ArcRY.Passage

variable {F : Type} [Field F] [NumberField F] (g : Config F)
    {p : Nat.Primes} (l : g.setup.Scope p)
    {s : Stage g.d.N} {y : s.Packet}
    (X : Col → g.clock.Color)
    {I J : Type} {U : UFrame I} {V : UFrame J}
    (r : Passage p y U V)

/-- Identifies horizontal endpoint terrains exactly (no re-tagging). -/
lemma eq_horizontal (j : J) (e : Bool) {k' : s.Packet → ℤ}
    (hz : r.z e j = ⟨_,good_base p (k' y)⟩) (hk : ∀ i, i ≠ y → r.k j i = k' i) :
    (r.isle g l X j).T e = g.plainLag l (k' ∘ s.pack) X := by
  have eq : Function.update (r.k j) y (k' y) = k' := by
    ext i
    by_cases hi : i = y
    · rw [hi,Function.update_self]
    · rw [Function.update_of_ne hi,hk i hi]
  change g.coast l y (r.k j) (r.z e j) X = _
  unfold Config.coast
  rw [hz,g.bay_base,eq]
  rfl

end ArcRY.Passage

end OAI.NumberTheory.Langlands.ArithmeticShtukas
