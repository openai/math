module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Curve
public import Mathlib.Basic.NNReal.Basic

/-! Depth recipes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open scoped NNReal
open CMP

abbrev arch : VPlace := .infinite default

structure Route where
  J : Finset ℕ
  S : Finset VPlace
  b : Board
  D : ℝ≥0

def blanket (S : Finset VPlace) (t : ℝ) : Holes :=
  ∑ v ∈ S, Finsupp.single v t

namespace Route
variable (R : Route)

def cold : Holes := blanket R.S R.D
def day : Holes := R.cold - Finsupp.single arch (R.D : ℝ)
def hot (h : ℝ≥0) : Holes := R.day - Finsupp.single arch (h : ℝ)
def stake (w : VPlace) (h : ℝ≥0) : Holes := R.cold - Finsupp.single w (h : ℝ)
def sunStake (w : VPlace) (h : ℝ≥0) : Holes := R.day - Finsupp.single w (h : ℝ)
def wide (w : VPlace) (h : ℝ≥0) : Holes := R.hot h - Finsupp.single w (h : ℝ)

end Route

section
variable (S : Finset VPlace) (t : ℝ)

lemma blanket_apply [DecidableEq VPlace] (v : VPlace) :
    blanket S t v = if v ∈ S then t else 0 := by
  simp only [blanket,Finsupp.finsetSum_apply,Finsupp.single_apply]
  simp

lemma blanket_eq {v} (hv : v ∈ S) : blanket S t v = t := by
  classical
  simp [blanket_apply,hv]

lemma blanket_here : Here S (blanket S t) := by
  classical
  intro v hv
  simp [blanket_apply,hv]

lemma blanket_mono : Monotone (blanket S) := by
  classical
  intro t s h v
  rw [blanket_apply,blanket_apply]
  split <;> [exact h;rfl]

@[simp]
lemma charge_blanket : charge (blanket S t) = S.card * t := by
  simp [blanket]

end

namespace Route
variable (R : Route) {w : VPlace} {h : ℝ≥0}

lemma day_le_cold : R.day ≤ R.cold :=
  sub_le_self _ (Finsupp.single_nonneg.mpr R.D.coe_nonneg)

lemma hot_le_day : R.hot h ≤ R.day :=
  sub_le_self _ (Finsupp.single_nonneg.mpr h.coe_nonneg)

lemma hot_le_cold : R.hot h ≤ R.cold := R.hot_le_day.trans R.day_le_cold

lemma stake_le_cold : R.stake w h ≤ R.cold :=
  sub_le_self _ (Finsupp.single_nonneg.mpr h.coe_nonneg)

lemma sunStake_le_day : R.sunStake w h ≤ R.day :=
  sub_le_self _ (Finsupp.single_nonneg.mpr h.coe_nonneg)

lemma sunStake_le_stake : R.sunStake w h ≤ R.stake w h :=
  sub_le_sub R.day_le_cold le_rfl


lemma wide_le_hot : R.wide w h ≤ R.hot h :=
  sub_le_self _ (Finsupp.single_nonneg.mpr h.coe_nonneg)

lemma wide_le_sunStake : R.wide w h ≤ R.sunStake w h :=
  sub_le_sub R.hot_le_day le_rfl

lemma wide_le_stake : R.wide w h ≤ R.stake w h :=
  R.wide_le_sunStake.trans R.sunStake_le_stake

lemma hot_anti : Antitone R.hot := fun _ _ u =>
  sub_le_sub le_rfl (Finsupp.single_le_single.mpr (NNReal.coe_le_coe.mpr u))

lemma stake_anti : Antitone (R.stake w) := fun _ _ u =>
  sub_le_sub le_rfl (Finsupp.single_le_single.mpr (NNReal.coe_le_coe.mpr u))

lemma sunStake_anti : Antitone (R.sunStake w) := fun _ _ u =>
  sub_le_sub le_rfl (Finsupp.single_le_single.mpr (NNReal.coe_le_coe.mpr u))

lemma wide_anti : Antitone (R.wide w) := fun _ _ u =>
  sub_le_sub (R.hot_anti u) (Finsupp.single_le_single.mpr (NNReal.coe_le_coe.mpr u))

lemma cold_here : Here R.S R.cold := blanket_here _ _

lemma cold_eq {v} (hv : v ∈ R.S) : R.cold v = R.D := blanket_eq _ _ hv


lemma here_cut {S d} (hd : Here S d) (hw : w ∈ S) (t : ℝ) :
    Here S (d - Finsupp.single w t) := by
  intro v hv
  have : w ≠ v := fun h => hv (h ▸ hw)
  classical
  simp [hd v hv,this]

variable (A : arch ∈ R.S) (W : w ∈ R.S)

include A in lemma day_here : Here R.S R.day := here_cut R.cold_here A _
include A in lemma hot_here : Here R.S (R.hot h) := here_cut (R.day_here A) A _
include W in lemma stake_here : Here R.S (R.stake w h) := here_cut R.cold_here W _
include A W in lemma sunStake_here : Here R.S (R.sunStake w h) := here_cut (R.day_here A) W _
include A W in lemma wide_here : Here R.S (R.wide w h) := here_cut (R.hot_here A) W _

include A in lemma day_arch : R.day arch = 0 := by
  simp [day,R.cold_eq A]
include A in lemma hot_arch : R.hot h arch = -(h : ℝ) := by
  simp [hot,R.day_arch A]
lemma day_ne {v} (hv : v ≠ arch) : R.day v = R.cold v := by
  classical
  simp [day,hv.symm]
lemma hot_ne {v} (hv : v ≠ arch) : R.hot h v = R.cold v := by
  classical
  simp [hot,R.day_ne hv,hv.symm]

include W in lemma stake_eq : R.stake w h w = (R.D : ℝ) - h := by
  simp [stake,R.cold_eq W]
lemma stake_ne {v} (hv : v ≠ w) : R.stake w h v = R.cold v := by
  classical
  simp [stake,hv.symm]

lemma sunStake_ne {v} (hv : v ≠ w) : R.sunStake w h v = R.day v := by
  classical
  simp [sunStake,hv.symm]

lemma wide_ne {v} (hv : v ≠ w) : R.wide w h v = R.hot h v := by
  classical
  simp [wide,hv.symm]

lemma sunStake_eq_stake {v} (hv : v ≠ arch) :
    R.sunStake w h v = R.stake w h v := by
  simp [sunStake,stake,R.day_ne hv]

lemma wide_eq_stake {v} (hv : v ≠ arch) :
    R.wide w h v = R.stake w h v := by
  simp [wide,stake,R.hot_ne hv]

lemma wide_eq_sunStake {v} (hv : v ≠ arch) :
    R.wide w h v = R.sunStake w h v :=
  (R.wide_eq_stake hv).trans (R.sunStake_eq_stake hv).symm

end Route

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
