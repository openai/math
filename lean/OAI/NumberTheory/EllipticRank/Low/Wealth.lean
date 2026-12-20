module
public import OAI.NumberTheory.EllipticRank.Low.Screens
public import OAI.NumberTheory.EllipticRank.Low.Read
public import OAI.NumberTheory.RankCircuits.Rich.Wealth

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

variable {s : Spool h} [Sized h t] [s.Ready t]

open Spool

/-- Glue over an internal partition. -/
theorem paste {I : NSA.Obj} (p : IPred I) {α : I → Sort*}
    (l : ∀ j : ISub p, α (ival j)) (r : ∀ j : ISub (otherSide p), α (ival j)) :
    ∃ x : ∀ i, α i, (∀ j, x (ival j) = l j) ∧ (∀ j, x (ival j) = r j) := by
  classical
  refine ⟨fun i => if h : i ∈ p then ival_isub i h ▸ l (isub i h)
    else ival_isub i (mem_other.mpr h) ▸ r (isub i (mem_other.mpr h)),?_,?_⟩
  · intro j; dsimp only; rw [dite_eq_left (ival_mem j)]
    apply eq_of_heq
    apply (eqRec_heq ..).trans
    rw [show isub _ (ival_mem j) = j from ival_inj (ival_isub ..)]
  · intro j; dsimp only; rw [dite_eq_right (mem_other.mp (ival_mem j))]
    apply eq_of_heq
    apply (eqRec_heq ..).trans
    rw [show isub _ (ival_mem j) = j from ival_inj (ival_isub ..)]

theorem Spool.wealth (s : Spool h) (t : Tune r.G r.L) [Sized h t] [Ready s t]
    (low : Oracle.Low r.L) : (s.low t).Wealth where
  pull g _ h hg :=
    let ⟨_,hU,e⟩ := Screens.rplot.mp h
    Screens.rplot.mpr ⟨_,hU.pull g hg,fun j => e _⟩

  split {I a u} p _ l r := by
    obtain ⟨L,hL,e⟩ := Screens.rplot.mp l
    obtain ⟨R,hR,k⟩ := Screens.rplot.mp r
    obtain ⟨U,uL,uR⟩ := paste p (α := fun i => Film h (a i)) L R
    refine Screens.rplot.mpr ⟨U,?_,?_⟩
    · apply Stock.split p (otherSide p) (fun _ => mem_other)
      · simpa only [uL]
      · simpa only [uR]
    · intro i
      by_cases hi : i ∈ p
      · rw [← ival_isub i hi,uL]; exact e _
      · rw [← ival_isub i (mem_other.mpr hi),uR]; exact k _
  probe {P a u} ha := by
    rw [Screens.rplot, Screens.legal]
    constructor
    · exact fun ⟨_,hU,e⟩ => ⟨_,hU.legal ha,e⟩
    · rintro ⟨U,hU,e⟩
      obtain ⟨_,hV,k⟩ := Ready.joint ha hU (fun i => (e i).dubs)
      exact ⟨_,hV,fun i => (e i).change (k i).symm⟩
  length {I P a} g _ hg ha hu := by
    obtain ⟨_,hU,e⟩ := Screens.rplot.mp hu
    simp only [(e _).size]
    exact hU.twoWay g a low hg
  prod {I P a b} g _ _ hg ha hb hu hv :=
    let ⟨_,hU,e⟩ := Screens.rplot.mp hu
    let ⟨_,hV,k⟩ := Screens.rplot.mp hv
    Screens.rplot.mpr ⟨_,lag_prod g a b hU hV hg,
      fun i => ((e i).prod (k i)).lag (s.prod (hU.script _) (hV.script _))⟩

  imageKer {I P a b} g f _ hg ha hb hf hu :=
    let ⟨_,hU,e⟩ := Screens.rplot.mp hu
    let ⟨img,k⟩ := lag_io g a b f hU hg
    ⟨Screens.rplot.mpr ⟨_,img,fun i => ((e i).image _).lag (s.image _ (hU.script _))⟩,
     Screens.rplot.mpr ⟨_,k,fun i => ((e i).ker _).lag (s.ker _ (hU.script _))⟩⟩
  pi {I P D} _ {a} g u hg hD ha hu := by
    have d := hD.internal.comp hg
    obtain ⟨U,hU,e⟩ := round_choose d (fun i k U => Screens U (u i k))
      (Screens.rplot.mp (hu _ d.index_internal _ d.boxed_slot))
    have l (i) : Legal (a (g i)) := by legal
    exact Screens.rplot.mpr ⟨_,lag_pi g hg a hD ha hU,fun i =>
      (Screens.piZone (e i) (l i) (hU.legal i (l i))).lag (hU.script_pi i (l i))⟩
