module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Premiere.Premiere
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Ascend
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maker.Issue

/-! Issuing with a split donor -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]

section

variable {D : Depot L} {G : GGov g L}

lemma Tips.Same.silent {a b : Tips D G} (same : a.Same b)
    (h : b.Silent) : a.Silent := by
  intro c p i hp hi ht
  rw [same _ hp hi, h c p i hp hi ht]

end

namespace Estate

open SatakeEq

variable {w : Street g K L} (x : Estate w)
variable {V : Type} {e : PlacementData (ZF K g.ι) V} {r : V → Multiset ℂ}

local notation "top" => Stage.last g.N_pos

theorem premiere_of_detect [HasDonors g K] (trials : x.Trials)
    (S) (hS : g.S₀ ⊆ S) (agrees : x.Agrees S hS top)
    (covered : Maker.Covered (w.G S top))
    (supplies : ∀ (d : Donor K) (hd : d.p ∉ S),
      Maker.Supplies (w.traffic S top) S x.galaxy.roots (x.tips S top d (at_base hS hd)))
    (d₀ : Donor K) (h₀ : d₀.p ∉ S)
    (detect : ¬ (x.tips S top d₀ (at_base hS h₀)).Silent)
    (lifts : HasLifts e (fun v => g.Marked S x.galaxy.roots (r v))) :
    ∃ p : Premiere w, (p.triple x).Experiments motionWeight e r := by
  obtain ⟨d,hd,-,split⟩ := HasDonors.exists g K 1 S 0
  have ha : ¬ (x.tips S top d (at_base hS hd)).Silent :=
    fun h => detect (Tips.Same.silent (agrees d₀ h₀ d hd) h)
  obtain ⟨m,c,η,legit,test⟩ :=
    Maker.Supplies.edition covered (trials S hS top d hd) (supplies d hd) ha lifts
  exact ⟨⟨S,hS,d,hd,split,m,η,legit,c⟩, test⟩

end Estate
end OAI.NumberTheory.Langlands.ArithmeticShtukas
