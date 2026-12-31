module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Rising
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pot.Moon
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Clock
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Chart.Lines
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Cure

/-!
# The palette permutation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.post DGCat.instCategoryObj
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable [Probe.PricingAPI]
variable {p} {b : U.Branch V} {H : Flight z w b g}
variable {ap : Aperture z F d} {ap' : Aperture w F d}
  {R : Antenna H ap ap'} {m : S.Move}

variable {T : Type}
variable {W : Wake H r.a r.o r.η}
  {t : T → z.Y F L}
  {a : Chart p F d} {u : Cider p ap r.a m}

variable {Q : Pot (castle r W R t a u)}

open DG.Brand

variable [PrismLaw] [Probe.ComparisonAPI] [Price.Brody]

theorem King.pendant (q : King Q) {v} (h : Gloss Q v) : ∃ l : Q.Pendant, l.Shiny v := by
  have wide := q.fuel.telescope (q.gleams h)
  have ex (n i) : ∃ M z, Speed Q.c.priceC Q.c.priceC 1 M ∧ v.To (v.recolor (glitter p n i)) M z := by
    have s : Speed a.onC a.onC 1 (clock p d n i) :=
      fun j => (Pace.one.mpr (tockDisplay p n i)).air d
        a.currency.color a.currency.color (a.positive j)
    obtain ⟨w,k⟩ := clockwork n i a.currency q.medal.ink (fragrant q.medal.ink q.medal.spark)
    unfold Gloss at h
    have l := h.trans k
    refine wide.lift q.fuel.clear.color.rich a.color.rich q.fuel.cured.speed
      (q.fuel.cured.speed.pre s) ⟨l.fits.trans h.fits.symm,?_⟩
    intro y _ _ f
    simpa only [map_mul,map_inv] using! (l.across y f).trans (h.across y (glitter p n i f)).symm
  choose M z s b using ex
  exact ⟨⟨M,z⟩,s,b⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
