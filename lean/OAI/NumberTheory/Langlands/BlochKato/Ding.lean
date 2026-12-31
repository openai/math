module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Prefix
public import OAI.NumberTheory.Langlands.BlochKato.StampCost
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Stripe

/-!
# Jet cell and defect

Inherit losses to a cell by the subquotient map through the
prefix. One fixed deficit ("ding") in each cell.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Transverse

open Section Fam Model _root_.MeasureTheory Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {M : F.Model} {x y : F.Generic} {R : Radar F}
  {p : Nat.Primes} {s : ℝ}

namespace Transverse

def ding (g : Gap F) (M : F.Model) (x y : F.Generic) : ℝ≥0∞ :=
  g (M.sect x y) (M.sect ⊥ y ⊔ F.rep x)

def fragment (M : F.Model) (x y : F.Generic) (A : F) :=
  (A ⊓ M.tip y) ⊔ F.rep x

variable (M x y)

lemma fragment_loss (g : Gap F) (A A') :
    g (fragment M x y A) (fragment M x y A') ≤ g A A' :=
  (g.sup_diag_le ..).trans (g.inf_diag_le ..)

lemma fragment_rolls {A} (h : F.Rolls p s A) :
    F.Rolls p s (fun t => fragment M x y (A t)) :=
  (h.inf (.const _)).sup (.const _)

lemma fragment_split [F.Sound] [AxisAPI] {x y} (g : Gap F) (h : x ≤ y) (A) :
    ding g M x y + g (M.tip y) A =
      g (M.sect x y) (fragment M x y A) + g (M.tip x) A := by
  have e : M.tip y ⊓ F.rep x = M.tip x := by
    rw [← M.sect_tip, M.sect_inf_of_le _ h, M.sect_tip]
  have di := g.diag_eq (show A ⊓ M.tip y ≤ _ from inf_le_right) (F.rep x)
  rw [e,inf_assoc,e, g.trim_inf le_rfl, g.trim_inf le_rfl] at di
  rw [← di, ← add_assoc, ding, M.sect_tip, g.add]
  · rfl
  · rw [← M.sect_tip]
    exact sup_le (sect_mono le_rfl bot_le le_rfl) (M.sect_lower h)
  · exact sup_le_sup inf_le_right le_rfl

end Transverse

namespace Radar.JetLaws

lemma film (k : R.JetLaws) (hp : p ∈ B.good) (z) (hm : M.Admissible) (h : F.Cell x y) :
    Film (R.j p z) p (M.sect x y) (rk y - rk x) where
  cut _ _ := (k.inv_j hp z).cut _
  nonneg := sub_nonneg.mpr (rk_mono h.le)
  rect := k.rect hm h hp z

variable [F.Sound] [RRAPI]

lemma film_tip [AxisAPI] (k : R.JetLaws) (hp : p ∈ B.good) (z)
    (hm : M.Admissible) (hx : F.Regular x) :
    Film (R.j p z) p (M.tip x) (rk x) := by
  simpa [sect_tip] using k.film hp z hm (F.rr.regular_bot.cell hx bot_le)

lemma film_model [AxisAPI] [BasicAPI] (k : R.JetLaws) (hp : p ∈ B.good) (z)
    (hm : M.Admissible) :
    Film (R.j p z) p M.val 1 := by
  simpa [F.basic.rk_top] using k.film_tip hp z hm F.rr.regular_top

lemma ding_J (k : R.JetLaws) (hm : M.Admissible) (h : F.Cell x y) :
    (ding R.J M x y).toReal = M.euler x y - (M.euler ⊥ y - M.euler ⊥ x) := by
  have t := stamp_link hm.finite (F.rr.regular_bot.cell h.left bot_le) h
  rw [ding,t.cost k,ENNReal.toReal_ofReal t.nonneg]
  unfold euler; ring

lemma ding_finite (k : R.JetLaws) (hm : M.Admissible) (h : F.Cell x y) :
    ding R.J M x y ≠ ⊤ :=
  (stamp_link hm.finite (F.rr.regular_bot.cell h.left bot_le) h).finite_cost k

lemma ding_local (k : R.JetLaws) (hp : p ∈ B.good) (hm : M.Admissible) (h : F.Cell x y) :
    ∀ᵐ z ∂legMeasure G p, ding (R.j p z) M x y ≠ ⊤ :=
  k.ae_finite (k.ding_finite hm h) hp

lemma ding_integrable (k : R.JetLaws) (hp : p ∈ B.good) (hm : M.Admissible) (h : F.Cell x y) :
    Integrable (fun z => (ding (R.j p z) M x y).toReal) (legMeasure G p) :=
  k.integrable (k.ding_finite hm h) hp

end Radar.JetLaws
end OAI.NumberTheory.Langlands.BlochKato
