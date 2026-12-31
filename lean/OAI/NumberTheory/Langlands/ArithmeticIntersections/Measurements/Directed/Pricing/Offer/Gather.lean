module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Offer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Gather
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Rearranging labels and grouping offers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable {w : World I C H} {S T L K : Label I}

namespace Offer

open CategoryTheory.Langlands

omit [Zero H] [QLinear C] in
lemma sum_total (x : Offer C H (S ×ₗ L)) : x.sum.total = x.total := by
  funext i
  exact (finsum_prod _).symm

lemma win_sum_iff (w : World I C H) (x : Offer C H (S ×ₗ L)) (z) :
    x.sum.Win w z ↔ x.Win w z := by
  constructor
  · rintro ⟨b,h⟩
    rw [sum_total] at h
    exact ⟨b,h⟩
  · rintro ⟨b,h⟩
    refine ⟨b,?_⟩
    rw [sum_total]
    exact h

section
omit [Zero H] [QLinear C]

lemma sum_pair (x : Offer C H (L ×ₗ S)) (y : Offer C H L) :
    (x.pair (y.pull fun _ => Prod.fst)).sum = x.sum.pair y :=
  congrArg (mk _) (funext fun i => funext fun l =>
    (finsum_tMap (fun j => x.run i (l,j)) (y.run i l)).symm)

lemma pair_sum (x : Offer C H L) (y : Offer C H (L ×ₗ S)) :
    ((x.pull fun _ => Prod.fst).pair y).sum = x.pair y.sum :=
  congrArg (mk _) (funext fun i => funext fun l =>
    (tMap_finsum (x.run i l) (fun j => y.run i (l,j))).symm)

abbrev grouped (x : Offer C H L) (f : L.Arr K) : Offer C H K :=
  ⟨x.toTray,fun i => gather (f i) (x.run i)⟩

lemma Legal.grouped {t k} {x : Offer C H L} (h : x.Legal t k) (f : L.Arr K) :
    (x.grouped f).Legal t k :=
  let ⟨_,u⟩ := h.budget
  ⟨h.toValid,_,u.mono fun _ g _ => k.pays_finsum fun _ => g _⟩

lemma grouped_total (x : Offer C H L) (f : L.Arr K) :
    (x.grouped f).total = x.total :=
  funext fun _ => finsum_gather' _ _

lemma grouped_pair (x : Offer C H L) (f : L.Arr K) (y : Offer C H K) :
    (x.pair (y.pull f)).grouped f = (x.grouped f).pair y := by
  refine congrArg (mk _) (funext fun i => funext fun k =>
    Eq.trans ?_ (finsum_tMap ..).symm)
  refine finsum_congr fun l => congrArg (fun j => _ ⊗ₐ y.run i j) l.property

end

lemma win_grouped (x : Offer C H L) (f : L.Arr K) {z} :
    (x.grouped f).Win w z ↔ x.Win w z := by
  constructor
  · rintro ⟨b,h⟩
    rw [grouped_total] at h
    exact ⟨b,h⟩
  · rintro ⟨b,h⟩
    exact ⟨b,by rw [grouped_total]; exact h⟩

lemma win_grouped_pair (x : Offer C H L) (f : L.Arr K) (y : Offer C H K) {z} :
    ((x.grouped f).pair y).Win w z ↔ (x.pair (y.pull f)).Win w z := by
  rw [← grouped_pair, win_grouped]

end Offer

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
