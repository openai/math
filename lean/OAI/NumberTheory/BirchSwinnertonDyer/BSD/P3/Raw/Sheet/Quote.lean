module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tab
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Place.Nontrivial
import OAI.NumberTheory.BirchSwinnertonDyer.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Invoice

/-!
# Length formulas

For wiring and concentrated scalar sections on stars.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped ENNReal
open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Raw
open SharedCat Common P4

variable {C : Context}

namespace Sheet
variable (D : Sheet C)

theorem costed : D.Costed := by
  exact Cabin.costed D

/-! Global formulas. -/
variable {a : Spokes} (M : FAb)
  {o : Wide.Pole (Place ℚ)}

lemma finite_E (h : Valid C a) (ho : (D.wide a M).High o) :
    elen ((D.wide a M).E o) ≠ ∞ :=
  (D.costed a M h o ho).1

lemma rrE (h : Valid C a) (ho : (D.wide a M).High o) :
    (elen ((D.wide a M).E o)).toReal * D.area a =
      D.volume * Real.log (Nat.card M.obj) * D.census a (Wide.deg o) :=
  (D.costed a M h o ho).2

/-- Uniform mass-one version for the detection estimate. -/
lemma rrE_uniform (h : Valid C a) (ho : (D.wide a M).High o)
    {w : Spoke} {b : ℝ}
    (hm : w.mass = 1)
    (hw : ∀ i, a.Leaf i → a.spoke i = w)
    (hb : ∀ i, a.Leaf i → D.width i = b) :
    (elen ((D.wide a M).E o)).toReal * (D.width a.root * b ^ (a.face.card - 1)) =
      (D.volume * Real.log (Nat.card M.obj)) *
        (D.width a.root + Wide.deg o + ((a.face.card - 1 : ℕ) : ℝ) *
          (w.nu * (b - 1) + w.profile.energy)) := by
  have leaf (i) (hi : i ∈ leaves a) : a.Leaf i := ((D.ribbon a).mem_leaves).mp hi
  have area : D.width a.root * b ^ (a.face.card - 1) = D.area a := by
    rw [area, ← Finset.mul_prod_erase _ _ a.root_mem]
    rw [← Finset.card_erase_of_mem a.root_mem, ← Finset.prod_const]
    congr 1
    exact Finset.prod_congr rfl (fun i hi => (hb i (leaf _ hi)).symm)
  have one (t : Finset ℝ) (ht : t ⊆ leaves a) : (∏ i ∈ t, (a.spoke i).mass) = 1 :=
    Finset.prod_eq_one fun i hi => by rw [hw i (leaf _ (ht hi)), hm]
  rw [area, D.rrE M h ho, census, harvest, one _ (by rfl), mul_one,
    ← Finset.card_erase_of_mem a.root_mem, ← nsmul_eq_mul, ← Finset.sum_const]
  congr 2
  exact Finset.sum_congr rfl (fun i hi => by
    rw [one _ (Finset.erase_subset _ _), mul_one,
      hw i (leaf i hi), hb i (leaf i hi), hm])

/-! Band formulas. -/
open Wide

variable (v : Place ℚ) (k l : ℝ)

private lemma band_cost (h : Valid C a) :
    elen (((D.wide a M).band v).B k l) ≠ ∞ ∧
    (elen (((D.wide a M).band v).B k l)).toReal * D.area a =
      D.charge M.obj * (max (l - k) 0 * harvest a) := by
  rcases le_total l k with le|le
  · rw [max_eq_right (sub_nonpos.mpr le), elen_of_isZero (((D.wide a M).band v).empty le)]
    simp
  obtain ⟨p,-,hl⟩ := (D.wide a M).anchor_high 0 v l
  have hk := hl.mono (anchor.anti le)
  have eqn : elen ((D.wide a M).E (anchor p v k)) =
      elen ((D.wide a M).E (anchor p v l)) + elen (((D.wide a M).band v).B k l) :=
    elen_shortExact ((D.wide a M).anchor_ses le hl).isSES.shortExact
  have fin := ENNReal.add_ne_top.mp (eqn ▸ D.finite_E M h hk)
  have z : deg (anchor p v k) = deg (anchor p v l) + (l - k) := by
    rw [anchor, anchor, deg_update, deg_update]
    ring
  have r := D.rrE M h hk
  rw [eqn, ENNReal.toReal_add fin.1 fin.2, add_mul, D.rrE M h hl, z, D.census_add, mul_add] at r
  rw [max_eq_left (sub_nonneg.mpr le)]
  exact ⟨fin.2, add_left_cancel r⟩

lemma finite_B (h : Valid C a) :
    elen (((D.wide a M).band v).B k l) ≠ ∞ :=
  (D.band_cost M v k l h).1

lemma rrB (h : Valid C a) :
    (elen (((D.wide a M).band v).B k l)).toReal * D.area a =
      D.volume * Real.log (Nat.card M.obj) * (max (l - k) 0 * harvest a) :=
  (D.band_cost M v k l h).2

end Sheet
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
