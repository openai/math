module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.WorldSupport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Slight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Amount


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P2.Realization
open Probe RAb Stone Privacy
open scoped ENNReal
variable (R : Realization) {M : Type} [AddCommGroup M]

public theorem base_orbit [R.World] (X : (R.q.W M).Part) (fin : h X ⊥ ≠ ∞) :
    ∃ Y ≤ X, h X ⊥ ≤ h Y ⊥ + 1 ∧
      ∀ g : R.Γ, ∃ k ∈ R.slight,
        ((R.baseAction M).act g).part Y = ((R.baseAction M).act k).part Y := by
  by_cases small : h X ⊥ ≤ 1
  · refine ⟨⊥,bot_le,small.trans le_add_self,fun g => ⟨1,R.slight.one_mem,?_⟩⟩
    rw [map_bot,map_bot]
  -- choose an expensive label
  have expensive : h X ⊥ - 1 < h X ⊥ := by
    apply ENNReal.sub_lt_self fin
    · exact ((lt_of_not_ge small).trans' zero_lt_one).ne'
    · simp
  obtain ⟨U,x,hx,hprice⟩ :
      ∃ (U : R.P.C) (x : R.B.L U M), X (R.q.cls x) ∧ h X ⊥ - 1 < R.q.price x := by
    by_contra! n
    apply expensive.not_ge
    conv_lhs => rw [h_amount]
    exact amount_le _ n
  let Y := sInf {Y : (R.q.W M).Part | Y (R.q.cls x)}
  have gen {Z} (hz : (Z : (R.q.W M).Part) (R.q.cls x)) : Y ≤ Z := sInf_le hz
  have mem : Y (R.q.cls x) := Part.sInf_apply _ _ |>.mpr (fun _ h => h)
  refine ⟨Y,gen hx,tsub_le_iff_right.mp (hprice.le.trans ?_),?_⟩
  · rw [h_amount]
    exact price_le_amount _ mem
  obtain ⟨D,hD,supp⟩ := R.probeSupport U
  -- restriction between translates gives inequality between generated parts
  have le (g k : R.Γ) (e : ∀ c z, (c,z) ∈ D → g c z = k c z) :
      ((R.baseAction M).act g).part Y ≤ ((R.baseAction M).act k).part Y := by
    obtain ⟨a,h⟩ := supp g k e
    rw [← ((R.baseAction M).act g).part.symm.le_iff_le, OrderIso.symm_apply_apply]
    apply gen
    rw [Relabel.Iso.part_symm_apply, baseAction_cls, ← h, ← R.q.res_cls]
    refine Part.res _ a ?_
    erw [← baseAction_cls]
    exact (((R.baseAction M).act k).part_app Y _).mpr mem
  intro g
  obtain ⟨k,hk,e⟩ := R.imitate g hD
  exact ⟨k,hk,le_antisymm (le _ _ fun c z hz => (e c z hz).symm) (le _ _ e)⟩

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
