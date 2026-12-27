module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Connect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Entropy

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

abbrev charge (M : ModuleCat ℤ) : ℝ :=
  D.volume * Real.log (Nat.card M)

lemma charge_nonneg (M : ModuleCat ℤ) [Finite M] : 0 ≤ D.charge M :=
  mul_nonneg D.volume_pos.le
    (Real.log_nonneg (by exact_mod_cast Nat.card_pos (α := M)))

lemma charge_pos (M : ModuleCat ℤ) [Finite M] [Nontrivial M] : 0 < D.charge M :=
  mul_pos D.volume_pos (Real.log_pos (by exact_mod_cast Finite.one_lt_card))

/-- Wiring length. -/
lemma elen_W (M : ModuleCat ℤ) [Finite M] :
    elen (D.W.obj M) = ENNReal.ofReal (D.charge M) := by
    rw [elen_iso (D.labelIso.app M)]
    change ((C.R.label D.rect).obj M).entropy = _
    rw [C.R.entropy_label, C.R.vol_volume, D.rect_volume]

theorem faithful_W : D.W.Faithful := by
    have hv : C.R.vol D.rect ≠ 0 := by
      rw [C.R.vol_volume, rect_volume]; exact D.volume_pos.ne'
    have := C.R.faithful_label D.rect hv
    constructor
    intro X Y f g e
    apply (C.R.label D.rect).map_injective
    rw [← cancel_epi (D.labelIso.hom.app X)]
    rw [← D.labelIso.hom.naturality, ← D.labelIso.hom.naturality, e]

attribute [instance] faithful_W

lemma finite_W (M : ModuleCat ℤ) [Finite M] : elen (D.W.obj M) ≠ ∞ := by
  simp [elen_W]

lemma flen_W (M : ModuleCat ℤ) [Finite M] :
    (elen (D.W.obj M)).toReal = D.volume * Real.log (Nat.card M) := by
  rw [elen_W, ENNReal.toReal_ofReal (D.charge_nonneg M)]

end Sheet

abbrev leaves (a : Spokes) := a.face.erase a.root

def harvest (a : Spokes) : ℝ := ∏ i ∈ leaves a, (a.spoke i).mass

namespace Sheet

variable (D : Sheet C)

/-- Denominator in length formulas. -/
def area (a : Spokes) : ℝ := ∏ i ∈ a.face, D.width i

lemma area_pos (a : Spokes) : 0 < D.area a :=
  Finset.prod_pos (fun _ _ => D.width_pos _)

/-- Affine RR expression at additional root degree z. -/
def census (a : Spokes) (z : ℝ) : ℝ :=
  (D.width a.root + z) * harvest a +
    ∑ i ∈ leaves a,
      ((a.spoke i).nu * (D.width i - (a.spoke i).mass) + (a.spoke i).profile.energy) *
        ∏ j ∈ (leaves a).erase i, (a.spoke j).mass

lemma census_add (a : Spokes) (z t : ℝ) :
    D.census a (z + t) = D.census a z + t * harvest a := by
  unfold census; ring

/-- Length formula for the high sections. -/
def Costed : Prop :=
  ∀ (a : Spokes) (M : FAb), Valid C a →
    ∀ (o : Wide.Pole (Place ℚ)), (D.wide a M).High o →
      elen ((D.wide a M).E o) ≠ ∞ ∧
      (elen ((D.wide a M).E o)).toReal * D.area a =
        D.charge M.obj * D.census a (Wide.deg o)

end Sheet
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
