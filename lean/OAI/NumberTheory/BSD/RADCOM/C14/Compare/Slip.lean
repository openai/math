module
public import OAI.NumberTheory.HeckeWeil.AR.Gap

namespace OAI.NumberTheory.BSD.RADCOM.Compare
open OAI.NumberTheory.HeckeWeil.AR

variable {L : Type*} [ValLat L] [IsModularLattice L]
variable {d p q w x x' y y' : L}

private lemma one_slip (h : x ≤ (d ⊓ y) ⊔ p) :
    gap (d ⊓ (x ⊔ p)) (y ⊔ q) ≤ gap (d ⊓ p) q := by
  refine (gap_mono_left (y := y ⊔ (d ⊓ p)) ?_ _).trans (gap_sup_left_le ..)
  calc
    d ⊓ (x ⊔ p) ≤ d ⊓ (p ⊔ (d ⊓ y)) :=
      inf_le_inf_left _ <| sup_le (sup_comm _ p ▸ h) le_sup_left
    _ = d ⊓ p ⊔ (d ⊓ y) := (inf_sup_assoc_of_le _ inf_le_left).symm
    _ ≤ _ := sup_le le_sup_right (inf_le_right.trans le_sup_left)

private lemma two_slips (h : x ≤ (d ⊓ y) ⊔ p) (h' : x' ≤ (d ⊓ y') ⊔ p)
    (hw : (y ⊔ q) ⊓ (y' ⊔ q) ≤ w ⊔ q) :
    gap (d ⊓ ((x ⊓ x') ⊔ p)) (d ⊓ (w ⊔ q)) ≤ 2 * gap (d ⊓ p) q := by
  let a := d ⊓ ((x ⊓ x') ⊔ p)
  rw [gap_eq, ← inf_assoc, inf_eq_left.mpr inf_le_left, ← gap_eq, two_mul]
  refine (gap_mono (x := a) (y := _ ⊓ _) ?_ hw).trans <|
    (gap_inf_le ..).trans (add_le_add (one_slip h) (one_slip h'))
  exact le_inf (inf_le_inf_left _ <| sup_le_sup_right inf_le_left _)
    (inf_le_inf_left _ <| sup_le_sup_right inf_le_right _)

/-- Error in replacing a vertical factor by a surrogate.
`x`, `x'` are grids with vertical packets; `y`, `y'` corresponding
grids with surrogate packets. `p`, `q` are sums of twenty auxiliary
packets; `d` is the cone used for transfer. -/
public theorem slip
    (h : x ≤ (d ⊓ y) ⊔ p)
    (h' : x' ≤ (d ⊓ y') ⊔ p)
    (hw : (y ⊔ q) ⊓ (y' ⊔ q) ≤ w ⊔ q)
    (hspan : w ≤ (d ⊓ w) ⊔ q) :
    gap ((x ⊓ x') ⊔ p) (w ⊔ p) ≤
      2 * gap (d ⊓ p) q + gap (d ⊓ q) p := by
  have hdp : (x ⊓ x') ⊔ p ≤ d ⊔ p := sup_le
    (inf_le_left.trans <| h.trans <| sup_le_sup_right inf_le_left _) le_sup_right
  have hm : gap (d ⊓ ((x ⊓ x') ⊔ p)) (w ⊔ p) ≤ _ :=
    (gap_triangle ..).trans (add_le_add (two_slips h h' hw) (one_slip hspan))
  replace hm := (gap_sup_right_le _ _ p).trans hm
  rwa [sup_assoc, sup_idem, inf_comm d, inf_sup_assoc_of_le _ le_sup_right,
    inf_eq_left.mpr hdp] at hm

end OAI.NumberTheory.BSD.RADCOM.Compare
