module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Yoke.Offer

/-! # Price subfield and a local-coordinates corollary -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard

open OrdFrame Mixed
open scoped Ac

namespace Yoke
variable {o : OrdFrame} {T : PlaceTower} {n : ℕ} (y : Yoke o T n)
local notation "K" => T.K n

open Price

/-- Bound with all labels in the pullback of a set of subfield colors.
May in particular take subfield = whole field. -/
lemma tariff (c : Chart K) {L : ℝ} (B : Box L) (hl : B.band.len ≤ 1)
    (A : Set (T.K n).G) (ha : c.p.f = B.colored A)
    {F : GField} (hFK : F ≤ K) (pull : ∃ s, A = (GField.res hFK) ⁻¹' s) :
    - y.L.deg (y.slot c) ≤
      y.m.ρ * A.ncard * B.moment * (c.w + B.age * rate F B.band.len) := by
  rw [y.slot_price,ha]
  exact y.bill.subfield_faceValue y.full.toMedium.toSlots y.m B hl hFK A pull c.w

/-- At any larger width that fits, identify this slot locally with the slot image
there. Evaluation is literally reading by the identity coefficient map to that
larger label with the slot test. (Use large pure widths for the digit model.) -/
lemma look (c : Chart K) (v : FinPlace K) {a b : ℝ} (hab : a ≤ b)
    (U : o.Width) (hu : c.w ≤ U.w) (hf : c.p.f.mass ≤ U.w) :
    let F := y.L.winAt v a b
    ∃ j : Mor (F (y.slot c)) (F (y.carrier U)),
      j.Monic ∧ j.range = y.image c.p U v a b ∧
      ∀ W : o.Width, W.w = c.w →
        j ≫ₐ F.map (y.rod U W 0) = F.map (y.ev c W) := by
  intro F
  let d : Chart K := { c with w := U.w, fits := c.fits.trans_le (by gcongr) }
  have m : Move d c 0 := ⟨.zero hu, le_rfl, le_rfl⟩
  have h : U.w = d.w := rfl
  let i := (y.shuttle_win_iso m rfl v rfl hab).iso
  refine ⟨i.inv ≫ₐ F.map (y.ev d U), i.inv_monic.seq (y.ev_win h hf v hab),?_,?_⟩
  · rw [i.inv_epic.range_seq]
    exact y.local_image h v hab
  · intro W hw
    apply i.hom_epic.cancel.mp
    rw [← Mor.seq_assoc,← Mor.seq_assoc,i.hom_inv,Mor.aid_seq,← AF.map_seq]
    exact (y.L.winAt_map_congr v (y.ev_comm m h hw) a b).trans (F.map_seq ..)

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
