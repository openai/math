module
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Panel
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.ArcProof
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Forcing
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.SliceCross
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-!
# Panel contact and forcing
-/

namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Duo.Panel
open Sheet Set

variable {W : Coh} [W.Zonal] {E : Curve} {D : Duo W E} (I : D.Panel)

lemma vertical {P Q h y δ} (hP : P ∈ E.labels) (hQ : Q ∈ E.labels)
    (hh : h ∈ D.region) (hδ : 0 < δ) (ht : D.B.nuLo * (h+y) + δ ≤ I.t)
    {p} (hp : p ∈ D.Ps) {F : NF} (s : Sector F (some p)) {l}
    (rP : P ∈ E.rational F) (rQ : Q ∈ E.rational F)
    (hl : 0 < l) (el : E.contact s.lift (P-Q) = l) :
    let Z : Slice W := ⟨some p,F,s,δ*l⟩
    Z.take D.V.amb (I.vert Q) ≤ Z.take D.V.amb (D.V.age h ⊔ D.V.pkt P y) := by
  intro Z
  have pos : 0 < Z.d := mul_pos hδ hl
  have hd := pos.le
  have v := I.reg_vert hQ
  rcases le_total y 0 with hy|hy
  · refine Z.take_mono hd v ((D.v.reg_age hh).sup (D.v.reg hP _)) ?_
    rw [D.v.full hP hy]
    exact v.le.trans le_sup_right
  let f u := Z.take D.V.amb (D.V.age u)
  let pkt z := Z.take D.V.amb (D.V.pkt Q z)
  rw [Z.take_sup (D.v.exact_age hp hh hP pos y)]
  refine le_trans (b := I.stair.cut f pkt) ?_ ?_
  · apply Stair.le_cut
    intro z hz
    have m := I.good.times z hz
    exact (Z.take_mono hd v ((D.v.reg_age m).sup (D.v.reg hQ _)) (Stair.cut_le hz)).trans_eq
      (Z.take_sup (D.v.exact_age hp m hQ pos _))
  have anti : AntitoneOn f D.region := fun _ hu _ hw l =>
    Z.take_mono hd (D.v.reg_age hw) (D.v.reg_age hu) (D.v.anti_age hu hw l)
  refine I.good.absorbs anti ?_ ?_ ?_ ?_
  · exact fun _ _ l => Z.take_mono hd (D.v.reg hQ _) (D.v.reg hQ _) (D.v.anti hQ l)
  · intro z
    refine Z.take_mono hd (D.v.reg hQ _) (D.v.reg_age ⟨le_rfl,D.B.h_nonneg⟩) ?_
    rw [D.v.age_zero]
    exact (D.v.reg hQ _).le
  · exact (anti hh ⟨D.B.h_nonneg,le_rfl⟩ hh.2).trans le_sup_left
  intro u hu
  rcases le_total h u with he|he
  · exact inf_le_left.trans ((anti hh hu he).trans le_sup_left)
  have ν := D.B.nuLo_pos
  have dur : δ * l = D.B.nuLo * (δ / D.B.nuLo) * l := by field_simp
  apply Z.take_contact hd
  apply D.v.contact hp s hP hQ rP rQ el hl (div_pos hδ ν) dur hu.1 he hh.2 hy
  rw [add_sub_cancel]
  have b := div_le_div_of_nonneg_right ht ν.le
  rw [add_div, mul_div_cancel_left₀ _ ν.ne'] at b
  exact b

lemma anchorProof : I.AnchorLaw := by
  intro P Q h y z z' δ X hP hQ hh hz hδ hz' ht x le p hp F s l rP rQ hl el Z
  have hd : 0 ≤ Z.d := (mul_pos hδ hl).le
  refine (Z.take_mono hd x (I.reg_block hQ z') le).trans ?_
  refine Z.cross_le hd (I.reg_vert hQ) (D.h.reg Q z')
    ((D.v.reg_age hh).sup (D.v.reg hP y)) (D.h.reg P z)
    (I.vertical hP hQ hh hδ ht hp s rP rQ hl el) ?_
  refine (Z.take_mono hd (D.h.reg Q _) (D.h.reg Q _) (D.h.anti Q hz')).trans ?_
  exact (Z.take_le_iff hd).mp
    (D.h.contact (D.v.good hp) s rP rQ hl el hδ hz rfl)

lemma cloudProof : I.CloudLaw := by
  intro R k P h y z d e hR hP hh _ hz zd dk he ht p hp F s l rR rP hl c
  exact Slice.force_cross _ (mul_pos (hz.trans zd) hl).le
    ((D.v.reg_age hh).sup (D.v.reg hR y)) (D.h.reg R z)
    (fun i => I.reg_vert (hP i)) (fun i => D.h.reg (P i) e)
    (fun i => I.vertical hR (hP i) hh (hz.trans zd) ht hp s rR (rP i) hl (c.one i))
    (fun _ => D.h.interpolate (D.v.good hp) s rR rP hl c hz zd dk he rfl)

public theorem providePanelTheory : PanelTheory where
  anchor := anchorProof
  cloud := cloudProof

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Duo.Panel
