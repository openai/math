module
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Arc
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Take
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.PartCharge
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

/-!
# Age-grade arc proof: flags and contact
-/

namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Sheet Arr OAI.NumberTheory.HeckeWeil.AR Set

variable {W : Coh} [W.Zonal]

namespace Slice
variable (Z : Slice W)
variable {A : W.C.Ob} {X Y : W.G.Cut} {s t : ℝ}

lemma power_inf_take (x : W.Reg A X) (ht : 0 ≤ t) (td : t ≤ Z.d) :
    Z.power A (Z.d - t) ⊓ Z.take A X =
      (Z.v.up t Z.d A).map (Z.v.shiftCut (t - Z.d) ((Z.resize t).take A X)) := by
  have p := Z.v.local_red ht A
  have q := Z.v.local_red (ht.trans td) A
  have a := x.dom Z.v
  change Z.v.power _ (Z.v.red Z.d A) ⊓ W.part Z.s.zone _ (Z.v.spec _ _ _) = _
  rw [W.inf_part _ q, ← Z.v.im_up ht td, ← map_comap,
    a.up_spec ht td,
    W.part_map _ (p.shift _ _) q (Z.v.up_on t Z.d A),
    W.part_shift _ p _ _ (a.spec_le ht)]
  rfl

lemma subduration (x : W.Reg A X) (y : W.Reg A Y)
    (hs : 0 ≤ s) (st : s ≤ t) (td : t ≤ Z.d)
    (h : (Z.resize (t-s)).take A X ≤ (Z.resize (t-s)).take A Y) :
    Z.power A s ⊓ Z.take A X ≤ Z.power A t ⊔ Z.take A Y := by
  have ht := hs.trans st
  rw [← Z.down_le_down_iff (inf_le_right.trans (Z.take_le A X)) (Z.take_le A Y),
    Z.down_take ht td y]
  let T := Z.resize t
  calc
    _ ≤ T.power A s ⊓ T.take A X := by
      apply le_inf
      · exact le_trans (map_mono _ inf_le_left)
          (Z.v.map_power_le s (Z.v.down_on ht td A))
      · exact le_trans (map_mono _ inf_le_right) (Z.down_take ht td x).le
    _ ≤ T.power A s ⊓ T.take A Y := by
      have z := sub_nonneg.mpr st
      have l : t - s ≤ T.d := sub_le_self t hs
      have e : T.d - (t - s) = s := sub_sub_cancel _ _
      rw [← e, T.power_inf_take x z l, T.power_inf_take y z l]
      exact map_mono _ (T.v.shiftCut_mono _ h)
    _ ≤ _ := inf_le_right

lemma charge_power_sup_take (x : W.Reg A X) (ht : 0 ≤ t) (td : t ≤ Z.d) :
    W.charge (Z.power A t ⊔ Z.take A X) =
      Z.wt * t * len X + W.charge (Z.power A t) := by
  rw [sup_comm, ← sub_eq_iff_eq_add, ← W.charge.gap_eq_sup, ← Z.ker_down,
    ← W.charge.map_eq_gap (by rw [Z.src_down]; exact Z.take_le A _),
    Z.down_take ht td x]
  exact (Z.resize t).charge_take ht x

lemma flag_zero (A) : Z.flag A 0 = (Z.red A).full := by
  rw [flag, zero_mul]
  exact Z.v.power_zero _

lemma laws (A) (hd : 0 < Z.d) : Z.Laws A where
  pos := mul_pos Z.s.weight_pos hd
  mono := Z.take_mono hd.le
  reward := Z.reward_eq hd.le
  last := by
    rw [flag, one_mul]
    exact (Z.v.killed_iff hd.le).mp (Z.v.killed_red hd.le _)
  line {X} _ := {
    val := W.charge.val
    mono l h := (Z.strict hd.le A).mono_le (h.trans_eq (Z.flag_zero _)) l
    anti := fun _ hs _ _ h => Z.v.power_anti (mul_nonneg hs.1 hd.le)
      (mul_le_mul_of_nonneg_right h hd.le) _
    base_le := (Z.take_le A X).trans_eq (Z.flag_zero _).symm }
  rate {X Y t} x y h := by
    have p := mul_nonneg h.1 hd.le
    have l := mul_le_of_le_one_left hd.le h.2
    rw [growth, flag, Z.charge_power_sup_take x p l, Z.charge_power_sup_take y p l, scale]
    ring
  sub {X Y s t} x y hs st ht h := by
    apply Z.subduration x y (mul_nonneg hs hd.le)
      (mul_le_mul_of_nonneg_right st.le hd.le) (mul_le_of_le_one_left hd.le ht)
    rw [← sub_mul]
    exact h

end Slice

namespace Slice
variable (Z : Slice W) {A : W.C.Ob} {X Y X' Y' : W.G.Cut}

public lemma take_sup (e : Z.spec A (X ⊔ Y) = Z.spec A X ⊔ Z.spec A Y) :
    Z.take A (X ⊔ Y) = Z.take A X ⊔ Z.take A Y := by
  unfold take part
  rw [e, W.part_sup]

public lemma take_inf (hd : 0 ≤ Z.d) (x : W.Reg A X) (y : W.Reg A Y)
    (e : Z.take A (X ⊔ Y) = Z.take A X ⊔ Z.take A Y) :
    Z.take A (X ⊓ Y) = Z.take A X ⊓ Z.take A Y := by
  refine (Z.strict hd A).eq_of_eq (inf_le_left.trans (Z.take_le A X))
    (le_inf (Z.take_mono hd (x.inf y) x inf_le_left) (Z.take_mono hd (x.inf y) y inf_le_right)) ?_
  apply add_right_cancel (b := W.charge (Z.take A X ⊔ Z.take A Y))
  rw [W.charge.val, ← e, Z.charge_take hd (x.inf y), Z.charge_take hd (x.sup y),
    Z.charge_take hd x, Z.charge_take hd y, ← mul_add, len_val, mul_add]

public lemma take_contact (hd : 0 ≤ Z.d)
    (h : Z.part A (Z.spec A X ⊓ Z.spec A Y) ≤ Z.spec A X' ⊔ Z.spec A Y') :
    Z.take A X ⊓ Z.take A Y ≤ Z.take A X' ⊔ Z.take A Y' := by
  have p := Z.red_local hd A
  unfold take part
  rw [← W.part_inf _ p, ← W.part_sup]
  exact (W.part_le_iff _ p).mp h

end Slice

public theorem provideArcTheory : ArcTheory where
  laws := fun _ => Slice.laws _ _
  contact {W} _ {E Ps B a K} h g {P Q x y l δ d}
      hP hQ hy hxy hδ hl ed {p} hp {F} s rP rQ el := by
    intro Z
    have hd : 0 < Z.d :=
      show 0 < d from ed.symm ▸ mul_pos hδ (mul_pos (mul_pos B.nuLo_pos h.apos) hl)
    let f := Z.take K.amb
    have x₁ := h.reg_age g.u_mem
    have x₂ := h.reg_age g.v_mem
    have l₁ := h.anti_age g.u_mem g.v_mem g.uv
    have l₂ : f (K.age g.v) ≤ f (K.age g.u) := Z.take_mono hd.le x₂ x₁ l₁
    have form {R} (hR : R ∈ E.labels) (z : ℝ) :
        f (K.gp g a R z) = f (K.age g.u) ⊓ (f (K.age g.v) ⊔ f (K.pkt R (a*z))) := by
      have ev := Z.take_sup (h.exact_age hp g.v_mem hR hd (a*z))
      change Z.take _ (K.age g.u ⊓ (K.age g.v ⊔ K.pkt R (a*z))) = _
      rw [Z.take_inf hd.le x₁ (x₂.sup (h.reg hR _)), ev]
      rw [← sup_assoc, sup_of_le_left l₁, ev, ← sup_assoc,
        sup_of_le_left (show Z.take _ _ ≤ _ from l₂)]
      exact Z.take_sup (h.exact_age hp g.u_mem hR hd _)
    change f _ ≤ f _
    rw [form hP, form hQ]
    refine le_inf inf_le_left ?_
    rw [inf_comm, sup_inf_assoc_of_le _ l₂, inf_comm]
    refine sup_le le_sup_left ?_
    have dur : d = B.nuLo * (a*δ) * l := by rw [ed]; ring
    exact Z.take_contact hd.le
      (h.contact hp s hQ hP rQ rP ((E.contact_sub_swap ..).trans el) hl
        (mul_pos h.apos hδ) dur g.lo g.uv g.hi (mul_nonneg h.apos.le hy)
        (by linear_combination hxy))

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
