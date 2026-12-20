module
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Slice
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.PartCharge
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

/-!
# Local operations on a slice
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Slice
open Sheet Arr OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Zonal] (Z : Slice W)

/-- Change duration. -/
def resize (t : ℝ) : Slice W := { Z with d := t }

abbrev down (A) (t) := Z.v.down Z.d t A

lemma take_le (A) (X) : Z.take A X ≤ (Z.red A).full :=
  W.part_le_full _ _ _

lemma src_down (A) (t) : (Z.down A t).src = Z.red A :=
  Z.v.src_down _ _ _

lemma ker_down (A) (t) : (Z.down A t).ker = Z.power A t :=
  Z.v.ker_down _ _ _

variable {A : W.C.Ob} {X Y : W.G.Cut} {U : W.C.Cut} {t : ℝ}

section Duration
variable (hd : 0 ≤ Z.d)
include hd

lemma red_local (A) : Z.v.Local (Z.red A) :=
  Z.v.local_red hd A

lemma strict (A) : W.charge.Strict (Z.red A).full :=
  (Z.red_local hd A).tor.strict

lemma take_le_spec (A) (X) : Z.take A X ≤ Z.spec A X :=
  W.part_le _ (Z.red_local hd A) _

lemma spec_mono (x : W.Reg A X) (y : W.Reg A Y) (l : X ≤ Y) : Z.spec A X ≤ Z.spec A Y :=
  (x.dom Z.v).mono hd (y.dom _) l

lemma take_mono (x : W.Reg A X) (y : W.Reg A Y) (l : X ≤ Y) : Z.take A X ≤ Z.take A Y :=
  W.part_mono _ _ (Z.spec_mono hd x y l)

lemma charge_take (x : W.Reg A X) :
    W.charge (Z.take A X) = Z.wt * Z.d * len X := by
  exact (W.charge_part_spec Z.s.zone hd x.toHost).trans (by rw [AV.weight_zone])

lemma sup_take_le (x : W.Reg A X) (y : W.Reg A Y) :
    Z.take A X ⊔ Z.take A Y ≤ Z.take A (X ⊔ Y) :=
  sup_le (Z.take_mono hd x (x.sup y) le_sup_left)
    (Z.take_mono hd y (x.sup y) le_sup_right)

lemma reward_eq (x : W.Reg A X) (y : W.Reg A Y) :
    Z.reward A X Y = W.charge (Z.take A (X ⊔ Y)) - W.charge (Z.take A X ⊔ Z.take A Y) := by
  rw [reward, gap_eq_sup, W.charge.gap_eq_sup,
    Z.charge_take hd (x.sup y), Z.charge_take hd y]
  ring

lemma reward_eq_gap (x : W.Reg A X) (y : W.Reg A Y) :
    Z.reward A X Y = W.charge.gap (Z.take A (X ⊔ Y)) (Z.take A X ⊔ Z.take A Y) := by
  rw [Z.reward_eq hd x y, W.charge.gap_of_ge (Z.sup_take_le hd x y)]

lemma reward_nonneg (x : W.Reg A X) (y : W.Reg A Y) :
    0 ≤ Z.reward A X Y := by
  rw [Z.reward_eq_gap hd x y]
  exact (Z.strict hd A).gap_nonneg (Z.take_le A _) _

lemma gap_take_le (x : W.Reg A X) (y : W.Reg A Y) :
    W.charge.gap (Z.take A X) (Z.take A Y) ≤ Z.wt * Z.d * gap X Y :=
  sub_nonneg.mp (Z.reward_nonneg hd x y)

end Duration

section Resize
variable (ht : 0 ≤ t) (td : t ≤ Z.d)
include ht td

lemma down_spec (x : W.Reg A X) :
    (Z.down A t).map (Z.spec A X) = (Z.resize t).spec A X :=
  (x.dom Z.v).down_spec ht td

lemma down_take (x : W.Reg A X) :
    (Z.down A t).map (Z.take A X) = (Z.resize t).take A X := by
  have h := W.part_map Z.s.zone (Z.red_local (ht.trans td) A) ((Z.resize t).red_local ht A)
    (Z.v.down_on ht td A) (Z.spec A X)
  change (Z.resize t).part A ((Z.down A t).map (Z.spec A X)) = _ at h
  rw [Z.down_spec ht td x] at h
  exact h.symm

lemma reward_resize_le (x : W.Reg A X) (y : W.Reg A Y) :
    (Z.resize t).reward A X Y ≤ Z.reward A X Y := by
  have hd := ht.trans td
  rw [(Z.resize t).reward_eq_gap ht x y, Z.reward_eq_gap hd x y,
      ← Z.down_take ht td x, ← Z.down_take ht td y, ← Z.down_take ht td (x.sup y),
      ← map_sup]
  exact (Z.strict hd A).gap_map_le _ (Z.take_le A _) _

end Resize

lemma part_eq_of_le_take (hd : 0 ≤ Z.d) (l : U ≤ Z.take A X) : Z.part A U = U := by
  have p := Z.red_local hd A
  exact (W.part_eq_self _ p).mpr (l.trans ((W.part_eq_self _ p).mp (W.part_idem _ p _)))

lemma down_le_down_iff {V} (u : U ≤ (Z.red A).full) (v : V ≤ (Z.red A).full) (t : ℝ) :
    (Z.down A t).map U ≤ (Z.down A t).map V ↔ U ≤ Z.power A t ⊔ V := by
  rw [map_le_iff_inf_le_comap, comap_map, Z.src_down,
    inf_of_le_left u, inf_of_le_left v, Z.ker_down]

lemma part_le_power_sup_take (hd : 0 ≤ Z.d)
    (l : Z.part A U ≤ Z.power A t ⊔ Z.spec A X) :
    Z.part A U ≤ Z.power A t ⊔ Z.take A X := by
  have p := Z.red_local hd A
  refine ((W.part_le_iff _ p).mp l).trans ?_
  rw [W.part_sup]
  exact sup_le_sup (W.part_le _ p _) le_rfl

private lemma many_intersection (hd : 0 ≤ Z.d) (x : W.Reg A X)
    {ι : Type} {M : ι → W.G.Cut} (m : ∀ i, W.Reg A (M i)) (s : Finset ι) :
    ∃ U ≤ Z.take A X, (∀ i ∈ s, U ≤ Z.spec A (M i)) ∧
      W.charge.gap (Z.take A X) U ≤ Z.wt * Z.d * ∑ i ∈ s, gap X (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => refine ⟨_,le_rfl, by simp, by simp [Charge.gap_self]⟩
  | @insert i s hi ih =>
    obtain ⟨U,l,hu,h⟩ := ih
    refine ⟨Z.take A (M i) ⊓ U, inf_le_right.trans l, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact inf_le_left.trans (Z.take_le_spec hd _ _)
      exact inf_le_right.trans (hu _ hj)
    · have b := Z.take_le A X
      rw [Finset.sum_insert hi, mul_add]
      have h' := (Z.strict hd A).gap_inf_le b b (Z.take A (M i)) U
      rw [inf_idem] at h'
      exact h'.trans (add_le_add (Z.gap_take_le hd x (m i)) h)

lemma force (x : W.Reg A X) (y : W.Reg A Y)
    {ι : Type} [Fintype ι] {M : ι → W.G.Cut} (m : ∀ i, W.Reg A (M i))
    (ht : 0 < t) (td : t ≤ Z.d) (force : Z.Force A t M Y) :
    Claim A X Y Z.s (t * gap X Y - Z.d * ∑ i, gap X (M i)) := by
  have hd := ht.le.trans td
  obtain ⟨U,l,hu,h⟩ := Z.many_intersection hd x m Finset.univ
  have u := l.trans (Z.take_le A _)
  have i := Z.part_le_power_sup_take hd (force U u fun j => hu j (Finset.mem_univ _))
  rw [Z.part_eq_of_le_take hd l, ← Z.down_le_down_iff u (Z.take_le _ _),
    Z.down_take ht.le td y] at i
  refine ⟨_,ht,?_⟩
  change Z.wt * _ ≤ (Z.resize t).reward A X Y
  rw [mul_sub, ← mul_assoc, ← mul_assoc, reward]
  refine sub_le_sub le_rfl ?_
  refine (((Z.resize t).strict ht.le A).gap_anti_right ((Z.resize t).take_le A X) i).trans ?_
  rw [← Z.down_take ht.le td x]
  exact ((Z.strict hd A).gap_map_le _ (Z.take_le A X) U).trans h

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Slice
