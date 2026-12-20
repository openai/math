module

public import OAI.NumberTheory.BSD.C03.Realize.Raw
public import OAI.NumberTheory.BSD.Prob.Degree.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open Classical OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.AddSeed

namespace OAI.NumberTheory.BSD.Realize.Raw

variable {V : Type} {ν : V → ℝ} (R : Raw ν)

abbrev Ref (x) := (R.con x).Ref
abbrev bonus (x) := (R.con x).bonus

theorem bonus_sum {x} (Z : R.Ref x) (X) {s : Finset V} (hs : Z.support ⊆ s) :
    R.bonus x Z X = ∑ v ∈ s, ν v * R.J x v X (Z v) :=
  (R.con x).bonus_sum Z X hs

def bill (x) (Z : R.Ref x) (X : R.Cut x) : WithBot ℝ :=
  negTop (R.h x X) + R.bonus x Z X

theorem bill_ne_bot (x Z X) : R.bill x Z X ≠ ⊥ ↔ R.h x X ≠ ⊤ := by simp [bill]

theorem pay (x Z X) (hx : R.h x X ≠ ⊤) :
    ↑((R.bill x Z X).unbotD 0 : ℝ) = R.bill x Z X := by
  have hx := (R.bill_ne_bot x Z X).mpr hx
  generalize R.bill x Z X = d at *
  cases d
  · exact (hx rfl).elim
  · rfl

variable {x y : R.P.Obj} [hR : R.Base]

def refProd (Z : R.Ref x) (W : R.Ref y) : R.Ref (R.P.prod x y) :=
  DFinsupp.zipWith (fun _ => R.latProd) (hR.latProd_zero x y) Z W

def refTens (Z : R.Ref x) (W : R.Ref y) : R.Ref (x ⊗ₚ y) :=
  DFinsupp.zipWith (fun _ => R.latTens) (hR.latTens_zero x y) Z W

@[simp] theorem refProd_apply (Z : R.Ref x) (W : R.Ref y) (v) :
    R.refProd Z W v = R.latProd (Z v) (W v) := rfl

@[simp] theorem refTens_apply (Z : R.Ref x) (W : R.Ref y) (v) :
    R.refTens Z W v = R.latTens (Z v) (W v) := rfl

@[simp] theorem refProd_zero : R.refProd (0 : R.Ref x) (0 : R.Ref y) = 0 :=
  DFinsupp.ext (hR.latProd_zero x y)

@[simp] theorem refTens_zero : R.refTens (0 : R.Ref x) (0 : R.Ref y) = 0 :=
  DFinsupp.ext (hR.latTens_zero x y)

theorem support_refProd (Z : R.Ref x) (W : R.Ref y) :
    (R.refProd Z W).support ⊆ Z.support ∪ W.support :=
  DFinsupp.support_zipWith

theorem support_refTens (Z : R.Ref x) (W : R.Ref y) :
    (R.refTens Z W).support ⊆ Z.support ∪ W.support :=
  DFinsupp.support_zipWith

theorem refTens_room (Z : R.Ref x) {W W' : R.Ref y} {b}
    (r : (R.con y).Room W W' b) :
    (R.con (x ⊗ₚ y)).Room (R.refTens Z W) (R.refTens Z W') b := by
  have step {v} (u : R.Lat x v) {w w' : R.Lat y v} {s} (h : w ≤ shift w' s) :
      R.latTens u w ≤ shift (R.latTens u w') s := by
    refine (hR.latTens_mono u h).trans_eq ?_
    simpa using hR.shift_latTens u w' 0 s
  exact ⟨r.nonneg, fun v => step _ (r.le v), fun v => step _ (r.ge v)⟩

theorem bonus_prod (Z : R.Ref x) (W : R.Ref y) (X Y) :
    R.bonus _ (R.refProd Z W) (R.prodCut X Y) =
      R.bonus x Z X + R.bonus y W Y := by
  rw [R.bonus_sum _ _ (R.support_refProd Z W),
    R.bonus_sum _ _ (Finset.subset_union_left (s₂ := W.support)),
    R.bonus_sum _ _ (Finset.subset_union_right (s₁ := Z.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [refProd_apply, hR.J_prod, mul_add]

theorem bonus_box (Z : R.Ref x) (W : R.Ref y)
    {X Y} (hx : R.h x X ≠ ⊤) (hy : R.h y Y ≠ ⊤) :
    R.bonus _ (R.refTens Z W) (R.box X Y) =
      len Y * R.bonus x Z X + len X * R.bonus y W Y := by
  rw [R.bonus_sum _ _ (R.support_refTens Z W),
    R.bonus_sum _ _ (Finset.subset_union_left (s₂ := W.support)),
    R.bonus_sum _ _ (Finset.subset_union_right (s₁ := Z.support)),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [refTens_apply, hR.J_box _ _ hx hy]
  ring

theorem bonus_cross (Z : R.Ref x) (W : R.Ref y)
    {X Y} (hx : R.h x X ≠ ⊤) (hy : R.h y Y ≠ ⊤) :
    R.bonus _ (R.refTens Z W) (R.cross X Y) + R.bonus _ (R.refTens Z W) (R.box X Y) =
      R.bonus _ (R.refTens Z W) (R.left x y X) + R.bonus _ (R.refTens Z W) (R.right x y Y) := by
  simp_rw [R.bonus_sum _ _ (R.support_refTens Z W), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [refTens_apply, ← mul_add, ← mul_add, hR.J_cross _ _ hx hy]

theorem supermod (Z : R.Ref x) (X Y) :
    R.bill x Z X + R.bill x Z Y ≤ R.bill x Z (X ⊓ Y) + R.bill x Z (X ⊔ Y) :=
  ((R.con x).angle_iff _).mp (hR.angle x) Z X Y

theorem finite_inf_sup {X Y} (hx : R.h x X ≠ ⊤) (hy : R.h x Y ≠ ⊤) :
    R.h x (X ⊓ Y) ≠ ⊤ ∧ R.h x (X ⊔ Y) ≠ ⊤ := by
  rw [← R.bill_ne_bot _ 0 (X ⊓ Y), ← R.bill_ne_bot _ 0 (X ⊔ Y), ← WithBot.add_ne_bot]
  apply ne_bot_of_le_ne_bot _ (R.supermod _ _ _)
  rw [WithBot.add_ne_bot, R.bill_ne_bot, R.bill_ne_bot]
  exact ⟨hx, hy⟩

def deg (x) (Z : R.Ref x) : Degree (R.Cut x) where
  reg X := R.h x X ≠ ⊤
  d X := (R.bill x Z X).unbotD 0
  reg_bot := by rw [hR.bot]; exact WithTop.coe_ne_top
  reg_top := by rw [hR.top]; exact WithTop.coe_ne_top
  reg_inf hx hy := (R.finite_inf_sup hx hy).1
  reg_sup hx hy := (R.finite_inf_sup hx hy).2
  d_bot := by simp [bill, bonus, hR.bot, Console.bonus_bot]
  supermod hx hy := by
    rw [← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_add, pay _ _ _ _ hx,
      pay _ _ _ _ hy, pay _ _ _ _ (R.finite_inf_sup hx hy).1,
      pay _ _ _ _ (R.finite_inf_sup hx hy).2]
    exact R.supermod Z _ _
  bdd := by
    obtain ⟨M, hM⟩ := (R.con x).bill_bdd (hR.nonneg x) Z
    refine ⟨M, fun X h => ?_⟩
    rw [← WithBot.coe_le_coe, pay _ _ _ _ h]
    exact hM X
  d_eq_zero {X} h := by
    have : R.h x X = ⊤ := not_not.mp h
    simp [bill, this]

theorem reg (x Z X) : (R.deg x Z).reg X ↔ R.h x X ≠ ⊤ := Iff.rfl

theorem dense (x Z) : Dense {X | (R.deg x Z).reg X} := hR.dense x

theorem extd (x Z X) : (R.deg x Z).extd X = R.bill x Z X := by
  by_cases hx : (R.deg x Z).reg X
  · rw [Degree.extd_eq _ hx]
    exact R.pay _ _ _ hx
  · rw [Degree.extd_not _ hx]
    exact (not_not.mp (mt (R.bill_ne_bot x Z X).mp hx)).symm

theorem closed (x Z) : (R.deg x Z).Closed := by
  rw [Degree.closed_iff_usc, funext (R.extd x Z)]
  exact (R.con x).bill_usc (hR.lsc x) Z

theorem extd_prod (Z : R.Ref x) (W : R.Ref y) (X Y) :
    (R.deg _ (R.refProd Z W)).extd (R.prodCut X Y) =
      (R.deg x Z).extd X + (R.deg y W).extd Y := by
  rw [extd, extd, extd, bill, bill, bill, hR.prod, bonus_prod, WithBot.coe_add, negTop_add]
  exact add_add_add_comm ..

theorem extd_zero (x X) : (R.deg x 0).extd X = negTop (R.h x X) := by
  simp [extd, bill, bonus]

theorem extd_nonpos (x X) : (R.deg x 0).extd X ≤ 0 := by
  rw [extd_zero, negTop_nonpos]
  exact hR.nonneg x X

theorem d_eq (Z : R.Ref x) {X} {c : ℝ} (h : R.h x X = c) :
    (R.deg x Z).d X = -c + R.bonus x Z X := by
  have hx : (R.deg x Z).reg X := by rw [reg, h]; exact WithTop.coe_ne_top
  rw [← WithBot.coe_eq_coe, ← Degree.extd_eq _ hx, R.extd, bill, h, negTop_coe,
    WithBot.coe_add]

theorem d_top (x Z) : (R.deg x Z).d ⊤ = R.bonus x Z ⊤ := by
  simpa using R.d_eq Z (c := 0) (hR.top x)

theorem d_top_zero (x) : (R.deg x 0).d ⊤ = 0 := by simp [d_top, bonus]

theorem d_diff (Z W : R.Ref x) {X} (hx : (R.deg x Z).reg X) :
    (R.deg x Z).d X - (R.deg x W).d X = R.bonus x Z X - R.bonus x W X := by
  obtain ⟨c,h⟩ := WithTop.ne_top_iff_exists.mp hx
  rw [R.d_eq Z h.symm, R.d_eq W h.symm]
  exact add_sub_add_left_eq_sub ..

theorem reg_box {Z : R.Ref x} {W : R.Ref y} {X Y}
    (hx : (R.deg x Z).reg X) (hy : (R.deg y W).reg Y) :
    (R.deg _ (R.refTens Z W)).reg (R.box X Y) := by
  rw [reg, hR.h_box hx hy, WithTop.add_ne_top]
  exact ⟨WithTop.mul_ne_top WithTop.coe_ne_top hx, WithTop.mul_ne_top WithTop.coe_ne_top hy⟩

theorem d_box {Z : R.Ref x} {W : R.Ref y} {X Y}
    (hx : (R.deg x Z).reg X) (hy : (R.deg y W).reg Y) :
    (R.deg _ (R.refTens Z W)).d (R.box X Y) =
      (R.deg x Z).d X * len Y + len X * (R.deg y W).d Y := by
  obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hx
  obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp hy
  have h : R.h _ (R.box X Y) = ↑(len Y * a + len X * b : ℝ) := by
    rw [WithTop.coe_add, WithTop.coe_mul, WithTop.coe_mul, ha, hb]
    exact hR.h_box hx hy
  rw [R.d_eq Z ha.symm, R.d_eq W hb.symm, R.d_eq _ h, R.bonus_box _ _ hx hy]
  ring

theorem d_cross {Z : R.Ref x} {W : R.Ref y} {X Y}
    (hx : (R.deg x Z).reg X) (hy : (R.deg y W).reg Y) :
    let D := R.deg _ (R.refTens Z W)
    D.d (R.cross X Y) =
      D.d (R.left x y X) + D.d (R.right x y Y) - D.d (R.box X Y) := by
  let D := R.deg _ (R.refTens Z W)
  have hl : D.reg (R.left x y X) := R.reg_box hx (R.deg y W).reg_top
  have hr : D.reg (R.right x y Y) := R.reg_box (R.deg x Z).reg_top hy
  have hb : D.reg (R.box X Y) := R.reg_box hx hy
  have hc : D.reg (R.cross X Y) := D.reg_sup hl hr
  dsimp [D] at *
  rw [eq_sub_iff_add_eq, ← WithBot.coe_eq_coe, WithBot.coe_add, WithBot.coe_add,
    ← Degree.extd_eq _ hl, ← Degree.extd_eq _ hr,
    ← Degree.extd_eq _ hb, ← Degree.extd_eq _ hc]
  simp only [extd, bill]
  rw [add_add_add_comm, add_add_add_comm (negTop (R.h _ (R.left ..))),
    ← negTop_add, ← negTop_add, ← WithBot.coe_add, ← WithBot.coe_add,
    hR.h_cross hx hy, R.bonus_cross _ _ hx hy]

omit hR in
theorem bonus_top (Z : R.Ref x) {s : Finset V} (hs : Z.support ⊆ s) :
    R.bonus x Z ⊤ = ∑ v ∈ s, ν v * len (Z v) := by
  rw [R.bonus_sum _ _ hs]
  exact Finset.sum_congr rfl fun v _ => congrArg (ν v * ·)
    (((R.con x).isSpec v).specCharge_top ((R.con x).capped (Z v)))

theorem extd_graph {f : x ⟶ₚ y} (hf : R.h _ (R.graph f) = 0)
    (Z : R.Ref x) (W : R.Ref y) {s} (hs : Z.support ∪ W.support ⊆ s) :
    (R.deg _ (R.refProd Z W)).extd (R.graph f) =
      ↑(∑ v ∈ s, ν v * R.J _ v (R.graph f) (R.latProd (Z v) (W v)) : ℝ) := by
  rw [R.extd, bill, hf, negTop_zero, zero_add,
    R.bonus_sum _ _ ((R.support_refProd Z W).trans hs)]
  rfl

theorem extd_diag (hid : R.h _ (R.graph (R.P.id x)) = 0)
    (Z W : R.Ref x) {s} (hs : Z.support ∪ W.support ⊆ s) :
    (R.deg _ (R.refProd Z W)).extd (R.graph (R.P.id x)) =
      ↑(∑ v ∈ s, ν v * len (Z v ⊓ W v) : ℝ) := by
  rw [R.extd_graph hid Z W hs]
  simp_rw [hR.J_diag]

theorem extd_diag_of_le (hid : R.h _ (R.graph (R.P.id x)) = 0)
    {Z W : R.Ref x} (h : ∀ v, Z v ≤ W v) :
    (R.deg _ (R.refProd Z W)).extd (R.graph (R.P.id x)) =
      (R.deg x Z).extd ⊤ := by
  rw [R.extd_diag hid Z W (Finset.Subset.refl _),
    Degree.extd_top, R.d_top, R.bonus_top Z (Finset.subset_union_left (s₂ := W.support))]
  simp_rw [fun v => inf_eq_left.mpr (h v)]

theorem graph_of_carries {e : x ≅ₚ y} (he : R.h _ (R.graph e.hom) = 0)
    {Z : R.Ref x} {W : R.Ref y} (h : ∀ v, R.Carries e (Z v) (W v)) :
    (R.deg _ (R.refProd Z W)).extd (R.graph e.hom) = (R.deg x Z).extd ⊤ ∧
      (R.deg x Z).extd ⊤ = (R.deg y W).extd ⊤ := by
  rw [R.extd_graph he Z W (Finset.Subset.refl _),
    Degree.extd_top, Degree.extd_top, R.d_top, R.d_top,
    R.bonus_top Z (Finset.subset_union_left (s₂ := W.support)),
    R.bonus_top W (Finset.subset_union_right (s₁ := Z.support))]
  simp only [fun v => (h v).2, fun v => (h v).1, and_self]

end OAI.NumberTheory.BSD.Realize.Raw
