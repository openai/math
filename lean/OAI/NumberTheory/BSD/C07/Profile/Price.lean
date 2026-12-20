module

public import OAI.NumberTheory.BSD.C07.Cross.Spec
public import OAI.NumberTheory.BSD.C07.Profile.API
public import OAI.NumberTheory.BSD.C07.Profile.Slope
public import OAI.NumberTheory.BSD.C08.Diag.API
import OAI.NumberTheory.BSD.C03.Sat
import OAI.NumberTheory.BSD.C07.Profile.Null

/-!
# Price formula in slots

For good masks, compare slot degree with the universal kernel price.
Equality for full diagrams.
This includes regularity of box profiles, when the multiplier is
positive, as well as the common degree of any boxes.

* `h.priceOf ht` for `h : M.Good R`, `ht : T.Good R`: formulas in
  terms of `T.cost`. Works also when x.rho = 0.
* `h.price hr` when `0 < x.rho`: use `M.kernel.cost`.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD.Masks
open AC

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {x : RDiag A pr}
    {G : PhaseGroup}

structure Price (M : Masks x G) (V : PlaceEnv A pr) (C : Cost G) : Prop where
  good_tapeKer (w : ℝ) {P : Profile G} (p : C.Regular P) :
    (x.tape w).Good (M.tapeKer w P)
  price_tapeKer (w : ℝ) {P : Profile G} (p : C.Regular P) :
    (x.tape w).price (M.tapeKer w P) = -(x.rho * C.h P w)
  regular_iff (hr : 0 < x.rho) {B : Box} {P : Profile G}
      (hb : P ≤ B.profile G) (hl : P.Lsc) :
    C.Regular P ↔ M.SlotGood B P
  regular_box (hr : 0 < x.rho) (B : Box) :
    C.Regular (B.profile G)
  slotGood (B : Box) {P : Profile G} (p : C.Regular P) :
    M.SlotGood B P
  slotCost_lower (w : ℝ) {B : Box} {P : Profile G} (hb : P ≤ B.profile G) (p : C.Regular P) :
    x.rho * (C.price P + w * P.comass) ≤ M.slotCost B w P
  slotCost (full : x.Full V) (w : ℝ) {B : Box} {P : Profile G}
      (hb : P ≤ B.profile G) (p : C.Regular P) :
    M.slotCost B w P = x.rho * (C.price P + w * P.comass)
  slot_mass_lower (B : Box) (w : ℝ) :
    x.rho * (C.price (B.profile G) + w * (B.profile G).comass) ≤ (x.slot B w).mass
  slot_mass (full : x.Full V) (B : Box) (w : ℝ) :
    (x.slot B w).mass = x.rho * (C.price (B.profile G) + w * (B.profile G).comass)

variable {M : Masks x G} {V : PlaceEnv A pr} {R : Rot V G}

private theorem zero_case (hx : x.Pre V) (hz : x.rho = 0) (C : Cost G) :
    M.Price V C := by
  have tape (w : ℝ) (P : Profile G) : M.tapeKer w P = ⊥ :=
    hx.tape_eq_bot hz w _
  exact {
    good_tapeKer w _ _ := by rw [tape]; exact Bundle.good_bot _
    price_tapeKer w _ _ := by rw [tape, hz, zero_mul, neg_zero, Bundle.price_bot]
    regular_iff hr := (hr.ne' hz).elim
    regular_box hr := (hr.ne' hz).elim
    slotGood B _ _ := M.slotGood_of_zero hx hz B _
    slotCost_lower _ _ _ _ _ := by rw [hz, zero_mul, M.slotCost_of_zero hx hz]
    slotCost _ _ _ _ _ _ := by rw [hz, zero_mul, M.slotCost_of_zero hx hz]
    slot_mass_lower _ _ := by rw [hz, zero_mul, hx.slot_mass_zero hz]
    slot_mass _ _ _ := by rw [hz, zero_mul, hx.slot_mass_zero hz]
  }

variable [A.Ambient] [GenericAPI] [InterpolationAPI] [StableAPI] [DiagTheory] [MasksKernel]

theorem Good.price (h : M.Good R) (hr : 0 < x.rho) : M.Price V M.kernel.cost := by
  have ht := h.kernel hr
  let C := M.kernel.cost
  have reg {B : Box} {P : Profile G}
      (hb : P ≤ B.profile G) (hl : P.Lsc) (hg : M.SlotGood B P) :
      C.Regular P ∧ x.rho * C.price P ≤ M.slotCost B 0 P := by
    rw [mul_comm x.rho, ← le_div_iff₀ hr]
    refine ht.regular_price_le_of_eventually hl ((eventually_ge_atTop B.m).mono fun w hw => ?_)
    have hp := h.cost.neg_price_le_slotCost hw hb hg
    rw [h.slotCost_affine w hb hg, h.rho_mul_comass] at hp
    change (↑(-(x.rho * _)) : WithBot ℝ) ≤ (x.tape w).deg (M.tapeKer w P)
    rw [(h.cost.good_tapeKer w hb hg).deg_eq, WithBot.coe_le_coe, neg_le,
      mul_add, mul_div_cancel₀ _ hr.ne', mul_left_comm x.rho w]
    exact hp
  have box (B : Box) : C.Regular (B.profile G) :=
    (reg le_rfl (B.profile_lsc G) (h.cost.slotGood_box B)).1
  have slot (B : Box) {P : Profile G} (p : C.Regular P) : M.SlotGood B P := by
    have pi := ht.cost_good.regular_inf p (box B)
    have s := (h.cost.good_tapeKer_iff (B := B) le_rfl inf_le_right).mp (ht.good_K _ pi)
    simpa only [SlotGood, slotKer_clip] using s
  have both (w : ℝ) {B : Box} {P : Profile G} (hb : P ≤ B.profile G) (p : C.Regular P) :
      x.rho * (C.price P + w * P.comass) ≤ M.slotCost B w P ∧
      (x.Full V → M.slotCost B w P = x.rho * (C.price P + w * P.comass)) := by
    have hg := slot B p
    rw [h.slotCost_affine w hb hg, h.rho_mul_comass, mul_add,
      mul_left_comm x.rho w, add_le_add_iff_right, add_left_inj]
    refine ⟨(reg hb p.lsc hg).2, fun full => ?_⟩
    refine tendsto_nhds_unique (h.slotCost_limit full hb hg)
      (((ht.cost_good.tendsto_h_sub p).const_mul x.rho).congr fun v => ?_)
    have eq : (x.tape v).price (M.tapeKer v P) = -(x.rho * M.kernel.cost.h P v) :=
      ht.price_K v p
    rw [eq, neg_neg, h.rho_mul_comass, mul_sub, mul_left_comm x.rho v]
  exact {
    good_tapeKer w _ p := ht.good_K w p
    price_tapeKer w _ p := ht.price_K w p
    regular_iff _ _ _ hb hl := ⟨slot _, fun hg => (reg hb hl hg).1⟩
    regular_box _ := box
    slotGood := slot
    slotCost_lower w _ _ hb p := (both w hb p).1
    slotCost full w _ _ hb p := (both w hb p).2 full
    slot_mass_lower B w := (both w le_rfl (box B)).1.trans_eq (h.cost.slotCost_box B w)
    slot_mass full B w := (h.cost.slotCost_box B w).symm.trans ((both w le_rfl (box B)).2 full)
  }

theorem Good.priceOf (h : M.Good R) {T : Kernel A G} (ht : T.Good R) :
    M.Price V T.cost := by
  rcases x.rho_nonneg.eq_or_lt with he | hr
  · exact zero_case h.pre he.symm T.cost
  rw [ht.cost_eq (h.kernel hr)]
  exact h.price hr

theorem Good.slotCost_compare {y : RDiag A pr} {N : Masks y G}
    (h : M.Good R) (k : N.Good R) (fx : x.Full V) (fy : y.Full V) (e : x.rho = y.rho)
    {B : Box} {P : Profile G} (hb : P ≤ B.profile G) (hl : P.Lsc) (g : M.SlotGood B P) :
    N.SlotGood B P ∧ ∀ w, M.slotCost B w P = N.slotCost B w P := by
  rcases x.rho_nonneg.eq_or_lt with he | hr
  · have he' := he.trans e
    exact ⟨N.slotGood_of_zero k.pre he'.symm B P,
      fun w => by rw [M.slotCost_of_zero h.pre he.symm, N.slotCost_of_zero k.pre he'.symm]⟩
  have hx := h.price hr
  have hy := k.priceOf (h.kernel hr)
  have p := (hx.regular_iff hr hb hl).mpr g
  exact ⟨hy.slotGood B p, fun w => by rw [hx.slotCost fx w hb p, hy.slotCost fy w hb p, e]⟩

end OAI.NumberTheory.BSD.Masks
