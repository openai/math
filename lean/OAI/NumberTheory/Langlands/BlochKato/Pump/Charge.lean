module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdinaryAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene

/-!
# Charges in stage units

We bundle some of the upstream sections+grids API classes as
`ChargeAPI` for ease of use here in the pump. As usual the goal
is to prove these APIs of the other theories, not assume more
hypotheses in the final result.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

class ChargeAPI : Prop where
  basic : BasicAPI
  axis : AxisAPI
  rr : RRAPI
  reserve : ReserveAPI
  ordinary : OrdinaryAPI
  energy : Degree.EnergyAPI.{0}
  grid : Degree.GridAPI.{0}

attribute [scoped instance] ChargeAPI.basic ChargeAPI.axis ChargeAPI.rr
  ChargeAPI.reserve ChargeAPI.ordinary ChargeAPI.energy ChargeAPI.grid

namespace Deck

variable (D : Deck F) [F.Sound] [ChargeAPI]

/-! ## Models and twists -/

variable {M N : F.Model} {d e : B.D} {x y : F.Generic}

lemma tw_line (d e) : D.tw d (D.line e) = D.line (d+e) := by
  rw [tw, line, F.basic.twist_line, line, map_add]

lemma tw_free (d) : D.tw d F.free = D.line d := by rw [← D.line_zero, D.tw_line, add_zero]

lemma line_mono : Monotone D.line := by
  intro d e h
  rw [← tw_free, ← tw_free]
  exact D.tw_mono h _

lemma line_inf (d e) : D.line (d ⊓ e) = D.line d ⊓ D.line e := by
  simp only [← D.tw_free, D.tw_inf]

lemma le_line (h : 0 ≤ d) : F.free ≤ D.line d := D.line_zero ▸ D.line_mono h

lemma filled_free (h : 0 ≤ d) : D.Filled d F.free := ⟨h, le_rfl, D.le_line h⟩

lemma Filled.near {D : Deck F} (h : D.Filled d M) : Near (D.phys d) F.free M := by
  refine ⟨.of_le h.lo, 1, zero_le_one, ?_⟩
  rw [one_smul]
  exact h.hi.trans_eq (D.tw_free d).symm

lemma filled_cup (h : 0 ≤ d) (x) : D.Filled d (D.cup d x) :=
  ⟨h, Model.le_spec .., Model.spec_le (D.le_line h)⟩

lemma cup_mono (h : d ≤ e) (le : x ≤ y) : D.cup d x ≤ D.cup e y :=
  Model.spec_mono le_rfl (D.line_mono h) le

lemma cup_bot (d) : D.cup d ⊥ = F.free := by
  refine le_antisymm (Model.spec_le_iff.mpr ⟨le_rfl, ?_⟩) (Model.le_spec ..)
  simp [F.basic.rep_bot]

lemma tw_cup (d e x) :
    D.tw d (D.cup e x) = (D.line d).spec (D.line (d+e)) x := by
  rw [cup, ← D.tw_line, ← D.tw_free d]
  exact F.ord.spec_twist ..

/-! ## Masses -/

lemma mass_mono (h : M ≤ N) (i) : D.mass M i ≤ D.mass N i :=
  mul_le_mul_of_nonneg_left (F.ax.charges_mono h i) D.pos.le

lemma mass_free (i) : D.mass F.free i = 0 := by simp [mass, F.ax.charges_free]

lemma mass_tw (d M i) : D.mass (D.tw d M) i = D.mass M i + B.D.deg d i := by
  rw [mass, tw, F.ax.charges_twist, Pi.add_apply, mul_add, D.deg_u, mass]

lemma mass_line (d i) : D.mass (D.line d) i = B.D.deg d i := by
  rw [← tw_free, mass_tw, mass_free, zero_add]

lemma mass_cup (hx : F.Actual x) (hd : 0 ≤ d) (i) :
    D.mass (D.cup d x) i = B.D.deg d i * rk x := by
  rw [mass, cup, ← tw_free, tw, F.ord.spec_charges hx _ (D.phys_nn hd), mul_add, ← mul_assoc, D.deg_u]
  simp [F.ax.charges_free]

lemma mass_add (M N i) :
    D.mass M i + D.mass N i = D.mass (M ⊔ N) i + D.mass (M ⊓ N) i := by
  simpa only [mass, ← mul_add, Pi.add_apply] using
    congrArg (fun w => D.u * w i) (F.ax.charges_modular M N)

/-! ## Potential and charges -/

lemma ind_dom (M i) (hx : F.Regular x) : Score2.ind x ∈ (D.g M i).dom :=
  ((M.potentialFacts i).ind_mem _).mpr (F.rr.axis_regular M i hx).1

lemma g_ind (M i) (hx : F.Regular x) : D.g M i (.ind x) = D.charge M i x := by
  rw [g_eq, (M.potentialFacts i).ind_val, F.rr.axis_charge M i hx, charge]

lemma charge_bot (M i) : D.charge M i ⊥ = 0 := by simp [charge, F.ax.charge_bot]

lemma charge_top (M i) : D.charge M i ⊤ = D.mass M i := by
  rw [charge, ← F.ax.charge_top, EReal.toReal_coe, mass]

lemma g_dom (M N i) : (D.g M i).dom = (D.g N i).dom := F.ord.pot_dom M N i

lemma nonpos (i) {X} (hx : X ∈ (D.g F.free i).dom) : D.g F.free i X ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos D.pos.le (F.free_nonpos i hx)

lemma charge_nonpos (i) (hx : F.Regular x) : D.charge F.free i x ≤ 0 := by
  rw [← D.g_ind _ _ hx]
  exact D.nonpos i (D.ind_dom _ _ hx)

lemma fee_nonneg {X} (hx : X ∈ (D.pair F.free).dom) : 0 ≤ D.fee X :=
  neg_nonneg.mpr (add_nonpos (D.nonpos _ hx.1) (D.nonpos _ hx.2))

lemma shift_dom (M i) (X : Score2 F.Generic) (c) :
    X.addConst c ∈ (D.g M i).dom ↔ X ∈ (D.g M i).dom :=
  (M.potentialFacts i).addConst_mem ..

lemma shift_free (i) {X} (hx : X ∈ (D.g F.free i).dom) (c) :
    D.g F.free i (X.addConst c) = D.g F.free i X :=
  congrArg (D.u * ·) (F.free_addConst i hx c)

lemma scale_dom (M i) (X : Score2 F.Generic) {c} (hc : 0 < c) :
    X.scale c ∈ (D.g M i).dom ↔ X ∈ (D.g M i).dom :=
  (M.potentialFacts i).dilate_mem _ hc

lemma g_scale (M i) (X : Score2 F.Generic) {c} (hc : 0 ≤ c) :
    D.g M i (X.scale c) = c * D.g M i X := by
  rw [g_eq, g_eq, (M.potentialFacts i).dilate_val _ hc, mul_left_comm]

/-! ## Areas -/

omit [F.Sound] [ChargeAPI] in
lemma pay_eq (M) : D.pay M = D.u^2 * M.chi.toReal := rfl

lemma pay_free : D.pay F.free = 0 := by simp [D.pay_eq, F.ax.chi_free]

lemma pay_super (hm : M.FiniteChi) (hn : N.FiniteChi) :
    D.pay M + D.pay N ≤ D.pay (M ⊔ N) + D.pay (M ⊓ N) := by
  simp only [pay_eq, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add,
    EReal.coe_toReal (F.ax.chi_ne_top _) hm, EReal.coe_toReal (F.ax.chi_ne_top _) hn]
  exact (F.ax.chi_super M N).trans (add_le_add
    (EReal.le_coe_toReal (F.ax.chi_ne_top _)) (EReal.le_coe_toReal (F.ax.chi_ne_top _)))

lemma split_nonneg (hm : M.FiniteChi) (hx : F.Regular x) :
    0 ≤ D.split M x := by
  rw [split, pay, χ, χ, χ, ← mul_add, sub_nonneg]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (Model.reserve_chi hm).split (F.rr.regular_bot.cell hx bot_le)
    (hx.cell F.rr.regular_top le_top)

/-! ## Fine width -/

lemma fine_zero : D.Fine 0 0 := by
  refine ⟨fun i => ⟨by simp, le_rfl, fun X hx => ?_⟩, ?_, ?_⟩
  · simpa using D.nonpos i hx
  · rw [neg_zero]
    exact ⟨le_rfl, le_rfl⟩
  · exact Score.finiteStep_constant _

open _root_.MeasureTheory

variable {X : Score2 F.Generic} {k : ℝ}

lemma bound_norm (hk : 0 ≤ k) (h : X.InRange (-k) k) : dist X 0 ≤ k := by
  apply le_of_sq_le_sq _ hk
  rw [← pairing_self, Score2.pairing_eq, Score.pair_self_eq_integral]
  calc
    _ ≤ ∫ _, k^2 ∂X.law := integral_mono_of_nonneg (by exact .of_forall fun t => sq_nonneg _)
      (integrable_const _) (by
        filter_upwards [Score.ae_mem_iff.mpr h] with t ht using sq_le_sq' ht.1 ht.2)
    _ = k^2 := by rw [integral_const, Score.law_real_univ, F.basic.rk_top, one_smul]

lemma Fine.norm {D : Deck F} (h : D.Fine X k) : dist X 0 ≤ k :=
  bound_norm h.fit.nonneg h.range

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
