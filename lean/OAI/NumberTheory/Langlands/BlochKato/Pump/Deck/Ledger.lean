module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Thrift
public import OAI.NumberTheory.Langlands.BlochKato.Radar.Valid
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Fund
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Tame
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Splice
import OAI.Analysis.Langlands.Age.Support
import Mathlib.Tactic.LinearCombination

/-!
# Free ledger

Validity assumptions on a deck give in particular the spectral twisting
formula. Combining this with our two-cell budgets gives the single-cell
ledger inequalities for pressure, including

* lower bound for a cup's area (`credit_cup`);
* the spectral norm on a safe cut is itself controlled (`vector_bound`).

The two-cell *defect* `split` remains unchanged under twisting a model
of this class, crucial for measuring in possibly large apertures.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

variable (D : Deck F)

structure Valid : Prop extends D.radar.Valid where
  score : B.score.Sound

open scoped RealInnerProductSpace

def credit (M : F.Model) (d : B.D) (x : F.Generic) : ℝ :=
  rk x * B.form d +
  D.charge M false x * B.D.deg d true +
  D.charge M true x * B.D.deg d false -
  ⟪D.vector M x, B.cls d⟫

variable {D} {M N : F.Model} {d : B.D} {x y : F.Generic}

namespace Valid

variable (h : D.Valid)
include h

lemma adm_free : F.free.Admissible := h.affine.free

lemma free : F.free.Tame := Model.Tame.free h.affine.toAdmFacts

lemma adm_tw (hm : M.Admissible) (d) : (D.tw d M).Admissible :=
  h.affine.twist hm _

lemma tw (hm : M.Tame) (hc : (B.age d).Compact) : (D.tw d M).Tame :=
  Model.Tame.twist h.affine.toAdmFacts hm (by rw [phys_eq, map_smul]; exact hc.smul _)

lemma sup (hm : M.Tame) (hn : N.Tame) : (M ⊔ N).Tame :=
  Model.Tame.sup h.affine.toAdmFacts hm hn

lemma inf (hm : M.Tame) (hn : N.Tame) : (M ⊓ N).Tame :=
  Model.Tame.inf h.affine.toAdmFacts hm hn

lemma vector_bot (hm : M.Admissible) : D.vector M ⊥ = 0 := by
  simp [vector, h.affine.spectral_bot hm]

lemma vector_free : D.vector F.free ⊤ = 0 := by
  simp [vector, h.affine.spectral_free]

lemma χ_tw (hm : M.Admissible) (hc : F.Cell x y) (d) :
    D.χ (D.tw d M) x y = D.χ M x y + (D.credit M d y - D.credit M d x) := by
  rw [χ, χ, Deck.tw, h.affine.formula hm hc, phys_eq, B.form_smul, map_smul, map_smul]
  simp only [credit, polar, Model.chargesOn, charge, Pi.smul_apply, smul_eq_mul,
    vector, real_inner_smul_left, real_inner_smul_right, inner_sub_left]
  have := D.pos
  field_simp
  ring

variable [F.Sound] [ChargeAPI]

lemma adm_line (d) : (D.line d).Admissible :=
  D.tw_free d ▸ h.adm_tw h.adm_free d

lemma line (hc : (B.age d).Compact) : (D.line d).Tame :=
  D.tw_free d ▸ h.tw h.free hc

lemma adm_cup (hd : 0 ≤ d) (hx : F.Regular x) : (D.cup d x).Admissible :=
  h.adm_free.spec (h.adm_line d) (D.le_line hd) hx

lemma cup (hd : 0 ≤ d) (hc : (B.age d).Compact) (hx : F.Regular x) :
    (D.cup d x).Tame :=
  let a := D.filled_cup hd x
  ⟨h.adm_cup hd hx, h.free.box.between (h.line hc).box a.lo a.hi⟩

lemma credit_bot (hm : M.Admissible) (d) : D.credit M d ⊥ = 0 := by
  simp [credit, h.vector_bot hm, charge_bot]

lemma split_tw (hm : M.Admissible) (hx : F.Regular x) (d) :
    D.split (D.tw d M) x = D.split M x := by
  let l := F.rr.regular_bot.cell hx bot_le
  let r := hx.cell F.rr.regular_top le_top
  rw [split, pay, split, pay, h.χ_tw hm l, h.χ_tw hm r, h.χ_tw hm (l.trans r)]
  ring

lemma split_line (d) (hx : F.Regular x) :
    D.split (D.line d) x = D.split F.free x := by
  rw [← tw_free, h.split_tw h.adm_free hx]

lemma pay_line (d) : D.pay (D.line d) = B.form d := by
  rw [← tw_free, pay, h.χ_tw h.adm_free (F.rr.regular_bot.cell F.rr.regular_top bot_le),
    ← pay, pay_free, h.credit_bot h.adm_free]
  simp [credit, h.vector_free, charge_top, mass_free, F.basic.rk_top]

lemma credit_cup (hd : 0 ≤ d) (hx : F.Regular x) :
    D.credit F.free d x ≤ D.pay (D.cup d x) := by
  have l : D.χ (D.line d) ⊥ x - D.χ F.free ⊥ x ≤ D.pay (D.cup d x) - D.pay F.free := by
    simp only [χ, pay_eq, ← mul_sub]
    exact mul_le_mul_of_nonneg_left
      (Model.gain_spec (D.le_line hd) hx h.adm_free.finite (h.adm_line d).finite) (sq_nonneg _)
  rw [← tw_free, h.χ_tw h.adm_free (F.rr.regular_bot.cell hx bot_le),
    h.credit_bot h.adm_free, pay_free] at l
  linear_combination l

lemma vector_bound {k} (m : D.Safe x k) :
    ‖D.vector F.free x‖ ≤ 2 * k := by
  have hr := m.regular
  have hk := (m false).nonneg
  rcases eq_or_ne x ⊥ with rfl | hne
  · rw [h.vector_bot h.adm_free, norm_zero]; positivity
  have lo : 0 < rk x := by simpa using rk_strictMono (bot_lt_iff_ne_bot.mpr hne)
  have hi : rk x ≤ 1 := (rk_mono le_top).trans_eq F.basic.rk_top
  have bud := (cell_bound hr m
    (Model.reserve_fund h.affine h.score.dense h.adm_free)).1
  have low : -(k*k) ≤ D.u^2 * (F.free.chiOn ⊥ x).toReal := by
    have n := D.split_nonneg h.adm_free.finite hr
    rw [split, pay_free, χ, χ] at n
    linear_combination n + (cell_bound hr m (Model.reserve_chi h.adm_free.finite)).2
  rw [Model.fund, h.affine.spectral_bot h.adm_free, sub_zero] at bud
  have q : ‖D.vector F.free x‖^2 / rk x ≤ (2*k)^2 := by
    simp only [vector, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp at bud
    linear_combination 2*bud + 2*low
  exact le_of_sq_le_sq (((div_le_iff₀ lo).mp q).trans
    (mul_le_of_le_one_right (sq_nonneg _) hi)) (by positivity)

end Valid

variable (D)

lemma aut_line (σ : F.Aut) (d) : σ.model (D.line d) = D.line d :=
  σ.model_line _

lemma aut_cup (σ : F.Aut) (d x) : σ.model (D.cup d x) = D.cup d (σ.generic x) := by
  rw [cup, σ.model_spec, σ.model_free, D.aut_line, cup]

lemma aut_pay (σ : F.Aut) (M) : D.pay (σ.model M) = D.pay M := by
  rw [pay_eq, pay_eq, σ.chi]

lemma aut_pay_cup (σ : F.Aut) (d x) : D.pay (D.cup d (σ.generic x)) = D.pay (D.cup d x) := by
  rw [← aut_cup, aut_pay]

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
