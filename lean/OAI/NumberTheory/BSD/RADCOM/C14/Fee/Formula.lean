module
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Lift
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Register
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment

/-!
# Lift price formula and attainment

Modify the register toward the target cut. At the new place in bundle
space, the bill for each regular cut is just an affine function of its score
at strike T/2 (taking the score on the primal kernel). Thus the price is
given by an affine function of the slope transform.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place.Rate
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [BackAPI] [BackLocal] [W.Strict]
variable {A : W.C.Ob} {v : W.Place} {T : ℝ} (r : v.Rate T A)
variable {X : W.G.Back.Cut} {U : W.C.Back.Cut}
include r

theorem d_toward (u : U ≤ (v.bred T A).full) :
    W.d (v.toward T A U) = T * W.r A - W.bmass U := by
  rw [← (v.bundle_toward r.tnonneg r.bundle u).cost_full,
    v.H_toward r.tnonneg r.bundle u, v.cost_toward r.tnonneg r.bundle.regular_full u,
    r.register.neutral.free_full.cost, v.bar_full r.tnonneg r.bundle, zero_add,
    Charge.gap, inf_of_le_right u, r.normal.bmass_bred r.tnonneg r.bundle]

theorem liftBill_formula (u : U ≤ (v.bred T A).full) (x : W.Regular A X) :
    v.liftBill T A U X =
      1 - (W.bmass U + 2 * (W.D (v.toward T A U)).score (T/2)
        ((W.η.ob (v.toward T A U)).orth X)) / (T * W.r A) := by
  have xr := (v.regular_toward r.tnonneg r.bundle u X).mpr x
  rw [liftBill, fee, ← add_div, one_sub_div r.den_pos.ne',
    Deg.score, xr.len_orth, v.r_toward r.tnonneg r.bundle u, D_deg]
  congr 1
  have c := v.cost_toward r.tnonneg x u
  rw [cost, r.d_toward u, Charge.gap, r.normal.bmass_bar r.tnonneg x.toBHost] at c
  rw [Charge.d1, Charge.gap, Charge.gap, r.normal.bmass_bar r.tnonneg x.toBHost,
    inf_comm U]
  linear_combination -2 * c

variable [W.Metric]

private theorem exists_attain (u : U ≤ (v.bred T A).full) :
    ∃ X, W.Regular A X ∧ v.liftBill T A U X =
      1 - (W.bmass U + 2 * (W.D (v.toward T A U)).H (T/2)) / (T * W.r A) := by
  have h := (v.bundle_toward r.tnonneg r.bundle u).good.hi_opt (T/2)
  have hr : W.Reg _ _ := h.1
  have x := (v.regular_toward r.tnonneg r.bundle u _).mp hr.regular_perp
  refine ⟨_, x, ?_⟩
  rw [r.liftBill_formula u x, Ob.orth_perp hr.le, h.2]

theorem liftPrice_formula (u : U ≤ (v.bred T A).full) :
    v.liftPrice T A U =
      1 - (W.bmass U + 2 * (W.D (v.toward T A U)).H (T/2)) / (T * W.r A) := by
  obtain ⟨X, hx, hp⟩ := r.exists_attain u
  refine le_antisymm ((r.liftPrice_le_bill u hx).trans_eq hp)
    (r.le_liftPrice fun Y hy => ?_)
  rw [r.liftBill_formula u hy]
  have y := (v.regular_toward r.tnonneg r.bundle u _).mpr hy
  have h := (v.bundle_toward r.tnonneg r.bundle u).good.score_le_H (T/2) y.reg
  have := r.den_pos
  gcongr

theorem exists_liftPrice (u : U ≤ (v.bred T A).full) :
    ∃ X, W.Regular A X ∧ v.liftBill T A U X = v.liftPrice T A U := by
  rw [r.liftPrice_formula u]
  exact r.exists_attain u

variable [W.TensorCompat] {B : W.C.Ob}

omit [BackAPI] [BackLocal] in
theorem rr (b : W.Register B) : v.Rate T (A * B) :=
  ⟨r.normal,r.tpos,r.register.mul b⟩

omit [BackAPI] [BackLocal] in
theorem ll (b : W.Register B) : v.Rate T (B * A) :=
  ⟨r.normal,r.tpos,b.mul r.register⟩

omit r [BackAPI] [BackLocal] [W.Strict] [W.TensorCompat] in
private lemma cyl_call (a : W.Bundle A) (b : W.Register B) (t : ℝ) :
    (W.slope B * W.slope A).call t = W.r B * (W.D A).H t := by
  rw [b.neutral.slope_eq, SLaw.scale, smul_mul_assoc, one_mul, ← SLaw.scale,
      SLaw.call_scale _ b.pos.le, a.slope_call]

theorem liftPrice_rr (u : U ≤ (v.bred T A).full) (b : W.Register B) :
    v.liftPrice T (A * B) (U ⊛ (v.bred T B).full) =
      v.liftPrice T A U := by
  have d := v.bundle_toward r.tnonneg r.bundle u
  have h : U ⊛ (v.bred T B).full ≤ (v.bred T (A * B)).full := by
    rw [v.bred_mul r.tnonneg]
    exact Cut.rmul_le_full u le_rfl
  rw [(r.rr b).liftPrice_formula h, r.liftPrice_formula u,
      v.toward_mul_right r.tnonneg r.bundle u b.bundle, r_mul,
      ← v.bar_full r.tnonneg b.bundle,
      r.normal.bmass_rmul_bar r.tnonneg r.bundle u ⟨b.bundle,le_rfl⟩,
      Ob.len_full, rk_H, ← (d.mul b.bundle).slope_call, W.slope_mul d b.bundle,
      mul_comm (W.slope _), cyl_call d b]
  have ha := r.register.pos
  have hb := b.pos
  have ht := r.tpos
  field_simp

theorem liftPrice_ll (u : U ≤ (v.bred T A).full) (b : W.Register B) :
    v.liftPrice T (B * A) ((v.bred T B).full ⊛ U) =
      v.liftPrice T A U := by
  have d := v.bundle_toward r.tnonneg r.bundle u
  have h : (v.bred T B).full ⊛ U ≤ (v.bred T (B * A)).full := by
    rw [v.bred_mul r.tnonneg]
    exact Cut.rmul_le_full le_rfl u
  rw [(r.ll b).liftPrice_formula h, r.liftPrice_formula u,
      v.toward_mul_left r.tnonneg b.bundle r.bundle u, r_mul,
      ← v.bar_full r.tnonneg b.bundle,
      r.normal.bmass_bar_rmul r.tnonneg ⟨b.bundle,le_rfl⟩ r.bundle u,
      Ob.len_full, rk_H, ← (b.bundle.mul d).slope_call, W.slope_mul b.bundle d,
      cyl_call d b]
  have ha := r.register.pos
  have hb := b.pos
  have ht := r.tpos
  field_simp

end OAI.NumberTheory.BSD.RADCOM.Coh.Place.Rate
