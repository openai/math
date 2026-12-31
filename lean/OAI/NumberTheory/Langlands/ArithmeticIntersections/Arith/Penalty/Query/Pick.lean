module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Price
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentDefs
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.WireSys.Sample
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Query.Dist
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-! Removing padding when search optimum is attained -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty

open scoped Ac
open Bundle

namespace Query

open WireSys
variable {R : Arith} {q : Query R} {U V : R.Bundle} {l m : ℝ}
local notation "S" => ofCategory R.G
local notation "c12" => TensorPP.cyl12 (WireSys.ten S)
local notation "c13" => TensorPP.cyl13 (WireSys.ten S)

section amp
variable [ChargeTensorAPI] [Ambient R]

theorem Fit.append {T} (h : q.Fit l m U T) (hv : V.Neutral) :
    q.Fit l m (U.tensor V) (c12 V.gen T) := by
  have d : (q.P.tensor (U.tensor V)).d (c12 V.gen T) =
      (V.rank : EReal) * (q.P.tensor U).d T := by
    change (q.P.tensor (U.tensor V)).d
      ((tAssoc q.P.gen U.gen V.gen).hom.push ((tRight V.gen).sub T)) = _
    rw [← map_tAssoc_hom, d_push, hv.d_tRight]
    exact satMono_of_isIso ((q.P.tensor U).tensor V) (q.P.tensor (U.tensor V)) (IsoA.hom_isIso _)
  have f : q.err (c12 V.gen T) = q.err T * V.rank := by
    rw [err, err, (S).replicaDist_cyl12, mass, div_mul_eq_mul_div]
    rfl
  rw [Fit, d, f, dPlus_r U hv, rank_product]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (nonneg_rank V)))
  rw [← EReal.coe_mul]
  exact le_of_eq (congrArg _ (by ring))

theorem Fit.other {T} (h : q.Fit l m U T) (hu : U.Neutral) :
    q.Fit l m (U.tensor U) (c13 U.gen T) := by
  have d : (q.P.tensor (U.tensor U)).d (c13 U.gen T) =
      (q.P.tensor (U.tensor U)).d (c12 U.gen T) := by
    let e := (tLeft q.P.obj).iso (tBraid U.obj U.obj)
    have g := d_push _ _ (satMono_of_isIso (q.P.tensor (U.tensor U))
      (q.P.tensor (U.tensor U)) e.hom_isIso) (c12 U.gen T)
    rw [show e.hom = _ ⊗ₐ (tBraid U.obj U.obj).hom from rfl,
      map_tensor, map_aid, map_tBraid_hom] at g
    exact g
  have f : q.err (c13 U.gen T) = q.err (c12 U.gen T) := by
    rw [err, err, (S).replicaDist_cyl13, (S).replicaDist_cyl12]
  rw [Fit, d, f]
  exact h.append hu

end amp

section merge
variable [Coherent R] (best : ∀ a b, q.Post l a b → a ≤ m)
  (hu : U.Neutral) (hr : U.rank = 1)
include hu hr

private theorem one_iff {T} :
    q.Fit l m U T ↔ ↑(m + l * q.err T) ≤ (q.P.tensor U).d T := by
  rw [Fit, hr, dPlus_zero hu, mul_zero, mul_one, add_zero]

include best
private theorem cap (T : (q.P.tensor U).Cut) :
    (q.P.tensor U).d T ≤ ↑(m + l * q.err T : ℝ) := by
  by_contra! h
  obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real h
  rw [EReal.coe_lt_coe_iff] at hb
  have fit : q.Fit l (b - l * q.err T) U T := by
    rw [one_iff hu hr, sub_add_cancel]
    exact hb'.le
  have := best _ _ ⟨U, T, hu, hr, fit, le_rfl⟩
  linarith

private theorem join_fit (hl : 0 ≤ l) {T T'}
    (h : q.Fit l m U T) (h' : q.Fit l m U T') :
    q.Fit l m U (T ⊔ T') := by
  rw [one_iff hu hr] at h h' ⊢
  have e : q.err (T ⊔ T') + q.err (T ⊓ T') ≤ q.err T + q.err T' := by
    unfold err
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right ((S).replicaDist_submod ..) q.hw.le

  apply (EReal.addLECancellable_coe (m + l * q.err (T ⊓ T'))).add_le_add_iff_right.mp
  apply le_trans _ (add_le_add le_rfl (cap best hu hr _))
  apply le_trans _ ((add_le_add h h').trans (d_add_d_le ..))
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith only [mul_le_mul_of_nonneg_left e hl]
end merge


private theorem replica {P H : R.G} (u : Sb (P ⊗ₒ H))
    (h : c12 H u = c13 H u) : ReplicaCut u := by
  -- As for wires in ../../WireAttain
  let W := S
  let x := W.ten.cyl H u
  let a := tAssoc P H H
  let b := (IsoA.refl P).tensor (tBraid H H)
  change W.map a.hom x = W.map b.hom (W.map a.hom x) at h
  change W.map (a.hom ≫ₐ b.hom ≫ₐ a.inv) x = x
  rw [W.map_seq, W.map_seq, ← h, W.map_inv_hom]

theorem Post.pick [ChargeTensorAPI] [Ambient R] {r : ℝ}
    (h : q.Post l m r) (hl : 0 ≤ l)
    (best : ∀ a b, q.Post l a b → a ≤ m)
    (long : ∀ b, q.Post l m b → b ≤ r)
    (desc : R.DescendsCuts) :
    ∃ Y, q.Hit l m Y := by
  obtain ⟨U, T, hu, hr, f, rt⟩ := h
  have he : (S).mass U.gen = 1 := by rw [mass]; exact hr
  have n₂ := hu.tensor hu
  have r₂ : (U.tensor U).rank = 1 := by rw [rank_product, hr, mul_one]
  have g := join_fit best n₂ r₂ hl (f.append hu) (f.other hu)
  have join := (long _ ⟨_, _, n₂, r₂, g, le_rfl⟩).trans rt
  have eq : c12 U.gen T = c13 U.gen T := by
    apply (eq_of_le_of_rk_ge le_sup_left ?_).trans (eq_of_le_of_rk_ge le_sup_right ?_).symm
    · rwa [(S).rk_cyl12, he, mul_one]
    · rwa [(S).rk_cyl13, he, mul_one]
  obtain ⟨Y, rfl⟩ := desc q.P.gen U hu (hr.symm ▸ zero_lt_one) T (replica T eq)
  rw [one_iff hu hr, hu.d_tRight, q.err_cyl, show R.rank U.gen = U.rank from rfl, hr,
    one_mul, EReal.coe_one, one_mul] at f
  exact ⟨Y, f⟩

end Query
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty
