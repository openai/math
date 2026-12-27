module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Spine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Test

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec.Ports CategoryTheory

open P3.Stars BSDSpec
open scoped ContDiff
namespace SpineImpl

variable (w : Window)

theorem regular :
    SAC.Regular (fun _ : Gal(ℚ/ℚ) => w) := by
  let f := fun t : ℝ => Real.exp (t/2) * w t
  have hf : ContDiff ℝ ∞ f :=
    ContDiff.mul (by fun_prop) w.smooth
  have cf : HasCompactSupport f := w.compact.mul_left
  refine ⟨fun _ => hf, 1, by norm_num, fun n => ?_⟩
  have ci : HasCompactSupport (iteratedDeriv n f) := by
    induction n with
    | zero => simpa using cf
    | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv
  have h := hf.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)
  have h₂ := h.abs.mul ((continuous_const.mul continuous_abs).rexp)
    (g := fun t => Real.exp (1 * |t|))
  have c₂ := ci.abs.mul_right
    (f' := fun t => Real.exp (1 * |t|))
  obtain ⟨C,hC⟩ := h₂.bddAbove_range_of_hasCompactSupport c₂
  refine ⟨C, fun _ t => ?_⟩
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact hC ⟨t,rfl⟩

def seam : SAC.Seam :=
  @SAC.lift ℚ _ _ (IsGalois.self ℚ) (Algebra.ofId ℚ SAC.Qbar) _ (regular w)

lemma compact : SAC.Seam.Compact (seam w) := by
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp w.compact.isBounded
  exact ⟨M, fun t _ ht => by
    have h : t ∈ tsupport (w : ℝ → ℝ) := subset_closure ht
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hM h⟩

def shape (B : Basin) (a : Test) (I : Finset ℝ)
    (h : a.face.map B.axis ⊆ I) : Laurent.Shape I where
  face := ((route B).obj a).val.face
  sub := h
  root := ((route B).obj a).val.root
  root_mem := ((route B).obj a).val.root_mem
  seam i := seam (((route B).obj a).val.wind i ())
  compact _ := compact _
  nonneg i z := (((route B).obj a).val.wind i ()).nonneg z.1

theorem short (B : Basin) (a : Test) (I : Finset ℝ)
    (h : a.face.map B.axis ⊆ I) : (shape B a I h).Short (1/2) := by
  intro i hi
  obtain ⟨l,r,k,hk⟩ := ((route B).obj a).prop.2 i hi
  exact ⟨l,r,k,fun _ => hk ()⟩

lemma reach (S : Finset Nat.Primes) : 1/2 ≤ Laurent.reach S := by
  obtain ⟨p,h⟩ := S.exists_notMem
  have : Nonempty {p : Nat.Primes // p ∉ S} := ⟨⟨p,h⟩⟩
  refine le_ciInf fun q =>
    le_trans ?_ (Real.log_le_log (x := 2) (by norm_num) (by exact_mod_cast q.val.prop.two_le))
  exact le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num))

end SpineImpl

open SpineImpl

/-- `P3.Spec.spokes ((spine B).shape a I h)` is definitionally
`((route B).obj a).val.uniform`. -/
def spine (B : Basin) : Spine B.axis where
  shape := shape B
  face _ _ _ := rfl
  root _ _ _ := rfl
  wind a _ _ i _ t := route_wind B a i () t
  wind_off a I h i hi g t := by
    change ((route B).obj a).val.wind i () t = _
    rw [route_test, Aster.rename_wind_of_notMem _ _ hi]; rfl
  short := short B
  ok a I h S _ m := by
    cases m with
    | glob =>
      exact ⟨fun i => ⟨IsLocallyConstant.const ((shape B a I h).wind i 1), fun _ => rfl⟩, fun i hi =>
        let ⟨_,_,k,hk⟩ := short B a I h i hi
        ⟨_,_,k.trans_le (reach S),hk⟩⟩
    | laur => trivial
  mono h := by
    have k := leOfHom ((route B).map (homOfLE h))
    exact ⟨k.1, fun t d _ => @k.2 ⟨t,d,fun _ => ()⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
