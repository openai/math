module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.BundleForm
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.BundleSections

/-!
# Seed section

A nonzero section of V tensor the FlagLine line, from `SeparatingForms`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {x : C.T}

variable {L : FlagLine s} {f : s.D → Matrix s.n L.m ℂ}

lemma markSection_mul (C : SNCModel V) (a : C.T → ℂ) (v : C.T → s.n → ℂ) (d) :
    C.markSection (fun y => a y • v y) d = a (C.p d) • C.markSection v d :=
  mulVec_smul ..

private lemma cancel {n m : Type} {a b : n → ℂ} {c : m → ℂ} (hc : c ≠ 0)
    (h : vecMulVec a c = vecMulVec b c) : a = b := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hc
  funext i
  exact mul_right_cancel₀ hj (congrArg (fun A => A i j) h)

private lemma unpack (hf : L.VForm V.Γ f) (C : SNCModel V) (x : C.T) :
    ∃ w, C.HV w x ∧ ∀ᶠ d in C.above x,
      vecMulVec (C.markSection w d) (C.beam L (C.lineTransition L x) d) = f d := by
  let u (d : s.D) (i : s.n) := C.under L x (fun d => f d i) d
  let b := C.beam L (C.lineTransition L x)
  have e : ∀ᶠ d in C.above x, vecMulVec (u d) (b d) = f d := by
    filter_upwards [eventually_all.mpr fun i => C.lineTransition_under L (.of_forall fun d => hf.row d i)]
      with d hd
    ext i j
    exact congrFun (hd i) j
  have ext : C.HV (C.sew u) x ∧ C.markSection (C.sew u) =ᶠ[C.above x] u := by
    apply sew_extends
    · simp only [regAt_pi,eventually_all]
      exact fun i => C.hol_under L (.of_forall fun d => RegAt.pi (hf.hol d i))
    · exact Soft.pi fun i => C.soft_under L (Soft.pi fun j =>
        (((s.mod_iff).mp hf.moderate).entry i j).mono le_top)
    · have n := (C.hl_lineTransition L x).eventually_ne (C.lineTransition_ne L x)
      filter_upwards [e,C.tendsto_above x |>.eventually n,eq_above_fiber e]
        with d ed hd e' g hg
      have ne : b (g • d) ≠ 0 := by
        unfold b
        rw [Ne,C.beam_zero_iff,C.p_smul hg]
        exact hd
      apply cancel ne
      rw [e' _ (C.p_smul hg d),hf.eqvt g hg,← ed,mul_vecMulVec,vecMulVec_mul,
        vecMul_transpose,show b (g • d) = _ from C.beam_smul L _ hg d]
  refine ⟨_,ext.1,?_⟩
  filter_upwards [e,ext.2] with d hd eq
  rw [eq]; exact hd

lemma seed (h : SeparatingForms s V.Γ) (C : SNCModel V) :
    ∃ (L : FlagLine s) (v : C.T → s.n → ℂ), (∃ x, v x ≠ 0) ∧
      ∀ x, C.HV (fun y => (C.lineTransition L x y)⁻¹ • v y) x := by
  obtain ⟨L,f,hf,d,hd⟩ := h.1
  choose w hv e using unpack hf C
  refine ⟨L,fun x => w x x,⟨C.p d,?_⟩,?_⟩
  · intro n
    dsimp only at n
    apply hd
    rw [← C.self_above (e _),markSection,n,mulVec_zero,zero_vecMulVec]
  · intro x
    apply (hv x).congr
    filter_upwards [(hv x).eventually,(C.hl_lineTransition L x).eventually,
      (C.hl_lineTransition L x).eventually_ne (C.lineTransition_ne L x),C.eventually_eventually (e x)]
      with y hy hw hn he
    suffices w x y = (C.lineTransition L y y / C.lineTransition L x y) • w y y by
      rwa [C.lineTransition_self,one_div] at this
    apply hy.ext ((hv y).smul ((C.hl_lineTransition L y).ratio hw hn))
    filter_upwards [he,e y,(C.tendsto_above y).eventually (hw.eventually_ne hn)]
      with d e₁ e₂ h
    have n := mt (C.beam_zero_iff L _ _).mp h
    rw [markSection_mul]
    apply cancel n
    rw [smul_vecMulVec,← vecMulVec_smul,
      ← C.beam_mul L (div_mul_cancel₀ (C.lineTransition L y (C.p d)) h).symm,
      e₁,e₂]

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
