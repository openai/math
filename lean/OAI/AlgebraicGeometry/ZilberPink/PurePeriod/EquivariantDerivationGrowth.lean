module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.EquivariantDerivation
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.NilpotentSystem

/-!
# Growth of gusts on frames

In an algebraic frame e the coefficientDeriv matrix K extends holomorphically, by a
logarithmic differential equation with nilpotent residue.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {I : Type} [Fintype I]
    {z : C.T → I → ℂ} {b : Finset I} {x : C.T}
variable [DecidableEq I] {δ : CDer} {β : s.D → Mat s.n} {d : s.D} {e : C.T → Mat s.n}

namespace EquivariantDerivation
variable (W : C.EquivariantDerivation δ)

def markedDerivative (z : C.T → I → ℂ) (e : C.T → Mat s.n) :=
  matrixDeriv (z ∘ C.p) δ W.β 0 (C.mark e)

omit [DecidableEq I] in
lemma markedDerivative_smul (hz : EtaleCoord z (C.p d)) (he : C.AF e (C.p d))
    {g} (hg : g ∈ V.Γ) :
    W.markedDerivative z e (g • d) = s.r g * W.markedDerivative z e d := by
  have eq := coefficientDeriv_pull (s.holIsoAt g d) (isoD (z := z) (by rw [C.p_smul hg]; exact hz))
    (matS δ W.β 0) (C.mark e)
  simp only [Function.comp_def,C.p_smul hg,C.mark_smul _ hg] at eq
  let a q := W.β (g • q)
  have t : (s.r g).map δ = 0 := by
    ext i j
    obtain ⟨k,hk⟩ := V.integral _ hg i j
    simp [← hk]
  refine eq.symm.trans ((matrixDeriv_mul (isoD hz) (regAt_const (c := s.r g)) he.frame.mark_hol
    δ a W.β 0).trans ?_)
  rw [matrixDeriv_const,t,zero_add,show a d = _ from rfl,W.eqvt g (V.rat hg),sub_self,zero_mul,zero_add]
  rfl

private lemma diff (hz : C.Chart z b (C.p d)) (he : C.AF e (C.p d)) (i) :
    wheel (z ∘ C.p) b i (W.markedDerivative z e) d =
      W.markedDerivative z e d * C.conn z b e i (C.p d) +
        C.mark e d * matrixDeriv z δ 0 0 (C.conn z b e i) (C.p d) := by
  have h := W.regularizedAt d hz.coord he
  have iz := isoD hz.coord
  have pg : scalarDeriv (z ∘ C.p) δ (fun q => spoke b i ((z ∘ C.p) q)) d = 0 := by
    unfold spoke
    split_ifs
    · exact coefficientDeriv_coord iz δ i
    rw [scalarDeriv_const]
    simp
  have e1 : wheel (z ∘ C.p) b i (W.markedDerivative z e) d =
      matrixDeriv (z ∘ C.p) δ W.β 0 (wheel (z ∘ C.p) b i (C.mark e)) d := by
    unfold matrixDeriv wheel markedDerivative
    rw [coefficientDeriv_smul iz (spoke_hol iz b i) (ax_hol iz h.hol i),pg,zero_smul,add_zero]
    exact congrArg _ (h.comm i)
  have e2 : wheel (z ∘ C.p) b i (C.mark e) =ᶠ[𝓝 d]
      fun q => C.mark e q * (C.conn z b e i ∘ C.p) q := by
    filter_upwards [ev_p he.eventually,ev_p hz.eventually] with q t u
    exact t.frame.wheel_mark u.sncChart i
  refine e1.trans ((coefficientDeriv_congr iz e2 _).trans
    ((matrixDeriv_mul iz h.hol (calmMD hz.coord (he.conn hz i) δ).hol δ W.β 0 0).trans ?_))
  exact congrArg (fun M => _ + C.mark e d * M)
    (coefficientDeriv_pull (C.holIsoAt d) hz.sncChart.iso (matS δ 0 0) _)

lemma coefficient (hz : C.Chart z b x) (he : C.AF e x) :
    ∃ K, HolAt K x ∧ W.markedDerivative z e =ᶠ[C.above x] fun d => C.mark e d * K (C.p d) := by
  let k d := (C.mark e d)⁻¹ * W.markedDerivative z e d
  let F := k ∘ Function.invFun C.p
  have inv d (t : C.Chart z b (C.p d)) (u : C.AF e (C.p d)) : k d = F (C.p d) := by
    obtain ⟨g,hg,h⟩ := (C.fiber _ _).mp (Function.invFun_eq (mem_range_self d)).symm
    unfold F k
    rw [Function.comp_apply,← h,C.mark_smul _ hg,W.markedDerivative_smul t.coord u hg,
        Matrix.mul_inv_rev,mul_assoc,imr (s.runit g)]
  have eq d (t : C.Chart z b (C.p d)) (u : C.AF e (C.p d)) :
      W.markedDerivative z e d = C.mark e d * F (C.p d) := by
    rw [← inv d t u]
    exact (mir u.frame.mark_unit _).symm
  let A := C.conn z b e
  let B i := matrixDeriv z δ 0 0 (A i)
  have w d (t : C.Chart z b (C.p d)) (u : C.AF e (C.p d)) :
      WheelEq z b A B F (C.p d) := by
    have hd := W.regularizedAt d t.coord u
    have ev := ev_p (t.eventually.and u.eventually)
    have hF : HolAt (F ∘ C.p) d :=
      ((hd.hol.lit_matInv u.frame.mark_unit).lit_matmul hd.good).congr
        (ev.mono fun q h => inv q h.1 h.2)
    refine ⟨(C.holIsoAt d).regAt_comp_iff.mp hF, fun i => ?_⟩
    have ed := W.diff t u i
    have eq' : W.markedDerivative z e =ᶠ[𝓝 d] fun q => C.mark e q * (F ∘ C.p) q :=
      ev.mono fun q h => eq q h.1 h.2
    rw [wheel_congr t.sncChart.isoD eq', wheel_matmul t.sncChart.isoD hd.hol hF,
        u.frame.wheel_mark t.sncChart, wheel_pull (C.holIsoAt d) t.sncChart.iso,eq d t u,
        Function.comp_apply,mul_assoc,mul_assoc,← mul_add,← mul_add] at ed
    unfold A B
    rw [sub_add_eq_add_sub,← u.frame.mark_unit.mul_right_inj.mp ed,add_sub_cancel_left]
  have ev := (hz.eventually.and he.eventually).filter_mono (finer_zar _)
  have hB i : HolAt (B i) x :=
    (DerivationCompatible.of_entry hz.sncChart.iso (fun j k => calm_reg hz.coord ((he.conn hz i).entry j k) δ)).good
  obtain ⟨K,hK,h⟩ := wheel_remove hz.sncChart.iso (fun i => (he.conn hz i).holAt) hB
    (ev.mono fun _ p => p.2.frame.nil p.1.sncChart) (f := F) (by
      filter_upwards [ev,hz.sncChart.base] with y p ey haw
      obtain ⟨d,rfl⟩ := (show y ∈ range C.p by rw [C.range_p]; exact ey.mpr haw)
      exact w d p.1 p.2)
  refine ⟨K,hK,?_⟩
  filter_upwards [(C.tendsto_above x).eventually (ev.and h),hz.sncChart.away_above]
    with d p haw
  rw [p.2 haw]
  exact eq d p.1.1 p.1.2

lemma markedDerivative_soft (hz : C.Chart z b x) (he : C.AF e x) :
    Soft (C.above x) s.radius (W.markedDerivative z e) := by
  obtain ⟨K,hK,h⟩ := W.coefficient hz he
  exact (he.frame.boundaryFrame.soft.mul (Soft.of_tendsto
    (hK.continuousAt.tendsto.comp (C.tendsto_above x)))).congr h.symm

end EquivariantDerivation
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
