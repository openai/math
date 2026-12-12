module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.LogConnectionAlg
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.RegularFrame

/-!
# Connection coefficients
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
variable [DecidableEq I] {e : C.T → Mat s.n} {N : I → Mat s.n} {v : C.T → s.n → ℂ}

/-- Connection matrix in frame e. -/
def conn (C : SNCModel V) (z : C.T → I → ℂ) (b : Finset I) (e : C.T → Mat s.n)
    (i : I) (x : C.T) : Mat s.n :=
  .of fun k j => rel e (C.nab z b i (cv e j)) x k

lemma AF.conn (h : C.AF e x) (hz : C.Chart z b x) (i) :
    MorphAt (C.conn z b e i) x :=
  morphAt_matrix_iff.mpr fun k j => (h.coord ((h.av j).nab hz i)).apply k

lemma Frame.mark_unit {d} (h : C.Frame e (C.p d)) : IsUnit (C.mark e d) :=
  C.self_above h.boundaryFrame.unit

lemma Frame.mark_hol {d} (h : C.Frame e (C.p d)) : HolAt (C.mark e) d :=
  C.self_above h.boundaryFrame.hol

lemma Frame.wheel_mark {d} (h : C.Frame e (C.p d)) (hz : C.SNCChart z b (C.p d)) (i) :
    wheel (z ∘ C.p) b i (C.mark e) d = C.mark e d * C.conn z b e i (C.p d) := by
  ext k j
  suffices (wheel (z ∘ C.p) b i (C.mark e) d).col j =
      C.mark e d *ᵥ rel e (C.nab z b i (cv e j)) (C.p d) from congrFun this k
  rw [← wheel_col hz.isoD h.mark_hol, show (fun d => (C.mark e d).col j) = C.markSection (cv e j)
    from rfl, ← markSection_nab hz (h.hv_col j),mark,rel,← mulVec_mulVec,miv h.unit]
  rfl

lemma Del.semi {f} (D : C.Del z b e N x) (hf : C.Frame f x) {i} (hi : spoke b i (z x) = 0) :
    ((e x)⁻¹ * f x) * C.conn z b f i x = N i * ((e x)⁻¹ * f x) := by
  ext k j
  suffices ((e x)⁻¹ * f x) *ᵥ rel f (C.nab z b i (cv f j)) x =
      N i *ᵥ rel e (cv f j) x from congrFun this k
  rw [← mulVec_mulVec,rel,miv hf.unit]
  change rel e _ x = _
  rw [(D.spec (hf.hv_col j) i).2,wheel,hi,zero_smul,add_zero]

lemma Frame.nil (h : C.Frame e x) (hz : C.SNCChart z b x) (v : I → ℂ)
    (hv : ∀ i, v i ≠ 0 → spoke b i (z x) = 0) :
    IsNilpotent (∑ i, v i • C.conn z b e i x) := by
  obtain ⟨e₀,N,D⟩ := hz.exists_del
  have semi : SemiconjBy ((e₀ x)⁻¹ * e x) (∑ i, v i • C.conn z b e i x)
      (∑ i, v i • N i) := by
    rw [SemiconjBy,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : v i = 0
    · simp [hi]
    rw [Matrix.mul_smul,Matrix.smul_mul,D.semi h (hv i hi)]
  have nil : IsNilpotent (∑ i, v i • N i) :=
    Commute.isNilpotent_sum (fun i _ => (D.nil i).smul _)
      fun i j _ _ => ((D.comm i j).smul_right _).smul_left _
  obtain ⟨n,hn⟩ := nil
  exact ⟨n,((mat_inv_unit D.frame.unit).mul h.unit).mul_right_inj.mp
    (by rw [(semi.pow_right n).eq,hn,zero_mul,mul_zero])⟩

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
