module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.LogConnectionAlg
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModelAlg
import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp

/-!
# Lowering operators

A high power of a log connection operator divides by
the local boundary parameter.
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

lemma HV.iter (hv : C.HV v x) (hz : C.SNCChart z b x) (i r) :
    C.HV ((C.nab z b i)^[r] v) x := by
  induction r with
  | zero => exact hv
  | succ r ih => rw [Function.iterate_succ_apply']; exact ih.nab hz i

lemma AV.iter (hv : C.AV v x) (hz : C.Chart z b x) (i r) :
    C.AV ((C.nab z b i)^[r] v) x := by
  induction r with
  | zero => exact hv
  | succ r ih => rw [Function.iterate_succ_apply']; exact ih.nab hz i

private lemma expand (D : C.Del z b e N x) (hv : C.HV v x) (i r) :
    ∃ w, HolAt w x ∧ ∀ᶠ y in 𝓝 x, rel e ((C.nab z b i)^[r] v) y =
      (N i ^ r) *ᵥ rel e v y + spoke b i (z y) • w y := by
  induction r with
  | zero => exact ⟨fun _ => 0,regAt_const, .of_forall fun _ => by simp⟩
  | succ r ih =>
    obtain ⟨w,hw,eq⟩ := ih
    have h := hv.iter D.sncChart i r
    refine ⟨_,((regAt_const (c := N i)).lit_mulVec hw).add
      (ax_hol D.sncChart.iso (h D.frame) i),?_⟩
    filter_upwards [eq,D.eventually,h.eventually] with y eq Dy hy
    rw [Function.iterate_succ_apply', (Dy.spec hy i).2, eq, pow_succ',
      mulVec_add,mulVec_mulVec,mulVec_smul,wheel,add_assoc,smul_add]

/-- A high power of a log connection operator divided by the boundary coordinate,
defined everywhere by extending from the interior where possible. -/
def lower (C : SNCModel V) (z : C.T → I → ℂ) (b : Finset I) (i : I)
    (v : C.T → s.n → ℂ) : C.T → s.n → ℂ :=
  C.sew fun d => (spoke b i (z (C.p d)))⁻¹ •
    C.markSection ((C.nab z b i)^[Fintype.card s.n + 1] v) d

lemma HV.lower (hv : C.HV v x) (hz : C.SNCChart z b x) (i) :
    C.HV (C.lower z b i v) x ∧
    spoke b i (z x) • C.lower z b i v x = (C.nab z b i)^[Fintype.card s.n + 1] v x := by
  obtain ⟨e,N,D⟩ := hz.exists_del
  obtain ⟨w,hw,eq⟩ := expand D hv i (Fintype.card s.n + 1)
  have e' : ∀ᶠ y in 𝓝 x,
      (C.nab z b i)^[Fintype.card s.n + 1] v y = spoke b i (z y) • (e y *ᵥ w y) := by
    filter_upwards [eq,D.frame.eventually] with y eq hy
    rw [pow_succ,Groups.isNilpotent_iff_pow_card.mp (D.nil i),
      zero_mul,zero_mulVec,zero_add,rel] at eq
    rw [← mulVec_smul,← eq,miv hy.unit]
  have h : C.lower z b i v =ᶠ[𝓝 x] (fun y => e y *ᵥ w y) := by
    apply D.frame.sew_eq hw
    filter_upwards [(C.tendsto_above x).eventually (e'.and hz.eventually)] with d hd
    rw [markSection,hd.1,mulVec_smul, inv_smul_smul₀ (hd.2.spoke_ne (C.p_mem d) i),
      mulVec_mulVec,mark]
  exact ⟨(D.frame.mulVec hw).congr h.symm, by rw [h.self_of_nhds,e'.self_of_nhds]⟩

lemma AV.lower (hv : C.AV v x) (hz : C.Chart z b x) (i) :
    C.AV (C.lower z b i v) x where
  hol := (hv.hol.and hz.eventually).mono fun _ hy => (hy.1.lower hy.2.sncChart i).1
  mer y := by
    obtain ⟨t,ht⟩ := inward (hv.hol.and hz.eventually)
    apply (((hv.iter hz i (Fintype.card s.n + 1)).mer y).smul
      (C.projModel.mer_of (hz.spoke_morph i) y).inv).congr (t := t)
    filter_upwards [ht] with a ha
    rw [← (ha.2.1.lower ha.2.2.sncChart i).2,
      inv_smul_smul₀ (ha.2.2.sncChart.spoke_ne ha.1 i)]

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
