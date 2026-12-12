module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.BundleFlagLine

/-!
# Forms as sections of the FlagLine line

The correspondence `beam` sends a section to its marking.
`extendSection` extends a Form. Thus the growth condition on Forms
encodes extension to *any* smooth projective SNC compactification,
in good frames.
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
variable {L : FlagLine s} {v w : C.T → ℂ} {e : C.T → Mat s.n}

section
variable (C L)

/-- Section in marking. -/
def beam (v : C.T → ℂ) (d : s.D) :=
  L.R (C.gauge d) *ᵥ v (C.p d) • L.baseGenerator

lemma beam_mem (v d) : C.beam L v d ∈ L.line d := by
  rw [FlagLine.line, ← C.gauge_push d, beam]
  exact (L.mem_move_iff (s.color _) (C.gauge_unit _)).mpr
    (Submodule.smul_mem _ _ L.baseGenerator_mem)

lemma beam_zero_iff (v d) : C.beam L v d = 0 ↔ v (C.p d) = 0 := by
  rw [beam,← mulVec_zero (L.R (C.gauge d)),
    (mulVec_injective_of_isUnit (L.unit (C.gauge_unit d))).eq_iff,
    smul_eq_zero, or_iff_left L.baseGenerator_ne]

lemma beam_add (v w d) :
    C.beam L (fun y => v y + w y) d = C.beam L v d + C.beam L w d := by
  rw [beam,add_smul,mulVec_add,beam,beam]

lemma beam_mul {d} {c : ℂ} (h : v (C.p d) = c * w (C.p d)) :
    C.beam L v d = c • C.beam L w d := by
  rw [beam,h,mul_smul,mulVec_smul,beam]

lemma beam_smul (v) {g} (hg : g ∈ V.Γ) (d) :
    C.beam L v (g • d) = L.R (s.r g) *ᵥ C.beam L v d := by
  rw [beam,C.gauge_smul hg,C.p_smul hg,map_mul,beam,mulVec_mulVec]

lemma beam_inv (e v d) :
    L.R ((C.mark e d)⁻¹) *ᵥ C.beam L v d = v (C.p d) • L.ray (e (C.p d)) := by
  rw [mark,Matrix.mul_inv_rev,beam,mulVec_mulVec,← map_mul,mul_assoc,
    mat_inv_mul (C.gauge_unit d),mul_one,mulVec_smul,FlagLine.ray]

end

lemma Frame.beam (h : C.Frame e x) (L : FlagLine s) (v) :
    C.beam L v =ᶠ[C.above x]
      (fun d => L.R (C.mark e d) *ᵥ v (C.p d) • L.ray (e (C.p d))) := by
  filter_upwards [(C.tendsto_above x).eventually h.eventually] with d hd
  rw [SNCModel.beam,mark,map_mul,← mulVec_mulVec,L.carry hd.unit]

lemma HL.soft (hv : C.HL L v x) : Soft (C.above x) s.radius (C.beam L v) := by
  have h := C.frame_origin x
  exact ((h.boundaryFrame.soft.lamp L).mulVec
    (.of_tendsto ((hv h).continuousAt.tendsto.comp (C.tendsto_above x)))).congr
      (h.beam L v).symm

lemma HL.hol {d} (hv : C.HL L v (C.p d)) : HolAt (C.beam L v) d := by
  have h := C.frame_origin (C.p d)
  exact (((L.hol _).comp (C.self_above h.boundaryFrame.hol)).lit_mulVec
    ((hv h).comp (C.holIsoAt d).holAt)).congr ((h.beam L v).symm.filter_mono (C.nhds_le d))

lemma beam_form (hv : ∀ x, C.HL L v x) : L.Form V.Γ (C.beam L v) where
  mem := C.beam_mem L v
  eqvt _ hg := C.beam_smul L v hg
  hol _ := (hv _).hol
  moderate := s.mod_iff.mpr (Soft.compact C.p fun x => (hv x).soft.mono inf_le_right)

section
variable (C L)

/-- Read scalar coefficient relative to lineTransition. -/
def under (x : C.T) (f : s.D → L.m → ℂ) (d : s.D) :=
  L.baseFunctional (L.R ((C.mark (C.origin x) d)⁻¹) *ᵥ f d)

/-- Section from a Form. -/
def extendSection (f : s.D → L.m → ℂ) (x : C.T) :=
  C.extendValue (C.under L x f) x

lemma under_lineTransition (x : C.T) :
    ∀ᶠ d in C.above x, C.under L x (C.beam L (C.lineTransition L x)) d = 1 := by
  filter_upwards [(C.tendsto_above x).eventually (C.lineTransition_ray L x)] with d h
  rw [under,C.beam_inv,h,L.baseFunctional_baseGenerator]

variable {f : s.D → L.m → ℂ}

lemma lineTransition_under (hf : ∀ᶠ d in C.above x, f d ∈ L.line d) :
    ∀ᶠ d in C.above x, C.under L x f d • C.beam L (C.lineTransition L x) d = f d := by
  filter_upwards [hf,C.under_lineTransition L x] with d hd e
  rw [under] at e
  have n : C.beam L (C.lineTransition L x) d ≠ 0 := by
    intro h
    rw [h, mulVec_zero, map_zero] at e
    exact zero_ne_one e
  obtain ⟨c,hc⟩ := L.line_mul (C.beam_mem L _ d) n hd
  rw [under,← hc,mulVec_smul,map_smul,e,smul_eq_mul,mul_one]

lemma hol_under (hf : ∀ᶠ d in C.above x, HolAt f d) :
    ∀ᶠ d in C.above x, HolAt (C.under L x f) d := by
  have h := (C.frame_origin x).boundaryFrame
  filter_upwards [h.hol,h.unit,hf] with d a b hd
  exact (((L.hol _).comp (a.lit_matInv b)).lit_mulVec hd).lit_clm L.baseFunctional

lemma soft_under (hf : Soft (C.above x) s.radius f) :
    Soft (C.above x) s.radius (C.under L x f) :=
  (((C.frame_origin x).boundaryFrame.soft_inv.lamp L).mulVec hf).clm L.baseFunctional

end

variable {f : s.D → L.m → ℂ}

lemma HL.read (hv : C.HL L v x) (h : f =ᶠ[C.above x] C.beam L v) :
    C.extendSection L f x = v x := by
  have t := ((hv (C.frame_origin x)).lit_clm L.baseFunctional).continuousAt
  apply Filter.Tendsto.limUnder_eq
  have e : L.baseFunctional (v x • L.ray (C.origin x x)) = v x := by
    simp [FlagLine.ray,C.origin_self,L.baseFunctional_baseGenerator]
  refine Eq.mp (congrArg (fun a => Tendsto (C.under L x f) (C.above x) (𝓝 a)) e)
    ((t.tendsto.comp (C.tendsto_above x)).congr' ?_)
  filter_upwards [h] with d hd
  rw [under,hd,C.beam_inv]
  rfl

lemma HL.extendSection (hv : C.HL L v x) (h : f =ᶠ[C.above x] C.beam L v) :
    C.extendSection L f =ᶠ[𝓝 x] v :=
  (hv.eventually.and (C.eventually_eventually h)).mono fun _ hy => hy.1.read hy.2

lemma HL.ext (hv : C.HL L v x) (hw : C.HL L w x)
    (h : C.beam L v =ᶠ[C.above x] C.beam L w) : v x = w x :=
  (hv.read (.refl _ _)).symm.trans (hw.read h)

private lemma from_form (C : SNCModel V) (h : L.Form V.Γ f) (x : C.T) :
    C.HL L (C.extendSection L f) x ∧ f =ᶠ[C.above x] C.beam L (C.extendSection L f) := by
  have cover : C.Covered (C.under L x f) x := by
    refine covered_of_soft (C.hol_under L (.of_forall h.hol))
      (C.soft_under L (h.soft.mono le_top)) (.of_forall fun d g hg => ?_)
    rw [under, C.mark_smul _ hg, h.eqvt _ hg, Matrix.mul_inv_rev,
      mulVec_mulVec, ← map_mul,mul_assoc,mat_inv_mul (s.runit _),mul_one,under]
  obtain ⟨a,ha,eq⟩ := cover
  have b := (C.hl_lineTransition L x).mul ha
  have e : f =ᶠ[C.above x] C.beam L (fun y => a y * C.lineTransition L x y) := by
    filter_upwards [eq,C.lineTransition_under L (.of_forall h.mem)] with d hd hu
    rw [C.beam_mul L (w := C.lineTransition L x) rfl,← hd,hu]
  have he := b.extendSection e
  refine ⟨b.congr he.symm,e.trans ?_⟩
  filter_upwards [(C.tendsto_above _).eventually he] with d hd
  rw [beam,beam,hd]

lemma hl_extendSection (C : SNCModel V) (h : L.Form V.Γ f) (x : C.T) :
    C.HL L (C.extendSection L f) x := (C.from_form h x).1

lemma beam_extendSection (C : SNCModel V) (h : L.Form V.Γ f) :
    C.beam L (C.extendSection L f) = f :=
  funext fun _ => C.self_above (C.from_form h _).2.symm

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
