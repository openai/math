module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.RegularFrame
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.LineTwists
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.LineGeneration
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModelAlg

/-!
# Regularity of the FlagLine and Forms in algebraic frames
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG

def FlagLine.flash {s : PureDomain} (L : FlagLine s) (A : Mat s.n) (j : L.m) :=
  (L.ray A j)⁻¹ • L.ray A

lemma Mer.lamp {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]
    {x : X} {s : PureDomain} {e : X → Mat s.n} (h : Mer e x) (L : FlagLine s) :
    Mer (fun y => L.R (e y)) x := by
  refine matrix fun i j => ?_
  obtain ⟨p,hp⟩ := L.polynomial i j
  simp_rw [← hp,← MvPolynomial.aeval_eq_eval]
  exact poly (fun _ => h.entry _ _) p

namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {x : C.T}
variable {e : C.T → Mat s.n} {L : FlagLine s} {v : C.T → ℂ} {d : ℕ}

lemma plus_zero (h : ∀ y, C.HL L v y) : C.LPlus L 0 v :=
  fun y _ _ => by
    simp only [pow_zero,div_one]
    exact (h y).ratio (C.hl_lineTransition L y) (C.lineTransition_ne L y)

lemma LPlus.hl (h : C.LPlus L d v) {i} (hi : C.projModel.v x i ≠ 0) :
    C.HL L (fun y => v y / C.projModel.v y i ^ d) x := by
  have f := C.hl_lineTransition L x
  apply (f.mul (h x hi)).congr
  filter_upwards [f.eventually_ne (C.lineTransition_ne L x)] with y hy
  rw [div_right_comm,div_mul_cancel₀ _ hy]

namespace AF

lemma plus (h : C.AF e x) (hv : C.LPlus L d v) {i} (hi : C.projModel.v x i ≠ 0) :
    MorphAt (fun y => (v y / C.projModel.v y i ^ d) • L.ray (e y)) x := by
  refine .pi fun k => C.projModel.gaga (fun y => Mer.apply ?_ k)
    ((h.eventually.and (C.projModel.zopen_v hi)).mono fun _ hy =>
      ((hv.hl hy.2) hy.1.frame).apply k)
  obtain ⟨j,hj⟩ := C.projModel.some y
  have f := C.frame_origin y
  have r := C.projModel.mer_div (C.projModel.twist_v d j) (C.projModel.twist_v d i) y
  apply (r.smul (((h.mer_inv f).lamp L).mulVec ((hv.hl hj) f).lit_mer)).congr
  filter_upwards [C.projModel.open_v hj,f.eventually] with t ht ft
  rw [L.pass ft.unit, ← mul_smul, mul_comm, ← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero d ht)]

lemma lamp (h : C.AF e x) (hv : ∀ y, C.HL L v y) :
    MorphAt (fun y => v y • L.ray (e y)) x := by
  obtain ⟨_,hi⟩ := C.projModel.some x
  simpa using h.plus (plus_zero hv) hi

lemma light (h : C.AF e x) (L : FlagLine s) :
    ∃ v : C.T → ℂ, v x ≠ 0 ∧ MorphAt (fun y => v y • L.ray (e y)) x :=
  let ⟨_,hi⟩ := C.projModel.some x
  let ⟨d,hd⟩ := (C.plus L).exists
  let ⟨_,hv,n⟩ := hd x
  ⟨_, div_ne_zero n (pow_ne_zero d hi), h.plus hv hi⟩

variable {j : L.m}

lemma ray_open (h : C.AF e x) (hj : L.ray (e x) j ≠ 0) :
    ∀ᶠ y in znhds x, L.ray (e y) j ≠ 0 :=
  let ⟨_,n,hv⟩ := h.light L
  (eventually_ne (hv.apply j) (mul_ne_zero n hj)).mono fun _ hy => right_ne_zero_of_mul hy

lemma flash (h : C.AF e x) (hj : L.ray (e x) j ≠ 0) :
    MorphAt (fun y => L.flash (e y) j) x := by
  obtain ⟨_,n,hv⟩ := h.light L
  refine .pi fun k => ((hv.apply k).div (hv.apply j) (mul_ne_zero n hj)).congr ?_
  filter_upwards [eventually_ne (hv.apply j) (mul_ne_zero n hj)] with y hy
  simpa only [FlagLine.flash,Pi.smul_apply,smul_eq_mul, ← div_eq_inv_mul] using
    mul_div_mul_left _ _ (left_ne_zero_of_mul hy)

end AF
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
