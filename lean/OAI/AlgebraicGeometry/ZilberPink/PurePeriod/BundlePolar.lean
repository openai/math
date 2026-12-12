module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.BundleSections
import OAI.NumberTheory.Transcendence.Groups.RSys.Polarization

/-!
# Polarization on the extension
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

lemma PureDomain.isom_rat (s : PureDomain) {g} (hg : g ∈ s.H) :
    (s.r g)ᵀ * s.B.Q * s.r g = s.B.Q := by
  rw [← (s.r_rat g hg).conjTranspose_eq]
  exact s.isom g

open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {x : C.T}

def Q (C : SNCModel V) (x : C.T) : Mat s.n :=
  C.extendValue (fun d => (C.anchor x d)ᵀ * s.B.Q * C.anchor x d) x

def gram (C : SNCModel V) (x : C.T) (e : Mat s.n) := eᵀ * C.Q x * e

variable {t : s.D → Mat s.n}

private lemma geq {g} (hg : g ∈ V.Γ) {d}
    (h : t (g • d) = s.r g * t d) :
    (t (g • d))ᵀ * s.B.Q * t (g • d) = (t d)ᵀ * s.B.Q * t d := by
  rw [h, transpose_mul,mul_assoc (t d)ᵀ,mul_assoc (t d)ᵀ,← mul_assoc _ (s.r g),
    s.isom_rat (V.rat hg),mul_assoc]

lemma BoundaryFrame.gram (h : C.BoundaryFrame t x) :
    C.Covered (fun d => (t d)ᵀ * s.B.Q * t d) x ∧
    C.Covered (fun d => ((t d)ᵀ * s.B.Q * t d)⁻¹) x := by
  let u d := (t d)ᵀ * s.B.Q * t d
  have hol : ∀ᶠ d in C.above x, HolAt u d :=
    h.hol.mono fun _ a => (a.lit_transpose.lit_matmul (regAt_const (c := s.B.Q))).lit_matmul a
  have eq : ∀ᶠ d in C.above x, ∀ g ∈ V.Γ, u (g • d) = u d :=
    h.eqvt.mono fun _ a g hg => geq hg (a g hg)
  refine ⟨covered_of_soft hol ((h.soft.transpose.mul (.const _)).mul h.soft) eq,
    covered_of_soft ((hol.and h.unit).mono fun d hd => hd.1.lit_matInv
      ((((isUnit_transpose _).mpr hd.2).mul s.B.isUnit).mul hd.2)) ?_
      (eq.mono fun _ a g hg => congrArg Inv.inv (a g hg))⟩
  simp only [Matrix.mul_inv_rev,← transpose_nonsing_inv]
  exact h.soft_inv.mul ((Soft.const _).mul h.soft_inv.transpose)

section
variable (C)

lemma Q_limit (x : C.T) :
    Tendsto (fun d => (C.anchor x d)ᵀ * s.B.Q * C.anchor x d) (C.above x) (𝓝 (C.Q x)) :=
  (C.boundaryFrame_anchor x).gram.1.tendsto

lemma Q_interior (d) :
    C.Q (C.p d) = (C.gauge d)ᵀ * s.B.Q * C.gauge d :=
  (C.boundaryFrame_anchor _).gram.1.value

lemma Q_unit (x : C.T) : IsUnit (C.Q x) :=
  .of_mul_eq_one _ (tendsto_nhds_unique ((C.Q_limit x).mul (C.boundaryFrame_anchor x).gram.2.tendsto)
    (tendsto_const_nhds.congr' ((C.boundaryFrame_anchor x).unit.mono fun _ hu =>
      (mat_mul_inv ((((isUnit_transpose _).mpr hu).mul s.B.isUnit).mul hu)).symm)))

lemma gram_mark (e : C.T → Mat s.n) (d) :
    (C.mark e d)ᵀ * s.B.Q * C.mark e d = C.gram (C.p d) (e (C.p d)) := by
  rw [gram,C.Q_interior,mark,transpose_mul]
  simp only [mul_assoc]

lemma gram_mul (x) (e f) :
    C.gram x (e*f) = fᵀ * C.gram x e * f := by
  rw [gram,gram,transpose_mul]
  simp only [mul_assoc]

lemma gram_unit {x} {e} (h : IsUnit e) : IsUnit (C.gram x e) :=
  (((isUnit_transpose _).mpr h).mul (C.Q_unit _)).mul h

end

private lemma gram_aux (Q A F : Mat s.n) (h : IsUnit A) :
    (A⁻¹ * F)ᵀ * (Aᵀ * Q * A) * (A⁻¹ * F) = Fᵀ * Q * F := by
  rw [mul_assoc, mul_assoc (Aᵀ * Q), mir h, mul_assoc Aᵀ,
    ← mul_assoc, ← transpose_mul, mir h, mul_assoc]

lemma Frame.gram_limit {e} (h : C.Frame e x) :
    Tendsto (fun d => (C.mark e d)ᵀ * s.B.Q * C.mark e d) (C.above x)
      (𝓝 (C.gram x (e x))) :=
  (((((show Continuous (fun A : Mat s.n => Aᵀ) from by fun_prop).tendsto _).comp h.tendsto).mul (C.Q_limit x)).mul h.tendsto).congr'
    ((C.boundaryFrame_anchor x).unit.mono fun _ => gram_aux _ _ _)

lemma Frame.gram {e} (h : C.Frame e x) :
    HolAt (fun y => C.gram y (e y)) x :=
  h.boundaryFrame.gram.1.hol (h.eventually.mono fun _ hy => hy.gram_limit)

def bil (C : SNCModel V) (x : C.T) (v w : s.n → ℂ) :=
  v ⬝ᵥ C.Q x *ᵥ w

section
variable (C)

lemma bil_mul (x) (e) (v w) :
    C.bil x (e *ᵥ v) (e *ᵥ w) = v ⬝ᵥ C.gram x e *ᵥ w := by
  rw [gram,bil,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec v,
    vecMul_transpose]

lemma bil_markSection (d) (v w) :
    C.markSection v d ⬝ᵥ s.B.Q *ᵥ C.markSection w d = C.bil (C.p d) (v (C.p d)) (w (C.p d)) := by
  rw [bil, C.Q_interior, markSection, markSection, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec (v _), vecMul_transpose]

lemma gram_bil (x) (e) (i j) :
    C.gram x e i j = C.bil x (e.col i) (e.col j) := by
  rw [gram,mul_assoc]
  rfl

end

lemma HV.bil {v w} (hv : C.HV v x) (hw : C.HV w x) :
    HolAt (fun y => C.bil y (v y) (w y)) x := by
  have h := C.frame_origin x
  have hg := h.gram.lit_mulVec (hw h)
  exact (RegAt.sum (s := Finset.univ) fun i _ => ((hv h).apply i).mul (hg.apply i)).congr
    (h.eventually.mono fun y hy => (C.bil_mul _ _ _ _).symm.trans
      (by rw [miv hy.unit,miv hy.unit]))

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
