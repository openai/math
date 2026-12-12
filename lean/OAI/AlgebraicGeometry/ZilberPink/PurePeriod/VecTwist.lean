module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.RegularFrame
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModelAlg

/-!
# Projective twists of the extended bundle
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
variable {e f : C.T → Mat s.n} {v w : C.T → s.n → ℂ}
variable {d k : ℕ} {a : C.T → ℂ} {i : C.ι}

variable (C) in
def strip (d : ℕ) (i : C.ι) (v : C.T → s.n → ℂ) (x : C.T) :=
  (C.projModel.v x i ^ d)⁻¹ • v x

variable (C) in
def VT (d : ℕ) (v : C.T → s.n → ℂ) (x : C.T) : Prop :=
  ∀ ⦃i⦄, C.projModel.v x i ≠ 0 → C.HV (C.strip d i v) x

lemma strip_scale (hi : C.projModel.v x i ≠ 0) (d v j) :
    (C.projModel.v x i ^ d / C.projModel.v x j ^ d) • C.strip d i v x = C.strip d j v x := by
  rw [strip, strip, ← mul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ (pow_ne_zero d hi), one_div]

lemma vt_at (hi : C.projModel.v x i ≠ 0) (h : C.HV (C.strip d i v) x) :
    C.VT d v x :=
  fun j hj => (h.smul (C.projModel.twist_v d i x hj)).congr
    ((C.projModel.open_v hi).mono fun _ hy => strip_scale hy d v j)

lemma VT.eventually (h : C.VT d v x) : ∀ᶠ y in 𝓝 x, C.VT d v y :=
  let ⟨_,hi⟩ := C.projModel.some x
  ((C.projModel.open_v hi).and (h hi).eventually).mono fun _ hy => vt_at hy.1 hy.2

lemma VT.smul (h : C.VT d v x) (ha : C.projModel.Twist k a x) :
    C.VT (k+d) (fun y => a y • v y) x :=
  fun _ hi => ((h hi).smul (ha hi)).congr (.of_forall fun y => by
    simp only [strip,pow_add,mul_inv, ← mul_smul, div_eq_mul_inv]; congr 1; ring)

variable (C) in
/-- Space of twisted sections. -/
def VO (d : ℕ) : Submodule ℂ (C.T → s.n → ℂ) where
  carrier := {v | ∀ x, C.VT d v x}
  zero_mem' _ _ _ := by
    unfold strip; simp only [Pi.zero_apply, smul_zero]; exact .zero
  add_mem' hv hw x _ hi := by
    unfold strip; simp only [Pi.add_apply,smul_add]; exact (hv x hi).add (hw x hi)
  smul_mem' c _ hv x _ hi :=
    ((hv x hi).smul (regAt_const (c := c))).congr (.of_forall fun _ => smul_comm ..)

lemma vo_smul (ha : a ∈ C.projModel.H k) (hv : v ∈ C.VO d) :
    (fun y => a y • v y) ∈ C.VO (k+d) :=
  fun y => (hv y).smul (ha y)

lemma bil_smul (C : SNCModel V) (x v w) (b c : ℂ) :
    C.bil x (b • v) (c • w) = (b*c) * C.bil x v w := by
  rw [bil,mulVec_smul,smul_dotProduct,dotProduct_smul,← mul_smul]
  rfl

lemma vo_bil (hv : v ∈ C.VO d) (hw : w ∈ C.VO k) :
    (fun y => C.bil y (v y) (w y)) ∈ C.projModel.H (d+k) :=
  fun x _ hi => ((hv x hi).bil (hw x hi)).congr (.of_forall fun y => by
    dsimp only
    rw [strip,strip,bil_smul,pow_add,div_eq_mul_inv,mul_inv,mul_comm])

lemma av_strip (hv : v ∈ C.VO d) (hi : C.projModel.v x i ≠ 0) :
    C.AV (C.strip d i v) x where
  hol := (C.projModel.zopen_v hi).mono fun y hy => hv y hy
  mer y :=
    let ⟨j,hj⟩ := C.projModel.some y
    have m := (hv y hj).mv.smul (C.projModel.mer_div
      (C.projModel.twist_v d j) (C.projModel.twist_v d i) y)
    fun _ he => (m he).congr ((C.projModel.open_v hj).mono fun _ ht => by
      dsimp only
      rw [strip_scale ht])

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
