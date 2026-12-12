module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.VecTwist
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FrameCover
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModelChow
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModelAlg
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SectionGerms

/-!
# Generation in a twist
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

structure TwistGeneration (C : SNCModel V) (d : ℕ) (e : C.T → Mat s.n) (x : C.T) : Prop where
  vo (j) : cv e j ∈ C.VO d
  unit : IsUnit (e x)

def Generates (C : SNCModel V) (d : ℕ) : Prop :=
  ∀ x, ∃ e, C.TwistGeneration d e x

def stripM (C : SNCModel V) (d : ℕ) (i : C.ι) (e : C.T → Mat s.n) (x : C.T) :=
  (C.projModel.v x i ^ d)⁻¹ • e x

lemma smul_unit {c : ℂ} {n : Type} [Fintype n] [DecidableEq n] {M : Mat n}
    (hc : c ≠ 0) (hu : IsUnit M) : IsUnit (c • M) := by
  rw [isUnit_iff_isUnit_det,det_smul]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hc)).mul ((isUnit_iff_isUnit_det _).mp hu)

namespace TwistGeneration

lemma af (h : C.TwistGeneration d e x) (hi : C.projModel.v x i ≠ 0) :
    C.AF (C.stripM d i e) x :=
  ⟨fun j => av_strip (h.vo j) hi, smul_unit (inv_ne_zero (pow_ne_zero d hi)) h.unit⟩

lemma eventually (h : C.TwistGeneration d e x) : ∀ᶠ y in znhds x, C.TwistGeneration d e y := by
  obtain ⟨i,hi⟩ := C.projModel.some x
  filter_upwards [(h.af hi).eventually,C.projModel.zopen_v hi] with y hy hi
  refine ⟨h.vo, ?_⟩
  simpa only [stripM,smul_inv_smul₀ (pow_ne_zero d hi)] using
    smul_unit (pow_ne_zero d hi) hy.unit

lemma mono (h : C.TwistGeneration d e x) (le : d ≤ k) : ∃ f, C.TwistGeneration k f x := by
  obtain ⟨i,hi⟩ := C.projModel.some x
  rw [← Nat.sub_add_cancel le]
  exact ⟨fun y => C.projModel.v y i ^ (k-d) • e y,
    fun j => vo_smul (C.projModel.twist_v _ _) (h.vo j),
    smul_unit (pow_ne_zero _ hi) h.unit⟩

def pairing (h : C.TwistGeneration d e x) (k : ℕ) :
    C.VO k →ₗ[ℂ] (s.n → C.projModel.H (d+k)) where
  toFun v j := ⟨_,vo_bil (h.vo j) v.property⟩
  map_add' _ _ := funext fun _ => Subtype.ext (funext fun y => by
    change C.bil y _ (_ + _) = C.bil y _ _ + C.bil y _ _
    simp only [bil,mulVec_add,dotProduct_add])
  map_smul' c _ := funext fun _ => Subtype.ext (funext fun y => by
    change C.bil y _ (c • _) = c • C.bil y _ _
    rw [bil,mulVec_smul,dotProduct_smul]; rfl)

lemma inj (h : C.TwistGeneration d e x) (k : ℕ) : Function.Injective (h.pairing k) := by
  intro v w eq
  have hv := (v-w).property
  apply Subtype.ext
  apply sub_eq_zero.mp
  refine vo_zero (x := x) hv ?_
  have en : h.pairing k (v-w) = 0 := by rw [map_sub,eq,sub_self]
  filter_upwards [h.eventually.filter_mono nhds_le_znhds] with y hy
  apply mulVec_injective_iff_isUnit.mpr (C.Q_unit y)
  apply mulVec_injective_iff_isUnit.mpr ((isUnit_transpose _).mpr hy.unit)
  rw [mulVec_zero,mulVec_zero]
  exact funext fun j => congrFun (congrArg Subtype.val (congrFun en j)) y

end TwistGeneration

lemma Generates.finite (h : C.Generates d) (k : ℕ) :
    FiniteDimensional ℂ (C.VO k) := by
  obtain ⟨e,he⟩ := h (C.p s.o)
  have := C.projModel.finite (d+k)
  exact FiniteDimensional.of_injective _ (he.inj k)

lemma clear (ha : a ∈ C.projModel.H d) (hv : ∀ x, C.MV v x)
    (off : ∀ x, a x ≠ 0 → C.HV v x) :
    ∀ᶠ n in atTop, (fun y => a y ^ n • v y) ∈ C.VO (d*n) := by
  apply uniform_le (fun n x => C.VT (d*n) (fun y => a y ^ n • v y) x)
  · rintro n m h x hx
    obtain ⟨k,rfl⟩ : ∃ k, m = k+n := ⟨m-n,by omega⟩
    simpa only [mul_add,pow_add,mul_smul] using hx.smul ((ha x).pow k)
  intro x
  obtain ⟨i,hi⟩ := C.projModel.some x
  have f := C.frame_origin x
  obtain ⟨n,h⟩ := (hv x f).clear (ha x hi)
    (f.eventually.mono fun _ hy h => off _ (by intro e; apply h; simp [e]) hy)
  refine ⟨n,(vt_at hi (f.hv (h.congr (.of_forall fun _ => ?_)))).eventually⟩
  simp only [strip,pow_mul,div_pow,mulVec_smul,← mul_smul]
  congr 1
  ring

lemma AF.weave (h : C.AF e x) : ∃ d e', C.TwistGeneration d e' x := by
  obtain ⟨k,_,a,ha,hx,key⟩ := C.projModel.basis h.eventually
  have ev := eventually_all.mpr fun j =>
    clear ha (h.av j).mer (fun _ hy => ((key _ hy).av j).hv)
  obtain ⟨n,hn⟩ := ev.exists
  exact ⟨_,fun y => a y ^ n • e y, hn, smul_unit (pow_ne_zero _ hx) h.unit⟩

lemma generates (C : SNCModel V) (B : HasHeckeForms V) :
    ∀ᶠ d in atTop, C.Generates d := by
  apply uniform_le (fun d x => ∃ e, C.TwistGeneration d e x)
  · rintro _ _ le _ ⟨_,h⟩
    exact h.mono le
  intro x
  obtain ⟨_,h⟩ := C.af B x
  obtain ⟨d,e,w⟩ := h.weave
  exact ⟨d, (w.eventually.filter_mono nhds_le_znhds).mono fun _ hy => ⟨e,hy⟩⟩

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
