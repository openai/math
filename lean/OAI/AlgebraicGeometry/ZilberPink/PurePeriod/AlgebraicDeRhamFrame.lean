module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TangentRigidity
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FrameNormalization
import OAI.AlgebraicGeometry.ZilberPink.AG.CPRep

/-!
# dR frames over Qbar
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG _root_.AlgebraicGeometry.PSpace
variable {s : PureDomain} {V : PeriodQuotient s}
namespace SNCModel
variable {C : SNCModel V} {N : ℕ} {x : C.T} {d : s.D} {i : C.ι}
variable {I : Type} [Fintype I] {z : C.T → I → ℂ} {b : Finset I} {δ : CDer}

variable [QForm V.X] [QForm C.T]

lemma AlgebraicSNCModel.descend {X : Type} [Var X] [QForm X] (G : C.AlgebraicSNCModel)
    {f : C.T → X} {S : C.T → Prop} (hs : ∀ᶠ y in qnhds x, S y)
    (m : ∀ y, S y → MorphAt f y)
    (q : ∀ d ∈ s.cm, S (C.p d) → QPt (f (C.p d))) :
    QMorphAt f x := by
  obtain ⟨U,k,o,r,u⟩ := mem_qnhds.mp hs
  refine qmorphAt_of_qpt_dense o r u (fun y h => m y (k h)) (fun y hy => ?_)
  have h : y ∈ closure (U ∩ C.p '' s.cm) :=
    o.isOpen.inter_closure ⟨hy,C.dense_cm y⟩
  refine closure_minimal ?_ zc_zcl.isClosed h
  rintro _ ⟨hy,d,hd,rfl⟩
  exact subset_zcl ⟨hy,G.pt hd,q d hd (k hy)⟩

lemma AlgebraicSNCModel.light (G : C.AlgebraicSNCModel) {c : ℂ}
    (h : ∀ (δ : CDer) (_ : C.EquivariantDerivation δ), δ c = 0) : QPt c :=
  is_qpt fun δ => h δ (C.vane G.bright δ).some

lemma AlgebraicSNCModel.lightV (G : C.AlgebraicSNCModel) {m : Type} [Finite m] {v : m → ℂ}
    (h : ∀ (δ : CDer) (_ : C.EquivariantDerivation δ), δ ∘ v = 0) : QPt v :=
  qpt_pi_iff.mpr fun _ => G.light fun δ W => congrFun (h δ W) _

lemma AlgebraicSNCModel.lightM (G : C.AlgebraicSNCModel) {m n : Type} [Finite m] [Finite n] {A : Matrix m n ℂ}
    (h : ∀ (δ : CDer) (_ : C.EquivariantDerivation δ), A.map δ = 0) : QPt A := by
  change QPt (fun i => A i)
  exact qpt_pi_iff.mpr fun i => G.lightV fun δ W => congrArg (· i) (h δ W)

lemma AlgebraicSNCModel.ev_v (G : C.AlgebraicSNCModel) (hi : C.projModel.v x i ≠ 0) :
    ∀ᶠ y in qnhds x, C.projModel.v y i ≠ 0 := by
  simp only [← C.projModel.chart] at hi ⊢
  exact (G.j.qmorphAt x).tendsto ((zo_inChart i).mem_qnhds (defined_inChart i) hi)

abbrev EquivariantDerivation.win (W : C.EquivariantDerivation δ) (d) := ms δ (W.β d) (0 : Mat s.n)

variable (C)

/-- Fiberwise quiet at CM points. -/
def DerivationFixed (e : C.T → Mat s.n) (x : C.T) : Prop :=
  ∀ d ∈ s.cm, C.p d = x → ∀ (δ : CDer) (W : C.EquivariantDerivation δ),
    (W.win d).act (C.mark e d) = 0

/-- Rational frame. -/
structure QF (e : C.T → Mat s.n) (x : C.T) : Prop where
  gold : C.AlgebraicSNCModel
  local_ok : ∀ᶠ y in qnhds x, (∀ j, C.AV (cv e j) y) ∧ C.DerivationFixed e y
  unit : IsUnit (e x)

variable {C} {e f : C.T → Mat s.n}

namespace QF

lemma af (h : C.QF e x) : C.AF e x :=
  ⟨(qself h.local_ok).1,h.unit⟩

lemma quiet (h : C.QF e x) : C.DerivationFixed e x :=
  (qself h.local_ok).2

lemma cm (h : C.QF e (C.p d)) (hd : d ∈ s.cm) (W : C.EquivariantDerivation δ) :
    (W.win d).act (C.mark e d) = 0 :=
  h.quiet d hd rfl δ W

lemma gram (h : C.QF e x) : QMorphAt (fun y => C.gram y (e y)) x := by
  apply h.gold.descend h.local_ok
  · exact fun _ hy => morphAt_matrix_iff.mpr fun j k => by
      simp only [C.gram_bil]; exact (hy.1 j).bil (hy.1 k)
  · intro d hd hy
    refine h.gold.lightM (fun δ W => ?_)
    rw [← C.gram_mark,W.act_B d,hy.2 d hd rfl δ W,transpose_zero,zero_mul,
        mul_zero,zero_mul,add_zero]

lemma eventually (h : C.QF e x) :
    ∀ᶠ y in qnhds x, C.QF e y :=
  ((qev h.local_ok).and (h.gram.ev_unit (C.gram_unit h.unit))).mono fun _ hy =>
    ⟨h.gold,hy.1,gram_unit_iff.mp hy.2⟩

lemma mul (h : C.QF e x) (k : QMorphAt f x) (u : IsUnit (f x)) :
    C.QF (fun y => e y * f y) x := by
  refine ⟨h.gold,?_,h.unit.mul u⟩
  filter_upwards [h.eventually,k.eventually,k.ev_unit u] with y hy ky uy
  refine ⟨(hy.af.mul ky.morphAt uy).av,?_⟩
  rintro d hd rfl δ W
  have e0 : (ms δ 0 0).act (f (C.p d)) = 0 := by
    simp [ms_act,δ_zero_mat δ (ky.map_qpt (h.gold.pt hd))]
  rw [mark,← mul_assoc]
  change (ms δ (W.β d) 0).act (C.mark e d * _) = _
  rw [ms_mul δ _ 0,hy.cm hd W,e0,zero_mul,mul_zero,add_zero]

end QF

omit [QForm C.T] [QForm V.X] in
lemma EquivariantDerivation.act_ratio (W : C.EquivariantDerivation δ) {E F : Mat s.n} (u : IsUnit E)
    (he : (W.win d).act E = 0) (hf : (W.win d).act F = 0) :
    (E⁻¹ * F).map δ = 0 := by
  have h := ms_mul δ (W.β d) 0 0 E (E⁻¹ * F)
  rw [← mul_assoc,mat_mul_inv u,one_mul,hf,he,zero_mul,zero_add,ms_act,zero_mul,mul_zero,
    add_zero,sub_zero] at h
  apply u.mul_right_inj.mp
  rw [← h,mul_zero]

lemma QF.ratio (h : C.QF e x) (k : C.QF f x) :
    QMorphAt (fun y => (e y)⁻¹ * f y) x := by
  refine h.gold.descend (h.eventually.and k.eventually) (fun _ hy => hy.1.af.ratio hy.2.af)
    (fun d hd hy => h.gold.lightM (fun δ W => ?_))
  have r := W.act_ratio hy.1.af.frame.mark_unit (hy.1.cm hd W) (hy.2.cm hd W)
  rwa [mark,mark,Matrix.mul_inv_rev,mul_assoc,← mul_assoc _ (C.gauge d),mat_inv_mul
    (C.gauge_unit d),one_mul] at r

lemma TwistedFrame.ConstantFrame.qf {f : C.TwistedFrame N} (h : f.ConstantFrame) (G : C.AlgebraicSNCModel)
    (u : IsUnit (f.raw x)) (hi : C.projModel.v x i ≠ 0) :
    C.QF (f.roll i) x := by
  refine ⟨G,?_, (f.af u hi).unit⟩
  filter_upwards [G.ev_v hi] with y hy
  refine ⟨fun j => av_strip (f j).property hy,?_⟩
  rintro d hd rfl δ W
  exact h.cm W hd hy

lemma AlgebraicSNCModel.qf (G : C.AlgebraicSNCModel) (x : C.T) :
    ∃ e, C.QF e x := by
  obtain ⟨i,hi⟩ := C.projModel.some x
  obtain ⟨_,p⟩ := (C.generates G.bright).exists
  obtain ⟨_,h,u⟩ := G.constantFrame p x
  exact ⟨_,h.qf G u hi⟩

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
