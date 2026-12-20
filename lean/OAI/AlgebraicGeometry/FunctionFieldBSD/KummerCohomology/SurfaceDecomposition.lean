module
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.CurveDetection
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleOrientation
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.AdicChern
import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Cartier
import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Divisor
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.CurveGeometry

/-!
# Splitting by curve kernel

Push of a curve is in divisor span, so the orthogonal of that span
is killed by all curve tests. Thus by curve detection the orthogonal
and span are complementary.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function


open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

variable {k : Type} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]


variable [LocalEtaleClass] [RationalEtaleClasses] (z : EtBasis ℓ k)
variable (X : SchFT k) [Smooth X.π] [IsProjective X.π]
variable (hℓ : (ℓ : k) ≠ 0)

abbrev expQ2 : (etaleQ k ℓ).g X (2*(1:ℕ)) ≃ₗ[ℚ_[ℓ]] HQ ℓ X.X 2 :=
  expQ z X.π 2

lemma cycle_mem (c : X.Cycles 1) :
    expQ2 z X ((etaleQ k ℓ).cycle (etaleQ.c1 z) X 1 c) ∈
      spanQ (.of_field X.π hℓ) := by
  induction c using cycle_induction with
  | prime x hx =>
    have cart := Fld.cartier X.π.isRegularLocalRing x (by simpa using hx)
    obtain ⟨L,s,hs,h⟩ := cart.exists_line
    have e : etaleZ.cl z X 1 (.prime x hx) = etaleZ.c1 z X L := by
      refine etaleZ.level_ext ℓ fun n => ?_
      rw [etaleZ.level_cl]
      exact Fld.cl_prime_one _ _ (by simpa using hx) cart hs h
    rw [← RationalEtaleClasses.toQ_cl z X ⟨inferInstance,inferInstance⟩, e]
    change expQ z X.π 2 (etaleQ.c1 z X L) ∈ _
    rw [expQ_c1]
    exact c1_mem_spanQ _ _
  | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  | neg a ha => rw [map_neg, map_neg]; exact Submodule.neg_mem _ ha


lemma proj_mem {w : (etaleQ k ℓ).Total X}
    (hw : w ∈ (etaleQ k ℓ).alg ((etaleQ k ℓ).cycle (etaleQ.c1 z)) X) :
    expQ2 z X ((etaleQ k ℓ).proj X (2*(1:ℕ)) w) ∈ spanQ (.of_field X.π hℓ) := by
  obtain ⟨n,hn,c,e⟩ := Coh.proj_mem_classes hw 1
  have h := cycle_mem z X hℓ c
  rw [e, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ]] at h
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr hn.ne')).mp h


omit [LocalEtaleClass] [RationalEtaleClasses] in
lemma addDim : (2*(1:ℕ) : ℤ) + 2*(1:ℕ) = 2*(2:ℕ) := rfl

def obstruction : HQ ℓ X.X 2 →ₗ[ℚ_[ℓ]] Module.Dual ℚ_[ℓ] (spanQ (.of_field X.π hℓ)) :=
  let B := ((etaleQ k ℓ).cup X addDim).compr₂ (etaleQ.trace z X ∘ₗ (etaleQ k ℓ).incl X _)
  let a := (expQ2 z X).symm.toLinearMap
  B.flip.compl₁₂ a (a ∘ₗ (spanQ (.of_field X.π hℓ)).subtype)


variable [EtaleOrientation] [CycleThm.{1}] [IsIntegral X.X] (hd : Order.krullDim X.X = 2)
include hd hℓ

lemma orthogonal (x : HQ ℓ X.X 2) (hx : obstruction z X hℓ x = 0) :
    CurveKernel X x := by
  obtain ⟨y,rfl⟩ := (expQ2 z X).surjective x
  intro C _ _ _ hC f
  have sx : SP X := ⟨inferInstance,inferInstance⟩
  have sc : SP C := ⟨inferInstance,inferInstance⟩
  let H := etaleQ k ℓ
  let t := etaleQ.trace z
  have s := (etaleQ.strong z).toTheory
  have hz := LinearMap.congr_fun hx ⟨_, proj_mem z X hℓ (s.alg_push sc sx f (s.alg_one sc))⟩
  change t X (H.incl X _ (H.cup X addDim ((expQ2 z X).symm (expQ2 z X
      (H.proj X _ (H.push t f 1)))) ((expQ2 z X).symm (expQ2 z X y)))) = 0 at hz
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    ← s.toDuality.trace_mul_incl sx ((CurveGeom.smdim X.π 2).mpr (by simpa)),
    s.toDuality.trace_push_mul sx, one_mul, H.pullTotal_incl] at hz
  have e : H.pull f _ y = 0 := (s.trace_top sc inferInstance
    ((CurveGeom.smdim C.π 1).mpr (by simpa))).1 (by rw [map_zero]; exact hz)
  refine (pullQ_expQ z (i := 2) X.π f.hom y).trans ?_
  rw [f.over]
  exact (congrArg (expQ2 z C) e).trans (map_zero _)


public lemma surface_lift [OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FFAlg k] [Numerical] [Curves] [OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : X ⟶ X) (q : ℕ)
    (x : brQ ℓ X.X) (hx : brPullQ ℓ f.hom x = q • x) :
    ∃ y : HQ ℓ X.X 2, toBrQ ℓ X.X y = x ∧ CurveKernel X y ∧
      pullQ ℓ 2 f.hom y = q • y := by
  obtain ⟨z⟩ := EtBasis.nonempty hℓ
  have fin := FiniteCoh.of_smooth X.π hℓ
  have := fin.finiteZ 2
  have := fin.finiteQ 2
  let g := obstruction z X hℓ ∘ₗ (spanQ fin.good).subtype
  have hg : Injective g := (injective_iff_map_eq_zero _).mpr fun w e =>
    Subtype.ext (curve_detect p X hd hℓ w w.property (orthogonal z X hℓ hd _ e))
  have hs : Function.Surjective g :=
    (g.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hg
  obtain ⟨t,ht⟩ := toBrQ_surjective fin.good x
  obtain ⟨w,hw⟩ := hs (obstruction z X hℓ t)
  let y := t - w.val
  have e : toBrQ ℓ X.X y = x := by rw [map_sub, ht,
    toBrQ_zero_of_span fin.good w.property, sub_zero]
  have k' := orthogonal z X hℓ hd y (by rw [map_sub]; exact sub_eq_zero.mpr hw.symm)
  refine ⟨y,e,k', sub_eq_zero.mp (curve_detect p X hd hℓ _ ?_ ?_)⟩
  · rw [mem_spanQ, map_sub, toBrQ_pull, map_nsmul, e, hx, sub_self]
  · intro C _ _ _ dim i
    rw [map_sub, map_nsmul, k' C dim i, smul_zero, sub_zero, ← pullQ_comp_apply]
    exact k' C dim (i ≫ f)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
