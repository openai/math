module
public import OAI.NumberTheory.BSD.RADCOM.C11.Cost.Sum
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.API
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.SVal
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Probe
public import OAI.NumberTheory.BSD.RADCOM.C11.Gram.Pencil
public import Mathlib.MeasureTheory.Measure.Support
public import OAI.NumberTheory.BSD.RADCOM.C11.Tree.HiddenEI
public import OAI.NumberTheory.BSD.RADCOM.C11.World.TestLaw
import OAI.NumberTheory.BSD.RADCOM.Pressure.Host
import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis

/-!
# Nonnegative cost on leaves of reachable trees

Every spectral event is required to host degrees with scores as indicated.
A product energy inequality for these degrees implies positivity
of aggregate cost at every point of the support, using the cost certificate.
-/

noncomputable section

set_option synthInstance.maxSize 1024
namespace OAI.NumberTheory.BSD.RADCOM.C11.Gram

open Energy MeasureTheory Filter

variable {I : Type} (x : QCol I)

private def f (T : ThetaWord I) (z : Fin 2 → ℤ) (v : SVal I) :=
  v.1.score x z ((2:ℕ) • T)

private def cross (T : ThetaWord I) (v : SVal I) :=
  (1/2:ℝ) • (f x T bothDir v - f x T fstDir v - f x T sndDir v)

private theorem four_cost (T : ThetaWord I) (β : ℝ) (v : SVal I) :
    4 * cost (fun u => (v.1 u).quad x) β T =
      f x T fstDir v * f x T sndDir v - β * cross x T v ^ 2 := by
  let p := fun u => (v.1 u).quad x
  have e₁ : v.1.score x fstDir = l p := by
    unfold Mass.score l; congr 1
    funext c; simp [p,zipChannel]
  have e₂ : v.1.score x sndDir = r p := by
    unfold Mass.score r; congr 1
    funext c; simp [p,zipChannel]
  have e₃ : v.1.score x bothDir = l p + r p + (2:ℝ) • b p := by
    ext c
    simpa [l,r,b,p,zipChannel] using (plus_two_polar p c.1 c.2).symm
  unfold cost cross f
  simp only [two_smul, map_add,e₁,e₂,e₃,AddMonoidHom.add_apply,smul_eq_mul,p]
  ring

private theorem cont_f (T : ThetaWord I) (z) : Continuous (f x T z) := by
  unfold f
  induction ((2:ℕ) • T) using FreeAbelianGroup.induction_on with
  | zero => simp only [map_zero]; exact continuous_const
  | of c =>
    simp only [Mass.score_of]
    have h : Continuous (fun v : SVal I => v.1 (zipChannel z c)) :=
      (continuous_apply _).comp continuous_fst
    have hl := HMat.continuous_quad.comp (h.prodMk (continuous_const (y := x)))
    exact hl
  | neg _ h => simp only [map_neg]; exact h.neg
  | add _ _ a b => simp only [map_add]; exact a.add b

private theorem cont_cross (T : ThetaWord I) : Continuous (cross x T) :=
  (((cont_f x T bothDir).sub (cont_f x T fstDir)).sub (cont_f x T sndDir)).const_smul (1/2:ℝ)

variable [Fintype I] [DecidableEq I]
variable {C : Sheet} [C.Ab] [C.Length] [C.Complete]
variable {S : Shell C} {β : Beta} {c : Chart S (β.Form (I × Fin 2))}

public structure Slot (x : QCol I) (c : Chart S (β.Form (I × Fin 2))) (A : S.F)
    {X : C.Ob} (L : Label X.End (SVal I)) (T : ThetaWord I) : Prop where
  ok : S.Ok A
  obj : S.η A = X
  scores (z : Fin 2 → ℤ) (hz : IsCoprime (z 0) (z 1)) :
    L.Scored ((c.test (β.sq (probeVec x z))).D A)
      (fun v => v.1.score x z ((2:ℕ) • T))

variable {x}

private theorem polar_eq (β : Beta) (a b : I × Fin 2 → ℝ) :
    β.xy a b = (1/2:ℝ) • (β.sq (a+b) - β.sq a - β.sq b) := by
  rw [← Beta.xy_self, ← Beta.xy_self, ← Beta.xy_self,
    map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, β.xy_comm b a]
  module


private def Bounded (x : QCol I) (T : ThetaWord I) (μ : Measure (SVal I)) : Prop :=
  MemLp (f x T fstDir) 2 μ ∧ MemLp (f x T sndDir) 2 μ ∧ MemLp (cross x T) 2 μ

private abbrev px (β : Beta) (x : QCol I) (z) := β.probe (probeVec x z)

private theorem cert [Label.Scored.API]
    {A : S.F} {X : C.Ob} {L : Label X.End (SVal I)} {T : ThetaWord I}
    (law : c.MatrixLaw) (s : Slot x c A L T) (bd : Bounded x T L.law) :
    CostCert L (c.D A) (px β x fstDir) (px β x sndDir)
      (f x T fstDir) (f x T sndDir) (cross x T) := by
  have a := s.scores fstDir ⟨1,0,by simp⟩
  have b := s.scores sndDir ⟨0,1,by simp⟩
  have d := s.scores bothDir ⟨1,0,by simp⟩
  refine ⟨⟨(law.law s.ok).comap_Iic _,a.full⟩,
    fun {_} h => s.obj ▸ law.test_zero.le h,
    a.measurable,b.measurable,(cont_cross x T).measurable,
    bd.1,bd.2.1,bd.2.2,a.eq,b.eq,?_,?_⟩
  · intro E hE
    unfold cross f
    rw [integral_smul, integral_sub (d.integrable.integrableOn.sub' a.integrable.integrableOn)
        b.integrable.integrableOn,
      integral_sub d.integrable.integrableOn a.integrable.integrableOn,
      ← d.eq hE, ← a.eq hE, ← b.eq hE]
    change (Probe.xy _ _).dot _ = (1/2:ℝ) •
      ((β.sq _).dot _ - (β.sq _).dot _ - (β.sq _).dot _)
    unfold px
    rw [Beta.probe_xy, polar_eq, ← probeVec_bothDir]
    simp only [map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply]
  · rw [Deg.test_add]
    exact a.add b ((law.test_sq (px β x fstDir)).law s.ok)
      ((law.test_sq (px β x sndDir)).law s.ok)


variable {ι : Type} [Fintype ι]

private def bill (β : Beta) (x : QCol I) (T : ThetaWord I) (v : SVal I) : ℝ :=
  f x T fstDir v * f x T sndDir v - (β:ℝ) * cross x T v ^ 2

private theorem integrated [Label.Scored.API] [CostBound]
    (law : c.MatrixLaw)
    {X : C.Ob} {L : Label X.End (SVal I)} {T : ι → ThetaWord I} {F : ι → S.F}
    (s : ∀ i, Slot x c (F i) L (T i))
    (h : (c.latProd F).Ineq 0)
    (bd : ∀ i, Bounded x (T i) L.law) :
    let z v := ∑ i, bill β x (T i) v
    Integrable z L.law ∧ 0 ≤ ∫ v, z v ∂L.law := by
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (bill β x (T i)) L.law := by
    unfold bill
    simp only [pow_two]
    obtain ⟨a,b,d⟩ := bd i
    exact (a.integrable_mul b).sub ((d.integrable_mul d).const_mul _)
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  dsimp only
  rw [integral_finsetSum _ hi]
  unfold bill
  rw [← Beta.probe_k β (px β x fstDir) (px β x sndDir)]
  refine Cost.total (X := fun _ => X) (fun i => cert law (s i) (bd i)) ?_
  let K (o : ι → C.Ob) := (Deg.wprod (fun _ => ⟨1,one_pos⟩)
    (fun i => (c.D (F i)).comap (Subtype.val : Set.Iic (o i).full → _))).Ineq 0
  have e : (fun i => S.η (F i)) = fun i => X := funext fun i => (s i).obj
  change K (fun _ => X)
  rw [← e]
  exact h

open scoped Topology

private theorem near {α : Type} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] (v : α) {g : α → ℝ} (hg : Continuous g) :
    ∀ᶠ E in (𝓝 v).smallSets, ∀ ν : Measure α, IsFiniteMeasure ν →
      (∀ᵐ x ∂ν, x ∈ E) → MemLp g 2 ν := by
  filter_upwards [eventually_smallSets_subset.mpr
    (hg.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖g v‖)))]
    with E hE ν _ hn
  exact MemLp.of_bound hg.aestronglyMeasurable _ (hn.mono fun _ hx => le_of_lt (hE hx))

omit [DecidableEq I] in
private theorem near_bd (v : SVal I) (x : QCol I) (T : ThetaWord I) :
    ∀ᶠ E in (𝓝 v).smallSets, ∀ ν : Measure (SVal I), IsFiniteMeasure ν →
      (∀ᵐ y ∂ν, y ∈ E) → Bounded x T ν := by
  filter_upwards [near v (cont_f x T fstDir), near v (cont_f x T sndDir),
    near v (cont_cross x T)] with _ a b d ν hn h
  exact ⟨a ν hn h, b ν hn h, d ν hn h⟩


/-- If slots can be hosted on every event, cost has nonnegative sum. -/
public theorem quota [Label.Scored.API] [CostBound]
    (law : c.MatrixLaw) (T : ι → ThetaWord I)
    {μ : Measure (SVal I)} [IsFiniteMeasure μ]
    (host : ∀ E, MeasurableSet E → ∃ (X : C.Ob) (L : Label X.End (SVal I)) (F : ι → S.F),
      L.law = μ.restrict E ∧ (∀ i, Slot x c (F i) L (T i)) ∧ (c.latProd F).Ineq 0)
    {v : SVal I} (hv : v ∈ μ.support) :
    0 ≤ ∑ i, cost (fun u => (v.1 u).quad x) β (T i) := by
  let z v := ∑ i, bill β x (T i) v
  suffices 0 ≤ z v by
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 4 by norm_num)
    simp only [Finset.mul_sum,four_cost]
    exact this
  have hz : Continuous z := by
    exact continuous_finsetSum _ (fun i _ =>
      ((cont_f _ _ _).mul (cont_f _ _ _)).sub (continuous_const.mul ((cont_cross _ _).pow 2)))
  by_contra! hn
  obtain ⟨e,hzv,he⟩ := exists_between hn
  obtain ⟨R,hR,small⟩ := eventually_smallSets.mp
    (eventually_all.mpr fun i => near_bd v x (T i))
  obtain ⟨E,hE,op,mem⟩ := mem_nhds_iff.mp
    (inter_mem hR (hz.continuousAt.eventually (ge_mem_nhds hzv)))
  have pos := (Measure.mem_support_iff_forall v).mp hv E (op.mem_nhds mem)
  obtain ⟨X,L,F,r,s,h⟩ := host E op.measurableSet
  have ae : ∀ᵐ y ∂L.law, y ∈ E := by rw [r]; exact ae_restrict_mem op.measurableSet
  obtain ⟨hi,le⟩ := integrated law s h
    (fun i => small E (hE.trans Set.inter_subset_left) i L.law inferInstance ae)
  have up := le.trans (integral_mono_ae hi (integrable_const e)
    (ae.mono fun _ hy => (hE hy).2))
  rw [r,setIntegral_const,smul_eq_mul] at up
  exact (mul_neg_of_pos_of_neg (ENNReal.toReal_pos pos.ne' (measure_ne_top μ E)) he).not_ge up

end OAI.NumberTheory.BSD.RADCOM.C11.Gram
