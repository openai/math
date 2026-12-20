module

public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Deficit
import Mathlib.Analysis.Matrix.PosDef
import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Space
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Tame
import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.API
import OAI.NumberTheory.BSD.RADCOM.C05.EI.SymPos
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindsBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.Complex
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.Real
import OAI.NumberTheory.BSD.RADCOM.HMat.Support

/-!
# Mean capacity via polynomial asymptotic
-/

noncomputable section
open Filter MeasureTheory OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss Topology Set
open scoped ENNReal
open OAI.NumberTheory.BSD.RADCOM.HMat
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.C05.GridLaw

variable {k : Kinds} {p : Pairs} {n : ℕ} {M : ℕ → ℝ} {β : ℝ} {s : Finset ℕ} {C : HMat ℕ}
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ]
  {ν : Measure Y} [IsProbabilityMeasure ν]
  {g : X → HMat ℕ} {h : Y → HMat ℕ}

@[expose] public def delta (μ : Measure X) (ν : Measure Y)
    (g : X → HMat ℕ) (h : Y → HMat ℕ) (I : HMat ℕ)
    (C A : HMat ℕ) : ℝ :=
  avg ν (fun y ↦ I.capacity C (A + h y)) -
  avg μ (fun x ↦ I.capacity C (A + g x))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

@[expose] public def rd (A : HMat ι) : ℝ :=
  (Matrix.of fun i j ↦ (A i j).re).det

theorem detP_real {A : HMat ι} (h : A.PosDef) (he : A.EntriesIn qReal) :
    A.detP = rd A := by
  have ha : 0 < rd A := ((Energy.SymMat.posDef_iff _).mpr h.real).det_pos
  rw [h.detP_eq, det, ← QMat.ofReal_real_eq_self.mpr he, QMat.gdet_ofReal]
  exact abs_of_pos ha

@[expose] public def poly (I C : HMat ℕ) (U : QMat ℕ ι) (W : HMat ℕ) : ℝ :=
  I.capacity C I / (I.pull U).detP * rd (W.pull U)

theorem pleasant_poly (I C : HMat ℕ) (U : QMat ℕ ι) : Pleasant (poly I C U) := by
  have : Pleasant (rd (ι := ι)) := by
    unfold rd
    simp only [Matrix.det_apply', Matrix.of_apply]
    fun_prop
  unfold poly
  fun_prop

public theorem valid_cost (hv : k.Valid s true C) (hn : 0 ≤ C) : (diagId s).IsCost C :=
  ⟨diagId_nonneg _,hn,QMat.rowLE_diagId.mpr hv.on.2⟩

variable [RegionTheory] {U : QMat ℕ ι}

theorem cap_poly (hc : (diagId s).IsCost C) (hf : (diagId s).IsTFrame C U)
    (he : U.EntriesIn qReal)
    {A : HMat ℕ} (ha : k.Valid s true A) {t : ℝ} (ht : ‖A‖ < t) :
    (diagId s).capacity C (t • diagId s + A) = poly (diagId s) C U (t • diagId s + A) := by
  have hv := (Kinds.Valid.diagId.real_smul t).add ha
  have hr : (t • diagId s + A).mat.RowLE (diagId s).mat :=
    QMat.rowLE_diagId.mpr hv.on.2
  have hp : (diagId s).Strict (t • diagId s + A) := by
    refine ⟨_, sub_pos.mpr ht, ?_⟩
    rw [sub_smul]
    have h := ha.neg.on.le_norm_smul_diagId
    rw [norm_neg] at h
    rw [sub_eq_add_neg]
    exact add_le_add le_rfl (by simpa using neg_le_neg h)
  rw [hc.capacity_tframe hr hf, detP_real ((hc.tstrict_iff_posDef hr hf).mp (hp.tstrict C))
    (hv.real_entries.pull he), poly]
  ring

omit [IsProbabilityMeasure μ] in
theorem IsShift.cap_error (hg : IsShift k p n M μ g) (hs : p.axes n ⊆ s)
    (hc : (diagId s).IsCost C) (hf : (diagId s).IsTFrame C U)
    (he : U.EntriesIn qReal) :
    Tendsto (fun t : ℝ ↦
      avg μ (fun x ↦ (diagId s).capacity C (t • diagId s + g x)) -
      avg μ (fun x ↦ poly (diagId s) C U (t • diagId s + g x)))
      atTop (𝓝 0) := by
  let I := diagId s
  let F (z : ℝ × HMat ℕ) :=
    I.capacity C (z.1 • I + z.2) - poly I C U (z.1 • I + z.2)
  have hp : Pleasant F :=
    (hc.pleasant_capacity.sub (pleasant_poly ..)).comp (by fun_prop)
  have hi t : Integrable (fun x ↦ F (t, g x)) μ :=
    (hg.hasMom.comp (hp.comp (by fun_prop))).integrable
  simp only [← avg_sub]
  change Tendsto (fun t ↦ avg μ (fun x ↦ F (t, g x))) _ _
  simp only [avg_eq (hi _)]
  rw [show (0 : ℝ) = ∫ _, (0 : ℝ) ∂μ from (integral_zero _ _).symm]
  have van t x (h : ‖g x‖ < t) : F (t, g x) = 0 :=
    sub_eq_zero.mpr (cap_poly hc hf he ((hg.valid x).mono hs) h)
  obtain ⟨B,j,hB,hF⟩ := hp.growth
  apply tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun t ↦ (hi t).aestronglyMeasurable) _
    ((hg.hasMom.moments j).const_mul B)
  · filter_upwards with x
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop ‖g x‖).mono fun t h ↦ (van t x h).symm)
  · filter_upwards [eventually_ge_atTop 0] with t ht
    filter_upwards with x
    rcases lt_or_ge ‖g x‖ t with h|h
    · rw [van t x h, norm_zero]; positivity
    simpa [Prod.norm_def, abs_of_nonneg ht, max_eq_right h] using hF (t, g x)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
public theorem Law.delta_limit_of_poly (L : Law k p n β M μ ν g h) (hs : p.axes n ⊆ s)
    (hc : (diagId s).IsCost C) (hf : (diagId s).IsTFrame C U)
    (he : U.EntriesIn qReal) (b : ℝ)
    (hb : ∀ t : ℝ,
      avg ν (fun x ↦ poly (diagId s) C U (t • diagId s + h x)) -
      avg μ (fun x ↦ poly (diagId s) C U (t • diagId s + g x)) = b) :
    Tendsto (fun t : ℝ ↦ delta μ ν g h (diagId s) C (t • diagId s)) atTop (𝓝 b) := by
  rw [show b = 0 - 0 + b by ring]
  refine (((L.step.cap_error hs hc hf he).sub (L.lane.cap_error hs hc hf he)).add
    tendsto_const_nhds).congr (fun t ↦ ?_)
  rw [← hb t]
  unfold delta
  ring

end OAI.NumberTheory.BSD.RADCOM.C05.GridLaw
