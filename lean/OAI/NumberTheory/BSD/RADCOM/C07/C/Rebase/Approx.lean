module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Rebase.Step
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Relabel
import OAI.NumberTheory.BSD.RADCOM.C07.E.Rectangle

/-!
# Angle approximation

A pointwise simple-function approximation to the phase adjustment.
Patching calibrated readings approximates rephased readings.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot
open Set Topology MeasureTheory

open Sheet Pen Filter
open scoped Quaternion

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {G : QGroup}


variable {H : QGroup}

/-- Simple angles approximating any unit in the original group. -/
structure Dial (G : QGroup) where
  size : ℕ → ℕ
  q (j : ℕ) : Fin (size j) → G
  ix (j : ℕ) : G → Fin (size j)
  measurable (j) : Measurable (ix j)
  approx (u : G) : Tendsto (fun j => q j (ix j u)) atTop (𝓝 u)

namespace Dial

instance (G : QGroup) : Nonempty (Dial G) := by
  let f := SimpleFunc.approxOn (id : G → G) measurable_id univ 1 trivial
  let e := fun j => Fintype.equivFin (f j).range
  refine ⟨fun j => _, fun j i => ((e j).symm i).val,
    fun j u => e j ⟨_,(f j).mem_range_self u⟩, ?_, ?_⟩
  · intro j
    exact (measurable_of_finite (e j)).comp (f j).measurable.subtype_mk
  · intro u
    simp only [Equiv.symm_apply_apply]
    exact SimpleFunc.tendsto_approxOn measurable_id (mem_univ 1) (subset_closure trivial)

variable (d : Dial G) (s : CosetGauge G H)

def recipe {x : ℕ} (hx : x % 8 = 4) : Recipe where
  x := x
  a := 14
  b := 22
  size := d.size
  q j i := d.q j i
  norm_q _ _ := by simp
  hx := by simp [color, show x % 2 = 0 by omega]
  ha := rfl
  hb := rfl
  xa := by omega
  xb := by omega
  ab := by decide

def key (j : ℕ) (z : Z G) := d.ix j (s.r z.g)

lemma measurable_key (j) : Measurable (d.key s j) :=
  (d.measurable j).comp (s.measurable.comp Z.measurable_g)

def angle (j : ℕ) (z : Z G) : ℍ := d.q j (d.key s j z)

lemma measurable_angle (j) : Measurable (d.angle s j) :=
  (measurable_of_finite (fun i => (d.q j i : ℍ))).comp (d.measurable_key s j)

lemma tendsto_patch (ι : Intensity G) {f : Z G × ℝ → ℍ} (hf : Continuous f)
    (b : Profile G) {m : Set (Z G)} (hm : MeasurableSet m) :
    Tendsto (fun j => ∑ i, (d.q j i : ℍ) *
        ∫ x in (b.piece (m ∩ d.key s j ⁻¹' {i})).hypo, f x ∂ι.μ)
      atTop (𝓝 (∫ x in (b.piece m).hypo, (s.r x.1.g : ℍ) * f x ∂ι.μ)) := by
  let F := fun j (x : Z G × ℝ) => d.angle s j x.1 * f x
  have meas (j) : Measurable (F j) :=
    ((d.measurable_angle s j).comp measurable_fst).mul hf.measurable
  have bound (j x) : ‖F j x‖ ≤ ‖f x‖ := by simp [F,angle,norm_mul]
  let J := fun j => ∫ x in (b.piece m).hypo, F j x ∂ι.μ
  have limit : Tendsto J atTop (𝓝 (∫ x in (b.piece m).hypo, (s.r x.1.g : ℍ) * f x ∂ι.μ)) :=
    tendsto_integral_of_dominated_convergence _ (fun j => (meas j).aestronglyMeasurable)
      (ι.integrableOn_hypo _ hf.norm) (fun j => .of_forall (bound j))
      (.of_forall fun _ => (tendsto_subtype_rng.mp (d.approx _)).mul tendsto_const_nhds)
  refine limit.congr' (.of_forall fun j => ?_)
  let S := fun i => (b.piece (m ∩ d.key s j ⁻¹' {i})).hypo
  have iffMem (i x) : x ∈ S i ↔ x ∈ (b.piece m).hypo ∧ d.key s j x.1 = i := by
    rw [show S i = _ from b.hypo_piece
      (hm.inter (d.measurable_key s j (measurableSet_singleton i))), b.hypo_piece hm]
    simp [and_assoc]
  have union : (b.piece m).hypo = ⋃ i, S i := by ext; simp [iffMem]
  have disj : Pairwise (Function.onFun Disjoint S) :=
    fun _ _ ne => disjoint_left.mpr fun _ h h' =>
      ne (((iffMem _ _).mp h).2.symm.trans ((iffMem _ _).mp h').2)
  have integ (i) : IntegrableOn (F j) (S i) ι.μ :=
    Integrable.mono' (ι.integrableOn_hypo _ hf.norm) (meas j).aestronglyMeasurable
      (.of_forall (bound j))
  have measurableSet (i) : MeasurableSet (S i) := Profile.measurableSet_hypo _
  dsimp only [J]
  rw [union, integral_iUnion_fintype measurableSet disj integ]
  refine Finset.sum_congr rfl fun i _ =>
    Eq.trans (setIntegral_congr_fun (measurableSet i) ?_) (integral_smul (d.q j i : ℍ) f)
  intro x hx
  simp only [F, angle, ((iffMem _ _).mp hx).2, smul_eq_mul]

end Dial

namespace Panel
variable {y : Finset ℕ} {x : ℕ} (g : Panel T y x)

def density (z : Z G × ℝ) : ℍ :=
  (1 * ∏ k ∈ y.erase x, g.A.diagonal k) •
    Trials.D g.e g.l (z.1.t, z.2) • z.1.s

lemma continuous_density : Continuous (g.density (G := G)) := by
  unfold density Trials.D
  fun_prop (disch := exact fun _ => Real.exp_ne_zero _)

def original (ι : Intensity G) (m : Set (Z G)) :=
  ∫ z in (g.B.profile.piece m).hypo, g.density z ∂ι.μ

def adjusted (s : CosetGauge G H) (ι : Intensity G) (m : Set (Z G)) :=
  ∫ z in (g.B.profile.piece m).hypo, (s.r z.1.g : ℍ) * g.density z ∂ι.μ

lemma original_eq (ι : Intensity G) (m) :
    g.original ι m = (1 * ∏ k ∈ y.erase x, g.A.diagonal k) •
      ∫ z in (g.B.profile.piece m).hypo,
        Trials.D g.e g.l (z.1.t, z.2) • z.1.s ∂ι.μ :=
  integral_smul ..

lemma original_relabel (ι : Intensity G) (s : CosetGauge G H) {m} (hm : MeasurableSet m) :
    g.original (ι.relabel s.relabel) m = g.adjusted s ι (s.relabel ⁻¹' m) := by
  rw [original, ι.relabel_integral_piece _ _ hm (g.continuous_density.stronglyMeasurable)]
  simp [adjusted, density, Z.s]

lemma tendsto_patch (ι : Intensity G) (s : CosetGauge G H) (d : Dial G)
    {m} (hm : MeasurableSet m) :
    Tendsto (fun j => ∑ i, (d.q j i : ℍ) * g.original ι (m ∩ d.key s j ⁻¹' {i}))
      atTop (𝓝 (g.adjusted s ι m)) :=
  d.tendsto_patch s ι g.continuous_density g.B.profile hm

variable [T.CoreBridge] {Y : Tests T W.N} {v : PhaseV T W P G}

lemma cross_original (h : v.Calibration Y y 1) {m} (hm : MeasurableSet m) :
    g.cross Y v m = g.original v.intensity m := by
  rw [original_eq]; exact h.cross g.cal hm _

lemma calibration (h : ∀ {i} (p : Panel T y i) {m}, MeasurableSet m →
    p.cross Y v m = p.original v.intensity m) :
    v.Calibration Y y 1 where
  cross := by
    intro B i z e l A m cal hm w
    have eq : ({z} ∪ {i}) ∪ y.erase i = y ∪ {z} := by
      rw [Finset.union_assoc, axes_union cal.mem, Finset.union_comm]
    have disj : Disjoint ({z} ∪ {i}) (y.erase i) := by simp [cal.fresh]
    obtain ⟨point,b,hp,hb,rfl⟩ := HMat.DP.split (eq.symm ▸ cal.dp) disj
    exact (h ⟨z,B,w,e,l,b,point,hb,hp,cal⟩ hm).trans (original_eq ..)

end Panel
end OAI.NumberTheory.BSD.RADCOM.Rot
