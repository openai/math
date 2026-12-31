module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Density
import OAI.NumberTheory.Langlands.BlochKato.Transverse.VarianceLaw
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Underwrite
import Mathlib.MeasureTheory.Function.L2Space

/-! Integration of the pointwise award. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}


variable {p : Nat.Primes} {R : Radar F} {M : F.Model} {C : FlagChain F.Generic n}
    {b : Basin F p}

lemma Panel.weight (A : Panel G m p) {f}
    (hf : Integrable f (legMeasure G p)) (w : Curve m → ℝ) :
    Integrable (fun z => w (A.shape z) * f z) (legMeasure G p) := by
  obtain ⟨_,b⟩ := (A.shape.map w).exists_forall_norm_le
  exact hf.bdd_mul (A.shape.map w).measurable.aestronglyMeasurable (Eventually.of_forall b)

lemma Shadow.Displacement.nonneg {o : Shadow F} {s T}
    (d : o.Displacement s T C) : 0 ≤ o.spread s T C := by
  refine Finset.sum_nonneg fun i _ => ?_
  obtain ⟨μ,_,_,_,_,_,v⟩ := d.law i
  rw [← v]
  exact integral_nonneg fun _ => sq_nonneg _

local notation "o" => shadow R M p
local notation "μ" => legMeasure G p

namespace Basin
variable (hc : RegularFlag C)

lemma strain_def (b : Basin F p) (z) :
    b.strain R M C z = ∑ i, ‖b.curve R M C i z‖^2 / C.mass i := rfl

include hc in
lemma strain_nonneg (b : Basin F p) (z) : 0 ≤ b.strain R M C z := by
  rw [strain_def]
  exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hc.2 i).le

include hc
variable [F.Sound] [AxisAPI] [BasicAPI]
lemma Level.measured (h : b.Level R M) (k : ∀ᵐ z ∂μ, (o z).Clean C)
    (A : Panel G b.m p)
    {d} (int : Integrable d μ)
    (energy : ∀ᵐ z ∂μ, (∀ s, (o z).Displacement s.val (b.Y z s) C) ∧
      b.strain R M C z + b.variance R M C A z ≤ d z) :
    b.Measured R M C := by
  let w (s : b.m.Index) (P : Curve b.m) := P.curv s / P.eval s.val
  have pos s z : 0 < w s (A.shape z) :=
    div_pos (A.pos z s) (Shadow.eval_pos (A.pos z) s)
  have pieces : ∀ᵐ z ∂μ, b.strain R M C z ≤ d z ∧ ∀ s,
      ‖b.spread R M C s z‖ ≤ (w s (A.shape z))⁻¹ * d z := by
    filter_upwards [energy] with z hz
    have term s := mul_nonneg (pos s z).le (show 0 ≤ b.spread R M C s z from (hz.1 s).nonneg)
    have nn : 0 ≤ b.variance R M C A z := Finset.sum_nonneg fun s _ => term s
    refine ⟨(le_add_of_nonneg_right nn).trans hz.2, fun s => ?_⟩
    rw [le_inv_mul_iff₀ (pos s z), Real.norm_eq_abs, abs_of_nonneg (show
      0 ≤ b.spread R M C s z from (hz.1 s).nonneg)]
    exact le_trans (b := b.variance R M C A z)
      (Finset.single_le_sum (fun j _ => term j) (Finset.mem_univ s))
      ((le_add_of_nonneg_left (strain_nonneg hc b z)).trans hz.2)
  have v s := (A.weight int (fun P => (w s P)⁻¹)).mono'
    (h.meas_spread k s).aestronglyMeasurable (pieces.mono fun z hz => hz.2 s)
  have sq (i) : Integrable (fun z => ‖b.curve R M C i z‖^2) μ := by
    refine (int.mul_const (C.mass i)).mono'
      ((continuous_id'.pow 2).comp_aestronglyMeasurable (h.meas_curve k i).norm) ?_
    filter_upwards [pieces] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_le_iff₀ (hc.2 i)]
    refine le_trans ?_ hz.1
    rw [strain_def]
    exact Finset.single_le_sum (f := fun j => ‖b.curve R M C j z‖^2 / C.mass j)
      (fun j _ => div_nonneg (sq_nonneg _) (hc.2 j).le) (Finset.mem_univ i)
  refine ⟨energy.mono (fun _ => And.left),
    fun i => (memLp_two_iff_integrable_sq_norm (h.meas_curve k i)).mpr (sq i), v,
    ?_, fun P => ?_⟩
  · exact integrable_finsetSum Finset.univ fun i _ => (sq i).div_const (C.mass i)
  · exact integrable_finsetSum Finset.univ fun s _ => P.weight (v s) (w s)

end Basin

open Trial
variable [F.Sound] [AxisAPI] [BasicAPI] [RRAPI]

/-- **Integrated variance energy** (trajectories variant). -/
theorem fair (jet : R.JetLaws) (hm : M.Admissible) : Fair R M := by
  refine ⟨fun h _ _ => Receipted.sponsored jet hm h,?_⟩
  rintro S b h A cost ⟨d,int,cheap,paid⟩ n C hc
  let g (p : S) z := 2 * R.defect M C p z + d p z
  have good (p : S) := h.good p p.property
  have ai (p : S) := jet.defect_integrable (good p) hm hc.1
  have gi p : Integrable (g p) (legMeasure G p) := ((ai p).const_mul _).add (int p)
  have energy (p : S) : ∀ᵐ z ∂legMeasure G p,
      (∀ s, (shadow R M p z).Displacement s.val ((b p).Y z s) C) ∧
      (b p).strain R M C z + (b p).variance R M C (A p) z ≤ g p z := by
    filter_upwards [awards jet hm C hc p (good p),paid p] with z a t
    exact a.local_energy _ _ _ _ _ ((A p).pos z) t
  have meas p := (h.level p).measured hc (Shadow.clean_ae jet hm hc (good p))
    (A p) (gi p) (energy p)
  refine ⟨meas, ?_⟩
  have total := jet.defect_cost hm hc.1 S h.good
  rw [← Finset.sum_attach] at total
  have total' : ∑ p : S, ∫ z, R.defect M C p z ∂legMeasure G p ≤ surplus M C := total
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left total' (by norm_num)) cheap)
  rw [strain, variance, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← integral_add (meas p).strain ((meas p).variance _), ← integral_const_mul,
    ← integral_add ((ai p).const_mul _) (int p)]
  exact integral_mono_ae ((meas p).strain.add ((meas p).variance _)) (gi p)
    ((energy p).mono fun _ => And.right)
