module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spectrum.Eval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Agreement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Lambda

/-!
# Profile laws

Given the scalar branch and physical lemmas, derive ProfileAPI.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open ArithmeticGeometry.Langlands

open Reading DigitRing MeasureTheory
open scoped TensorProduct RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime]

namespace Spectrum

variable {X : Type} [Finite X]
variable {N L : Type} {holds : Book N → Set L → Prop} (S : Spectrum p holds)
local notation "R" => AinfC p

lemma profile_model (a t x q) {r : Reading p X} (hr : r.Valid)
    {ι : Type} [Finite ι] {s : ι → Reading p X} (hs : ∀ i, (s i).Valid)
    {d} {e : ι → ℝ} (h : r.ball d = ⨅ i, (s i).ball (e i)) :
    ENNReal.ofReal d ≤ S.profile a t x r q ↔
      ∀ i, ENNReal.ofReal (e i) ≤ S.profile a t x (s i) q :=
  Capacity.depth_model _ hr hs h

attribute [local instance] evalLaws

variable [DigitLaws] {t : ℝ} {x : L → X} {r : Reading p X}

private lemma prof_comp {Y : Type} [Finite Y] (hx : Bits holds (0,t) x)
    (a) (f : X → Y) {r : Reading p Y} (hr : r.Valid) (q) :
    S.profile a t (f ∘ x) r q = S.profile a t x (r.pull f) q := by
  have aux d :
      ENNReal.ofReal d ≤ S.profile a t (f ∘ x) r q ↔
      ENNReal.ofReal d ≤ S.profile a t x (r.pull f) q := by
    obtain ⟨ι,_,k,y,h⟩ := hr.model' d
    have e : (r.pull f).ball d = ⨅ i, (digit (k i) (y i ∘ f)).ball d := by
      rw [pull_ball,h d le_rfl]
      simp_rw [Submodule.comap_iInf, ← pull_ball, pull_digit]
    rw [S.profile_model _ _ _ _ hr (fun i => valid_digit _ _) (e := fun _ => d) (h d le_rfl),
      S.profile_model _ _ _ _ (hr.pull f) (fun i => valid_digit _ _) (e := fun _ => d) e]
    simp_rw [agreement,S.evalDigit_comp hx]
  exact le_antisymm (depth_le p fun _ h => (aux _).mp h.le)
    (depth_le p fun _ h => (aux _).mpr h.le)

private lemma transport {s} (hs : Bits holds (0,s) x) (ht : Bits holds (0,t) x)
    (a) (hr : r.Valid) (d : ℝ) (q) :
    ENNReal.ofReal d ≤ S.profile a s x r q ↔
      ENNReal.ofReal (d - (t-s)*q.im) ≤ S.profile a t x r q := by
  obtain ⟨ι,_,k,y,h⟩ := hr.model' (max d (d - (t-s)*q.im))
  rw [S.profile_model _ _ _ _ hr (fun i => valid_digit _ _) (e := fun _ => _)
      (h _ (le_max_left ..)),
    S.profile_model _ _ _ _ hr (fun i => valid_digit _ _) (e := fun _ => _)
      (h _ (le_max_right ..))]
  simp_rw [agreement]
  exact forall_congr' fun i => S.digit_transport (S.evalDigit_rel ht hs a _) _ _ _

private lemma full_baseline {a : Apt N} (hx : Bits holds (0,t) x) {v}
    (hv : Bits holds (a.atTime t v) x) (q) :
    (S.capacity a t x q).Baseline ⟪v,q⟫ := by
  classical
  intro k i
  have e : (Pi.single i 1 : X → R) = ({i} : Set X).indicator 1 := by
    ext; simp [Pi.single_apply, Set.indicator]
  rw [← profile,agreement,e,S.evalDigit_indicator hx]
  exact S.profile_digitBit (hx _) (hv _) k q

private lemma bits (hx : Bits holds (0,t) x) (a : Apt N) (v) :
    Bits holds (a.atTime t v) x ↔ ∀ (y : X → R) q,
      ENNReal.ofReal ⟪v,q⟫ ≤ S.profile a t x (digit 1 y) q := by
  refine ⟨fun hv _ q => (S.full_baseline hx hv q).le_depth (valid_digit ..),
    fun h u => (S.digit_copy a v (hx u)).mpr fun q => ?_⟩
  rw [← S.evalDigit_indicator hx,← agreement]; exact h _ _

private lemma glue_cell (a t x) (hr : r.Valid) {c : Cell Plane} (hc : ¬ c.IsCentral) {d}
    (h : ∀ᵐ q ∂Λ Plane, q ∈ c → ENNReal.ofReal d ≤ S.profile a t x r q) :
    ∀ q ∈ c, ENNReal.ofReal d ≤ S.profile a t x r q := by
  obtain ⟨ι,_,k,y,e⟩ := hr.model' d
  rw [ae_Λ] at h
  simp_rw [S.profile_model _ _ _ _ hr (fun i => valid_digit _ _) (e := fun _ => d) (e d le_rfl),
    agreement] at h ⊢
  intro q hq i
  refine le_trans ?_ ((S.cutData t a).depth_le_digitProfile _ _ hq)
  exact (S.cutData t a).digit_glue (h.mono fun z hz hz' => hz hz' i) (fun h' => (hc h').elim)

private lemma glue_lsc {a} (hr : r.Valid) {f} (hf : IsDepth f)
    (h : ∀ᵐ q ∂Λ Plane, ENNReal.ofReal (f q) ≤ S.profile a t x r q) :
    ∀ q, q ≠ 0 → ENNReal.ofReal (f q) ≤ S.profile a t x r q := by
  intro q hq
  refine depth_le p fun r hi => ?_
  have hrq : r * Real.log p < (f q)⁺ :=
    (lt_of_not_ge fun h' => hi.not_ge (ENNReal.ofReal_le_ofReal h')).trans_le (le_posPart _)
  obtain ⟨c,hc,g,hc'⟩ := Cell.exists_mem_subset_noncentral hq (hf q _ hrq)
  refine S.glue_cell a t x hr hc' ?_ q hc
  filter_upwards [h] with z hz hz'
  have : r * Real.log p < (f z)⁺ := g hz'
  exact le_trans (by simpa [posPart_def] using ENNReal.ofReal_le_ofReal this.le) hz

end Spectrum

/-- Auxiliary facts accompanying the scalar reading lemmas. -/
class BranchBase : Prop where
  theta_lift (p : ℕ) [Fact p.Prime] (x : unitBall (Cp p)) :
    Ainf.theta p (Cp p) (lift p x) = x
  xi_torsion (p : ℕ) [Fact p.Prime] (r : ℚ) : Torsion p (boxSlice p (xi p) r)
  branch_torsion {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
      (σ : K →+* Cp p) (m : ℕ) (r : ℚ) :
    Torsion p ((boxSlice p ((AinfOrder.branch p σ 0)^m) r).restrictScalars (AinfC p))

namespace Spectrum
attribute [local instance] evalLaws

variable {X : Type} [Finite X]
variable {N L : Type} {holds : Book N → Set L → Prop} (S : Spectrum p holds)
local notation "R" => AinfC p
variable [DigitLaws] [BranchBase]

private lemma theta_eval {t : ℝ} {x : L → X} (hx : Bits holds (0,t) x)
    (y : X → unitBall (Cp p)) :
    theta (S.evalDigit t x (lift p ∘ y)) = S.signal t x (fun i => y i) := by
  rw [← ghost_zero,S.evalDigit_ghost hx]
  simp [BranchBase.theta_lift]

variable [BranchLaws]

private lemma physical_rat {t} {x : L → X} (hx : Bits holds (0,t) x)
    (a) (y : X → unitBall (Cp p)) (c : Cell Plane) (r : ℚ) :
    Grade ((S.cuts t a).proj c (S.signal t x (fun i => y i))) (r * Real.log p) ↔
    ∀ q ∈ c, ENNReal.ofReal (r * Real.log p) ≤ S.profile a t x (physical y) q := by
  rw [← S.theta_eval hx]
  have e := (S.cutData t a).theta_proj c (S.evalDigit t x (lift p ∘ y))
  rw [← e,grade_theta_iff,← S.contained_cell _ _ _ c (valid_physical y)]
  simp only [physical,slice_rat,contained_ideal flat (BranchBase.xi_torsion p r)]
  rw [← S.proj_evalDigit, xi_def]
  rfl

private lemma branch_cell_aux {K : Type} [Field K] [NumberField K]
    (σ : K →+* Cp p) (m)
    (y : X → AinfOrder p K) (a t) (x : L → X) (c : Cell Plane) (r : ℚ) :
    let I := boxSlice p ((AinfOrder.branch p σ 0)^m) r
    (∑ᶠ i, Ideal.Quotient.mk I (y i) ⊗ₜ[R] ((S.digitCuts t a).proj c (S.weigh t x i))) = 0 ↔
    ∀ q ∈ c, ENNReal.ofReal (r * Real.log p) ≤ S.profile a t x (branch σ m y) q := by
  intro I
  rw [← S.contained_cell _ _ _ c (valid_branch σ m y)]
  simp only [branch,slice_rat,contained_tensor flat (BranchBase.branch_torsion σ m r)]
  rfl

theorem profileLaws : S.ProfileLaws where
  profile_digit a t x k y q := S.agreement a t x k y q
  physical_cell hx a y c d := by
    constructor
    · intro h q hq
      refine depth_le p fun r hr => (S.physical_rat hx a y c r).mp (h.mono ?_) q hq
      exact le_of_not_gt fun h' => hr.not_ge (ENNReal.ofReal_le_ofReal h'.le)
    intro h
    refine grade_of_lt fun b hb => ?_
    obtain ⟨r,hr,h'⟩ := exists_depth_btwn p hb
    exact ((S.physical_rat hx a y c r).mpr fun q hq =>
      (ENNReal.ofReal_le_ofReal h'.le).trans (h q hq)).mono hr.le
  branch_cell := S.branch_cell_aux
  profile_comp hx a f _ hr := S.prof_comp hx a f hr
  profile_transport hs ht a _ hr := S.transport hs ht a hr
  baseline hx _ hv := S.full_baseline hx hv
  bits_iff hx := S.bits hx
  profile_lsc a t x _ hr := S.lsc a t x hr
  profile_glue hr _ hf := S.glue_lsc hr hf
  capacity_usc a t x U := S.usc a t x U

end Spectrum

theorem profileAPI [DigitLaws] [BranchBase] [BranchLaws] : ProfileAPI where
  reading := inferInstance
  eval S := S.evalLaws
  laws S := S.profileLaws

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
