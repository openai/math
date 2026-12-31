module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.TestNet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Uniform
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ExactAddAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Script
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page.Exact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Printer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Wedge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.Regular

/-!
# Lower semicontinuity of arbitrary tests using uniform printers
-/


noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts

open Filter Arith _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Vertical Oscillator Literal Page _root_.MeasureTheory
open scoped Ac PrimeCentral Topology ENNReal

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {N L : Type} [Finite L] {X : Roster B N} {p : Nat.Primes} (S : Station X)

local notation "Good" => Net (X := X) (p := p) (L := L)
local notation "c" => S.samples.loc p

set_option backward.isDefEq.respectTransparency.types false in
lemma net_states {I : Type} {x : ∀ _ : I, ∀ i, State (X.localD p i).data L}
    (hx : ∀ j, Good (fun i => (x j i).val)) :
    Good (fun i => (⨆ j, x j i).val) := by
  classical
  simp_rw [State.val_iSup]
  refine net_iSup fun t => ?_
  induction t using Finset.induction_on with
  | empty =>
    have h := net_issue (L := L) (p := p) X .one
    unfold issue at h
    simpa only [Finset.sup_empty,State.val_bot,Scene.ofTrial_one] using h
  | @insert j t h ih =>
    simp_rw [Finset.sup_insert, State.val_sup]
    exact (hx j).mul ih

lemma net_record (t : ℝ) : Good (fun i => ((c i).D.record (0,t) id).val) :=
  (regular_score S (0,t) id 0).net


def Band (d : Cell Plane) : Prop :=
  ∃ σ, (σ = 1 ∨ σ = -1) ∧ BandCell σ d

lemma grow {σ : ℝ} {d : Cell Plane} (hd : BandCell σ d) {r : ℝ} (hr : 0 < r) :
    BandCell σ (d.dilate r) := by
  obtain ⟨l,u,hl,hlu,h⟩ := hd
  refine ⟨r*l,r*u,mul_pos hr hl,mul_lt_mul_of_pos_left hlu hr,fun q hq => ?_⟩
  have g := h _ (Cell.mem_dilate.mp hq)
  rwa [Complex.smul_im,smul_eq_mul,mul_left_comm,Set.mem_Ioo,
    lt_inv_mul_iff₀ hr,inv_mul_lt_iff₀ hr] at g

variable [Nontrivial N] (a : Apt N) (t : ℝ)

section
variable [VerticalSystem]

def Programs : Prop :=
  ∀ (d : Patch), Band d.cell → ∀ h k i r b, Good (fun j =>
    (VerticalSystem.upgrade (c j) (program p L d.chart h k i) a t r b).val)

variable [VerticalSystem.Law] [TestAPI] [DigitLaws]

lemma net_digit (H : Programs (p := p) (L := L) S a t)
    {d : Patch} (hd : Band d.cell) (k y) :
    Good (fun i => ((c i).test a t (Reading.digit k y) d.depth).val) := by
  obtain ⟨h,hr⟩ := (ready p k d.b).exists
  obtain ⟨z,hz⟩ := exists_close h k y
  simp_rw [test_eq_stage a t _ d hr hz, stage, State.val_sup]
  exact (net_record S t).mul (net_states fun i => H d hd h k i z _)


lemma net_patch (H : Programs (p := p) (L := L) S a t)
    {d : Patch} (hd : Band d.cell) {r : Reading p L} (hr : r.Valid) :
    Good (fun i => ((c i).test a t r d.depth).val) := by
  obtain ⟨_,_,k,y,he⟩ := hr.model' d.b
  simp_rw [test_model a t _ d hr k y (he _ le_rfl), State.val_sup]
  exact (net_record S t).mul (net_states fun j => net_digit S a t H hd (k j) (y j))

end

def Slices (f : Plane → ℝ) := {d : Patch // Band d.cell ∧ d.val ≤ fun q => ENNReal.ofReal (f q)}

lemma cover {f : Plane → ℝ} (hf : IsDepth f) {q : Plane} (hq : q.im ≠ 0)
    {r} (hr : 0 ≤ r) (hlt : r < f q) : ∃ d : Slices f, q ∈ d.val.cell ∧ d.val.b = r := by
  have : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * q.im := by
    rcases lt_or_gt_of_ne hq with h|h
    · exact ⟨-1, .inr rfl,by simpa⟩
    · exact ⟨1, .inl rfl,by simpa⟩
  obtain ⟨σ,hs,hσ⟩ := this
  obtain ⟨l,hl,hl'⟩ := exists_between hσ
  obtain ⟨u,hu⟩ := exists_gt (σ * q.im)
  have nb : {z : Plane | σ * z.im ∈ Set.Ioo l u} ∈ 𝓝 q :=
    (show Continuous (fun z : Plane => σ * z.im) by fun_prop).continuousAt
      (Ioo_mem_nhds hl' hu)

  obtain ⟨C,hC,k⟩ := exists_chart (show q ≠ 0 by rintro rfl; exact hq rfl)
    (inter_mem nb ((IsDepth.iff_isOpen.mp hf r hr).mem_nhds hlt))
  let d : Patch := ⟨C,r,hr⟩
  exact ⟨⟨d,⟨σ,hs,l,u,hl,hl'.trans hu, fun _ h => (k h).1⟩,
    d.val_le.mpr fun _ h => ENNReal.ofReal_le_ofReal (k h).2.le⟩,hC,rfl⟩

section
variable [VerticalSystem] [TestAPI] {r : Reading p L} {f : Plane → ℝ}

lemma test_slices (D : LocalScene p N) (hr : r.Valid) (hf : IsDepth f) :
    D.test a t r f = D.D.record (0,t) id ⊔ ⨆ d : Slices f, D.test a t r d.val.depth := by
  obtain _|_ := isEmpty_or_nonempty L
  · exact Subsingleton.elim ..
  apply eq_of_forall_ge_iff
  intro s
  rw [sup_le_iff,iSup_le_iff]
  refine ⟨fun h => ⟨(D.record_le_test ..).trans h,fun d =>
    (D.test_mono a t hr d.val.isDepth (Eventually.of_forall fun q =>
      depth_ofReal_le.mp (d.property.2 q))).trans h⟩, fun h => ?_⟩
  rw [← (D.test a t r f).pull_id]
  refine D.test_le_of_ae hr hf (D.held_iff.mpr h.1) ?_
  filter_upwards [strip_ae 0] with q hq
  by_contra! hh
  obtain ⟨v,hv,hlt,hlt'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hh
  obtain ⟨d,hd,rfl⟩ := cover hf hq hv (lt_of_not_ge fun e => hlt'.not_ge (ENNReal.ofReal_le_ofReal e))
  have acc := (D.test_le_iff_id hr d.val.isDepth).mp (h.2 d)
  exact hlt.not_ge (((d.val.accepts ..).mp acc).2 q hd)

variable [VerticalSystem.Law] [DigitLaws]

lemma net_slices (H : Programs (p := p) (L := L) S a t)
    (hr : r.Valid) (hf : IsDepth f) :
    Good (fun i => ((c i).test a t r f).val) := by
  simp_rw [test_slices a t _ hr hf, State.val_sup]
  exact (net_record S t).mul (net_states fun d => net_patch S a t H d.property.1 hr)
end

public theorem testNet_of_script
    [RawLaw] [Assembly.Theorem] [Process] [Helpers] [ExactAddAPI]
    [UniformAtlasAPI] [DigitLaws] (s : Script)
    [@VerticalSystem.Law s.system] [@TestAPI s.system] :
    @TestNet s.system := by
  let := s.system
  constructor
  intro B _ _ N L _ _ X p S a t r f hr hf
  refine net_slices S a t ?_ hr hf
  rintro d ⟨σ,hs,hd⟩ h k i z b
  let P := program p L d.chart h k i
  obtain ⟨A,hA⟩ := UniformAtlasAPI.capture p a P.bit (cut := P.cut) hs
    (fun j => grow hd (rate_pos p h j.1))
  let pr : Printer P a := ⟨A⟩
  have H := net_state S (A := pr) hA t z b
  simp_rw [Printer.eq_upgrade s] at H
  exact H

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts
