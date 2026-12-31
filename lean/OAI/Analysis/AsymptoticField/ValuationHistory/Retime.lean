module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.AsymptoticField.Magnitude
public import OAI.Analysis.AsymptoticField.ValuationHistory.Definition

/-!
# Model cutting and retiming histories (Paper IV)

Linear operators of norm ≤ 1: `retime` by nondecreasing affine maps,
cut strictly `before` a time or starting `fromTime`, or select a `segment`.
In each case we use right values at jumps and cuts, so that the output
is càdlàg. See Raw for the underlying operators; model versions use
*hyperreal* parameters (not Col!).
See Control for effects on the primitive.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace ValuationHistory
open Filter Set Topology

section
variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)]

/-- Model version of `AsymptoticField.ValuationHistory.Cad.retime`, via representatives. -/
@[no_expose]
def MCad.retime (a r : Hyper ℝ) : MCad X →L[𝓡] MCad X :=
  cLin _ _ fun i => Cad.retime (a.seq i) (r.seq i)

/-- Model version of `AsymptoticField.ValuationHistory.Cad.before`, via representatives. -/
@[no_expose]
def MCad.before (a : Hyper ℝ) : MCad X →L[𝓡] MCad X :=
  cLin _ _ fun i => Cad.before (a.seq i)

variable {f : MCad X} {f₀ : ∀ i, Cad (X₀ i)} {a b r : Hyper ℝ} {a₀ b₀ r₀ : RepresentativeSequence ℝ}

private lemma desc_retime (a r : Hyper ℝ) :
    LinDesc (MCad.retime (X := X) a r) (fun i => Cad.retime (a.seq i) (r.seq i)) :=
  cLin_desc_one _ _ _ (fun _ => Cad.norm_retime _ _)

private lemma desc_before (a : Hyper ℝ) :
    LinDesc (MCad.before (X := X) a) (fun i => Cad.before (a.seq i)) :=
  cLin_desc_one _ _ _ (fun _ => Cad.norm_before _)

lemma Rep.before (hf : Represents f₀ f) (ha : Represents a₀ a) :
    Represents (fun i => Cad.before (a₀ i) (f₀ i)) (MCad.before a f) :=
  ((desc_before a).rep hf).congr
    ((Rep.hyper_eq_seq ha).mono fun _ h => by rw [h])

lemma Rep.retime (hf : Represents f₀ f) (ha : Represents a₀ a) (hr : Represents r₀ r) :
    Represents (fun i => Cad.retime (a₀ i) (r₀ i) (f₀ i)) (MCad.retime a r f) :=
  ((desc_retime a r).rep hf).congr
    (((Rep.hyper_eq_seq ha).and (Rep.hyper_eq_seq hr)).mono fun _ h => by rw [h.1, h.2])

/-- Model version of `AsymptoticField.ValuationHistory.Cad.fromTime`. -/
def MCad.fromTime (a : Hyper ℝ) : MCad X →L[𝓡] MCad X :=
  ContinuousLinearMap.id _ _ - MCad.before a

/-- Model version of `AsymptoticField.ValuationHistory.Cad.segment`. -/
def MCad.segment (a b : Hyper ℝ) : MCad X →L[𝓡] MCad X :=
  MCad.fromTime a ∘L MCad.before b

lemma Rep.fromTime (hf : Represents f₀ f) (ha : Represents a₀ a) :
    Represents (fun i => Cad.fromTime (a₀ i) (f₀ i)) (MCad.fromTime a f) :=
  hf.sub (Rep.before hf ha)

lemma Rep.segment (hf : Represents f₀ f) (ha : Represents a₀ a) (hb : Represents b₀ b) :
    Represents (fun i => Cad.segment (a₀ i) (b₀ i) (f₀ i)) (MCad.segment a b f) :=
  Rep.fromTime (Rep.before hf hb) ha

namespace NearlyInternalOn
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] {s : Set Y} {g : Y → MCad X}
    {u v : Y → Hyper ℝ}

lemma retime (hg : NearlyInternalOn g s) (hu : NearlyInternalOn u s) (hv : NearlyInternalOn v s) :
    NearlyInternalOn (fun y => MCad.retime (u y) (v y) (g y)) s := by
  obtain ⟨g₀, hg⟩ := hg
  obtain ⟨u₀, hu⟩ := hu
  obtain ⟨v₀, hv⟩ := hv
  exact ⟨fun i y => Cad.retime (u₀ i y) (v₀ i y) (g₀ i y),
    fun _ _ h h' => Rep.retime (hg h h') (hu h h') (hv h h')⟩

lemma before (hg : NearlyInternalOn g s) (hu : NearlyInternalOn u s) :
    NearlyInternalOn (fun y => MCad.before (u y) (g y)) s := by
  obtain ⟨g₀, hg⟩ := hg
  obtain ⟨u₀, hu⟩ := hu
  exact ⟨fun i y => Cad.before (u₀ i y) (g₀ i y),
    fun _ _ h h' => Rep.before (hg h h') (hu h h')⟩

lemma fromTime (hg : NearlyInternalOn g s) (hu : NearlyInternalOn u s) :
    NearlyInternalOn (fun y => MCad.fromTime (u y) (g y)) s :=
  hg.sub (NearlyInternalOn.before hg hu)

lemma segment (hg : NearlyInternalOn g s) (hu : NearlyInternalOn u s) (hv : NearlyInternalOn v s) :
    NearlyInternalOn (fun y => MCad.segment (u y) (v y) (g y)) s :=
  NearlyInternalOn.fromTime (NearlyInternalOn.before hg hv) hu

end NearlyInternalOn

namespace MCad
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X X₀]

@[simp] lemma retime_apply (a r : Hyper ℝ) (f : MCad X) (t : Hyper ℝ) :
    retime a r f t = f (a + max r 0 * t) := by
  have h := Rep.atSeq (Rep.retime (represents_reprSeq f) (a := a) (r := r) a.mk_seq r.mk_seq) t
  apply h.eq
  simp only [Cad.retime_apply]
  apply Rep.atCad (represents_reprSeq f)
  change Hyper.mk _ = _
  transfer i
  rfl

@[simp] lemma before_apply (a : Hyper ℝ) (f : MCad X) (t : Hyper ℝ) :
    before a f t = if t < a then f t else 0 := by
  have h := Rep.atSeq (Rep.before (represents_reprSeq f) (a := a) a.mk_seq) t
  apply h.eq
  simp only [Cad.before_apply]
  split
  · rename_i ht
    have : Ev i, t.seq i < a.seq i := by transfer i [ht]; exact ht
    exact (Rep.atSeq (represents_reprSeq f) t).congr (this.mono fun _ h => (ite_eq_left h).symm)
  · rename_i ht
    have : Ev i, ¬ t.seq i < a.seq i := by transfer i [ht]; exact ht
    exact Represents.zero.congr (this.mono fun _ h => (ite_eq_right h).symm)

@[simp] lemma fromTime_apply (a : Hyper ℝ) (f : MCad X) (t : Hyper ℝ) :
    fromTime a f t = if a ≤ t then f t else 0 := by
  simp [fromTime, ← not_lt, sub_ite]

@[simp] lemma segment_apply (a b : Hyper ℝ) (f : MCad X) (t : Hyper ℝ) :
    segment a b f t = if t ∈ Ico a b then f t else 0 := by
  simp [segment, mem_Ico, ite_and]

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X X₀]

lemma norm_retime (a r : Hyper ℝ) : ‖retime (X := X) a r‖ ≤ 1 :=
  (desc_retime a r).norm

lemma norm_before (a : Hyper ℝ) : ‖before (X := X) a‖ ≤ 1 :=
  (desc_before a).norm

lemma norm_fromTime (a : Hyper ℝ) : ‖fromTime (X := X) a‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact um_sub le_rfl ((desc_before a).bound x)

lemma norm_segment (a b : Hyper ℝ) : ‖segment (X := X) a b‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (ProductBound.le_one (norm_fromTime a) (norm_nonneg _) (norm_before b))

end MCad
end
end ValuationHistory

end

end OAI.Analysis.AsymptoticField
