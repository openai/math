module

public import OAI.CategoryTheory.Langlands.Skew.Rolling
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.Length.Defect
import OAI.NumberTheory.Langlands.DepthFlat

/-!
# Saturated cuts

Such a cut is presented as an inverse system of subobjects with
length linear in width. This means exactly the window images of a
strict mono, and provides an actual strict short sequence. The
rolling kernels/images give these cuts in the limit.
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands

open MeasureTheory Depths
open scoped Ac NNReal

set_option autoImplicit false

variable {M : Model} {A B C : Bundle M} {d b : ℝ≥0}

@[instance_reducible] def Strict (f : Mor A B) (g : Mor B C) : Prop :=
  ∀ d, ShortExactA ((win d).map f) ((win d).map g)

@[instance_reducible] def StrictIn (f : Mor A B) : Prop :=
  ∀ d, ((win d).map f).Monic

lemma Strict.strictIn {f : Mor A B} {g : Mor B C} (h : Strict f g) : StrictIn f :=
  fun d => (h d).monic

/-- Saturation as a condition on families of window cuts. -/
structure Sat (S : ∀ d, Sb (win d A)) : Prop where
  push {d b : ℝ≥0} (h : d ≤ b) : (down A h).push (S b) = S d
  linear : ∃ r : ℝ, ∀ d : ℝ≥0, (len M.C).sb (S d) = d * r

lemma StrictIn.sat {f : Mor A B} (hf : StrictIn f) :
    Sat (fun d => ((win d).map f).range) where
  push := push_range f
  linear := ⟨_, fun d => ((len M.C).rk_monic (hf d)).trans (length_win A d)⟩

namespace Sat
variable {S : ∀ d, Sb (win d A)} (p : Sat S)
include p

lemma sends (h : d ≤ b) : (down A h).Sends (S b) (S d) :=
  Mor.sends_iff_push.mpr (p.push h).le

lemma linear_quot : ∃ r : ℝ, ∀ d : ℝ≥0, len M.C (S d).quot = d * r := by
  obtain ⟨r,hr⟩ := p.linear
  refine ⟨len M.C (win 1 A) - r, fun d => ?_⟩
  rw [mul_sub, ← hr, ← length_win]
  exact eq_sub_of_add_eq' ((len M.C).sb_add_quot _)

lemma flat_quot (b : ℝ≥0) : (len M.C).Flat b (S b).quot := by
  obtain ⟨r,hr⟩ := p.linear_quot
  let d : ℝ≥0 := ⟨b/2, by positivity⟩
  have h : d ≤ b := half_le_self b.coe_nonneg
  have e := length_push_ker (len M.C) (S b).proj_epic h
  rw [Sb.ker_proj, p.push, ← (len M.C).sb_add_quot (S d), hr] at e
  rw [Length.flat_iff_crooked _ ((killed A b).quot _), Length.crooked, sub_half, hr]
  rw [show (↑d : ℝ) = b/2 from rfl] at e
  linarith

lemma flat_sub (b : ℝ≥0) : (len M.C).Flat b (S b).obj :=
  Length.flat_left (S b).short (flat A b) (p.flat_quot b)

lemma restriction_epic (h : d ≤ b) : (p.sends h).restrict.Epic := by
  intro x
  obtain ⟨y,hy,he⟩ := (p.push h).ge ((S d).incl_mem x)
  obtain ⟨z,rfl⟩ := Sb.mem_iff.mp hy
  exact ⟨z, (S d).incl_monic (by rw [Mor.Sends.restrict_incl_apply, he])⟩

lemma sub_form : Form (levels (fun d => (S d).obj) (fun h => (p.sends h).restrict)) := by
  obtain ⟨r,hr⟩ := p.linear
  refine Flows.form_flat ?_ r p.flat_sub hr
  refine ⟨?_, fun h => p.restriction_epic h⟩
  intro d b c h k
  change (p.sends k).restrict ≫ₐ (p.sends h).restrict = (p.sends (h.trans k)).restrict
  apply (S d).incl_monic.cancel.mp
  rw [Mor.seq_assoc, Mor.Sends.restrict_incl, ← Mor.seq_assoc, Mor.Sends.restrict_incl,
    Mor.seq_assoc, down_seq, Mor.Sends.restrict_incl]

lemma quo_form : Form (levels (fun d => (S d).quot) (fun h => (p.sends h).onQuot)) := by
  obtain ⟨r,hr⟩ := p.linear_quot
  refine Flows.form_flat ?_ r p.flat_quot hr
  constructor
  · intro d b c h k
    change (p.sends k).onQuot ≫ₐ (p.sends h).onQuot = (p.sends (h.trans k)).onQuot
    apply (S c).proj_epic.cancel.mp
    rw [← Mor.seq_assoc, Mor.Sends.proj_onQuot, Mor.seq_assoc, Mor.Sends.proj_onQuot,
      ← Mor.seq_assoc, down_seq, Mor.Sends.proj_onQuot]
  · intro d b h
    change (p.sends h).onQuot.Epic
    apply Mor.Epic.of_seq (f := (S b).proj)
    rw [Mor.Sends.proj_onQuot]
    exact (down_epic A h).seq (S d).proj_epic

lemma sequence :
    ∃ (X Y : Bundle M) (i : Mor X A) (q : Mor A Y),
      Strict i q ∧ ∀ d, ((win d).map i).range = S d := by
  refine ⟨bundle _ p.sub_form, bundle _ p.quo_form,
    assemble (fun d => (S d).incl) (fun h => (p.sends h).restrict_incl.symm),
    assemble (fun d => (S d).proj) (fun h => (p.sends h).proj_onQuot),
    fun d => (S d).short, fun d => (S d).range_incl⟩

end Sat

section Limits
open RankMetric Filter Topology
variable [LengthComplete M.C]

theorem sat_inner (f : Mor A B) :
    ∃ S, Sat S ∧ (∀ d, S d ≤ ((win d).map f).ker) ∧
      ∀ d : ℝ≥0, rk (S d) = len M.C (win d A) - d * eventualRank (len M.C) f := by
  let S d := ⨅ a, inner f a d
  have tend (d) : Tendsto (fun a => inner f a d) atTop (𝓝 (S d)) :=
    tendsto_atTop_iInf (fun _ _ h => inner_anti f h d)
  have eqn (d) : rk (S d) = len M.C (win d A) - d * eventualRank (len M.C) f :=
    tendsto_nhds_unique (continuous_rk.continuousAt.tendsto.comp (tend d))
      (((diff_tends (len M.C) f d).const_sub _).congr fun a => (inner_length f a d).symm)
  refine ⟨S, ⟨?_, ⟨len M.C (win 1 A) - eventualRank (len M.C) f, ?_⟩⟩, ?_, eqn⟩
  · intro d b h
    have add : Tendsto (fun a => a+(b-d)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_self_add) tendsto_id
    exact tendsto_nhds_unique
      ((down A h).continuous_push.continuousAt.tendsto.comp (tend b))
      (((tend d).comp add).congr fun a => (push_inner f a h).symm)
  · intro d
    rw [← Sb.rk_eq, eqn, length_win A d, mul_sub]
  · intro d
    exact iInf_le_of_le 0 (inner_le f _ _)

theorem sat_outer (f : Mor A B) :
    ∃ S, Sat S ∧ (∀ d, ((win d).map f).range ≤ S d) ∧
      ∀ d : ℝ≥0, rk (S d) = d * eventualRank (len M.C) f := by
  let S d := ⨆ a, outer f a d
  have tend (d) : Tendsto (fun a => outer f a d) atTop (𝓝 (S d)) :=
    tendsto_atTop_iSup (fun _ _ h => outer_mono f h d)
  have eqn (d) : rk (S d) = d * eventualRank (len M.C) f :=
    tendsto_nhds_unique (continuous_rk.continuousAt.tendsto.comp (tend d))
      ((diff_tends (len M.C) f d).congr fun a => (outer_length f a d).symm)
  refine ⟨S, ⟨?_, ⟨_, eqn⟩⟩, ?_, eqn⟩
  · intro d b h
    exact tendsto_nhds_unique
      ((down B h).continuous_push.continuousAt.tendsto.comp (tend b))
      ((tend d).congr fun a => (push_outer f a h).symm)
  · intro d
    exact le_iSup_of_le 0 (le_outer f _ _)

end Limits

namespace StrictIn

variable {i : Mor A B} (hi : StrictIn i)
include hi

lemma cancel {f g : Mor C A} (h : f ≫ₐ i = g ≫ₐ i) : f = g := by
  apply win_ext
  intro d
  exact (hi d).cancel.mp (by rw [← AF.map_seq, ← AF.map_seq, h])

lemma factor (f : Mor C B) :
    (∀ d, ((win d).map f).range ≤ ((win d).map i).range) ↔
      ∃ g, g ≫ₐ i = f := by
  constructor
  · intro h
    choose g hg using fun d => (hi d).exists_lift _ (h d)
    refine ⟨assemble g ?_, ?_⟩
    · intro d b k
      exact (hi d).cancel.mp (by
        rw [Mor.seq_assoc, ← natural, ← Mor.seq_assoc, hg, natural, Mor.seq_assoc, hg])
    · exact win_ext (fun d => by rw [AF.map_seq, map_assemble, hg])
  · rintro ⟨g, rfl⟩ d
    rw [AF.map_seq]
    exact Mor.range_seq_le ..

lemma sequence : ∃ (Y : Bundle M) (q : Mor B Y), Strict i q := by
  obtain ⟨_, _, _, q, s, e⟩ := hi.sat.sequence
  exact ⟨_, q, fun d => ⟨hi d,
    ExactA.iff_range.mpr ((e d).symm.trans (s d).exact.range), (s d).epic⟩⟩

end StrictIn
end OAI.CategoryTheory.Langlands.Skew
