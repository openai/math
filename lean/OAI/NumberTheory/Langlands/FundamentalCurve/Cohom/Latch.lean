module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CohomBasic
public import OAI.NumberTheory.Langlands.ELength
import OAI.NumberTheory.Langlands.Length.EGap
import OAI.NumberTheory.Langlands.AFExact

/-!
# Kernel and cokernel estimates in subquotient presentations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation

variable {C D : Ac} [Abel D] {A B : D}

def latch (f : Mor A B) (U : Sb A) (V : Sb B) :=
  U ⊓ f.pull V

def plug (f : Mor A B) (U : Sb A) (V : Sb B) :=
  V ⊔ f.push U


theorem plug_add_latch (ℓ : Length D ℝ) (f : Mor A B) (U : Sb A) (V : Sb B) :
    ℓ.sb (plug f U V) + ℓ.sb (latch f U V) = ℓ.sb U + ℓ.sb V := by
  have h : f.ker ≤ f.pull V := f.pull_bot ▸ f.pull_mono bot_le
  unfold plug latch
  rw [← ℓ.sb_push_add f (U ⊓ _),Mor.push_inf_pull,inf_assoc,inf_eq_right.mpr h,
    ← add_assoc, sup_comm, ℓ.modular, add_right_comm, ℓ.sb_push_add]

variable [Abel C] {X Y : C} {F G : AF C D} (ℓ : Length D ℝ≥0∞)
    (hf : F.Exact) (hg : G.Exact) (a : AT F G)

theorem push_image (S : Sb X) :
    (a.app X).push (F.sub S) =
    (G.map S.incl).push (a.app S.obj).range := by
  change (a.app X).push (F.map S.incl).range = _
  rw [← Mor.range_seq, a.natural, Mor.range_seq]

theorem kernel_on_sub (S : Sb X) :
    (F.map S.incl).push (a.app S.obj).ker ≤
    latch (a.app X) (F.sub S) ⊥ := by
  apply le_inf
  · exact Mor.push_le_range ..
  · rw [Mor.push_le_iff, ← Mor.seq_pull, a.natural, Mor.seq_pull]
    exact (Mor.pull_bot _).symm.le.trans (Mor.pull_mono _ bot_le)


variable {S T : Sb X} {g : Mor S.obj Y} (ep : g.Epic) (e : S.incl.push g.ker = T)

include hf hg ep e

theorem kernel_length :
    ℓ.sb (a.app Y).ker =
    ℓ.eGap (latch (a.app X) (F.sub S) (G.sub T)) (F.sub T) := by
  have h : latch (a.app X) (F.sub S) (G.sub T) =
      (F.map S.incl).push ((F.map g).pull (a.app Y).ker) := by
    unfold latch
    change (F.map S.incl).range ⊓ _ = _
    rw [inf_comm, ← Mor.push_pull, ← Mor.seq_pull,a.natural,Mor.seq_pull,
      ← e,hg.sub_push,(hg.map_monic S.incl_monic).pull_push,hg.sub_ker,
      ← Mor.pull_bot, ← Mor.seq_pull, ← a.natural, Mor.seq_pull,Mor.pull_bot]
  rw [h,Length.eGap_gc,← e,hf.sub_push,
    (hf.map_monic S.incl_monic).pull_push, hf.sub_ker,
    ← Mor.pull_bot (F.map g), ← Length.eGap_gc,(hf.map_epic ep).push_pull,Length.eGap_bot]


theorem cokernel_length :
    ℓ (a.app Y).range.quot =
    ℓ.eGap (G.sub S) (plug (a.app X) (F.sub S) (G.sub T)) := by
  have h : plug (a.app X) (F.sub S) (G.sub T) =
      (G.map S.incl).push ((G.map g).pull (a.app Y).range) := by
    unfold plug
    rw [push_image,← e,hg.sub_push,hg.sub_ker,
      ← Mor.push_sup,sup_comm, ← Mor.pull_push, ← Mor.range_seq,
      ← a.natural,Mor.range_seq,(hf.map_epic ep).range,Mor.push_top]
  rw [h]
  change _ = ℓ.eGap (G.map S.incl).range _
  rw [← Mor.push_top (G.map S.incl),Length.eGap_gc,(hg.map_monic S.incl_monic).pull_push,
    ← Length.eGap_gc,Mor.push_top,(hg.map_epic ep).range,Length.eGap_top_left]
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
