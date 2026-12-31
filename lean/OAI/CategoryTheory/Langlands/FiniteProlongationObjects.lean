module

public import OAI.CategoryTheory.Langlands.ProlongationEmbedding
import OAI.NumberTheory.Langlands.LengthRanked
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Finite objects are actual under bounded composition completeness
-/

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac ENNReal Topology
open Filter

universe u

/-- Every increasing sequence of objects of bounded length embeds into an object. -/
@[expose] public def BoundedUnion (C : Ac) [Abel C] [Measured C] : Prop :=
  ∀ (X : ℕ → C) (f : ∀ i, Mor (X i) (X (i+1))), (∀ i, (f i).Monic) →
    (∃ b, ∀ i, len C (X i) ≤ b) →
      ∃ (A : C) (e : ∀ i, Mor (X i) A), (∀ i, (e i).Monic) ∧ ∀ i, f i ≫ₐ e (i+1) = e i

variable {C : Ac.{u}} [Abel C] [Measured C]

namespace SeqA

public theorem live_of_monic {X : SeqA C} (hX : ∀ i, (step X i).Monic) (i) :
    live X i = ENNReal.ofReal (len C (ev i X)) := by
  refine (live_le_len _ _).antisymm (le_live _ fun j h => ?_)
  have hm : (tr X h).Monic := by
    induction h using Nat.leRec with
    | refl => rw [tr_refl]; exact (Mor.IsIso.aid _).monic
    | le_succ_of_le h ih => rw [tr_succ _ h]; exact ih.seq (hX _)
  rw [(len C).rk_monic hm]

variable [LengthComplete C] (X : SeqA C)

private def kern (i n) := (tr X (le_max_left i n)).ker
private def K (i) := ⨆ n, kern X i n

omit [Measured C] [LengthComplete C] in
private theorem kern_eq {i n} (h : i ≤ n) : kern X i n = (tr X h).ker := by
  unfold kern
  suffices ∀ m (hm : i ≤ m), m = n → (tr X hm).ker = (tr X h).ker from
    this _ _ (max_eq_right h)
  rintro _ _ rfl; rfl

private theorem tendsto_kern (i) : Tendsto (kern X i) atTop (𝓝 (K X i)) := by
  have := RankMetric.supConvergenceClass (Sb (ev i X))
  refine tendsto_atTop_iSup fun n m h => ?_
  unfold kern
  rw [← tr_tr X (le_max_left i n) (max_le_max_left i h)]
  exact Mor.ker_le_seq ..

private theorem pull_K (i) : (step X i).pull (K X (i+1)) = K X i := by
  have h := ((step X i).continuous_pull.tendsto _).comp (tendsto_kern X (i+1))
  refine tendsto_nhds_unique (h.congr' ?_) (tendsto_kern X i)
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  change (step X i).pull _ = _
  rw [kern_eq _ hn, ← Mor.ker_seq, ← tr_step, tr_tr, kern_eq X ((Nat.le_succ i).trans hn)]

private theorem live_le_quot (i) : live X i ≤ ENNReal.ofReal (len C (K X i).quot) := by
  have hc : Continuous (fun S : Sb (ev i X) => len C S.quot) := by
    have eq (S : Sb (ev i X)) : len C S.quot = len C (ev i X) - rk S := by
      rw [eq_sub_iff_add_eq,add_comm,Sb.rk_eq,(len C).sb_add_quot]
    simp_rw [eq]
    exact continuous_const.sub continuous_rk
  refine ge_of_tendsto (((ENNReal.continuous_ofReal.comp hc).tendsto _).comp (tendsto_kern X i)) ?_
  exact Eventually.of_forall fun n => by
    change live X i ≤ ENNReal.ofReal (len C (kern X i n).quot)
    rw [kern, ← (len C).rk_eq_quot_ker]
    exact live_le ..

private theorem project :
    ∃ (Y : SeqA C) (f : Mor X Y), f.Epic ∧ (∀ i, (step Y i).Monic) ∧ length C X ≤ length C Y := by
  have hs i : (step X i).Sends (K X i) (K X (i+1)) := (pull_K X i).ge
  let Y := mk (fun i => (K X i).quot) (fun i => (hs i).onQuot)
  let f : Mor X Y := shape.hom (fun i => (K X i).proj) fun i => (hs i).proj_onQuot
  have hm (i) : (step Y i).Monic := by
    rw [Mor.monic_iff]
    change ∀ x, (hs i).onQuot x = 0 → x = 0
    intro x
    obtain ⟨x,rfl⟩ := (K X i).proj_epic x
    rw [Mor.Sends.proj_onQuot_apply]
    simpa only [Sb.proj_eq_zero] using (show step X i x ∈ K X (i+1) → x ∈ K X i from
      fun h => (pull_K X i).le h)
  refine ⟨Y,f,shape.epic_iff.mpr (fun i => (K X i).proj_epic), hm, ?_⟩
  rw [length_eq,length_eq]
  exact iSup_mono fun i => (live_le_quot X i).trans_eq (live_of_monic hm i).symm

end SeqA

namespace Prolongation

variable [Serre.Available.{u}]

public theorem iso_of_epic {X Y : Prolongation C} {f : Mor X Y} (hf : f.Epic)
    (hfin : length C X ≠ ∞) (h : length C X ≤ length C Y) : f.IsIso := by
  have he := (length C).add ⟨f.ker.incl_monic,f.exact_ker,hf⟩
  have eq := h.antisymm ((length C).epic_le hf)
  have hl : length C f.ker.obj = 0 := by
    apply le_antisymm _ zero_le
    rw [← ENNReal.add_le_add_iff_right hfin,eq,zero_add,← he]
    exact h
  have hz := (faithful C).eq_zero.mp hl
  exact (f.exact_ker.monic_iff.mpr (hz.eq_from _)).isIso hf

variable [LengthComplete C]

open SeqA in
public theorem actual_of_finite (h : BoundedUnion C) (X : Prolongation C)
    (hfin : Prolongation.length C X ≠ ∞) :
    ∃ B, Nonempty (IsoA X (inc C B)) := by
  obtain ⟨Y,f,hf,hy,hl⟩ := project (repr X)
  let e : IsoA X (Q C Y) := (iso_of_epic ((Q_exact C).map_epic hf) hfin hl).iso
  have h' : Prolongation.length C X = SeqA.length C Y := (Prolongation.length C).iso e
  have hb i : len C (ev i Y) ≤ (Prolongation.length C X).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin,h',← live_of_monic hy]
    exact live_le_length ..
  obtain ⟨A,g,hg,hn⟩ := h _ _ hy ⟨_,hb⟩
  let u : Mor Y (SeqA.const C A) :=
    shape.hom g fun i => (Mor.seq_aid _).trans (hn i).symm
  exact actual_of_monic (A := A) (e.hom ≫ₐ (Q C).map u)
    (e.hom_monic.seq ((Q_exact C).map_monic (shape.monic_iff.mpr hg)))

end Prolongation
end OAI.CategoryTheory.Langlands
