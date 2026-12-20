module

public import OAI.NumberTheory.HeckeWeil.AR.Scores
public import OAI.NumberTheory.HeckeWeil.AR.Fold

/-!
# Supported flags

Flags living in a closed distributive patch form a closed convex cone
closed under lattice operations. For closedness use continuity at
non-atom cuts; for convexity use midpoint approximation by folding.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- Closed distributive patch. -/
structure Panel {L : Type*} [RankLat L] (D : Set L) : Prop extends Patch D where
  closed : IsClosed D

lemma Patch.panel_closure {L : Type*} [RankLat L] {D : Set L}
    (h : Patch D) : Panel (closure D) where
  bot_mem := subset_closure h.bot_mem
  top_mem := subset_closure h.top_mem
  inf_mem {x y} hx hy := by
    have q : (x, y) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
    exact Set.MapsTo.closure (t := D) (fun _ p => h.inf_mem p.1 p.2)
      (continuous_fst.inf continuous_snd) q
  sup_mem {x y} hx hy := by
    have q : (x, y) ∈ closure (D ×ˢ D) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
    exact Set.MapsTo.closure (t := D) (fun _ p => h.sup_mem p.1 p.2)
      (continuous_fst.sup continuous_snd) q
  distrib {x y z} hx hy hz := by
    have q : (x, y, z) ∈ closure (D ×ˢ D ×ˢ D) := by
      rw [closure_prod_eq, closure_prod_eq]; exact ⟨hx, hy, hz⟩
    have hc : IsClosed {p : L × L × L | p.1 ⊓ (p.2.1 ⊔ p.2.2) =
        p.1 ⊓ p.2.1 ⊔ p.1 ⊓ p.2.2} := isClosed_eq (by fun_prop) (by fun_prop)
    exact closure_minimal (fun _ p => h.distrib p.1 p.2.1 p.2.2) hc q
  closed := isClosed_closure

variable {X : Type*} [Flags X] [CutTheory X]

lemma MaxFlat.panel {S : Set X} (h : MaxFlat S) : Panel {U | ind U ∈ S} :=
  ⟨h.patch, h.closed.preimage continuous_ind⟩

lemma closed_supported {D : Set (Obj X)} (hd : IsClosed D) : IsClosed (supported D) := by
  apply isClosed_of_closure_subset
  intro x hx t
  have hf : ∃ᶠ u in 𝓝[≤] t, ContinuousAt (cut x) u := by
    intro k
    obtain ⟨l, hl, hs⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp k
    have e := ((countable_cut x).mono hs).measure_zero volume
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero, sub_nonpos] at e
    exact (not_le.mpr hl) e
  refine hd.mem_of_frequently_of_tendsto (hf.mono fun u hu => ?_) ((isFil_cut x).left t)
  exact hd.mem_of_frequently_of_tendsto
    ((mem_closure_iff_frequently.mp hx).mono fun y hy => hy u)
    ((continuousAt_cut hu).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds))

namespace Panel
variable {D : Set (Obj X)} (d : Panel D) {x y : X}
include d
-- Uniform API under the cut calculus even though not every lemma needs it.
set_option linter.unusedSectionVars false

lemma ind_supported {U} (h : U ∈ D) : ind U ∈ supported D := by
  intro t
  rw [cut_ind]
  split_ifs
  · exact d.top_mem
  · exact h
  · exact d.bot_mem

lemma ind_mem_iff {U} : ind U ∈ supported D ↔ U ∈ D :=
  ⟨fun h => by simpa [cut_ind, not_le_of_gt (show (0 : ℝ) < 1 from zero_lt_one)] using h 1,
    d.ind_supported⟩

lemma zero_supported : (0 : X) ∈ supported D := by
  rw [← ind_bot]
  exact d.ind_supported d.bot_mem

lemma shift_supported (hx : x ∈ supported D) (s) : shift x s ∈ supported D :=
  fun _ => by rw [cut_shift]; exact hx _

lemma dil_supported (hx : x ∈ supported D) (s) : dil s x ∈ supported D := by
  rcases le_or_gt s 0 with h | h
  · rw [dil_nonpos h]; exact d.zero_supported
  exact fun _ => by rw [cut_dil h]; exact hx _

lemma inf_supported (hx : x ∈ supported D) (hy : y ∈ supported D) :
    x ⊓ y ∈ supported D :=
  fun _ => by rw [cut_inf]; exact d.inf_mem (hx _) (hy _)

lemma sup_supported (hx : x ∈ supported D) (hy : y ∈ supported D) :
    x ⊔ y ∈ supported D :=
  fun _ => by rw [cut_sup]; exact d.sup_mem (hx _) (hy _)

lemma cadd_supported (hx : x ∈ supported D) (hy : y ∈ supported D) :
    cadd x y ∈ supported D := by
  refine d.dil_supported (x := halfChord x y) ?_ 2
  have c := closed_supported d.closed
  refine (closure_minimal ?_ (c.prod c) (Fold.limit (bt_tight x) (bt_tight y))).1
  rintro _ ⟨l, rfl⟩
  induction l with
  | nil => exact ⟨hx, hy⟩
  | cons r l ih =>
    have p := d.shift_supported ih.1 r
    have q := d.shift_supported ih.2 (-r)
    exact ⟨d.inf_supported p q, d.sup_supported p q⟩

end OAI.NumberTheory.HeckeWeil.AR.Panel
