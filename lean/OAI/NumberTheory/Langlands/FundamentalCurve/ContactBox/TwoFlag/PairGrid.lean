module

public import OAI.NumberTheory.Langlands.RankedGrid
public import OAI.NumberTheory.Langlands.RankedInterval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Two-flag volume grids
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.TwoFlag

open Combinatorics.Langlands

open MeasureTheory Set

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

def bar (a : ℝ) : Measure ℝ := volume.restrict (Icc (-a) 0)
instance (a) : IsFiniteMeasure (bar a) := by unfold bar; infer_instance

lemma end_bar {a t} (ht : t ∈ Icc 0 a) : (bar a).real (Ici (-t)) = t := by
  rw [Measure.real,bar,Measure.restrict_apply measurableSet_Ici,
    show Ici (-t) ∩ Icc (-a) 0 = Icc (-t) 0 from
      Set.ext fun _ => ⟨fun h => ⟨h.1,h.2.2⟩,
        fun h => ⟨h.1,(neg_le_neg ht.2).trans h.1,h.2⟩⟩,
    Real.volume_Icc,zero_sub,neg_neg,
    ENNReal.toReal_ofReal ht.1]

lemma total {a} (ha : 0 ≤ a) : (bar a).real univ = a := by
  simp [Measure.real,bar,ha]

lemma size {a} (ha : 0 ≤ a) (s) : (bar a).real s ∈ Icc 0 a :=
  ⟨measureReal_nonneg,(measureReal_mono (subset_univ s)).trans_eq (total ha)⟩

private lemma chain {s t : Set ℝ} (hs : UpperEvent s) (ht : UpperEvent t) :
    s ⊆ t ∨ t ⊆ s := by
  by_contra! h
  obtain ⟨x,hx,kx⟩ := not_subset.mp h.1
  obtain ⟨y,hy,ky⟩ := not_subset.mp h.2
  rcases le_total x y with h|h
  · exact ky (hs.upper h hx)
  · exact kx (ht.upper h hy)

abbrev Floor (z : L) := RankIcc (show ⊥ ≤ z from bot_le)

private lemma feeReal {X : Type} [MeasurableSpace X] (μ : Measure X) (s)
    {r : ℝ} (hr : 0 ≤ r) : (r.toNNReal • μ).real s = r * μ.real s := by
  unfold Measure.real
  rw [Measure.smul_apply]
  change (↑r.toNNReal * μ s).toReal = _
  simp [hr]

private lemma axis {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) {z : L}
    {f : ℝ → L} (hf : Monotone f) (e : f a = z)
    (rank : ∀ t ∈ Icc 0 a, rk (f t) = r*t) :
    ∃ G : Grid ℝ (Floor z),
      ∀ s : Set ℝ, UpperEvent s → (G.cut s).val = f ((bar a).real s) := by
  let b := bar a
  let q (s) : Floor z := ⟨f (b.real s),bot_le,(hf (size ha s).2).trans_eq e⟩
  have m : Monotone q := fun _ _ h => hf (measureReal_mono h)
  refine ⟨Grid.of (r.toNNReal • b) q ?_ ?_ ?_ ?_,
    fun s hs => by rw [Grid.cut_of _ _ _ _ _ _ hs]⟩
  · intro s t hs ht
    rcases chain hs ht with h|h
    · rw [union_eq_self_of_subset_left h, sup_eq_right.mpr (m h)]
    · rw [union_eq_self_of_subset_right h, sup_eq_left.mpr (m h)]
  · intro s t hs ht
    rcases chain hs ht with h|h
    · rw [inter_eq_self_of_subset_left h, inf_eq_left.mpr (m h)]
    · rw [inter_eq_self_of_subset_right h, inf_eq_right.mpr (m h)]
  · exact RankIcc.ext ((congrArg f (total ha)).trans e)
  · intro s _
    rw [RankIcc.rk_eq,rk_bot,sub_zero,show (q s).val = _ from rfl,rank _ (size ha s)]
    exact (feeReal _ _ hr).symm

/-- Pair of flags up to a common endpoint, in the interval ending there. -/
theorem pair {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    {f g : ℝ → L} (hf : Monotone f) (hg : Monotone g) (e : g b = f a)
    (rk2 : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 b, rk (f s ⊓ g t) = r*s*t) :
    ∃ G : Grid (ℝ × ℝ) (Floor (f a)),
      G.law = r.toNNReal • (bar a).prod (bar b) ∧
      ∀ s t : Set ℝ, UpperEvent s → UpperEvent t →
        (G.cut (s ×ˢ t)).val = f ((bar a).real s) ⊓ g ((bar b).real t) := by
  have ea (s) (hs : s ∈ Icc 0 a) : rk (f s) = (r*b)*s := by
    have h := rk2 s hs b ⟨hb,le_rfl⟩
    rw [e,inf_eq_left.mpr (hf hs.2)] at h
    exact h.trans (by ring)
  have eb (t) (ht : t ∈ Icc 0 b) : rk (g t) = (r*a)*t := by
    have h := rk2 a ⟨ha,le_rfl⟩ t ht
    rwa [← e,inf_eq_right.mpr (hg ht.2)] at h
  obtain ⟨F,hF⟩ := axis ha (mul_nonneg hr hb) hf rfl ea
  obtain ⟨H,hH⟩ := axis hb (mul_nonneg hr ha) hg e eb
  obtain ⟨G,j⟩ := Grid.exists_joint (G := F) (H := H)
    ⟨fun _ => F.compatible_of_chain _, fun _ => H.compatible_of_chain _⟩
  have c (s t) (hs : UpperEvent s) (ht : UpperEvent t) :
      (G.cut (s ×ˢ t)).val = f ((bar a).real s) ⊓ g ((bar b).real t) := by
    rw [j.cut_prod hs ht,RankIcc.val_inf,hF s hs,hH t ht]
  refine ⟨G,UpperCodes.measure_ext_prod fun s t hs ht => ?_, c⟩
  rw [← G.rk_cut (hs.prod ht), RankIcc.rk_eq, c s t hs ht, rk_bot, sub_zero,
    rk2 _ (size ha s) _ (size hb t)]
  rw [feeReal _ _ hr]
  simp [Measure.real,mul_assoc]

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.TwoFlag
