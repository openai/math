module

public import OAI.NumberTheory.BSD.C04.D.Test
public import OAI.NumberTheory.BSD.C04.D.Bounded
import OAI.NumberTheory.RankCircuits.Cash

/-!
# The uncrossing estimate for profile costs

We cap and uncross recursively, maintaining the remainder (sum minus
capped minimum) as a test and estimating the defect in the subadditivity
bound on cost of the sum split into remainder and capped minimum.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory Set Filter

namespace OAI.NumberTheory.BSD.C04.Uncross

section List

variable {D : Type*}

/-- Meet a list of scores/flags with a given one. -/
def tiny {X : Type*} [SemilatticeInf X] (y : D → X) (f : D) : List D → X
  | [] => y f
  | p::l => y p ⊓ tiny y f l

lemma scut_tiny {X : Type*} [Flags X] (y : D → X) (f : D) (l : List D) (t : ℝ) :
    scut (tiny y f l) t = tiny (fun p ↦ scut (y p) t) f l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [tiny, scut_inf, ih]; rfl

/-- Add a list of scores to a given one. -/
def agg (f : D → ℝ) : List (D → ℝ) → D → ℝ
  | [] => f
  | p::l => agg f l + p

/-- Remainder after taking capped minimum. -/
def rest (ε : ℝ) (f : D → ℝ) : List (D → ℝ) → D → ℝ
  | [] => shave ε f
  | p::l => (rest ε f l + p) ⊔ agg f l

abbrev Threshold (D : Type*) := (D → ℝ) → (D → ℝ) → ℝ → ℝ

/-- Width threshold for the uncrossing estimate, from a pairwise
additivity threshold. -/
def threshold (T : Threshold D) (f : D → ℝ) : List (D → ℝ) → ℝ → ℝ
  | [], _ => 0
  | p::l, δ => max (threshold T f l (δ/2)) (T (agg f l) p (δ/2))

end List

variable {V : Type*} {α : Type} [Fintype α]

/-- Action on tests with asymptotically additive flag cost. -/
structure Model (A : Ambient V) (h K w : ℝ) (T : Threshold (Age α))
    (y : (Age α → ℝ) → F A.L) : Prop extends TestAction h y where
  bounded {f} : IsTest h f → A.BoundedFlag (y f)
  additive {f g} : IsTest h f → IsTest h g → ∀ {δ}, 0 < δ → T f g δ ≤ w →
    A.fee (y f) + A.fee (y g) ≤ A.fee (y (f+g)) + δ*K

variable {A : Ambient V} {h K w : ℝ} {T : Threshold (Age α)}
    {y : (Age α → ℝ) → F A.L}
    {f : Age α → ℝ} {l : List (Age α → ℝ)} {ε δ : ℝ}

lemma test_agg (hf : IsTest h f) (hl : ∀ p ∈ l, IsTest h p) :
    IsTest h (agg f l) := by
  induction l with
  | nil => exact hf
  | cons _ _ ih =>
      obtain ⟨hp, hl⟩ := List.forall_mem_cons.mp hl
      exact (ih hl).add hp

lemma test_rest (hf : IsTest h f) (hl : ∀ p ∈ l, IsTest h p) (hε : 0 ≤ ε) :
    IsTest h (rest ε f l) := by
  induction l with
  | nil => exact hf.shaved hε
  | cons _ _ ih =>
      obtain ⟨hp, hl⟩ := List.forall_mem_cons.mp hl
      exact ((ih hl).add hp).sup (test_agg hf hl)

namespace Model

variable (H : Model A h K w T y)
include H

lemma bounded_tiny (hf : IsTest h f) (hl : ∀ p ∈ l, IsTest h p) :
    A.BoundedFlag (tiny y f l) := by
  induction l with
  | nil => exact H.bounded hf
  | cons _ _ ih =>
      obtain ⟨hp, hl⟩ := List.forall_mem_cons.mp hl
      exact (H.bounded hp).inf (ih hl)

lemma nonneg_tiny (hf : IsTest h f) (hl : ∀ p ∈ l, IsTest h p) :
    0 ≤ tiny y f l := by
  induction l with
  | nil => exact H.nonneg hf
  | cons _ _ ih =>
      obtain ⟨hp, hl⟩ := List.forall_mem_cons.mp hl
      exact le_inf (H.nonneg hp) (ih hl)

omit H in
private lemma tiny_mem {S : Set (F A.L)} (hs : MaxFlat S)
    (hm : ∀ {g}, IsTest h g → y g ∈ S)
    (hf : IsTest h f) (hl : ∀ p ∈ l, IsTest h p) :
    tiny y f l ∈ S := by
  induction l with
  | nil => exact hm hf
  | cons _ _ ih =>
      obtain ⟨hp, hl⟩ := List.forall_mem_cons.mp hl
      exact hs.inf_mem (hm hp) (ih hl)

private lemma uncross (hf : IsTest h f) (hl : ∀ p ∈ l, IsTest h p)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hδ : 0 < δ) (ht : threshold T f l δ ≤ w) :
    cadd (y (rest ε f l)) (tiny y f l ⊓ anchor ε) = y (agg f l) ∧
    A.fee (y (rest ε f l)) + A.fee (tiny y f l ⊓ anchor ε) ≤
      A.fee (y (agg f l)) + δ*K := by
  induction l generalizing δ with
  | nil =>
      have eq : y (shave ε f) = shift (y f ⊔ anchor ε) (-ε) := by
        rw [H.shaved hf hε, shift_sup, shift_anchor, add_neg_cancel, anchor_zero]
      rw [rest, tiny, agg, eq]
      constructor
      · rw [cadd_shift_left, cadd_comm, cadd_sort, cadd_anchor, shift_shift_neg]
      · have hi := (H.bounded hf).submod (A.boundedFlag_anchor ε)
        rw [A.fee_anchor, add_zero] at hi
        rw [A.fee_shift, add_comm]
        exact hi.trans (le_add_of_nonneg_right (mul_nonneg hδ.le hK))
  | cons p l ih =>
      obtain ⟨hp, hl⟩ := List.forall_mem_cons.mp hl
      rw [threshold, max_le_iff] at ht
      obtain ⟨eq, cost⟩ := ih hl (half_pos hδ) ht.1
      let g := tiny y f l ⊓ anchor ε
      change cadd _ g = _ at eq
      change _ + A.fee g ≤ _ at cost
      have ha := test_agg hf hl
      have hr := test_rest hf hl hε
      obtain ⟨S, hs, hm⟩ := H.toTestAction.flat
      have hg : g ∈ S := hs.inf_mem (tiny_mem hs hm hf hl) (hs.anchor_mem ε)
      have re : y (rest ε f (p::l)) = cadd (y (rest ε f l)) (y p ⊔ g) := by
        rw [rest, H.sup (hr.add hp) ha, H.add hr hp,
          cadd_sup hs (hm hr) (hm hp) hg, eq]
      have br := H.bounded (test_rest hf (List.forall_mem_cons.mpr ⟨hp, hl⟩) hε)
      rw [re] at br
      rw [re, agg, tiny, inf_assoc]
      change cadd _ (y p ⊓ g) = _ ∧ _ + A.fee (y p ⊓ g) ≤ _
      constructor
      · rw [(hs.flat.rotates (hm hr) (hs.sup_mem (hm hp) hg)
              (hs.inf_mem (hm hp) hg)).assoc,
            cadd_comm (y p ⊔ g), cadd_sort, cadd_comm (y p) g,
            ← (hs.flat.rotates (hm hr) hg (hm hp)).assoc, eq, H.add ha hp]
      · have bp := H.bounded hp
        have bg : A.BoundedFlag g := (H.bounded_tiny hf hl).inf (A.boundedFlag_anchor ε)
        cash only [cost, bp.submod bg, (H.bounded hr).subadd (bp.sup bg) br,
          H.additive ha hp (half_pos hδ) ht.2]

omit H in
private lemma integral_eq {x : F A.L} (hx : 0 ≤ x) (hε : 0 ≤ ε) :
    (∫ t in Icc (0:ℝ) ε, A.charge (scut x t)) = A.fee (x ⊓ anchor ε) := by
  have hc : InCap 0 ε (x ⊓ anchor ε) :=
    ⟨le_inf (by rwa [anchor_zero]) (anchor_mono hε), inf_le_right⟩
  rw [A.fee_eq_Icc hc, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp [scut_inf, scut_anchor, ht.2]

/-- Uncrossing comparison. At a sufficient width the cost of a meet in
the second ambient (integrated on [0,ε]) is bounded by that in the first
plus an error. -/
theorem compare {B : Ambient V} {y' : (Age α → ℝ) → F B.L}
    (H' : Model B h K w T y')
    (h_fee : ∀ {g}, IsTest h g → B.fee (y' g) = A.fee (y g))
    (hf : IsTest h f) (hl : ∀ p ∈ l, IsTest h p)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hδ : 0 < δ) (ht : threshold T f l δ ≤ w) :
    (∫ t in Icc (0:ℝ) ε, B.charge (scut (tiny y' f l) t)) -
      (∫ t in Icc (0:ℝ) ε, A.charge (scut (tiny y f l) t)) ≤ δ*K := by
  rw [integral_eq (H.nonneg_tiny hf hl) hε, integral_eq (H'.nonneg_tiny hf hl) hε]
  have ha := test_agg hf hl
  have hr := test_rest hf hl hε
  have upper := (H'.uncross hf hl hK hε hδ ht).2
  have eq := (H.uncross hf hl hK hε hδ ht).1
  rw [h_fee hr, h_fee ha, ← eq] at upper
  have lower := (H.bounded hr).subadd ((H.bounded_tiny hf hl).inf (A.boundedFlag_anchor ε))
    (by rw [eq]; exact H.bounded ha)
  cash only [upper, lower]

end Model

end OAI.NumberTheory.BSD.C04.Uncross
