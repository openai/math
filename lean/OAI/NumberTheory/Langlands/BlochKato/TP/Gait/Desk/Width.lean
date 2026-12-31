module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Assay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Tune
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Meter

/-!
# Ledger: spectator width rise and splitting of Lines
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Scale Studio CX REC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (d : Desk K) (I : Batch)

section
variable {x z : ℕ} {a b : Pole K}

lemma tune_head (xz : x ≠ z) (a) : (d.tune z a).head I x = d.head I x := by
  rw [head,head,tune_header _ xz]

lemma tune_base_le (z) (ab : a ≤ b) :
    (d.tune z a).base I ≤ (d.tune z b).base I :=
  charge_mono (d.tune_v_le z ab)

lemma tune_start_le (ab : a ≤ b) (xz : x ≠ z) :
    (d.tune z a).start I x ≤ (d.tune z b).start I x := by
  rw [start,start,tune_head _ _ xz,tune_head _ _ xz]
  exact sub_le_sub (d.tune_base_le I z ab) le_rfl

variable {I} in
lemma tune_leaf_le (ab : a ≤ b) (xz : x ≠ z) (u : HP I K) :
    (d.tune z a).leaf x u ≤ (d.tune z b).leaf x u :=
  sub_le_sub (d.tune_start_le I ab xz) le_rfl

variable {I} in
lemma tune_Pad_le (ab : a ≤ b) (xz : x ≠ z) (u : HP I K) :
    (d.tune z a).Pad x u ≤ (d.tune z b).Pad x u :=
  add_le_add (d.tune_start_le I ab xz) le_rfl

lemma tune_bill_le (ab : a ≤ b) (xz : x ≠ z) (k) :
    (d.tune z a).bill I x k ≤ (d.tune z b).bill I x k :=
  d.tune_leaf_le ab xz _

lemma tune_Page_le (ab : a ≤ b) (xz : x ≠ z) (k) :
    (d.tune z a).Page I x k ≤ (d.tune z b).Page I x k :=
  d.tune_Pad_le ab xz _

end

variable {I} {R : Type} [Ring R] {J : Type} [Fintype J]
  {F : Fabric R (HD I K)}

structure Adjusts (M : Roll F J) : Prop where
  raise {z A} (spare : z ∉ A) {η} (h : 0 < η) {a b} (ab : a ≤ b)
      {u} (hu : (d.tune z a).Lines M A η u) :
      ∃ v, (d.tune z b).Lines M A η v ∧ (∀ x ∉ A, v x = 0) ∧
        ∀ x ∈ A, ∀ xz : x ≠ z, ∀ k, swift k →
          (d.tune z b).peek x k (v x) =
            voiceUp (d.tune_bill_le I ab xz k) ((d.tune z a).peek x k (u x))
  cut {z A} (spare : z ∉ A) {η} (h : 0 < η) {a b c} (s : Split (d.b z) a b c)
      {w} (hw : (d.tune z c).Lines M A η w) :
      ∃ u v, (d.tune z a).Lines M A η u ∧ (d.tune z b).Lines M A η v ∧
        (∀ x ∉ A, u x = 0 ∧ v x = 0) ∧
        ∀ x ∈ A, ∀ xz : x ≠ z, ∀ k, swift k → ∀ m n,
          (d.tune z c).peek x k (w x) =
            voiceUp (d.tune_bill_le I s.le₁ xz k) m +
            voiceUp (d.tune_bill_le I s.le₂ xz k) n →
            (d.tune z a).peek x k (u x) = m ∧
            (d.tune z b).peek x k (v x) = n

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
