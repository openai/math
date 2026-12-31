module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Hull
import OAI.NumberTheory.Langlands.Length.LengthBipro
import Mathlib.Tactic.Linarith

/-!
# Single-axis assay
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
open Cube
open scoped Ac

variable {n : ℕ}

namespace Arena
open scoped ENNReal
variable {C : Ac} [Abel C]

variable (ℓ : Length C ℝ)

lemma defect_length {X : C} (S T : Sb X) :
    ℓ (S.defect T) = ℓ.sb S - ℓ.sb (S ⊓ T) := by
  rw [eq_sub_iff_add_eq]
  have h := ℓ.sb_push_add T.proj S
  rw [Sb.ker_proj] at h
  exact h

set_option backward.isDefEq.respectTransparency.types false in
lemma bulk_mid (x : Arena C n) (k) :
    ℓ (x.gauge k .mid) =
      ∑ v : Layer n k, ℓ ((x.hi v).defect (x.lo v)) := by
  simp only [gauge, arrow, Runway.src, Runway.tgt, Mor.aid_push,
    defect_length,upper,lower,layerCut, ← Sb.prodPi_inf,Length.sb_prodPi,Finset.sum_sub_distrib]

lemma entry_bound {ι κ : Type} [Finite ι] [Finite κ] {X : ι → C} {Y : κ → C}
    (f : Mor (bipro X) (bipro Y)) (S : ∀ i, Sb (X i)) (T : ∀ j, Sb (Y j))
    (i : ι) (j : κ) :
    ℓ (((bipro.entry f j i).push (S i)).defect (T j)) ≤
      ℓ ((f.push (Sb.prodPi S)).defect (Sb.prodPi T)) := by
  apply (ENNReal.ofReal_le_ofReal_iff (ℓ.nonneg _)).mp
  change ℓ.en _ ≤ ℓ.en _

  rw [length_defect, length_defect, bipro.entry,Mor.seq_push,Mor.seq_push,
    ← Sb.push_proj_prodPi T j]
  refine (ℓ.en.eGap_push ..).trans (ℓ.en.eGap_mono_left (f.push_mono ?_) _)
  rw [Mor.push_le_iff, Sb.pull_incl_prodPi]

theorem one_edge : Edge (⊥ : Vtx 1) ⊤ := by
  exact ⟨bot_le,by simp [codim]⟩

def flow (x : Arena C 1) :=
  ((x.edge _ _ one_edge).push (x.hi ⊥)).defect (x.lo ⊤)

theorem single_flow (x : Arena C 1) :
    ℓ x.flow ≤ ℓ (x.gauge 0 .target) := by
  have s : sign (⊥ : Vtx 1) ⊤ = 1 := by simp [sign,parity,codim]
  have h := entry_bound ℓ (diff x.obj x.edge 0)
    (fun v => x.hi v) (fun v => x.lo v)
    ⟨⊥,by simp [level]⟩ ⟨⊤,by simp [level]⟩
  rw [entry_diff, inc_edge one_edge, s, one_smul ℤ] at h
  exact h

private lemma cases_one (v : Vtx 1) :
    (v = ⊥ ∧ level v = 0) ∨ (v = ⊤ ∧ level v = 1) := by
  cases e : v 0
  · left; exact ⟨funext fun i => Subsingleton.elim (0:Fin 1) i ▸ e,
      by simp [level,e]⟩
  · right; exact ⟨funext fun i => Subsingleton.elim (0:Fin 1) i ▸ e,
      by rw [level, Fin.sum_univ_one, e]; rfl⟩

theorem single_cost (x : Arena C 1) (k) {e : ℝ} (nn : 0 ≤ e)
    (bound : ∀ v, ℓ ((x.hi v).defect (x.lo v)) ≤ e + ℓ x.flow) :
    x.cost ℓ k ≤ e := by
  unfold cost shortage
  apply max_le nn
  simp only [bulk_mid]
  generalize a : ℓ (x.gauge k .source) = s
  generalize b : ℓ (x.gauge k .target) = t
  have sn : 0 ≤ s := a ▸ ℓ.nonneg _
  have tn : 0 ≤ t := b ▸ ℓ.nonneg _
  cases isEmpty_or_nonempty (Layer 1 k) with
  | inl h =>
    rw [Fintype.sum_empty]
    linarith
  | inr h =>
    obtain ⟨v⟩ := h
    let : Unique (Layer 1 k) := {
      default := v
      uniq w := by
        have := v.property
        have := w.property
        apply Subtype.ext
        rcases cases_one v.val with ⟨d,h⟩|⟨d,h⟩ <;>
          rcases cases_one w.val with ⟨d',h'⟩|⟨d',h'⟩ <;>
            first | exact d'.trans d.symm | omega }
    rw [Fintype.sum_unique, sub_le_iff_le_add]
    refine (bound _).trans (add_le_add le_rfl ((single_flow ..).trans ?_))
    have d : k = 0 ∨ k = 1 := v.property ▸ ((cases_one v.val).imp And.right And.right)
    rcases d with rfl|rfl
    · exact b.le.trans (le_add_of_nonneg_left sn)
    · exact a.le.trans (le_add_of_nonneg_right tn)

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
