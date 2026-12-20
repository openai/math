module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.DiagPart
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Integral

/-!
# Induction for diagonal section widths

Between two points of a grid with diagonal difference, one may
reduce questions on sections to positive single-coordinate steps.
For instance, this shortens naturality checks. Uses Künneth.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open HMat

variable {T : Tower} [T.Laws]
variable {S : Finset ℕ} {D : Set (HMat ℕ)}

/-- From composition and addition, reduce to positive axis steps. -/
theorem Grid.induction_sections (hg : Grid S D)
    (P : HMat ℕ → HMat ℕ → T.A → Prop)
    (zero : ∀ ⦃u v⦄, u ∈ D → v ∈ D → P u v 0)
    (scalar : ∀ ⦃u⦄, u ∈ D → ∀ x : KB, P u u (algebraMap KB T.A x))
    (axis : ∀ ⦃u i⦄ ⦃q : ℚ⦄ ⦃s⦄, u ∈ D → i ∈ S → 0 < q →
      s ∈ T.H (q • diagId {i}) → P u (u + q • diagId {i}) s)
    (add : ∀ ⦃u v s t⦄, u ∈ D → v ∈ D →
      s ∈ T.H (v-u) → t ∈ T.H (v-u) → P u v s → P u v t → P u v (s+t))
    (comp : ∀ ⦃u v w s t⦄, u ∈ D → v ∈ D → w ∈ D →
      s ∈ T.H (v-u) → t ∈ T.H (w-v) → P u v s → P v w t → P u w (t*s))
    {u v s} (hu : u ∈ D) (hv : v ∈ D) (hd : (v-u).Diagonal) (hs : s ∈ T.H (v-u)) :
    P u v s := by
  by_cases hz : s = 0
  · rw [hz]; exact zero hu hv
  have hw := (hg.width hv).sub (hg.width hu)
  choose q hq using hw.allowed.rat_diagonal
  have hq0 (i) : 0 ≤ q i := by
    rw [← Rat.cast_nonneg (K := ℝ), hq]
    exact diagonal_nonneg (T.nonneg hs hz) i
  let d (i : ℕ) := q i • diagId {i}
  have hdw (i) : (d i).Width {i} := (Width.diagId _).rat_smul _
  have base {b c t} (hb : b ∈ D) (ht : t ∈ T.H (c-b)) (he : c-b = 0) : P b c t := by
    rw [he] at ht
    obtain ⟨x,rfl⟩ := Tower.mem_H_zero.mp ht
    rw [sub_eq_zero.mp he]
    exact scalar hb x
  suffices ∀ I, I ⊆ S → ∀ b ∈ D, v-b = ∑ i ∈ I, d i → ∀ t ∈ T.H (v-b), P b v t by
    apply this S (Finset.Subset.refl _) u hu _ s hs
    refine (hd.eq_sum hw.on).trans (Finset.sum_congr rfl ?_)
    intro i _
    rw [← hq, Rat.cast_smul_eq_qsmul]
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _ b hb he t ht
    exact base hb ht (by rw [he, Finset.sum_empty])
  | @insert i I hi ih =>
    intro hsub b hb he t ht
    obtain ⟨hiS, hIS⟩ := Finset.insert_subset_iff.mp hsub
    let c := b + d i
    have hc : c ∈ D := hg.step hb hiS (hq0 i)
    have hcb : c-b = d i := add_sub_cancel_left ..
    have hvc : v-c = ∑ j ∈ I, d j := by
      rw [show c = b + d i from rfl, ← sub_sub, he, Finset.sum_insert hi, add_sub_cancel_left]
    have hvw : (v-c).Width I := by
      rw [hvc]
      exact .sum fun j hj => (hdw j).mono (Finset.singleton_subset_iff.mpr hj)
    have hcw : (c-b).Width {i} := hcb.symm ▸ hdw i
    rw [← sub_add_sub_cancel v c b] at ht
    refine Tower.kunneth_induction hvw hcw (Finset.disjoint_singleton_right.mpr hi) ht ?_ ?_
    · intro x y hx hy
      refine comp hb hc hv hy hx ?_ (ih hIS c hc hvc x hx)
      rcases (hq0 i).eq_or_lt with hzi|hpi
      · exact base hb hy (by rw [hcb]; dsimp [d]; rw [← hzi, zero_smul])
      · exact axis hb hiS hpi (by rw [hcb] at hy; exact hy)
    · intro x y hx hy
      rw [sub_add_sub_cancel] at hx hy
      exact add hb hv hx hy

end OAI.NumberTheory.BSD.RADCOM.Pen
