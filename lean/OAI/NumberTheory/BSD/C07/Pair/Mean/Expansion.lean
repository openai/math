module
public import OAI.NumberTheory.BSD.C04.Packet.Mode
public import OAI.NumberTheory.BSD.C04.Herm.RankOne
public import OAI.NumberTheory.BSD.C04.Herm.SplitInv

/-!
# Changing widths on a frame
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

variable {κ : Type*}

namespace Herm

variable {R : Type*} [Field R] [StarRing R] {A : Herm κ R}

lemma IsDiag.split (h : A.IsDiag) (i : κ) : A.Split i (A i i) := by
  classical
  rw [split_iff]
  intro j
  split_ifs with e
  · rw [e]
  · exact h e

variable [Finite κ]

lemma Split.span_single [DecidableEq κ] {i : κ} {r : R}
    (h : A.Split i r) (hd : A.det ≠ 0) :
    A.span (Pi.single i 1) = r := by
  rw [span, quad_single, (h.inv hd).diag, inv_inv]

lemma IsDiag.span_axis (h : A.IsDiag) (hd : A.det ≠ 0) (i : κ) :
    A.span ((Col.axis i).vec R) = A i i := by
  classical
  rw [Col.vec_axis, (h.split i).span_single hd]

lemma IsDiag.span_signed (h : A.IsDiag) (hd : A.det ≠ 0) (i : SignedAxis κ) :
    A.span (i.col.vec R) = A i.idx i.idx := by
  induction i using SignedAxis.inductionOn with
  | posCase i => rw [SignedAxis.col_pos, h.span_axis hd, SignedAxis.idx_pos]
  | negCase i =>
    rw [SignedAxis.col_neg, SignedAxis.col_pos, Col.vec_neg, span, quad_neg_vec]
    exact h.span_axis hd i

end Herm

namespace PktMode

variable {ι : Type*} [Finite κ] {m : PktMode} {A C : Herm κ ℚ}
variable {v : ι → Col κ}

namespace Frame
variable (h : m.Frame A v)
include h

lemma span_pos (i : ι) : 0 < A.span ((v i).vec ℚ) :=
  h.pd.pd.span_pos ((v i).vec_ne_zero ℚ)

section single
variable {j : ι} {t : ℚ}

lemma turn (ht : 0 < A.span ((v j).vec ℚ) + t) :
    m.Frame (A + t • (v j).sq ℚ) v where
  pd := ⟨h.pd.width.add ((h.column j).ray.sq.smul t), by
    rw [Col.sq_eq]
    exact (h.pd.pd.pd_add_outer ((v j).vec_ne_zero ℚ)).mpr ht⟩
  valid := {
    allowed := h.valid.allowed
    separated := h.valid.separated
    diag := by
      intro
      exact h.valid.diag.add ((h.valid.axis j).sq.smul t)
    axis := by intro; exact h.valid.axis
  }
  column := h.column

lemma span_turn (ht : 0 < A.span ((v j).vec ℚ) + t) :
    (A + t • (v j).sq ℚ).span ((v j).vec ℚ) = A.span ((v j).vec ℚ) + t := by
  have k := (h.turn ht).pd.pd
  rw [Col.sq_eq] at k ⊢
  exact h.pd.pd.span_add_outer ((v j).vec_ne_zero ℚ) k

lemma span_turn_ne (ht : 0 < A.span ((v j).vec ℚ) + t) {i : ι} (hne : i ≠ j) :
    (A + t • (v j).sq ℚ).span ((v i).vec ℚ) = A.span ((v i).vec ℚ) := by
  let : Nontrivial ι := ⟨i,j,hne⟩
  obtain ⟨s, hs, rfl⟩ := h.valid.exists_signed
  have k := h.turn ht
  rw [k.valid.diag.span_signed k.pd.pd.det_pos.ne', h.valid.diag.span_signed h.pd.pd.det_pos.ne',
    Herm.add_apply, Herm.smul_apply, Col.sq_apply, (s j).col_of_ne (hs.ne hne)]
  simp

lemma delta_turn (ht : 0 < A.span ((v j).vec ℚ) + t) :
    m.delta (A + t • (v j).sq ℚ) =
      m.delta A * ((A.span ((v j).vec ℚ) + t) / A.span ((v j).vec ℚ)) := by
  rw [(h.turn ht).pd.delta, h.pd.delta, Col.sq_eq,
    h.pd.pd.det_add_outer t ((v j).vec_ne_zero ℚ)]
  ring

end single

section many
variable {t : ι → ℚ}

lemma turns (ht : ∀ i, 0 < A.span ((v i).vec ℚ) + t i)
    {s : Finset ι} (e : A + ∑ i ∈ s, t i • (v i).sq ℚ = C) :
    m.Frame C v ∧
    (∀ i ∈ s, C.span ((v i).vec ℚ) = A.span ((v i).vec ℚ) + t i) ∧
    (∀ i ∉ s, C.span ((v i).vec ℚ) = A.span ((v i).vec ℚ)) ∧
    m.delta C = m.delta A * ∏ i ∈ s,
      ((A.span ((v i).vec ℚ) + t i) / A.span ((v i).vec ℚ)) := by
  classical
  subst C
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert j s hj ih =>
    have es := Finset.sum_insert (f := fun i => t i • (v i).sq ℚ) hj
    rw [add_comm (t j • (v j).sq ℚ)] at es
    rw [es, ← add_assoc, Finset.prod_insert hj]
    obtain ⟨k, kin, kout, kd⟩ := ih
    have hj' := ht j
    rw [← kout j hj] at hj'
    refine ⟨k.turn hj', ?_, ?_, ?_⟩
    · intro i hi
      by_cases e : i = j
      · subst i
        rw [k.span_turn hj', kout j hj]
      rw [k.span_turn_ne hj' e, kin i ((Finset.mem_insert.mp hi).resolve_left e)]
    · intro i hi
      rw [Finset.mem_insert, not_or] at hi
      rw [k.span_turn_ne hj' hi.1, kout i hi.2]
    · rw [k.delta_turn hj', kd, kout j hj, mul_assoc]
      congr 1
      exact mul_comm _ _

lemma resize [Fintype ι] {a : ι → ℚ} (ha : ∀ i, 0 < a i)
    (e : A + ∑ i, (a i - A.span ((v i).vec ℚ)) • (v i).sq ℚ = C) :
    m.Frame C v ∧ (∀ i, C.span ((v i).vec ℚ) = a i) ∧
    m.delta C = m.delta A * ∏ i, (a i / A.span ((v i).vec ℚ)) := by
  simpa using h.turns (t := fun i => a i - A.span ((v i).vec ℚ)) (by simpa) e

end many
end Frame
end PktMode
end OAI.NumberTheory.BSD
