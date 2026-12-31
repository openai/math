module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWrap

/-!
# Canonical maps of intervals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Cut Pt

namespace Ivl

variable {S : PP Mat} {I J K : Ivl S} {X : Cut S}

/-- The natural map goes forward (both numerator and denominator). -/
structure Fwd (I J : Ivl S) : Prop where
  lo_le : I.lo ≤ J.lo
  hi_le : I.hi ≤ J.hi

theorem Fwd.refl (I : Ivl S) : I.Fwd I := ⟨le_rfl, le_rfl⟩

theorem Fwd.trans (h : I.Fwd J) (k : J.Fwd K) : I.Fwd K :=
  ⟨h.lo_le.trans k.lo_le, h.hi_le.trans k.hi_le⟩

theorem IsSub.fwd (h : I.IsSub J) : I.Fwd J := ⟨h.lo_eq.le, h.hi_le⟩

theorem IsQuot.fwd (h : I.IsQuot J) : J.Fwd I := ⟨h.lo_le, h.hi_eq.ge⟩

/-- Natural relation. -/
def step (I J : Ivl S) : Cut S :=
  I.ident ≫ₖ J.ident

@[simp] theorem rev_step (I J : Ivl S) : (I.step J).rev = J.step I := by
  rw [step, step, rev_seq, rev_ident, rev_ident]

@[simp] theorem step_self (I : Ivl S) : I.step I = I.ident := I.rel_ident.ident_seq

@[simp] theorem dom_step (I J : Ivl S) : (I.step J).dom = I.clamp J.hi := by
  rw [step, dom_seq, rev_ident, dom_ident, image_ident]

@[simp] theorem ran_step (I J : Ivl S) : (I.step J).ran = J.clamp I.hi := by
  rw [← dom_rev, rev_step, dom_step]

@[simp] theorem ker_step (I J : Ivl S) : (I.step J).ker = I.clamp J.lo := by
  rw [step, ker_seq, rev_ident, ker_ident, image_ident]

@[simp] theorem mulVal_step (I J : Ivl S) : (I.step J).mulVal = J.clamp I.lo := by
  rw [← ker_rev, rev_step, ker_step]

theorem rel_step (I J : Ivl S) : (I.step J).Rel I J := by
  apply Rel.mk
  all_goals simp only [dom_step, ran_step, ker_step, mulVal_step]
  all_goals first | exact (has_clamp _ _).1 | exact (has_clamp _ _).2

theorem Has.image_step (h : I.Has X) (J : Ivl S) : (I.step J).image X = J.clamp X := by
  rw [step, image_seq, h.image_ident, Ivl.image_ident]

theorem Within.step (h : I.Within J) : I.step J = I.ident := h.seq_ident
theorem Within.step' (h : I.Within J) : J.step I = I.ident := h.ident_seq

namespace Fwd
variable (h : I.Fwd J)
include h

theorem clamp (hx : I.Has X) : J.clamp X = X ⊔ J.lo := by
  rw [Ivl.clamp, inf_eq_left.mpr (hx.2.trans h.hi_le)]

theorem clamp' (hx : J.Has X) : I.clamp X = X ⊓ I.hi := by
  rw [clamp_alt, sup_eq_right.mpr (h.lo_le.trans hx.1)]

theorem hom_step : (I.step J).Hom I J :=
  ⟨rel_step .., by rw [dom_step, h.clamp' J.has_hi, inf_eq_right.mpr h.hi_le],
    by rw [mulVal_step, h.clamp I.has_lo, sup_eq_right.mpr h.lo_le]⟩

theorem ker_step : (I.step J).ker = J.lo ⊓ I.hi := by
  rw [Ivl.ker_step, h.clamp' J.has_lo]

theorem ran_step : (I.step J).ran = I.hi ⊔ J.lo := by
  rw [Ivl.ran_step, h.clamp I.has_hi]

theorem image_step (hx : I.Has X) : (I.step J).image X = X ⊔ J.lo := by
  rw [hx.image_step, h.clamp hx]

theorem image_step' (hx : J.Has X) : (J.step I).image X = X ⊓ I.hi := by
  rw [hx.image_step, h.clamp' hx]

theorem pair_mem_step {x y} :
    pair x y ∈ I.step J ↔ x ∈ I.hi ∧ x-y ∈ J.lo := by
  rw [step, pair_mem_seq]
  simp only [pair_mem_ident]
  constructor
  · rintro ⟨z,⟨hx,hxz⟩,_,hzy⟩
    exact ⟨hx, by simpa using add_mem (h.lo_le hxz) hzy⟩
  · rintro ⟨hx,hxy⟩
    exact ⟨x, ⟨hx,by simp⟩, h.hi_le hx, hxy⟩

theorem diag_le_step : I.hi.diag ≤ I.step J :=
  le_pair.mpr (fun x y hx => h.pair_mem_step.mpr ⟨hx.1, by rw [(pair_mem_diag.mp hx).2]; simp⟩)

theorem step_eq :
    I.step J = I.hi.diag ⊔ I.lo.prod J.lo := by
  refine le_antisymm ?_ (sup_le h.diag_le_step (rel_step ..).1)
  apply le_pair.mpr
  intro x y hxy
  obtain ⟨hx,d⟩ := h.pair_mem_step.mp hxy
  refine ⟨pair x x, ⟨hx,rfl⟩, pair 0 (y-x), pair_mem_prod.mpr ⟨zero_mem _,?_⟩,?_⟩
  · rw [← neg_sub]; exact neg_mem d
  · simp

theorem step_seq (g : J.Fwd K) :
    I.step J ≫ₖ J.step K = I.step K := by
  apply (h.hom_step.seq g.hom_step).eq_of_le (h.trans g).hom_step
  apply le_pair.mpr
  intro x z
  rw [pair_mem_seq, (h.trans g).pair_mem_step]
  simp only [h.pair_mem_step, g.pair_mem_step]
  exact fun ⟨_,⟨hx,a⟩,_,b⟩ => ⟨hx, by simpa using add_mem (g.lo_le a) b⟩

end Fwd
end Ivl


namespace Ivl.Fwd

variable {S : PP Mat} {I I' J J' : Ivl S} {R T : Cut S}

theorem ident_le (h : I.Fwd J) : I.ident ≤ J.ident :=
  fun _ hx => ⟨h.hi_le hx.1, h.lo_le hx.2⟩

theorem sq_le (h : I.Fwd I') (k : J.Fwd J')
    (hr : R.Rel I J) (ht : T.Rel I' J') :
    R ≫ₖ J.step J' ≤ I.step I' ≫ₖ T ↔ R ≤ T := by
  rw [step, step, ← seq_assoc, hr.seq_ident, seq_assoc, ht.ident_seq]
  constructor
  · intro e
    calc
      R = R ≫ₖ J.ident := hr.seq_ident.symm
      _ ≤ R ≫ₖ J'.ident := seq_mono le_rfl k.ident_le
      _ ≤ I.ident ≫ₖ T := e
      _ ≤ I'.ident ≫ₖ T := seq_mono h.ident_le le_rfl
      _ = T := ht.ident_seq
  · intro e
    calc
      R ≫ₖ J'.ident = I.ident ≫ₖ R ≫ₖ J'.ident := by rw [← seq_assoc, hr.ident_seq]
      _ ≤ I.ident ≫ₖ T ≫ₖ J'.ident := seq_mono le_rfl (seq_mono e le_rfl)
      _ = _ := by rw [ht.seq_ident]

theorem sq (h : I.Fwd I') (k : J.Fwd J')
    (hr : R.Hom I J) (ht : T.Hom I' J') :
    R ≫ₖ J.step J' = I.step I' ≫ₖ T ↔ R ≤ T := by
  rw [← h.sq_le k hr.rel ht.rel]
  exact ⟨Eq.le, (hr.seq k.hom_step).eq_of_le (h.hom_step.seq ht)⟩

end Ivl.Fwd
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
