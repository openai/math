module

public import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Rank gaps

For a monotone length the gap measures failure of inclusion; its symmetrization
is a pseudodistance. This works in ordered groups (even partially ordered). We
show basic bounds and contraction of PP operations in each argument.
-/

public section

namespace OAI.NumberTheory.Langlands.RawPP.Length

variable {C : Ac} {X Y : C} {G : Type} [AddCommGroup G]

section Raw

variable {S : RawPP C} (L : S.Length G)

@[simp] theorem gap_self (p : S.pred X) : L.gap p p = 0 := by simp [gap]

theorem gap_of_le {p q : S.pred X} (h : p ≤ q) : L.gap p q = 0 := by
  rw [gap, inf_eq_left.mpr h, sub_self]

theorem dist_comm (p q : S.pred X) : L.dist p q = L.dist q p := by
  rw [dist, dist, sup_comm, inf_comm]

@[simp] theorem dist_self (p : S.pred X) : L.dist p p = 0 := by simp [dist]

theorem dist_of_le {p q : S.pred X} (h : p ≤ q) : L.dist p q = L q - L p := by
  rw [dist, sup_eq_right.mpr h, inf_eq_left.mpr h]

variable [PartialOrder G] {L}

theorem Strict.mono (h : L.Strict) : L.Mono := by
  intro _ p q hpq
  rcases hpq.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (h hlt).le

theorem Strict.eq_of_le {p q : S.pred X} (h : L.Strict) (hp : p ≤ q) (hq : L q ≤ L p) :
    p = q := hp.eq_or_lt.resolve_right fun hl => (h hl).not_ge hq

theorem Mono.nonneg (h : L.Mono) (p : S.pred X) : 0 ≤ L p :=
  (L.bot).symm.le.trans (h bot_le)

variable [IsOrderedAddMonoid G]

theorem Mono.gap_nonneg (h : L.Mono) (p q : S.pred X) : 0 ≤ L.gap p q :=
  sub_nonneg.mpr (h inf_le_left)

theorem Mono.dist_nonneg (h : L.Mono) (p q : S.pred X) : 0 ≤ L.dist p q :=
  sub_nonneg.mpr (h (inf_le_left.trans le_sup_left))

theorem Strict.gap_nonpos (h : L.Strict) {p q : S.pred X} :
    L.gap p q ≤ 0 ↔ p ≤ q := by
  rw [gap, sub_nonpos]
  exact ⟨fun e => inf_eq_left.mp (h.eq_of_le inf_le_left e),
    fun hp => (congrArg _ (inf_eq_left.mpr hp)).symm.le⟩

theorem Strict.gap_eq_zero (h : L.Strict) {p q : S.pred X} :
    L.gap p q = 0 ↔ p ≤ q := by
  rw [le_antisymm_iff, and_iff_left (h.mono.gap_nonneg ..), h.gap_nonpos]

theorem Mono.gap_le_dist (h : L.Mono) (p q : S.pred X) :
    L.gap p q ≤ L.dist p q :=
  sub_le_sub (h le_sup_left) le_rfl

theorem Mono.sub_le_gap (h : L.Mono) (p q : S.pred X) :
    L p - L q ≤ L.gap p q :=
  sub_le_sub le_rfl (h inf_le_right)

theorem Strict.dist_eq_zero (h : L.Strict) {p q : S.pred X} :
    L.dist p q = 0 ↔ p = q := by
  constructor
  · intro e
    exact le_antisymm (h.gap_nonpos.mp ((h.mono.gap_le_dist ..).trans e.le))
      (h.gap_nonpos.mp ((h.mono.gap_le_dist ..).trans ((L.dist_comm ..).trans e).le))
  · rintro rfl
    apply dist_self

theorem Mono.gap_antitone (h : L.Mono) (p : S.pred X) : Antitone (L.gap p) :=
  fun _ _ e => sub_le_sub le_rfl (h (inf_le_inf le_rfl e))

theorem Mono.map_le (h : L.Mono) (f : Mor X Y) (p) :
    L (S.map f p) ≤ L p := by
  conv => rhs; rw [L.add f p]
  exact le_add_of_nonneg_left (h.nonneg _)

end Raw

variable {S : PP C} (L : S.Length G)

theorem gap_eq (p q : S.pred X) :
    L.gap p q = L (p ⊔ q) - L q := by
  rw [gap, sub_eq_sub_iff_add_eq_add, L.sup_add_inf]

theorem dist_eq (p q : S.pred X) :
    L.dist p q = L.gap p q + L.gap q p := by
  rw [dist, gap_eq, gap, inf_comm, sub_add_sub_cancel]

theorem pre (f : Mor X Y) (q) :
    L (S.pre f q) = L (S.pre f ⊥) + L (S.map f ⊤ ⊓ q) := by
  rw [L.add f (S.pre f q), S.map_pre, inf_eq_right.mpr (S.pre_mono f bot_le)]

@[simp] theorem map_iso_hom (e : IsoA X Y) (p) :
    L (S.map e.hom p) = L p :=
  L.map_of_pre_eq_bot _ p (S.pre_hom_bot e)

@[simp] theorem map_iso_inv (e : IsoA X Y) (q) :
    L (S.map e.inv q) = L q := L.map_iso_hom e.symm q

@[simp] theorem pre_iso_hom (e : IsoA X Y) (q) :
    L (S.pre e.hom q) = L q := by rw [← S.map_inv, map_iso_inv]

@[simp] theorem pre_iso_inv (e : IsoA X Y) (p) :
    L (S.pre e.inv p) = L p := L.pre_iso_hom e.symm p

namespace Mono

variable [PartialOrder G] [IsOrderedAddMonoid G] {L} (h : L.Mono)

include h

theorem gap_mono (q : S.pred X) {p p'} (le : p ≤ p') :
    L.gap p q ≤ L.gap p' q := by
  rw [gap_eq, gap_eq]
  exact sub_le_sub (h (sup_le_sup le le_rfl)) le_rfl

theorem gap_triangle (p q r : S.pred X) : L.gap p r ≤ L.gap p q + L.gap q r := by
  calc
    L.gap p r ≤ L p - L ((p ⊓ q) ⊓ r) :=
      sub_le_sub le_rfl (h (inf_le_inf inf_le_left le_rfl))
    _ = L.gap p q + L.gap (p ⊓ q) r := (sub_add_sub_cancel ..).symm
    _ ≤ _ := add_le_add le_rfl (h.gap_mono r inf_le_right)

theorem dist_triangle (p q r : S.pred X) : L.dist p r ≤ L.dist p q + L.dist q r := by
  rw [dist_eq, dist_eq, dist_eq, add_add_add_comm, add_comm (L.gap q p)]
  exact add_le_add (h.gap_triangle ..) (h.gap_triangle ..)

theorem gap_inf_right (p q r : S.pred X) :
    L.gap (p ⊓ r) (q ⊓ r) ≤ L.gap p q := by
  apply le_trans _ (h.gap_mono q (inf_le_left (b := r)))
  rw [gap, gap]
  exact sub_le_sub le_rfl (h (le_inf inf_le_left
    (le_inf inf_le_right (inf_le_left.trans inf_le_right))))

theorem gap_inf (p q r s : S.pred X) :
    L.gap (p ⊓ r) (q ⊓ s) ≤ L.gap p q + L.gap r s := by
  apply (h.gap_triangle _ (q ⊓ r) _).trans
  apply add_le_add (h.gap_inf_right ..)
  rw [inf_comm q r, inf_comm q s]
  exact h.gap_inf_right ..

theorem gap_sup_right (p q r : S.pred X) :
    L.gap (p ⊔ r) (q ⊔ r) ≤ L.gap p q := by
  apply le_trans _ (h.gap_antitone p (le_sup_left (b := r)))
  rw [gap_eq, gap_eq]
  exact sub_le_sub (h (sup_le (sup_le le_sup_left
    (le_sup_right.trans le_sup_right)) le_sup_right)) le_rfl

theorem gap_sup (p q r s : S.pred X) :
    L.gap (p ⊔ r) (q ⊔ s) ≤ L.gap p q + L.gap r s := by
  apply (h.gap_triangle _ (q ⊔ r) _).trans
  apply add_le_add (h.gap_sup_right ..)
  rw [sup_comm q r, sup_comm q s]
  exact h.gap_sup_right ..

theorem gap_map (f : Mor X Y) (p q) :
    L.gap (S.map f p) (S.map f q) ≤ L.gap p q := by
  rw [gap_eq, gap_eq, ← S.map_sup, L.add f (p ⊔ q), L.add f q,
      add_sub_add_comm]
  exact le_add_of_nonneg_left (sub_nonneg.mpr (h (inf_le_inf le_sup_right le_rfl)))

theorem gap_pre (f : Mor X Y) (p q) :
    L.gap (S.pre f p) (S.pre f q) ≤ L.gap p q := by
  apply le_trans _ (h.gap_inf_right p q (S.map f ⊤))
  rw [gap, ← S.pre_inf, L.pre f p, L.pre f (p ⊓ q), add_sub_add_left_eq_sub, gap]
  rw [inf_comm p (S.map f ⊤)]
  exact sub_le_sub le_rfl (h (le_inf (inf_le_left.trans inf_le_left)
    (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_left))))

theorem dist_inf (p q r s : S.pred X) :
    L.dist (p ⊓ r) (q ⊓ s) ≤ L.dist p q + L.dist r s := by
  rw [dist_eq, dist_eq, dist_eq, add_add_add_comm]
  exact add_le_add (h.gap_inf ..) (h.gap_inf ..)

theorem dist_sup (p q r s : S.pred X) :
    L.dist (p ⊔ r) (q ⊔ s) ≤ L.dist p q + L.dist r s := by
  rw [dist_eq, dist_eq, dist_eq, add_add_add_comm]
  exact add_le_add (h.gap_sup ..) (h.gap_sup ..)

theorem dist_map (f : Mor X Y) (p q) :
    L.dist (S.map f p) (S.map f q) ≤ L.dist p q := by
  rw [dist_eq, dist_eq]
  exact add_le_add (h.gap_map ..) (h.gap_map ..)

theorem dist_pre (f : Mor X Y) (p q) :
    L.dist (S.pre f p) (S.pre f q) ≤ L.dist p q := by
  rw [dist_eq, dist_eq]
  exact add_le_add (h.gap_pre ..) (h.gap_pre ..)

end Mono
end OAI.NumberTheory.Langlands.RawPP.Length

namespace OAI.NumberTheory.Langlands.RankPP

theorem mono {C : Ac} {G : Type} [AddCommGroup G] [PartialOrder G] (S : RankPP C G) :
    S.len.Mono := S.strict.mono

end OAI.NumberTheory.Langlands.RankPP
