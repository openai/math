module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant.Card

/-!
# Critical orientation readings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant

open Plate Dia CategoryTheory

open scoped Classical

open Common Hang Beat

namespace Card
variable {m d : ℤ} {b : Beat m}
variable {R : Type} [CommRing R] {T D : Dia (VI R)} {c : footD R d ⟶ᵈ T}
variable {f : c.cone ⟶ᵈ D} {k r : ℕ} (s : Card b f k r)
variable (a : ℚ →+* R) (ha : a.Smooth) (ξ : R →+* Qbar)

local notation "A" => f.cone
local notation "N" => (2*(r:ℤ))

include s in
lemma detectorsA : Nonempty (Detector k a ha ξ N A) := by
  apply detectors
  intro i
  refine space_ge k a ha ξ (Strict A ((A).deg i)).low (fun j => s.slopeA j.val (fun h => ?_)) (show N-1 < N by omega)
  have jlt : (A).deg (tip f) < (A).deg i := h ▸ j.property
  have e := s.highTip i (s.nearTip.symm.trans_le jlt.le)
  rw [e] at jlt
  exact lt_irrefl _ jlt

lemma baseRoot :
    peg s.t.pos s.t.cell s.t.deg = s.t.into := rfl

variable {a ha ξ}

def Root (z : high k a ha ξ N D) : Prop :=
  visit k a ha ξ s.t.into z.val = ori k a ha ξ (D.X s.t.cell) r

lemma solo_zero {z : high k a ha ξ N D} (h : s.Root z) :
    Solo r 0 (s.crit b.star) 1 z.val := by
  refine ⟨by rw [mul_zero]; exact s.t.pos, by rw [s.deg,low,_root_.ite_eq_left rfl], ?_,?_⟩
  · rw [s.rank, low,_root_.ite_eq_left rfl]
  intro l hl
  obtain rfl := s.t.unique l hl
  rw [s.star,_root_.ite_eq_left rfl,one_smul,ray,sub_zero,Int.toNat_natCast]
  exact h

variable (k a ha ξ f r) in
abbrev cap := (visit k a ha ξ f.ι).sliceQ N

def Dark (a : ℚ →+* R) (ha : a.Smooth) (ξ : R →+* Qbar) : Prop :=
  ∀ z, visit k a ha ξ s.t.into (cap f k r a ha ξ z).val = 0

lemma inr_mat (i : D.I) :
    f.ι.mat i = Word.single ⟨.inr i,𝟙 _⟩ := rfl

private lemma dark (h : s.Dark a ha ξ)
    (rdr : Detector k a ha ξ N A) (z) :
    rdr.eye (.inr s.t.cell) z = 0 := by
  have e : s.t.into ≫ᵈ f.ι =
      peg s.lowA (.inr s.t.cell) s.t.deg := by
    apply Hom.ext; funext i
    rw [← s.baseRoot,Hom.mat_post,DMat.seq_apply,peg_mat,Word.single_bind,peg_mat]
    rw [inr_mat,Word.map_single,Category.id_comp]
    rfl
  rw [rdr.eye_min s.lowA (.inr s.t.cell) s.t.deg,← e]
  exact (visit_post k a ha ξ s.t.into f.ι z.val).trans (h z)

lemma detect (h : s.Dark a ha ξ) (rdr : Detector k a ha ξ N A)
    (z) (hz : ∀ x, rdr.eye (s.label x) z = 0) : z = 0 := by
  apply rdr.detect
  rintro ((_|i)|i)
  · have := hz b.star; rw [s.label_star] at this; exact this
  · refine ge_relative k a ha ξ _ ?_ (rdr.deg _ _)
    change N + -(T.deg i + 1) < 2*(T.X i).rank
    rw [s.rankT]
    have := (s.degT i).1; omega
  · rcases (s.slope i).eq_or_lt with eq | lt
    · obtain ⟨x,rfl⟩ := s.spans i eq
      by_cases e : x = b.star
      · rw [e,s.star]; exact s.dark h rdr z
      · rw [← s.label_of e]; exact hz x
    · refine ge_relative k a ha ξ _ ?_ (rdr.deg _ _)
      change N + -(D.deg i) < 2*(D.X i).rank; omega

variable (a ha ξ) in
abbrev unit (x : b.X) := s.fee x • ray k a ha ξ r ((A).X (s.label x)) (b.wt x)

variable (a ha ξ) in
lemma unit_ne (x : b.X) : s.unit a ha ξ x ≠ 0 := by
  obtain ⟨hi,le⟩ := s.lit x
  exact smul_ne_zero (s.fee_ne x) (ori_ne _ _ _ _ _ (by omega) (by omega))

lemma gen (rdr : Detector k a ha ξ N A) (x z) :
    ∃ q : ℚ, rdr.eye (s.label x) z = q • s.unit a ha ξ x := by
  obtain ⟨hi,le⟩ := s.lit x
  have g := rdr.deg (s.label x) z
  rw [s.dg, show N+-(2*b.wt x) = 2*((r:ℤ)-b.wt x).toNat by omega] at g
  obtain ⟨t,eq⟩ := ori_span _ _ _ _ _ g
  exact ⟨t / s.fee x, by rwa [unit,smul_smul,div_mul_cancel₀ _ (s.fee_ne x)]⟩

variable (a ha ξ) in
abbrev opL (x : b.X) := pull k a ha ξ N (b.pos x).le (s.L x)

lemma test (rdr : Detector k a ha ξ N A) {z} (h : s.Root z)
    (x y) (le : b.wt x ≤ b.wt y) :
    rdr.eye (s.label x) (s.opL a ha ξ y z) =
      if x = y then s.unit a ha ξ x else 0 := by
  rw [opL,(s.solo_zero h).see _ _ _ (by omega) _ (s.dg x) (s.lit x),add_zero]
  split
  · rename_i e; rw [mul_one,s.costar x y e]
    split
    · rfl
    · exact zero_smul _ _
  · rename_i e; rw [zero_smul,_root_.ite_eq_right (fun v => e (congrArg _ v))]

end Card
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Slant
