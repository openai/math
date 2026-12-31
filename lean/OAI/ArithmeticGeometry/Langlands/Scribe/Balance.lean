module
import Mathlib.Tactic.Linarith

public import OAI.ArithmeticGeometry.Langlands.Scribe.Diagonal
import OAI.NumberTheory.Langlands.RawPP.Length.FreeLength

/-!
# Balanced projections of diagonals
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Scribe

open NumberTheory.Langlands

open scoped Ac
open bip

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {C E : Ac.{0}} [Abel E] [Measured E] (H : AF C E)
variable {U W V : C} {X Y Z : E}

local notation "m" => Length.sb (len E)

/-- Criterion making a projection an isomorphism on the diagonal:
a balanced partition of the length; β is the sacrificed side. -/
structure Balance {F : AF C E} (p : AT H F) where
  α : Length E ℝ
  β : Length E ℝ
  sum (X : E) : α X + β X = len E X
  rank {U V : C} (f : Mor U V) :
    α.rk (H.map f) = β.rk (H.map f)
  level (W : C) : len E (F W) = α (H W)
  onto (W : C) : α.rk (p.app W) = α (H W)

variable {D : Ac.{0}} [Abel D] [Measured D]
    {L : AF E D} {H} (d : Diagonal H L)
    {F : AF C E} {p : AT H F} (b : Balance H p)

lemma Diagonal.half (W) :
    (len D).sb (d.cut W) = len E (H W) / 2 := by
  have h := d.volume (0 : Mor (H W) 0)
  rw [AF.map_zero, Mor.ker_zero, Mor.ker_zero, inf_top_eq] at h
  rw [h]
  apply le_antisymm
  · refine (wt_le ..).mpr ?_
    intro T _
    rw [top_inf_eq, Mor.aid_pull]
    linarith [(len E).sb_le T]
  · have h := test H (aid (H W)) ⊤ (T := ⊤) (.top ..)
    rw [top_inf_eq, Mor.aid_pull, Length.sb_top] at h
    linarith

namespace Balance

lemma sum_sb (P : Sb X) : b.α.sb P + b.β.sb P = m P := b.sum _

lemma half (W) : b.α (H W) = len E (H W) / 2 := by
  have h : b.α (H W) = b.β (H W) := by simpa using b.rank (aid W)
  linarith [b.sum (H W)]

lemma match_sb {T : Sb (H W)} (h : Tame H T) : b.β.sb T = m T / 2 := by
  have e : b.α.sb T = b.β.sb T :=
    (H.ppLength b.β).app_of_rank (H.ppLength b.α) (AddMonoidHom.id ℝ)
      (by intro _ _ f; rw [AF.ppLength_rank, AF.ppLength_rank, b.rank]; rfl)
      (.id _) h
  linarith [b.sum_sb T]

include b in
lemma vanish (W) :
    (len D).sb (d.cut W ⊓ (L.map (p.app W)).ker) = 0 := by
  refine le_antisymm ?_ ((len D).sb_nonneg _)
  rw [d.volume]
  refine (wt_le ..).mpr ?_
  intro T h
  rw [Mor.aid_pull, ← b.sum_sb, ← b.match_sb h, sub_nonpos]
  apply le_trans (add_le_add (b.α.sb_mono inf_le_left) (b.β.sb_mono inf_le_right))
  linarith [b.onto W, b.α.ker_add_rk (p.app W)]

include b in
lemma iso (W) : ((d.cut W).incl ≫ₐ L.map (p.app W)).IsIso := by
  rw [(len_faithful D).isIso_iff, Length.rk_incl_seq]
  have h := (len D).sb_push_add (L.map (p.app W)) (d.cut W)
  rw [vanish d b, add_zero] at h
  exact ⟨h, by rw [h, d.half, d.scale.len_eq, b.level, b.half]⟩

end Balance

namespace Diagonal

def project (W : C) : IsoA (d.cut W).obj (L (F W)) :=
  (b.iso d W).iso

lemma project_square (f : Mor W V) :
    (Mor.sends_iff_pull.mpr (d.natural f)).restrict ≫ₐ (d.project b V).hom =
    (d.project b W).hom ≫ₐ (F.seq L).map f := by
  change _ ≫ₐ _ ≫ₐ _ = (_ ≫ₐ _) ≫ₐ L.map (F.map f)
  rw [← Mor.seq_assoc, Mor.Sends.restrict_incl, Mor.seq_assoc, Mor.seq_assoc,
    ← AF.map_seq, p.natural, AF.map_seq]

def compare {G : AF C E} {q : AT H G} (c : Balance H q) :
    AI (F.seq L) (G.seq L) where
  app W := (d.project b W).symm.trans (d.project c W)
  natural {W V} f := by
    apply (d.project b W).hom_epic.cancel.mp
    simp only [IsoA.trans_hom, IsoA.symm_hom]
    rw [Mor.seq_assoc _ _ ((G.seq L).map f),
      ← Mor.seq_assoc, ← d.project_square b,
      Mor.seq_assoc, ← d.project_square c]
    simp

end Diagonal
end OAI.ArithmeticGeometry.Langlands.Scribe
