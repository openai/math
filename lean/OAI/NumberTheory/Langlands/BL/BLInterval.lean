module

public import OAI.NumberTheory.Langlands.BL.BLBT

public import OAI.NumberTheory.Langlands.BLWindow
public import OAI.NumberTheory.Langlands.BLSum

/-!
# Window predicates as a lattice interval
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BL

open scoped Ac
open BF

variable {C : Ac} [Abel C] [Tau C] {A B : FB C}

/-- Negative counterpart to `BL.sup_shear`. -/
theorem inf_shear (f : Mor (bd C A) (bd C B)) (L : BL A) (M : BL B) :
    act (bshear f).symm (L.sum M) ⊓ L.sum M = (pull f L M).sum M := by
  refine eq_of_forall_le_iff fun P => ?_
  have hl : (bshear f).symm.inv ≫ₐ bfst = bfst := bip.shear_hom_fst f
  have hr : (bshear f).symm.inv ≫ₐ bsnd = bsnd + bfst ≫ₐ f := bip.shear_hom_snd f
  rw [le_inf_iff, le_act, sends_to_sum, hl, hr, le_sum, le_sum, sends_to_pull]
  exact ⟨fun ⟨⟨a,b⟩,_,c⟩ => ⟨⟨a, by simpa using b.sub c⟩, c⟩,
    fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a, c.add b⟩, a, c⟩⟩

variable {d : ℝ}

theorem ofSb_le_ofSb {X Y : Sb (win d A)} : ofSb X ≤ ofSb Y ↔ X ≤ Y :=
  (baseLayer A d).lift_le_lift

/-- Window predicates as a lattice interval. -/
@[expose] def ofSbIso (hd : 0 ≤ d) :
    Sb (win d A) ≃o Set.Icc ((base A).move (-d)) (base A) :=
  (baseLayer A d).intervalIso (floor_le _ hd)

variable (hd : 0 ≤ d)
include hd

theorem ofSb_sup (X Y : Sb (win d A)) : ofSb (X ⊔ Y) = ofSb X ⊔ ofSb Y :=
  congrArg Subtype.val (map_sup (ofSbIso hd) X Y)

theorem ofSb_inf (X Y : Sb (win d A)) : ofSb (X ⊓ Y) = ofSb X ⊓ ofSb Y :=
  congrArg Subtype.val (map_inf (ofSbIso hd) X Y)

theorem ofSb_range_iso (a : IsoA (bd C A) (bd C B)) (u : Mor A B)
    (k : (bd C).map u = a.hom) :
    ofSb ((win d).map u).range = act a (base _) ⊔ (base B).move (-d) := by
  refine eq_of_forall_ge_iff fun _ => ?_
  rw [ofSb_range hd, k, sup_le_iff, push_le, act_le]

theorem exists_chart_ofSb (X : Sb (win d A)) :
    ∃ (B : FB C) (a : IsoA (bd C B) (bd C A)) (u : Mor B A),
      (bd C).map u = a.hom ∧ ofSb X = act a (base _) ∧ X = ((win d).map u).range := by
  obtain ⟨B,a,ha⟩ := (ofSb X).exists_chart
  have h := ha.trans_le (ofSb_le X)
  rw [act_le, sends_base_iff] at h
  obtain ⟨u,hu⟩ := h
  refine ⟨_, a, u, hu, ha.symm, (ofSbIso hd).injective (Subtype.ext ?_)⟩
  change ofSb X = ofSb _
  rw [ofSb_range_iso hd a u hu, ha, sup_eq_left.mpr (le_ofSb hd X)]

variable [Measured C]

theorem rk_ofSb (X : Sb (win d A)) :
    rk (ofSb X) = rk X - len C (win 1 A) * d := by
  have h : rk (ofSb X) = rk ((base A).move (-d)) + rk X :=
    (baseLayer A d).rk_intervalIso (floor_le _ hd) X
  have h' : rk ((base A).move (-d)) = rk (base A) + len C (win 1 A) * -d :=
    (len C).bRank_move _ _
  rw [h, h', rk_base]
  ring

theorem gap_ofSb (X Y : Sb (win d A)) : gap (ofSb X) (ofSb Y) = gap X Y := by
  rw [gap, gap, ← ofSb_inf hd, rk_ofSb hd, rk_ofSb hd]
  ring

theorem rdist_ofSb (X Y : Sb (win d A)) : rdist (ofSb X) (ofSb Y) = rdist X Y :=
  (baseLayer A d).rdist_intervalIso (floor_le _ hd) X Y

end OAI.NumberTheory.Langlands.BL
