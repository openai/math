module

public import OAI.NumberTheory.Langlands.LocalFlare
public import OAI.CategoryTheory.Langlands.MC
import OAI.NumberTheory.Langlands.BL.BLIntervalTensor
import OAI.NumberTheory.Langlands.BLSum

/-!
# Positive windows
-/

@[expose] public section
noncomputable section
namespace OAI.CategoryTheory.Langlands.MC

open NumberTheory.Langlands
open BT
open scoped Ac

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {A : FB C} {d e : ℝ}

def tablet (S : Sb (win d A)) : MC A :=
  shift ((LForm.baseChart A).lit S) d

variable (hd : 0 ≤ d)
include hd

lemma tablet_mem (S : Sb (win d A)) : tablet S ∈ Set.Icc 0 (shift 0 d) := by
  constructor
  · rw [tablet, le_shift_iff, LForm.Chart.lit, ← LForm.Chart.embed_base (LForm.baseChart A),
      ← LForm.Chart.embed_shift, LForm.Chart.embed_le]
    exact BL.le_ofSb hd S
  · rw [tablet, shift_le_shift_iff, LForm.Chart.lit,
      ← LForm.Chart.embed_base (LForm.baseChart A), LForm.Chart.embed_le]
    exact BL.ofSb_le S

lemma tablet_exists {x : MC A} (hx : x ∈ Set.Icc 0 (shift 0 d)) :
    ∃ S : Sb (win d A), tablet S = x := by
  obtain ⟨S,h⟩ := (LForm.baseChart A).exists_lit hd
    (shift_le_shift_iff.mpr hx.1) (le_shift_iff.mp hx.2)
  exact ⟨S, by rw [tablet,h,shift_shift,neg_add_cancel,shift_zero]⟩

lemma tablet_rk (S : Sb (win d A)) : rk (tablet S) = rk (0 : MC A) + rk S := by
  rw [tablet, rk_shift, LForm.Chart.rk_lit _ hd, rk_shift]
  ring

lemma tablet_gap (S T : Sb (win d A)) : gap (tablet S) (tablet T) = gap S T := by
  rw [tablet, tablet, gap_shift_shift, LForm.Chart.lit, LForm.Chart.lit,
    LForm.Chart.gap_embed, BL.gap_ofSb hd]

lemma tablet_sup (S T : Sb (win d A)) : tablet (S ⊔ T) = tablet S ⊔ tablet T := by
  unfold tablet LForm.Chart.lit
  rw [BL.ofSb_sup hd, LForm.Chart.embed_sup, shift_sup]

lemma tablet_inf (S T : Sb (win d A)) : tablet (S ⊓ T) = tablet S ⊓ tablet T := by
  unfold tablet LForm.Chart.lit
  rw [BL.ofSb_inf hd, LForm.Chart.embed_inf, shift_inf]

omit hd in
lemma tablet_top : tablet (⊤ : Sb (win d A)) = shift 0 d := by
  unfold tablet LForm.Chart.lit
  rw [BL.ofSb_top, LForm.Chart.embed_base]

lemma tablet_down (h : d ≤ e) (S : Sb (win e A)) :
    tablet ((down A h).push S) = shift (tablet S) (d-e) ⊔ 0 := by
  rw [tablet, tablet, LForm.Chart.lit_push_down _ hd,
    shift_sup, shift_shift, shift_shift, neg_add_cancel,shift_zero]
  ring_nf

omit hd in
lemma tablet_raise (h : d ≤ e) (S : Sb (win d A)) :
    tablet ((down A h).pull S) = shift (tablet S) (e-d) := by
  unfold tablet LForm.Chart.lit
  rw [BL.ofSb_pull_down, shift_shift]
  ring_nf

private lemma bake {B : FB C} (S : Sb (win d A)) (f : Mor A B)
    (i : IsoA (bd C A) (bd C B)) (eq : (bd C).map f = i.hom) :
    tablet (((win d).map f).push S) =
      shift (embed (BF.act i (BL.ofSb S))) d ⊔ 0 := by
  unfold tablet LForm.Chart.lit
  rw [BL.ofSb_push hd, eq, ← Mor.seq_aid i.hom, ← BF.push_act_dom, BF.push_aid,
    LForm.Chart.embed_sup, shift_sup]
  congr 1
  change shift ((LForm.baseChart B).embed (shift _ (-d))) d = 0
  rw [LForm.Chart.embed_shift, LForm.Chart.embed_base, shift_shift, neg_add_cancel, shift_zero]

lemma tablet_act {B : FB C} (S : Sb (win d A)) (i : IsoA A B) :
    tablet (((win d).map i.hom).push S) = act i (tablet S) := by
  rw [bake hd S i.hom ((bd C).iso i) rfl, ← act_embed, ← act_shift]
  change act i (tablet S) ⊔ 0 = _
  rw [sup_eq_left]
  rw [← act_zero i, ← gap_eq_zero, gap_act, gap_eq_zero]
  exact (tablet_mem hd S).1

lemma tablet_tau {t : ℝ} (ht : 0 ≤ t) (S : Sb (win d A)) :
    tablet ((tau t _).push S) = shift (tablet S) (-t) ⊔ 0 := by
  rw [← FB.win_tau, bake hd _ _ (tauIso t _) (by rw [tauIso_hom ht, BF.bd_tau]),
    BF.act_tauIso]
  change shift ((LForm.baseChart A).embed (shift _ (-t))) d ⊔ 0 = _
  rw [tablet, LForm.Chart.lit, LForm.Chart.embed_shift, shift_shift, shift_shift, add_comm]

lemma tablet_up (h : d ≤ e) (S : Sb (win d A)) :
    tablet ((up A h).push S) = tablet S := by
  nth_rw 1 [← (epic_down A h).push_pull S]
  rw [← Mor.seq_push, down_up, tablet_tau (hd.trans h) (sub_nonneg.mpr h), tablet_raise,
    shift_shift, add_neg_cancel, shift_zero, sup_eq_left.mpr (tablet_mem hd S).1]

variable [LocalCore C] [SemTensor C] [TailTensor C] {B : FB C}

lemma tablet_tensor (he : 0 ≤ e) (S : Sb (win d A)) (T : Sb (win e B)) :
    tablet (A := A ⊗ₒ B) (d := d+e)
      (((down A (le_add_of_nonneg_right he)).pull S).tensor
        ((down B (le_add_of_nonneg_left hd)).pull T)) =
    tensor (tablet S) (tablet T) := by
  have lower := BL.tensor_mono (BL.le_ofSb hd S) (BL.le_ofSb he T)
  rw [BL.tensor_move, BL.tensor_base, ← neg_add] at lower
  unfold tablet LForm.Chart.lit
  rw [BL.ofSb_tensor (add_nonneg hd he), BL.ofSb_pull_down, BL.ofSb_pull_down,
    sup_eq_left.mpr lower, tensor_shift]
  exact congrArg (fun x => shift x (d+e)) (tensor_embed ..).symm

lemma tablet_whisker (S : Sb (win d A)) (B : FB C) :
    tablet (A := A ⊗ₒ B) (d := d) (S.tensor (⊤ : Sb (win d B))) =
    tensor (tablet S) 0 := by
  unfold tablet LForm.Chart.lit
  rw [BL.ofSb_tensor_top hd, ← LForm.Chart.embed_base (LForm.baseChart B)]
  change shift (embed ((BL.ofSb S).tensor _)) d = _
  rw [← tensor_embed]
  simpa only [shift_zero, add_zero] using (tensor_shift (embed (BL.ofSb S)) (embed (BL.base B)) d 0).symm

end OAI.CategoryTheory.Langlands.MC
