module
public import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Narrow
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Balanced
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Pull

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable (W : Coh) {A B : W.C.Ob} {X : W.G.Cut} {U : W.C.Cut} {t : ℝ}

private def rankQ : W.C.Charge := W.η.pullCharge (Length.charge W.G)

private def scoreQ (t : ℝ) : W.C.Charge where
  eval U := W.charge U - t * rankQ W U
  zero := by simp
  val U V := by rw [sub_add_sub_comm, sub_add_sub_comm (W.charge U), ← mul_add,
    W.charge.val, (rankQ W).val, mul_add]
  map f _ h := by rw [sub_add_sub_comm, ← mul_add, W.charge.map _ h, (rankQ W).map _ h]

private theorem score_eq (t : ℝ) (hu : U ≤ A.full) :
    scoreQ W t U = W.charge U - t * len (W.η.cut U) := by
  change _ - t * rankQ W U = _
  rw [rankQ, W.η.pullCharge_apply _ hu]
  rfl

private theorem obj_score (t : ℝ) (A) :
    (scoreQ W t).obj A = W.d A - t * W.r A := by
  rw [Charge.obj, score_eq _ _ le_rfl, W.η.cut_fullT]
  rfl

public theorem semi_iff_charge :
    W.Semi A t ↔ W.d A = t * W.r A ∧
      ∀ ⦃U⦄, U ≤ A.full → W.charge U ≤ t * len (W.η.cut U) := by
  refine ⟨fun h => ⟨h.eq, fun U hu => (W.charge_le_deg hu rfl).trans (h.le ?_)⟩, ?_⟩
  · exact ⟨⟨h.bundle, W.η.cut_le_fullT hu⟩, U, hu, rfl⟩
  · rintro ⟨e, k⟩
    refine ⟨(W.bundle_iff A).mpr ?_, e, ?_⟩
    · intro U hu u
      have z := k hu
      rw [u, Cut.len_bot, mul_zero] at z
      by_contra hne
      exact z.not_gt (W.charge_pos hu u hne)
    · intro X hx
      simpa [deg, hx.eta_sat] using k hx.sat_le

private theorem semi_iff_balanced : W.Semi A t ↔ (scoreQ W t).Balanced A := by
  rw [semi_iff_charge]
  refine ⟨fun ⟨e,k⟩ => ⟨by rw [obj_score, e, sub_self], fun hu => ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · rw [score_eq _ _ hu]
    exact sub_nonpos.mpr (k hu)
  · have p := h.obj
    rwa [obj_score, sub_eq_zero] at p
  · intro U hu
    have p := h.le hu
    rwa [score_eq _ _ hu, sub_nonpos] at p

public section

instance wide_semi (t : ℝ) : Wide (fun A => W.Semi A t) := by
  have e : (fun A => W.Semi A t) = (scoreQ W t).Balanced :=
    funext fun _ => propext (semi_iff_balanced W)
  rw [e]
  infer_instance

instance wide_neutral : Wide W.Neutral := W.wide_semi 0

theorem semi_zero (t : ℝ) : W.Semi 0 t := (W.wide_semi t).zero

theorem neutral_zero : W.Neutral 0 := W.semi_zero 0

variable {W} {f g : W.C.Arr}

theorem Semi.of_iso (h : W.Semi A t) (hf : f :ₒ A ⟶ B) (i : f.Iso) : W.Semi B t := by
  rw [semi_iff_balanced, ← hf.src] at h
  rw [semi_iff_balanced, ← hf.tgt]
  exact h.iso i

theorem Semi.shortExact (h : W.Semi f.src t) (k : W.Semi g.tgt t)
    (s : ShortExact f g) : W.Semi f.tgt t := by
  rw [semi_iff_balanced] at *
  exact h.ses k s

theorem Semi.plus (h : W.Semi A t) (k : W.Semi B t) : W.Semi (A ⊞ B) t :=
  (W.wide_semi t).plus h k

theorem Semi.le_charge (h : W.Semi A t) (hu : U ≤ A.full) :
    W.charge U ≤ t * len (W.η.cut U) :=
  ((W.semi_iff_charge).mp h).2 hu

theorem Semi.sub_iff (h : W.Semi A t) (hu : U ≤ A.full) :
    W.Semi (A.sub U) t ↔ W.charge U = t * len (W.η.cut U) := by
  rw [semi_iff_balanced] at h ⊢
  rw [h.sub_iff hu, score_eq _ _ hu, sub_eq_zero]

theorem Semi.quot_iff (h : W.Semi A t) (hu : U ≤ A.full) :
    W.Semi (A.quot U) t ↔ W.charge U = t * len (W.η.cut U) := by
  rw [semi_iff_balanced] at h ⊢
  rw [h.quot_iff hu, score_eq _ _ hu, sub_eq_zero]

theorem Semi.pre_iff (h : W.Semi A t) (hx : W.Reg A X) :
    W.Semi (W.pre A X) t ↔ W.deg A X = t * len X := by
  rw [pre, h.sub_iff hx.sat_le, deg, hx.eta_sat]

theorem Semi.post_iff (h : W.Semi A t) (hx : W.Reg A X) :
    W.Semi (W.post A X) t ↔ W.deg A X = t * len X := by
  rw [post, h.quot_iff hx.sat_le, deg, hx.eta_sat]

namespace Neutral

theorem of_iso (h : W.Neutral A) (hf : f :ₒ A ⟶ B) (i : f.Iso) : W.Neutral B :=
  h.semi.of_iso hf i

theorem plus (h : W.Neutral A) (k : W.Neutral B) : W.Neutral (A ⊞ B) :=
  h.semi.plus k.semi

theorem charge_nonpos (h : W.Neutral A) (hu : U ≤ A.full) :
    W.charge U ≤ 0 := by simpa using h.semi.le_charge hu

theorem sub_iff (h : W.Neutral A) (hu : U ≤ A.full) :
    W.Neutral (A.sub U) ↔ W.charge U = 0 := by
  rw [Neutral, h.semi.sub_iff hu, zero_mul]

theorem quot_iff (h : W.Neutral A) (hu : U ≤ A.full) :
    W.Neutral (A.quot U) ↔ W.charge U = 0 := by
  rw [Neutral, h.semi.quot_iff hu, zero_mul]

theorem pre_iff (h : W.Neutral A) (hx : W.Reg A X) :
    W.Neutral (W.pre A X) ↔ W.Clear A X := by
  rw [Neutral, h.semi.pre_iff hx, zero_mul, h.clear_iff, and_iff_right hx]

theorem post_iff (h : W.Neutral A) (hx : W.Reg A X) :
    W.Neutral (W.post A X) ↔ W.Clear A X := by
  rw [Neutral, h.semi.post_iff hx, zero_mul, h.clear_iff, and_iff_right hx]

end Neutral

theorem Clear.neutral_pre (h : W.Clear A X) : W.Neutral (W.pre A X) :=
  (h.neutral.pre_iff h.reg).mpr h

theorem Clear.neutral_post (h : W.Clear A X) : W.Neutral (W.post A X) :=
  (h.neutral.post_iff h.reg).mpr h

attribute [wt_fwd] Neutral.bundle Semi.bundle

end
end OAI.NumberTheory.BSD.RADCOM.Coh
