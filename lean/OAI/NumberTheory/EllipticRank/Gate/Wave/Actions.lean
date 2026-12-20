module
public import OAI.NumberTheory.EllipticRank.Gate.Wave.Effects
public import OAI.NumberTheory.EllipticRank.Arrow.Lane

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
open Housing

variable {t : Theater} {r : Shard} (w : t.Mic r)
  {a : t.stock.Table} {f g : t.Note r}

lemma wave_missing (h : t.Tune _ f) (m : Missing t.toEnv t.stock a) :
    Agree (t.wave w a f) 0 := by
  refine ear_agree ?_
  rintro ⟨i,z,k⟩
  rw [wave_note,ear_zero]
  rw [show (0 : t.Ω r → t.R) = ∑ᶠ _ : t.stock.Y, ∑ᶠ _ : t.stock.slot, 0 by simp]
  refine agree_fin fun y => agree_fin fun x => ?_
  by_cases ne : a z x y = 0
  · rw [ne,zero_smul]
  refine (agree_smul _ (agree_zero.mpr ?_)).trans (Agree.of_eq (smul_zero _))
  refine product_missing (h _) (typed_lamp _ (t.mic_typed w _ _)) ?_
  intro p hp q hq hz u
  exact ne (m z x y _ (t.offset_le _) _ _ (t.site_cellCone (interior_subset hp))
    (((t.fits.bricks y).cone t.valid).mp (interior_subset hq))
    (t.site_cellCone (interior_subset hz)) u)

abbrev transpose (e : (t.S r).Hom (t.S r)) (f : t.Note r) : t.Note r :=
  fun u i => e (f u i)

lemma ear_lane (L) (i z k) :
    t.ear _ (i,z,k) (transpose (t.laneMul r L) f) =
      ∑ᶠ l, L k l • t.ear _ (i,z,l) f := by
  funext u
  let := Fintype.ofFinite t.D
  rw [finsum_eq_sum_of_fintype,Finset.sum_apply,← finsum_eq_sum_of_fintype]
  exact t.laneMul_coord ..

lemma wave_lane (h : t.Tune _ f) (L) :
    Agree (t.wave w a (transpose (t.laneMul r L) f))
      (transpose (t.laneMul r L) (t.wave w a f)) := by
  refine ear_agree ?_
  rintro ⟨i,z,k⟩
  rw [ear_lane,wave_note]
  conv_rhs => enter [1,l]; rw [wave_note]; simp only [smul_fin]
  conv_rhs => rw [FSum.comm]
  refine agree_fin fun y => ?_
  conv_rhs => rw [FSum.comm]
  refine agree_fin fun x => ?_
  rw [ear_lane]
  have c := (t.mic_typed w i y).color
  refine (agree_smul _ (beam.fin _ (fun _ => color_smul _ (h.color _)) c)).trans ?_
  rw [smul_fin]
  exact agree_fin fun _ =>
    (agree_smul _ (beam_smul _ _ (h.color _) c)).trans (Agree.of_eq (smul_comm ..))

variable {s : t.stock.Scalar}

lemma ear_slot (hs : Scalar t.stock s) (i z k) :
    t.ear _ (i,z,k) (transpose (t.slotMul r s) f) =
      ∑ᶠ x, s z x • t.ear _ (i,x,k) f := by
  funext u
  let := Fintype.ofFinite t.stock.slot
  rw [finsum_eq_sum_of_fintype,Finset.sum_apply,← finsum_eq_sum_of_fintype]
  exact t.slotMul_coord _ hs ..

lemma wave_post (hs : Scalar t.stock s) :
    Agree (t.wave w (t.stock.post s a) f)
      (transpose (t.slotMul r s) (t.wave w a f)) := by
  refine ear_agree ?_
  rintro ⟨i,z,k⟩
  rw [ear_slot hs,wave_note]
  refine Agree.of_eq ?_
  conv_rhs => enter [1,u]; rw [wave_note]; simp only [smul_fin]
  conv_rhs => rw [FSum.comm]
  refine finsum_congr fun y => ?_
  conv_rhs => rw [FSum.comm]
  refine finsum_congr fun x => ?_
  rw [Stock.post,fin_smul]
  refine finsum_congr fun u => ?_
  rw [mul_smul]
  by_cases ne : s z u = 0
  · rw [ne,zero_smul,zero_smul]
  unfold hall
  rw [hs.color ne]

lemma wave_pre (hs : Scalar t.stock s) (h : t.Tune _ f) :
    Agree (t.wave w a (transpose (t.slotMul r s) f))
      (t.wave w (t.stock.pre a s) f) := by
  refine ear_agree ?_
  rintro ⟨i,z,k⟩
  rw [wave_note,wave_note]
  refine agree_fin fun y => ?_
  simp only [Stock.pre,fin_smul,mul_smul]
  conv_rhs => rw [FSum.comm]
  refine agree_fin fun u => ?_
  rw [ear_slot hs,← smul_fin]
  have c := (t.mic_typed w i y).color
  exact agree_smul _ ((beam.fin _ (fun _ => color_smul _ (h.color _)) c).trans
    (agree_fin fun _ => beam_smul _ _ (h.color _) c))
