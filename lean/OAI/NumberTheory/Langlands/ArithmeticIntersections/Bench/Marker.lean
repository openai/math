module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Season
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Api
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Score
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Pavement.Valid.Common
import OAI.NumberTheory.Langlands.Search.Response
import OAI.NumberTheory.Langlands.Search.WindowFacts

/-! # Shape of one spike family -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench
open Search Pave _root_.MeasureTheory

variable {g n : ℕ} {p : Cfg g n} {w : ℝ}

lemma pitch_le : pitch g n ≤ 1 / ((B n : ℝ)^3 * (T g n : ℝ)^2) := by
  have h : 1 ≤ (B n : ℝ) := by exact_mod_cast B_pos n
  have := T_pos g n
  unfold pitch
  refine one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h (by decide)) (sq_nonneg _))

lemma m_eq :
    p.m = p.δ * p.y0 * (∏ i : Fin g, p.v i.succ) / (g+2).factorial := by
  rw [Cfg.m, Fin.prod_univ_succ, Cfg.v, ite_eq_left rfl]

lemma meet_vol (x y z : ℝ) (h : |x-y| = p.δ*z) (hle : z ≤ 1) :
    volume.real ((footprint p w x).band ∩ (footprint p w y).band) =
      p.δ * (1-z) := by
  have := mul_nonneg p.δ_pos.le (sub_nonneg.mpr hle)
  rw [Block.band, Block.band, Set.Ioc_inter_Ioc, Real.volume_real_Ioc, max_eq_iff]
  left
  dsimp [footprint]
  rcases le_total x y with e | e
  · rw [max_eq_right e, min_eq_left (add_le_add_left e _)]
    rw [abs_of_nonpos (sub_nonpos.mpr e)] at h
    constructor <;> linarith
  · rw [max_eq_left e, min_eq_right (add_le_add_left e _)]
    rw [abs_of_nonneg (sub_nonneg.mpr e)] at h
    constructor <;> linarith

public lemma split_of_complements {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {f : Score L} (h : ∀ t, IsComplemented (f.ge t)) : Split f := by
  intro t ε he
  obtain ⟨v,hv⟩ := h t
  exact ⟨v, by rw [hv.inf_eq_bot,hv.sup_eq_top]; simpa⟩

variable (t : Tiny p w)
include t

lemma marker_tail (j : ℕ) :
    tail j (slope p.v) 0 = ((j+1).factorial : ℝ) / (g+j.succ).factorial *
      ∏ i : Fin g, p.v i.succ := by
  simpa [responsePow, div_eq_mul_inv, mul_comm, tail, slope, Nat.add_comm] using
    responsePow_eq j (fun i : Fin g => p.v i.succ) 0 le_rfl
      (fun i => ⟨t.meter_pos _, (t.meter_lt _).le⟩)

variable [Theory] {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {b : Bench g n S L} (h : b.Valid w)

local notation "F" x:arg s:arg => b.P.simplex (footprint p w x) s (slope p.v)

include h

lemma mean (x s) : (F x s).mean = den L * p.m := by
  rw [h.results.mean (t.marker _).weak _ (slope_ok t.meter_pos), marker_tail t, m_eq]
  have := t.wpos
  dsimp [den,footprint]
  field_simp

lemma pair {X x y} (s) (hx : footprint p w x ≤ inner p X) (hy : footprint p w y ≤ inner p X)
    (z : ℝ) (hxy : |x-y| = p.δ*z) (hle : z ≤ 1) :
    (F x s).pair (F y s) = den L * p.σ^2 * (1-z) := by
  rw [h.results.pair (t.inner X).weak (t.marker _).weak (t.marker _).weak hx hy rfl
    _ (slope_ok t.meter_pos), marker_tail t, meet_vol x y z hxy hle, p.σ_sq t.cpos,
    m_eq, Nat.factorial_succ (g+2),
    show (Nat.factorial (2+1) : ℝ) = 6 by norm_num [Nat.factorial]]
  have := t.wpos
  dsimp [den,footprint]
  push_cast
  rw [show (g:ℝ)+2+1=g+3 by ring]
  field_simp
  ring

lemma sq {X x} (s) (hx : footprint p w x ≤ inner p X) :
    (F x s).pair (F x s) = den L * p.σ^2 := by
  simpa using pair t h s hx hx 0 (by simp) zero_le_one

public lemma Valid.season (hd : 0 < den L) : b.Season p w where
  toTiny := t
  valid := h
  rank_pos := hd
  split _ hb s r _ := split_of_complements (h.results.complement hb.weak s r)
  shape X s k := ⟨b.P.simplex_inRange .., mean t h .., sq t h s (t.fits X k)⟩
  grid X s := h.cogrid (t.inner X).weak s (fun _ => (t.marker _).weak)
    (t.fits X) (fun _ => slope_ok t.meter_pos)
  pair X s k j := pair t h s (t.fits X k) (t.fits X j) _ (by
      unfold left
      rw [← abs_of_pos p.δ_pos, ← abs_mul, abs_of_pos p.δ_pos]
      congr 1
      ring) (abs_le.mpr ⟨by linarith [offset_pos k,offset_lt_one j],
        by linarith [offset_pos j,offset_lt_one k]⟩)
  near X s k y ya yb := by
    have hy := t.fits_offset X y k ya yb
    refine ⟨b.P.simplex_inRange ..,sq t h s hy, ?_⟩
    let z := (y - p.δ * (offset g n k - 1)) / p.δ
    have hz : z ≤ pitch g n := (div_le_iff₀ p.δ_pos).mpr (by linarith)
    have hm : z ≤ 1 := by linarith [offset_pitch_lt_one k, offset_pos k]
    refine le_trans ?_ (pair t h s hy (t.fits X k) z ?_ hm).symm.le
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hz.trans pitch_le) 1)
        (by positivity)
    · rw [left, add_sub_add_left_eq_sub, abs_of_nonneg (sub_nonneg.mpr ya)]
      exact (mul_div_cancel₀ _ p.δ_pos.ne').symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench
