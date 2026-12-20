module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.LaunchBasic
import OAI.NumberTheory.HeckeWeil.AR.Cut
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic

/-!
# Digit estimates for search
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open OAI.NumberTheory.HeckeWeil.AR Find Set Filter

namespace Page.Initial

variable {T : First} {E : Curve} {g : ℕ} {p : Page T E (Fin g)}
    {W R : ℝ} {k : ℕ}
variable [T.Valid] (h : p.Initial W R k) (q : Nat.Primes)
include h

lemma digit_cap : InCap 0 1 ((p.tuner W R).digit q) := by
  rw [tuner_digit]
  constructor
  · rw [anchor_le_iff, T.cut_digit p.dim q h.width.le, ite_eq_left le_rfl]
  · refine le_anchor_iff.mpr fun t ht => ?_
    rw [T.cut_digit p.dim q h.width.le, ite_eq_right (not_le.mpr (by positivity)), ite_eq_right ht.not_ge]

lemma digit_split (t) : IsComplemented (cut ((p.tuner W R).digit q) t) :=
  T.complemented_cut_digit p.dim q h.width.le _

lemma digit_height : (p.A W).h ((p.tuner W R).digit q) ≠ ⊤ := by
  change (T.arith _ _).h (T.digit ..) ≠ _
  rw [T.height_digit p.dim q h.width.le]; simp

lemma digit_level (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    len (cut ((p.tuner W R).digit q) t) = 1 - t := by
  rw [tuner_digit, T.len_cut_digit _ _ h.width.le,
    show T.factor p.dim = _ from h.rho, inv_mul_cancel₀ h.width.ne', one_mul,
    max_eq_left (sub_nonneg.mpr ht'), min_eq_right (sub_le_self _ ht.le)]

lemma digit_close [GeometryAPI] (hq : E.PGood q) (b : Box)
    (hb : b.h = W / Real.log q.val) (v : OAI.NumberTheory.RankCircuits.FinEmb T.big q) :
    ∃ f, InCap 0 1 f ∧ (p.tuner W R).sim ⟨b, .all, 0, 0⟩ ≤ f ∧
      Close (p.A W) ⟨q, v⟩ ((p.tuner W R).digit q) f (W * b.nuLo) 0 := by
  obtain ⟨f,hf,cover,e⟩ := T.digit_witness p.dim q (h.unram hq) h.width.le b.band
  refine ⟨f,hf, ?_, ?_⟩
  · let s : Sim E g := ⟨b, .all, 0, 0⟩
    have hs : s.Valid W k :=
      { pos := show 0 < b.h by rw [hb]; exact div_pos h.width (Tape.lg_pos _)
        mass := (b.mass_le_period q).trans_eq (by rw [hb]; exact div_mul_cancel₀ _ (Tape.lg_pos _).ne')
        depth := Nat.zero_le k
        rational := fun _ => (E.rational _).zero_mem
        coeff := fun _ => le_rfl }
    change (p.tuner W R).sim s ≤ f
    refine le_iff_cut.mpr fun t => ?_
    rcases le_or_gt t 0 with ht|ht
    · rw [hf.cut_top ht]
      exact le_top
    rcases lt_or_ge 1 t with ht'|ht'
    · rw [(p.tuner_sim_cap s).cut_bot ht']
      exact bot_le
    have hx : slopes R s = 0 := by ext; simp [slopes,s]
    rw [h.cut_sim hs ht, hx, h.valid.geo.level_zero hs.mass _ (h.named hs.rational)
      (mul_le_of_le_one_left hs.pos.le (sub_le_self _ ht.le))]
    rw [show s.box.h = _ from hb]
    exact iSup₂_le fun σ _ => cover _ ⟨ht,ht'⟩ σ
  · rw [Close, zero_mul]
    exact (dist_eq_zero.mpr (e v)).le

end Page.Initial

end OAI.NumberTheory.BSD.RADCOM.Jet
