module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Harvest
import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Trim

/-!
# Response from ticket estimates

The proposed clipper is the point for the base box. Calls at mesh
strikes are bounded by ticket valuation via free conversions.
For the lower bound, calls are close to those for the separated pair,
since passing to the swap ticket costs little valuation.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Plan

open QBox OAI.NumberTheory.HeckeWeil G T AR

noncomputable section

variable {r : Plan} {H : Hall}

private def Z (r : Plan) (k : Slots) := r.base.repeatOn k

private lemma Zgood (r : Plan) (k : Slots) : (r.Z k).Good :=
  r.base_range.good.repeatOn k

namespace Harvest
variable {s : Scene H r.E} (h : r.Harvest s)
include h

private lemma nn (k : Slots) : 0 ≤ s.val (k.prod r.E) (r.Z k) :=
  h.base.trans_eq (h.ok.val_repeat k r.E r.base_range.good).symm

private lemma nn_mix (k : Slots) (g : (k.prod r.E).GLQ) :
    0 ≤ s.val (k.prod r.E) ((r.Z k).mix g) := by
  rw [h.ok.val_mix _ (r.Zgood k)]; exact h.nn k

private lemma response (k : Slots) (g : (k.prod r.E).GLQ) :
    H.response r.E k (s.pt r.E r.base) g =
      both (s.pt (k.prod r.E) (r.Z k)) (s.pt (k.prod r.E) ((r.Z k).mix g)) := by
  have eq : s.pt (k.prod r.E) (r.Z k) = H.rep k (s.pt r.E r.base) :=
    h.ok.realizes.stack k r.E (fun _ => r.base_range.good)
  rw [Hall.response, h.ok.realizes.mix _ g (r.Zgood k), eq]

private lemma forward (t : Ticket r) :
    call (s.pt t.row (r.Z t.K)) (s.pt t.row ((r.Z t.K).mix t.g)) t.s ≤ t.val s :=
  h.ok.call_le t.row (r.Zgood _) ((r.Zgood _).mix _) (h.nn _) t.repeat_le t.mix_le

private lemma reverse (t : Ticket r) :
    call (s.pt t.row ((r.Z t.K).mix t.g.symm)) (s.pt t.row (r.Z t.K)) t.s ≤ t.val s := by
  rw [Ticket.val, ← h.ok.val_mix t.row (t.good _) t.g.symm]
  refine h.ok.call_le t.row ((r.Zgood _).mix _) (r.Zgood _) (h.nn_mix ..)
    (mix_mono t.repeat_le _) ?_
  have e := mix_mono t.mix_le t.g.symm
  rw [mix_shift, mix_cancel] at e
  exact e

private lemma at_strike (j : Fin 3) (g : Grid r.p) :
    H.response r.E (Hall.fins (r.tests j).k) (s.pt r.E r.base) (r.tests j).g (strike g) ≤
      2 * (r.peak (r.tests j).k (strike g) + 2*r.ρ) := by
  rw [h.response, both, two_mul]
  exact add_le_add ((h.forward _).trans (h.ask (j, false, g)))
    ((h.reverse _).trans (h.ask (j, true, g)))

private lemma all_strike (j : Fin 3) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 20) :
    H.response r.E (Hall.fins (r.tests j).k) (s.pt r.E r.base) (r.tests j).g a ≤
      2 * r.peak (r.tests j).k a + 6*r.ρ := by
  let v := H.response r.E (Hall.fins (r.tests j).k) (s.pt r.E r.base) (r.tests j).g
  obtain ⟨g,hg,hg'⟩ := round_strike r.p ha.1 ha.2
  change _ ≤ a + r.ρ at hg'
  have hs : v a - v (strike g) ≤ 2 * r.ρ := by
    refine (both_slope _ _ _ _).trans ?_
    rw [H.rate_one, abs_of_nonpos (sub_nonpos.mpr hg)]; linarith
  have he : r.peak (r.tests j).k (strike g) ≤ r.peak (r.tests j).k a := by
    have := r.u_pos (r.tests j).k; unfold peak; gcongr
  dsimp only [v] at hs
  linarith [h.at_strike j g]

private lemma vanish (t : Ticket r) (e : t.g = t.g.symm) :
    both (s.pt t.row (t.T 0)) (s.pt t.row ((t.T 0).mix t.g)) t.s = 0 := by
  have hx := t.good 0
  have hy := hx.mix t.g
  have g := h.ok.realizes
  apply both_vanish
  · rw [← g.shift _ _ hy]; exact g.mono (hy.shift _) hx (t.invol e)
  · rw [← g.shift _ _ hx]; apply g.mono (hx.shift _) hy
    have p := mix_mono (t.invol e) t.g.symm
    rw [mix_shift, mix_cancel, ← e] at p
    exact p

private lemma near (t : Ticket r) (a : ℝ) :
    |H.response r.E t.K (s.pt r.E r.base) t.g a -
      both (s.pt t.row (t.T 0)) (s.pt t.row ((t.T 0).mix t.g)) a| ≤ 4 * t.val s := by
  rw [h.response, show 4 * t.val s = 2 * (t.val s + t.val s) from by ring]
  refine (both_dist ..).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
  · exact h.ok.d1_le _ (r.Zgood _) (h.nn _) t.repeat_le
  · rw [Ticket.val, ← h.ok.val_mix t.row (t.good _) t.g]
    exact h.ok.d1_le _ ((r.Zgood _).mix _) (h.nn_mix ..) (mix_mono t.repeat_le _)

private lemma clipper : H.Clipper r.toRequest (s.pt r.E r.base) where
  capped := h.ok.capped _ r.base_range
  upper j _ _ x y z hxy := by
    refine r.fits_fee (r.tests j).k (trim_close x y z (r.u_pos (r.tests j).k) ?_)
    intro a ha
    rw [hxy]; exact h.all_strike j ha
  lower x y z hxy hx hy := by
    refine trim_apart x y z _ _ h.apart (h.vanish _ r.star_symm) ?_ hx hy
    intro a
    rw [hxy]
    exact (h.near r.star a).trans (by linarith [h.low])

end Harvest

public lemma works [Price.ScoreRules] [WidthAPI] [VolAPI] [StripAPI]
    [Prism.WireAPI] [Gen.GetsRules] (r : Plan) {f : Fare} (hf : f.h = r.h) :
    r.panel.Works r.toRequest f where
  gain := r.panel_gain hf
  clipper h := ⟨_, (r.harvest hf h).clipper⟩

end
end OAI.NumberTheory.BSD.RADCOM.Sep.Plan
