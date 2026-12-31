module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroForecast
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

-- internal

/-!
# Ruling isolation for macro stages

In the exterior use outer trace separation. In the interior or annulus, a point
on a ruling line with clearance gives a live visit (in I the clearance ball misses
the axis). Then inner trace separation applies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

noncomputable section

open Ep

-- begin internal

open Kit

section
variable [Epoch]

private theorem here {l : ℋ Lens} {t : ℋ ℝ}
    (ok : Ev l.Ok) (ht : Ev (t ≤ l.finish)) : Cast.Here (.rule l) t := by
  refine ⟨ok, ?_⟩
  evt [ht]
  exact ⟨ht, fun h => (h ⟨_, rfl⟩).elim, fun ⟨_, _, h⟩ => by cases h⟩

private theorem no_print (l : ℋ Lens) : Ev (¬ (Cast.rule l).Printing) :=
  Ev.all fun ⟨_, _, h, _⟩ => nomatch h

private theorem ann (w : Wedges) (sp : Spacing) {l : ℋ Lens} {t : ℋ ℝ}
    (ok : Ev l.Ok) (ht : Ev (t ≤ l.finish))
    (hz : Ev ((l.ruling .annulus).pt t ∈ Region.annulus.scene.zone)) :
    Cast.Live (.rule l) t := by
  apply (sp.depth.axis (here ok ht) (no_print l)).mpr
  obtain ⟨C, h⟩ := sp.atlas
  have pos : 0 < C := Ev.const_iff.mp (h.mono (·.pos))
  apply (K.const_mag (inv_pos.mpr pos).ne').lo.mono_left
  evt [h, ok, ht, hz, w.deltaPos, no_print l] with h ok ht hz hp hn
  rw [Real.norm_of_nonneg (inv_pos.mpr pos).le, Real.norm_of_nonneg dist_nonneg]
  have hr := (h.lens ok).annulus ht
    (le_trans (mul_le_mul_of_nonneg_right (by norm_num : (0.1 : ℝ) ≤ 0.5) hp.le) hz.2)
  apply (h.flight (c := .rule l) ok).axis hn ht
  have : 0 ≤ design.τ := by linarith only [h.span, maxSpan_pos]
  exact (sub_le_self _ this).trans hr.le

private theorem meet (w : Wedges) (sp : Spacing)
    {R : Region} {r : ℋ ℝ} (m : Margin r)
    {l k : ℋ Lens} {t s : ℋ ℝ} (hl : Ev l.Ok) (hk : Ev k.Ok)
    (ht : Ev (t ∈ (l.ruling R).times)) (hs : Ev (s ∈ (k.ruling R).times))
    (safe : Ev (R.safeAt r ((l.ruling R).pt t)))
    (zone : Ev ((l.ruling R).pt t ∈ R.scene.zone))
    (close : Close ((l.ruling R).pt t) ((k.ruling R).pt s)) : Ev (l = k) := by
  cases R with
  | interior =>
    refine sp.silence.inner ?_ (here hk hs) close
    apply (sp.depth.axis (here hl ht) (no_print l)).mpr
    exact w.off_of_ball (a := 58) (x := _) (Ev.all ⟨by norm_num, by norm_num⟩)
      (m.1.mono And.left) m.2 safe
  | annulus =>
    exact sp.silence.inner (ann w sp hl ht zone) (here hk hs) close
  | exterior =>
    exact sp.silence.outer (hl.and ht) (hk.and hs) close

end

-- end internal

public theorem isolated : Usually (∀ (R : Region) (δ : ℋ ℝ), Margin δ →
    (∀ x : ℋ (X 4), Ev (R.safeAt δ x) → Ev (x ∈ R.scene.zone)) →
    Isolated R δ K) := /-impl-/ by
  refine (wedges.and spacing).mono ?_
  rintro _ ⟨w, sp⟩ R δ m z a b t s ha hb ht hs ne safe
  by_contra low
  obtain ⟨l, hl⟩ := Ev.exists_iff.mp (ha.mono Region.mem_rulings.mp)
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp (hb.mono Region.mem_rulings.mp)
  have hp : Ev (R.safeAt δ ((l.ruling R).pt t)) := by evt [hl, safe]; rwa [← hl.2]
  have ht' : Ev (t ∈ (l.ruling R).times) := by evt [hl, ht]; rwa [← hl.2]
  have hs' : Ev (s ∈ (k.ruling R).times) := by evt [hk, hs]; rwa [← hk.2]
  have e : Ev (l = k) := by
    apply meet w sp m (hl.mono And.left) (hk.mono And.left) ht' hs' hp (z _ hp)
    intro high
    apply low
    apply high.mono_left
    evt [hl, hk]
    rw [← hl.2, ← hk.2, Real.norm_of_nonneg dist_nonneg, dist_eq_norm]
  apply Ev.not_iff.mp ne
  evt [hl, hk, e]
  rw [hl.2, hk.2, e]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
