module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Evaluate
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Deck
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Pay
import OAI.NumberTheory.BSD.RADCOM.C04.Join.Upward

/-!
# The order bound

Apply the upward gap lemma with regression on the whole deck.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Find.Play
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.BSD.RADCOM.C04.Join

private lemma cap {X : Type*} [Flags X] {x : X} {a b} :
    InCap a b (canonical x) ↔ InCap a b x := by
  simp only [InCap, ← canonical_anchor (X := X), canonical_le_canonical]

public theorem orders [Bins] : Orders where
  hits {_ _} s h {todo deck z} d hz := by
    constructor
    · intro f x hx hf
      exact (h.pool_tail d hz f hx hf).trans (by pmoney h only [h.wp todo])
    · intro f g hf hg split le
      unfold H
      rw [← canonLift_canonical, ← canonLift_canonical]
      apply le_trans (gap_upward (η := s.weight todo / N s.n ^ 2)
        (Isometry.of_dist_eq h.link.gauss.map_dist) h.link.gauss.zero ?_
        (by pmoney h only) (cap.mpr hf) (cap.mpr hg) (canonical_le_canonical.mpr le)
        (by intro t; rw [cut_canonical]; exact split t))
      · pmoney h only [h.wp todo]
      intro U
      obtain ⟨a,ea⟩ := (canonicalEquiv s.A.X).surjective (ind U)
      change canonical a = _ at ea
      rw [← ea, canonLift_canonical, ← anchor_zero]
      have ha : InCap 0 1 a := cap.mp (ea.symm ▸ inCap_ind U)
      exact h.pool_tail d hz a (neg_nonpos.mpr h.np.le)
        ⟨ha.1,le_trans ha.2 (anchor_mono h.np')⟩

end OAI.NumberTheory.BSD.RADCOM.Find.Play
