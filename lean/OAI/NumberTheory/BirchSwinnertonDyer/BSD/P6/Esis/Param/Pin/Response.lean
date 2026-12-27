module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Rating
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever.Core

/-!
# Inputs for Hecke on poses
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

namespace Param.Pin

open CategoryTheory Plate Common Garden Lever
open scoped Common.Analytic

variable {E : EC ℚ} {D L : ℕ} [Tall D] [Tall L]
    (c : Pin E) (t : Style) (b : Band E.conductor t.level D)

private lemma see (M : Label D) {z : ℂ} (hz : 0 < z.im) :
    Lever.image (c.swan t b).pose M z = c.image t b M z :=
  (c.swan t b).pose_rootPt M hz

lemma falls (b' : Band E.conductor t.level L) (d : D ∣ L) :
    down d 0 ≫ (c.swan t b).pose.f = (c.swan t b').pose.f := by
  refine ext_rootPt here fun M z hz ↦ ?_
  rw [QP.comp_hom, Sch.comp_app, down_rootPt _ _ _ hz,
    (c.swan t b).pose_rootPt _ hz, (c.swan t b').pose_rootPt _ hz]
  exact (c.image_red t b d M z hz).symm

lemma eigen (p : Nat.Primes) (h : ¬ p.val ∣ D) :
    Eigen (c.swan t b).pose p.val (E.ap p) where
  scalar M N u e z hz := by
    rw [c.see _ _ _ hz, c.see _ _ _ hz, c.image_scale _ _ M N u e z hz]
  law M z hz A B ha hb := by
    have hp := p.prop.pos
    have hz' : 0 < (p.val*z).im := by simp; positivity
    rw [c.see _ _ _ hz', c.see _ _ _ hz, ← c.image_sum t b p h A ha B hb M z hz]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ c.see _ _ _ (by simp; positivity)

end Param.Pin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
