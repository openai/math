module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Book
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Opening
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Song
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Price.Price

/-!
# Interpolation and pay test
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Filter Topology Set Film SharedCat H

set_option autoImplicit false
namespace Tape.K10.Far
open MeasureTheory

variable {A : Arith} [Shifts A] [H.Good A]
  {X : A.C} [Neutral X]
variable (G : Germ) (T : Tape A) [T.Good] (w : ℝ)
variable {p q r : Profile}


lemma Germ.fuse {b} (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (cond : ∀ x, 0 < r x → b ≤ (p x + q (x * G.θ⁻¹) - r x) * x.R) :
    G.bar b (fun n => T.kernel w p ⊓ T.kernel w (q.right (low n))) ≤
      G.bar b (fun _ => T.kernel w r) := by
  exact Song.fuse G T w hb hp hq hr cond

lemma Germ.fuse_low {b} (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (cond : ∀ x, 0 < r x → b ≤ (p (x * G.θ) + q x - r x) * (x * G.θ).R) :
    G.bar b (fun n => T.kernel w p ⊓ T.kernel w (q.right (low n))) ≤
      G.bar b (fun n => T.kernel w (r.right (low n))) := by
  exact Song.fuse_low G T w hb hp hq hr cond

lemma pay_test {U : Cut X} {u : ℝ → Cut X} {h D η : ℝ}
    (hp : p.Lsc) (bound : ∀ x, p x ≤ h) (hq : q.Basic)
    (hU : Visible U) (hu : Cheap u) (hd : 0 ≤ D) (hη : 0 < η)
    (quote : ∀ (G : Germ) x, 0 < q x → 0 < p (x * G.θ) →
      ∀ b, 0 < b → b ≤ (1 + η) * (q x + p (x * G.θ)) * (x * G.θ).R →
        dirDist (G.bar b (fun _ => U)) (G.bar b u) ≤ b * D) :
    Pay (box (T.kernel w p) U) p.nu
      (fun n => box (T.kernel w (q.right (low n))) (u n))
      (p.nu * D * (q.mu + h * volume.real (Function.support q))) := by
  exact Price.pay_test T w hp bound hq hU hu hd hη quote

end Tape.K10.Far
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
