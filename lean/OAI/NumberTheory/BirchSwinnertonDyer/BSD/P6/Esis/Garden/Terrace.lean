module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Access
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Pond

/-!
# The base coordinate ring

Global regular functions on the modular curve base are exactly the
packets holomorphic on the upper half-plane. In particular a function
vanishing at one marking, identically in a germ, is zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter _root_.Topology Topology
open BSD.Common BSD.Modular GF
open scoped BSD.Common.Analytic

namespace BSD.P6.Esis.Garden

open Y

lemma terrace_exists (D : ℕ) [Tall D] :
    ∃ e : (vine D 0).space.Func ≃+* Shore D,
      ∀ r M (z : ℂ), 0 < z.im → ∀ a,
        (vine D 0).space.eval (rootPt r M z) a = Shore.eval M z (e a) := by
  unfold rootPt ch vine; rw [seed_eq]; exact Y.Wave.terrace D

def balcony (D : ℕ) [Tall D] : (vine D 0).space.Func ≃+* Shore D :=
  (terrace_exists D).choose

variable {D : ℕ} [Tall D] (r : ℚ →+* ℂ)

lemma balcony_eval (M : Label D) {z : ℂ} (hz : 0 < z.im) (a) :
    Shore.eval M z (balcony D a) = (vine D 0).space.eval (rootPt r M z) a :=
  ((terrace_exists D).choose_spec r M z hz a).symm

lemma eval_balcony (M : Label D) {z : ℂ} (hz : 0 < z.im) (a) :
    (vine D 0).space.eval (rootPt r M z) ((balcony D).symm a) = Shore.eval M z a := by
  rw [← balcony_eval _ _ hz,RingEquiv.apply_symm_apply]

end BSD.P6.Esis.Garden

end OAI.NumberTheory.BirchSwinnertonDyer
