module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Block
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Cost

/-!
# Marker coefficient costs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MvPolynomial
open scoped Polynomial
open MPoly (slice)

variable {μ K : Type*} [Field K] (i : μ) {m : ℕ} {p q : MvPolynomial μ K}
variable {x y : K} {k l d : ℕ} {a b h : ℝ} {v : Cost K}

namespace Cost

def MBound (v : Cost K) (p : MvPolynomial μ K) (a : ℝ) : Prop :=
  ∀ n, v.allows (p.coeff n) a

theorem MBound.mono (hp : v.MBound p a) (le : a ≤ b) : v.MBound p b :=
  fun n => v.weaken (hp n) le

theorem MBound.sub (hp : v.MBound p a) (hq : v.MBound q a) : v.MBound (p-q) (a+v.w) :=
  fun n => by rw [coeff_sub]; exact v.sub (hp n) (hq n)

theorem MBound.block (hp : v.MBound p a) (r : Fin m) (e) : v.Bound (Ramp.block i r e p) a :=
  fun n => by rw [coeff_block]; exact hp _

theorem mbound_of_block (hm : 0 < m)
    (hb : ∀ (r : Fin m) e, v.Bound (block i r e p) a) : v.MBound p a :=
  via_block i hm (fun r e n => by rw [← coeff_block]; exact hb r e n)

end Cost

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
