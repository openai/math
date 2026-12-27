module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Language
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Complete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pool

/-!
# Integral critical diagrams on a sufficiently small chart
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown

open Plate Filter AlgebraicGeometry

variable {X : QP ℚ} [AlgebraicGeometry.IsIntegral X.space.scheme.left]
variable {p : X.Pool}

theorem eventually_certificate
    {r : ℕ} {m d : ℤ} {T : Dia (VI p.S)}
    (t : T.Coda 0) (z : T.Intro (-d)) (hm : 2 ≤ m) (hr : m ≤ r)
    (hd : d = 2*m - 2) (rank : ∀ i, (T.X i).rank = r)
    (deg : ∀ i, 0 ≤ T.deg i ∧ T.deg i ≤ d) :
    ∀ᶠ q in atBot, ∃ h : q ≤ p,
      Nonempty (Certificate r m (t.tag (VI.bc (QP.Pool.res h)))
        (z.tag (VI.bc (QP.Pool.res h)))) := by
  have : CharZero X.space.ff := (RingHom.charZero_iff (p.toFF.comp p.a).injective).mp inferInstance
  have hf : Filled X.space.ff r m := by exact filled _ hm hr
  let u : Manifest p.S r m := ⟨d, hd, T, rank, deg, t, z⟩
  obtain ⟨K⟩ := hf (u.tag p.toFF).request
  filter_upwards [eventually_certificate_of u K] with q hq
  obtain ⟨h, c, _⟩ := hq
  exact ⟨h, ⟨c⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
