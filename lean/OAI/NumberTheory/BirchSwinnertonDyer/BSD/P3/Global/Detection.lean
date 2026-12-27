module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Double
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QLength
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Single
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Ledger.Integral


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Vol QForm

variable {P : Probe} [P.Saturated]

namespace Ledger

private lemma solid {Y : QForm P} (h : Clean Y) : m.Solid Y := by
  intro X hx f
  exact h.eq_zero ((X.rank_eq_zero.mp (X.entropy_ne_top.mp hx)).eq_of_src _ _)

private lemma torsion : (m (P := P)).HasTorsion := by
  intro X
  obtain ⟨T,_,e,h,_⟩ := saturation (⊥ : Subobject X)
  exact ⟨T,m.small (e.symm.trans (m.r.size_bot)),solid h.2⟩

end Ledger

namespace Series

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {S : Series σ} {a : Block I} {W : RObj R (QForm P)}
variable {m : ℤ}

theorem detect_bottom (pos : S.Positive) (lat : Mono W.X.toArch)
    (rank : QForm.rank (S.hw W a 0) = 0) : IsZero (S.hw W a 0) :=
  bottom_zero pos (Ledger.solid lat) rank

variable [Uncountable I] [S.Bond (QForm P)]

/-- Detection in one (positive) degree. For any chain of the
specified length, given path vanishing bounds below m. -/
theorem detect (pos : S.Positive) (lat : Mono W.X.toArch)
    {d} (bounds : S.Bounds d m) (p : PathSpine I (chainLength d m))
    (rank : ∀ i, 0 ≤ i → i ≤ m → QForm.rank (S.hw W (p.v 0) i) = 0)
    (van : ∀ i, 0 ≤ i → i ≤ m → ¬ IsZero (S.hw W (p.v 0) i) →
      ∃ c h, ∀ j, IsZero (S.double W (p.v 0) c h i j)) :
    (S.comparison p).H W m = 0 :=
  single bounds p pos Ledger.torsion (Ledger.solid lat) rank van

/-- Global exactness criterion. It's enough to find one monic route
for each positive degree. -/
theorem exact_of_double (pos : S.Positive) (lat : Mono W.X.toArch)
    (generic : ∃ a, ∀ i, QForm.rank (S.hw W a i) = 0)
    (van : ∀ a i, ∃ b h, ∀ j, IsZero (S.double W a b h i j))
    (routes : S.Routes W) (c : Block I) (m : ℤ) :
    IsZero (S.hw W c m) :=
  criterion pos routes Ledger.torsion (Ledger.solid lat) generic van c m

end Series

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
