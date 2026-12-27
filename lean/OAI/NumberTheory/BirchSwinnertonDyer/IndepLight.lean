module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Lie

/-!
# Comparisons independent of the arithmetic constant
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.Common BSDSpec.Abelian

variable {K : Type} [Field K]

theorem BSD.Common.AV.spec_dim (A : AV K) :
    A.spec.dim = A.dim := by
  have h : ∃ d, Nonempty (A.spec.LieBasis d) :=
    ⟨_, (lieBasis_iff A _).mpr rfl⟩
  exact ((lieBasis_iff A _).mp (Classical.epsilon_spec h)).symm

theorem BSDSpec.Abelian.Points.IsAV.lieBasis_iff {A : Points K} (h : A.IsAV) (d : ℕ) :
    Nonempty (A.LieBasis d) ↔ d = A.dim := by
  rw [eq_comm]
  change _ ↔ h.av.spec.dim = _
  rw [h.av.spec_dim]
  exact BSDSpec.Abelian.lieBasis_iff h.av d

variable [NumberField K]

theorem BSDSpec.Abelian.Points.IsAV.isEuler {A : Points K} (h : A.IsAV) :
    IsEuler A A.euler :=
  Classical.epsilon_spec h.eulerOk.euler.exists

theorem BSDSpec.Abelian.Points.IsAV.euler_iff {A : Points K} (h : A.IsAV) (D) :
    IsEuler A D ↔ D = A.euler :=
  ⟨fun hD => h.eulerOk.euler.unique hD h.isEuler, (·.symm ▸ h.isEuler)⟩

theorem BSD.Common.AV.spec_euler [Places K] (A : AV K) :
    A.spec.euler = ofCovariant A.euler :=
  (isEuler_iff _ _).mp A.spec_isAV.isEuler

end OAI.NumberTheory.BirchSwinnertonDyer
