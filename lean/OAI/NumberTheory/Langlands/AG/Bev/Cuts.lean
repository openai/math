module

public import OAI.NumberTheory.Langlands.AG.MorphismsClosed
public import OAI.NumberTheory.Langlands.AG.QC.Image
import OAI.NumberTheory.Langlands.AG.Kernel
import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.FiniteDesc

/-! # Bev: closed immersion ideal shorthands -/

public section

namespace OAI.NumberTheory.Langlands.AG.Bev
open _root_.CategoryTheory Space QC

variable {k : Type} [CommRing k] {C Z : Space k} {i : C ⟶ Z} {Q : QC Z}

/-- `m` presents the ideal sheaf of the closed immersion `i`. -/
structure Cuts (i : C ⟶ Z) (m : Q ⟶ unit Z) : Prop where
  defines : (imageIdeal m).Defines i
  mono : Mono m

lemma exists_cuts [IsScheme Z] (hi : ClosedImm i) :
    ∃ (Q : QC Z) (m : Q ⟶ unit Z), Cuts i m := by
  obtain ⟨Q, m, h⟩ := hi.ideal.exists_sheaf_scheme
  exact ⟨Q, m, ⟨h.image.symm ▸ hi.defines, h.mono⟩⟩

namespace Cuts
variable {m : Q ⟶ unit Z}

lemma closedImm (h : Cuts i m) : ClosedImm i := h.defines.closedImm

lemma image (h : Cuts i m) : imageIdeal m = h.closedImm.ideal :=
  h.defines.unique h.closedImm.defines

lemma injective_chart [IsScheme Z] (h : Cuts i m) {A} {z : Z A} (hz : IsChart z) :
    Function.Injective (m.app z) := (mono_iff_chart m).mp h.mono z hz

lemma finite [IsScheme Z] [IsNoetherianRing k] (h : Cuts i m)
    (hZ : LocallyFiniteType (toPt Z)) : Q.IsFinite := by
  apply isFinite_of_chart
  intro A z hz
  have sq : IsPullback (𝟙 Z) (toPt Z ≫ (ptIso k).hom) (toPt Z) (ptIso k).inv :=
    .of_horiz_isIso ⟨rfl⟩
  have : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp (hZ.charts sq z hz)
  have := Algebra.FiniteType.isNoetherianRing k A
  let f : Q.obj z →ₗ[A] A := m.appL z
  exact Module.Finite.of_injective f (h.injective_chart hz)

lemma fg [IsScheme Z] [IsNoetherianRing k] (h : Cuts i m)
    (hZ : LocallyFiniteType (toPt Z)) : h.closedImm.ideal.FG := by
  rw [← h.image]
  exact imageIdeal_fg m (h.finite hZ)

end Cuts
end OAI.NumberTheory.Langlands.AG.Bev
