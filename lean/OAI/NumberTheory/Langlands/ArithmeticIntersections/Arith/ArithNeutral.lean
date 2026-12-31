module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Neutral objects

Semistable of slope zero, formulated natively for objects by testing coherent
subobjects (no generic presentation needed). Equivalent to `Bundle.Neutral`
for bundles. Closed under extensions, kernels and cokernels.

`NeutralTensor` adds tensor closure.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {X Y Z : R.C}

/-- Neutral object (automatically a bundle). -/
structure NeutralObj (X : R.C) : Prop where
  deg : R.deg X = 0
  nonpos (U : Sb X) : R.deg U.obj ≤ 0

namespace NeutralObj

theorem isBundle (h : NeutralObj X) : IsBundle X :=
  isBundle_iff.mpr fun U _ => R.deg_eq_zero.mp ((h.nonpos U).antisymm (R.deg_nonneg _))

theorem zero (R : Arith) : NeutralObj (0 : R.C) :=
  ⟨R.deg_zero, fun U => by
    have h := R.deg_strictMono.monotone (show U ≤ ⊤ from le_top)
    simpa using h⟩

theorem of_monic (h : NeutralObj Y) {f : Mor X Y} (hf : f.Monic) (d : R.deg X = 0) :
    NeutralObj X :=
  ⟨d, fun U => (R.deg_push_of_monic hf U) ▸ h.nonpos (f.push U)⟩

theorem of_iso (h : NeutralObj Y) (e : IsoA X Y) : NeutralObj X :=
  h.of_monic e.hom_monic ((R.deg_iso e).trans h.deg)

theorem sub (h : NeutralObj X) (U : Sb X) (d : R.deg U.obj = 0) : NeutralObj U.obj :=
  h.of_monic U.incl_monic d

theorem quot (h : NeutralObj X) (U : Sb X) (d : R.deg U.obj = 0) : NeutralObj U.quot := by
  refine ⟨by rw [R.deg_quot, d, h.deg, sub_self], ?_⟩
  intro V
  have h' := h.nonpos (U.proj.pull V)
  rwa [R.deg_pull_of_epic U.proj_epic, U.ker_proj, d, zero_add] at h'

theorem extn (hx : NeutralObj X) (hz : NeutralObj Z) {f : Mor X Y} {g : Mor Y Z}
    (h : ShortExactA f g) : NeutralObj Y := by
  refine ⟨by rw [R.deg_exact h, hx.deg, hz.deg, zero_add], ?_⟩
  intro U
  have h' := hz.nonpos (g.push U)
  rw [R.deg_push, sub_nonpos, ← h.exact.range, ← f.push_pull, R.deg_push_of_monic h.monic] at h'
  exact h'.trans (hx.nonpos _)

theorem bip (hx : NeutralObj X) (hy : NeutralObj Y) : NeutralObj (bip X Y) :=
  hx.extn hy (bip.short_inl ..)

theorem deg_ker_range (hx : NeutralObj X) (hy : NeutralObj Y) (f : Mor X Y) :
    R.deg f.ker.obj = 0 ∧ R.deg f.range.obj = 0 :=
  (add_eq_zero_iff_of_nonneg (a := OrderDual.toDual (R.deg f.ker.obj))
    (b := OrderDual.toDual (R.deg f.range.obj)) (hx.nonpos _) (hy.nonpos _)).mp
    ((R.deg_exact f.short_factor).symm.trans hx.deg)

theorem ker (hx : NeutralObj X) (hy : NeutralObj Y) (f : Mor X Y) :
    NeutralObj f.ker.obj :=
  hx.sub _ (hx.deg_ker_range hy f).1

theorem range (hx : NeutralObj X) (hy : NeutralObj Y) (f : Mor X Y) :
    NeutralObj f.range.obj :=
  hy.sub _ (hx.deg_ker_range hy f).2

theorem coker (hx : NeutralObj X) (hy : NeutralObj Y) (f : Mor X Y) :
    NeutralObj f.range.quot :=
  hy.quot _ (hx.deg_ker_range hy f).2

end NeutralObj

namespace Bundle

variable {A B : R.Bundle}

theorem deg_le_d_fiber (A : R.Bundle) (U : Sb A.obj) :
    (R.deg U.obj : EReal) ≤ A.d (A.fiber U) :=
  le_iSup₂_of_le U rfl le_rfl

theorem Neutral.obj (h : A.Neutral) : NeutralObj A.obj :=
  ⟨h.deg, fun U =>
    EReal.coe_nonpos.mp ((A.deg_le_d_fiber U).trans (h.nonpos _))⟩

theorem neutral_iff : A.Neutral ↔ NeutralObj A.obj :=
  ⟨Neutral.obj, fun h => ⟨h.deg, fun _ => iSup₂_le fun U _ => EReal.coe_nonpos.mpr (h.nonpos U)⟩⟩

namespace Neutral

theorem of_iso (h : A.Neutral) (e : IsoA B.obj A.obj) : B.Neutral :=
  neutral_iff.mpr (h.obj.of_iso e)

theorem zero (R : Arith) : Neutral (0 : R.Bundle) :=
  neutral_iff.mpr (NeutralObj.zero R)

theorem bip (h : A.Neutral) (k : B.Neutral) : (A.bip B).Neutral :=
  neutral_iff.mpr (h.obj.bip k.obj)

theorem reframe (h : A.Neutral) {P : R.G} (e : IsoA A.gen P) :
    (A.reframe e).Neutral :=
  neutral_iff.mpr h.obj

end Neutral

end Bundle

/-- Closure of neutral bundles under tensor. Used for the tensor structure on the
neutral category. (Closure under unit is automatic.) -/
class NeutralTensor (R : Arith) : Prop where
  unit : R.unit.Neutral
  tensor {A B : R.Bundle} : A.Neutral → B.Neutral → (A.tensor B).Neutral

variable [NeutralTensor R]

theorem Bundle.Neutral.tensor {A B : R.Bundle} (h : A.Neutral) (k : B.Neutral) :
    (A.tensor B).Neutral :=
  NeutralTensor.tensor h k

theorem NeutralObj.tensor (hx : NeutralObj X) (hy : NeutralObj Y) : NeutralObj (X ⊗ₒ Y) := by
  have := hx.isBundle
  have := hy.isBundle
  have ax : (Bundle.of X).Neutral := Bundle.neutral_iff.mpr hx
  have ay : (Bundle.of Y).Neutral := Bundle.neutral_iff.mpr hy
  exact (ax.tensor ay).obj

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
