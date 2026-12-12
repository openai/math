module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.CharacterKernel
public import OAI.NumberTheory.Transcendence.Groups.Arith.VLe
import OAI.NumberTheory.Transcendence.Groups.Arith.Bounded

/-!
# Arithmetic bounds for charter
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H : QGrp}

lemma Hom.vle_integral (f : G.Hom H) :
    VLe (G.pts ℤ) ((H.pts ℤ).comap f.hom) :=
  (VLe.map_iff _).mp (vle_map_integral G.rational f.regular f.rationalOn_rep)

lemma QSub.vle_component (S : G.QSub) : VLe S.inside S.component.inside :=
  VLe.comap (zIdentityComponent_relIndex_ne_zero S.sub) G.sub.subtype

lemma gm_vle_bot : VLe (gm.pts ℤ) ⊥ := by
  let e : GL gm.n ℤ ≃* ℤˣ := Units.mapEquiv Matrix.uniqueRingEquiv.toMulEquiv
  have := Finite.of_equiv _ e.symm.toEquiv
  have : Finite (gm.pts ℤ) := Set.Finite.to_subtype
    (show ((Subtype.val : gm → _) ⁻¹' range (GeneralLinearGroup.map (algebraMap ℤ ℂ))).Finite from
      (finite_range _).preimage Subtype.val_injective.injOn)
  exact VLe.iff_finite.mpr inferInstance

lemma vle_charter (G : QGrp) : VLe (G.pts ℤ) G.charter.inside := by
  refine VLe.trans ?_ G.charterAll.vle_component
  apply G.charterAll.closed_inside.relIndex_ne_zero_iff.mpr
  intro x hx
  rw [charterAll,QSub.mem_cap]
  intro χ
  refine χ.kernel.closed_inside.zIdentityComponent_le ?_ hx
  exact (χ.vle_integral.trans (gm_vle_bot.comap χ.hom)).trans_le fun y hy => (χ.mem_kernel _).mpr hy
