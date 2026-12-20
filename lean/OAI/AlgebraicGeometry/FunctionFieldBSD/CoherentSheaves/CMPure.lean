module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import OAI.NumberTheory.Transcendence.Shared.CohenMacaulay
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import OAI.NumberTheory.Transcendence.Shared.Serre
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize

/-!
# Pure-dimensional Cohen–Macaulay schemes

Miracle flatness; follows `OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.GenericRank`, generalized
from smooth to CM source.
-/

@[expose] public section

open CategoryTheory OAI.NumberTheory.Transcendence Shared
namespace AlgebraicGeometry.Scheme

/-- Pure-dimensional and Cohen-Macaulay (intended for locally
finite type over a field). -/
structure CMPure (X : Scheme.{0}) (d : ℕ) : Prop where
  cm (x : X) : CohenMacaulay (X.Os x)
  dim (x : X) : Order.height x + Order.coheight x = d

namespace CMPure

variable {k : Type} [Field k] {X Y : Scheme.{0}} {d : ℕ}

theorem of_smooth (f : X ⟶ Sp k) [Smooth f] (hdim : ∀ x, f.rdim x = d) :
    X.CMPure d where
  cm x :=
    have := (f.smoothAt x).isRegularLocalRing
    CohenMacaulay.of_regular _
  dim x := by rw [← f.rdim_eq, hdim]

theorem height_le (h : X.CMPure d) (x : X) : Order.height x ≤ d := by
  rw [← h.dim x]
  exact le_self_add

theorem dim_le (h : X.CMPure d) : Order.krullDim X ≤ d := by
  rw [Order.krullDim_eq_iSup_height]
  exact iSup_le fun x => WithBot.coe_le_coe.mpr (h.height_le _)

theorem dim_eq (h : X.CMPure d) [Nonempty X] : Order.krullDim X = d := by
  rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  simp [h.dim]

end CMPure
end AlgebraicGeometry.Scheme

open IsLocalRing in
lemma RingHom.dim_fiber_le_zero {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    (g : A →+* B) (q : g.QuasiFinite) :
    ringKrullDim (B ⧸ Ideal.map g (maximalIdeal A)) ≤ 0 := by
  let := g.toAlgebra
  have : Algebra.QuasiFinite A B := q
  let K := ResidueField A
  have : Module.Finite K (TensorProduct A K B) := Module.Finite.of_quasiFinite
  have := IsArtinianRing.of_finite K (TensorProduct A K B)
  change ringKrullDim (B ⧸ Ideal.map (algebraMap A B) _) ≤ _
  rw [ringKrullDim_eq_of_ringEquiv
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (maximalIdeal A)).toRingEquiv.trans
      (Algebra.TensorProduct.comm A B K).toRingEquiv)]
  simpa using Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 0 (TensorProduct A K B))

namespace AlgebraicGeometry.Scheme.CMPure
variable {X Y : Scheme.{0}} {d : ℕ}

theorem flat (h : X.CMPure d) [IsLocallyNoetherian X]
    (reg : ∀ y, IsRegularLocalRing (Y.Os y))
    (dim : Order.krullDim Y ≤ d)
    (f : X ⟶ Y) [LocallyQuasiFinite f] : Flat f := by
  apply Flat.of_stalkMap
  intro x
  have : IsNoetherianRing (X.Os x) := inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x))
  apply (h.cm x).miracle (f.mapOs x)
  refine (add_le_add le_rfl (RingHom.dim_fiber_le_zero _ (f.quasiFiniteAt x))).trans ?_
  have e {Z : Scheme.{0}} (z : Z) :
      ringKrullDim (Z.Os z) = (Order.coheight z : WithBot ℕ∞) :=
    ringKrullDim_stalk_eq_coheight z
  rw [add_zero, e, e, WithBot.coe_le_coe]
  have hh := Order.height_le_height_apply_of_strictMono _
    f.strictMono_of_locallyQuasiFinite x
  have lt : Order.height x < ⊤ := lt_of_le_of_lt (h.height_le _) (by simp)
  rw [← ENat.add_le_add_iff_left lt.ne, h.dim x]
  refine (add_le_add hh le_rfl).trans ?_
  have : Nonempty Y := ⟨f x⟩
  rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty] at dim
  exact iSup_le_iff.mp (WithBot.coe_le_coe.mp dim) (f x)

end AlgebraicGeometry.Scheme.CMPure
