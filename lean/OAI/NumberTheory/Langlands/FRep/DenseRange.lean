module

public import OAI.NumberTheory.Langlands.FRep.FRepSimple
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.DenseEmbedding

/-!
# Restriction along a dense-range homomorphism
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] [TopologicalSpace k] [T2Space k]
  {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
  {X Y : FRep k G} {f : H →* G}

theorem IsContinuous.compSub_surjective (hx : X.IsContinuous) (hf : DenseRange f) :
    Function.Surjective (X.compSub f) := by
  intro S
  let M : Submodule k X := S.toSubmodule
  refine ⟨⟨M, ?_⟩, rfl⟩
  intro g x h
  change X.ρ g x ∈ M
  suffices he : M.mkQ (X.ρ g x) = 0 by exact (Submodule.Quotient.mk_eq_zero M).mp he
  refine (Module.forall_dual_apply_eq_zero_iff k _).mp (fun φ => ?_)
  refine hf.induction_on g (isClosed_eq (hx x (φ ∘ₗ M.mkQ)) continuous_const) (fun a => ?_)
  have : M.mkQ (X.ρ (f a) x) = 0 :=
    (Submodule.Quotient.mk_eq_zero M).mpr (S.apply_mem_toSubmodule a h)
  rw [this, map_zero]

theorem IsContinuous.simple_comp_iff (hx : X.IsContinuous) (hf : DenseRange f) :
    (X.comp f).Simple ↔ X.Simple :=
  X.simple_comp_iff_of_sub (hx.compSub_surjective hf)

theorem IsContinuous.semisimple_comp_iff (hx : X.IsContinuous) (hf : DenseRange f) :
    (X.comp f).Semisimple ↔ X.Semisimple :=
  X.semisimple_comp_iff_of_sub (hx.compSub_surjective hf)

theorem Simple.comp_of_denseRange (hs : X.Simple) (hx : X.IsContinuous) (hf : DenseRange f) :
    (X.comp f).Simple :=
  (hx.simple_comp_iff hf).mpr hs

theorem Semisimple.comp_of_denseRange (hs : X.Semisimple) (hx : X.IsContinuous)
    (hf : DenseRange f) : (X.comp f).Semisimple :=
  (hx.semisimple_comp_iff hf).mpr hs

namespace IsContinuous
variable (hx : X.IsContinuous) (hy : Y.IsContinuous) (hf : DenseRange f)
include hx hy hf

theorem compHom_surjective : Function.Surjective (X.compHom Y f) := by
  intro u
  refine ⟨Hom.mk' _ _ u.toLinearMap (fun g x => ?_), rfl⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  rw [map_sub, sub_eq_zero]
  refine hf.induction_on g (isClosed_eq (hx x (φ ∘ₗ u.toLinearMap)) (hy _ φ)) (fun a => ?_)
  exact congrArg φ (u.comm a x)

theorem homDim_comp : (X.comp f).homDim (Y.comp f) = X.homDim Y :=
  X.homDim_comp_of_full Y (hx.compHom_surjective hy hf)

theorem embeds_comp_iff : (X.comp f).Embeds (Y.comp f) ↔ X.Embeds Y :=
  X.embeds_comp_iff_of_full Y (hx.compHom_surjective hy hf)

theorem iso_comp_iff : (X.comp f).Iso (Y.comp f) ↔ X.Iso Y :=
  X.iso_comp_iff_of_full Y (hx.compHom_surjective hy hf)

end IsContinuous
end OAI.NumberTheory.Langlands.FRep
