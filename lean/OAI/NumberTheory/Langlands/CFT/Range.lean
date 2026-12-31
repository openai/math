module

public import OAI.NumberTheory.Langlands.CFT.Bound

/-! Working on the range of an injective homomorphism. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Function

variable {G H A : Type} [Group G] [Group H] [CommGroup A] (ρ : Act G A)
  {j : H →* G} (hj : Injective j)

private def unr : j.range →* H :=
  (MonoidHom.ofInjective hj).symm.toMonoidHom

private theorem un (g : j.range) : j (unr hj g) = g :=
  congrArg Subtype.val ((MonoidHom.ofInjective hj).apply_symm_apply g)

private theorem eqv :
    Equivariant (ρ.comp j) (ρ.comp j.range.subtype) (unr hj) (.id _) := by
  intro g x
  change ρ (j (unr hj g)) x = _
  rw [un]
  rfl

include hj

theorem bounded_range (h : BoundedH (ρ.comp j)) :
    BoundedH (ρ.comp j.range.subtype) :=
  h.of_iso (eqv ρ hj) (MonoidHom.ofInjective hj).symm.bijective bijective_id

theorem pull_range_eq_one {x : H2 ρ} (hx : H2.pull ρ j x = 1) :
    H2.pull ρ j.range.subtype x = 1 := by
  suffices H2.map _ _ _ _ (eqv ρ hj) (H2.pull ρ j x) =
      H2.pull ρ j.range.subtype x by rw [← this, hx, map_one]
  erw [H2.pull, H2.pull, H2.map_comp]
  exact DFunLike.congr_fun (H2.map_congr _ _ (fun g => un hj g) (fun _ => rfl) _ _) x

end OAI.NumberTheory.Langlands.CFT
