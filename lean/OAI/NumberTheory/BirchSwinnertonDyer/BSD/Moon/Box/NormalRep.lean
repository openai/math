module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.MoonLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Normal
public import Mathlib.Topology.LocallyConstant.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Rep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LiftPlus

/-!
# Realization via the Lift criterion
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Moon.Box
open BSDSpec.Moon

variable {K M : Type} [Field K] [Countable K] [AddCommGroup M]

omit [Countable K] in
private theorem lift_map {X Y : Scheme.{0}} {η : Spec (.of K) ⟶ X}
    {x : X} {q σ} (h : Lift η x q σ) (i : X ⟶ Y) : Lift (η ≫ i) (i x) q σ := by
  obtain ⟨R, L, _, _, _, _, _, _, _, j, ι, s, t, e, rfl, more⟩ := h
  exact ⟨R, L, _, inferInstance, inferInstance, inferInstance, _, _, inferInstance,
    j ≫ i, ι, s, t, by rw [← Category.assoc, e, Category.assoc],
    Scheme.Hom.comp_apply .., more⟩

variable {X : Land} [IsAffine X.scm] {η : spec K ⟶ X}

theorem normal_rep' (n : NormalGeneric η.scm)
    (p : Pin K) (r : Gabs K →* AddMonoid.End M)
    (lc : ∀ m, IsLocallyConstant (fun σ => r σ m))
    (h : ∀ (x : CP X.scm) σ, Lift η.scm x 1 σ → ∀ m, r σ m = m) :
    ∃ A : Box X, A.Lives ∧ A.RawSingle 0 ∧
      ∃ c : (A.stalk (η p.pt)) ≃+ M,
        ∀ σ α, c ((pull η A).gal p σ α) = r σ (c α) := by
  obtain ⟨R, _, _, _, _, _, _, i, hi, e⟩ := normal_iso_chart n
  have ih (σ) (g : Inertial R σ) : ∀ m, r σ m = m := by
    obtain ⟨x, c, u, gu⟩ := g.closed
    have cl : IsClosed {i.scm x.top} := by
      rw [← Set.image_singleton]
      exact i.scm.isClosedMap _ c
    apply h ⟨_, cl⟩ σ
    rw [← e, Land.comp_scm]
    apply lift_map
    erw [germPt, specMap_scm, Land.Pt.top, ← pt_ring_scm, lift_iff_plus]
    exact ⟨_, u.over, fun a => by
      rw [pow_one]
      exact congrArg (fun u => u.ring a) gu⟩
  obtain ⟨A, a, s, v⟩ := normal_rep R p r lc ih
  have : germPt R K = η ≫ inv i := by rw [← e, Category.assoc]; simp
  rw [this] at v
  exact ⟨pull (inv i) A, a.pull _, fun x => s (inv i x), v⟩

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
