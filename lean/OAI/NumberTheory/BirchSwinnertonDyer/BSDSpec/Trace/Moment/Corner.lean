module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Home
public import Mathlib.RepresentationTheory.Semisimple

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.All
import OAI.NumberTheory.BirchSwinnertonDyer.Semisimple

/-!
# Corner Hom

Pass through the two projectors. Even idempotence is unnecessary.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Abelian BSD BSD.Common Function
open scoped RepNotation

section Abstract
variable {G V V' W W' : Type} [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'}
  {σ : Representation ℂ G W} {σ' : Representation ℂ G W'}

open _root_.Representation.IntertwiningMap Representation.IntertwiningMap in
lemma factor {X : Type*} [AddCommGroup X] [Module ℂ X]
    (a : ρ →ᵣ ρ') (b : ρ' →ᵣ ρ)
    (p : σ →ᵣ σ') (j : σ' →ᵣ σ)
    (ha : Surjective a) (hb : Injective b) (hp : Surjective p) (hj : Injective j)
    (hρ : ρ.IsSemisimpleRepresentation)
    (hσ : σ.IsSemisimpleRepresentation)
    (x : X →ₗ[ℂ] (ρ →ᵣ σ)) (hx : Bijective x)
    (c : Module.End ℂ X)
    (hc : ∀ f u, x (c f) u = j (p (x f (b (a u))))) :
    Module.finrank ℂ (ρ' →ᵣ σ') = Module.finrank ℂ (LinearMap.range c) := by
  let extend : (ρ' →ᵣ σ') →ₗ[ℂ] (ρ →ᵣ σ) :=
    (llcomp ρ σ' σ j).comp ((llcomp ρ ρ' σ').flip a)
  let cut : X →ₗ[ℂ] (ρ' →ᵣ σ') :=
    (llcomp ρ' σ σ' p) ∘ₗ ((llcomp ρ' ρ σ).flip b) ∘ₗ x
  have hi : Injective extend := by
    intro f g h
    ext u
    obtain ⟨u, rfl⟩ := ha u
    exact hj (DFunLike.congr_fun h u)
  have hs : Surjective cut := by
    obtain ⟨q, hq⟩ := hσ.rightInverse p hp
    obtain ⟨r, hr⟩ := hρ.leftInverse b hb
    intro f
    obtain ⟨u, hu⟩ := hx.2 (q.comp (f.comp r))
    refine ⟨u, ?_⟩
    ext v
    change p (x u (b v)) = _
    rw [hu]
    change p (q (f (r (b v)))) = f v
    rw [hq, hr]
  have h : (LinearEquiv.ofBijective x hx).toLinearMap ∘ₗ c = extend ∘ₗ cut := by
    ext f u
    exact hc f u
  rw [← (LinearEquiv.ofBijective x hx).finrank_map_eq, ← LinearMap.range_comp,
    h, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hs)]
  exact (LinearEquiv.ofInjective extend hi).finrank_eq

end Abstract

variable {K : Type} [Field K] (A B : GS K)
  (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

def drop (e : A.spec.Coeff) :
    A.ρVC ℓ →ᵣ A.projρVC ℓ (coeffEquiv A e) :=
  .ofLinearMap (A.actVpC ℓ (coeffEquiv A e)).rangeRestrict fun _ _ =>
    Subtype.ext (GS.actVpC_comm ..)

theorem drop_surjective (e : A.spec.Coeff) : Surjective (drop A ℓ e) := by
  rintro ⟨y, x, rfl⟩
  exact ⟨x, rfl⟩

def keep (e : A.spec.Coeff) :
    A.projρVC ℓ (coeffEquiv A e) →ᵣ A.ρVC ℓ :=
  .ofLinearMap (LinearMap.range (A.actVpC ℓ (coeffEquiv A e))).subtype fun _ _ => rfl

variable [NumberField K] [A.IsAV] [B.IsAV]

public theorem realized_bijective : Bijective (realized A B ℓ) :=
  (A.vpcHom_bijective B ℓ).comp (home A B).bijective

public theorem corner_semi (e : A.spec.Coeff) :
    (A.projρVC ℓ (coeffEquiv A e)).IsSemisimpleRepresentation :=
  (A.ρVC_isSemisimple ℓ).of_injective (keep A ℓ e) Subtype.val_injective

public theorem corner_eq (e : A.spec.Coeff) (f : B.spec.Coeff) :
    Module.finrank ℂ
      (A.projρVC ℓ (coeffEquiv A e) →ᵣ B.projρVC ℓ (coeffEquiv B f)) =
      A.spec.corner B.spec e f := by
  refine factor (drop A ℓ e) (keep A ℓ e) (drop B ℓ f) (keep B ℓ f)
    (drop_surjective _ _ _) Subtype.val_injective (drop_surjective _ _ _) Subtype.val_injective
    (A.ρVC_isSemisimple ℓ) (B.ρVC_isSemisimple ℓ) (realized A B ℓ)
    (realized_bijective ..) (A.spec.cornerMap B.spec e f) ?_
  intro u x
  change realized A B ℓ
      (Points.compC (Points.compC (endAsHom e) u) (endAsHom f)) x =
    B.actVpC ℓ (coeffEquiv B f)
      (realized A B ℓ u (A.actVpC ℓ (coeffEquiv A e) x))
  rw [realized_comp, realized_comp, ← realized_coeff, ← realized_coeff]
  rfl

public theorem corner_units : A.spec.corner B.spec 1 1 = A.spec.homDim B.spec := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let := padicComplex p
  rw [Points.corner, cornerMap_one, LinearMap.range_id, finrank_top,
    (LinearEquiv.ofBijective _ (realized_bijective A B p)).finrank_eq,
    GS.finrank_intertwiningMap_ρVC, spec_homDim]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
