module

public import OAI.NumberTheory.Langlands.AG.SurchargeTest
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.ChartBuild.Atlas
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.QIdealDescent
import Mathlib.RingTheory.LocalProperties.Basic

/-! # Ideal tests via perfect affine atlas -/

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory

variable {k : Type} [Field k]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

lemma core_local {A : CommAlgCat.{0} k} [IsLocalRing A] : IsLocalRing (core p A) := by
  have := RingHom.domain_nontrivial (core.proj p A).hom.toRingHom
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (core.proj p A a) with h|h
  · exact Or.inl (core.isUnit_of_proj p h)
  · exact Or.inr (core.isUnit_of_proj p (by rwa [map_sub,map_one]))

lemma ilocal {X : Space k} {I J : QIdeal X}
    (h : ∀ ⦃A : CommAlgCat.{0} k⦄ [IsLocalRing A] (x : X A), I.val x = J.val x) :
    I = J := by
  refine QIdeal.ext fun {A} x => Ideal.eq_of_localization_maximal fun P hP => ?_
  let B := CommAlgCat.of k (Localization.AtPrime P)
  have : IsLocalRing B := inferInstanceAs (IsLocalRing (Localization.AtPrime P))
  let φ : A ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.AtPrime P))
  have e := h (X.map φ x)
  rw [I.naturality,J.naturality] at e
  exact e

set_option backward.isDefEq.respectTransparency.types false in
public theorem idealTestAPI [ChartedAPI k] [ChartBuild.Covers k] : IdealTestAPI k p where
  charted := by
    intro X hx I J h
    obtain ⟨U,f,hf,s⟩ := hx.atlas
    have := hf.domain.qcSepScheme
    have := hf.domain.charted.isPerfect p
    refine (ChartBuild.Covers.surj hf.etale s).joint.ideal_ext fun _ => ilocal ?_
    intro A _ x
    have := core_local p (A := A)
    obtain ⟨y,hy⟩ := (PerfectLocal.zarEquiv (p := p)).surj x |>.localRing

    rw [U.map_id, Space.coreProj_app] at hy
    rw [← hy,QIdeal.naturality,QIdeal.naturality,QIdeal.val_pull,QIdeal.val_pull,h]

end OAI.NumberTheory.Langlands.AG
