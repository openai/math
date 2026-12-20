module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.PairSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.RigidSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.SpreadCriterion
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.PairAdj
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.PicBridge
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rdim
import OAI.NumberTheory.Transcendence.MixedTate.AV.Lift
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Division
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.RatComp
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import Mathlib.Data.Nat.Factorial.NatCast

/-!
# Openness of duality

Test by dimensions and all prime-torsion. The Weil criterion proves
each test is open; for invertible primes it's clopen.
-/

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {A D : AGp S} {P : Bi A D}
  {k : Type} [Field k]

private lemma fiber_dim (h : A.AbVar) {u : S.pt k} {X : AGp (Sp k)} (a : Cart u.hom X A) :
    X.dim = A.alg.π.rdim (A.zeroHom.hom u.support) := by
  obtain ⟨x, e, -⟩ := Scheme.exists_preimage_of_isPullback a.alg.pb
    (A.zeroHom.hom u.support) (IsLocalRing.closedPoint k)
    (congrArg (fun f => f u.support) A.zeroHom.over)
  have := h.smooth
  exact (h.of_cart a).rdim_eq x ▸
    ((Scheme.Hom.rdim_baseChange a.alg.pb x).trans (congrArg _ e))

private lemma fiber_dim_cc (h : A.AbVar) {u : S.pt k} {X : AGp (Sp k)} (a : Cart u.hom X A)
    {K : Type} [Field K] {v : S.pt K} {Y : AGp (Sp K)} (b : Cart v.hom Y A)
    (hv : v.support ∈ connectedComponent u.support) : Y.dim = X.dim := by
  rw [fiber_dim h b, fiber_dim h a]
  have := h.smooth
  exact (A.alg.π.isLocallyConstant_rdim.comp_continuous A.zeroHom.hom.continuous)
    |>.apply_eq_of_isPreconnected isPreconnected_connectedComponent hv mem_connectedComponent

variable [RigidTheory] [DualTheory]

private lemma affine [IsAffine S] [IsLocallyNoetherian S]
    (p : ℕ) (hp : p.Prime) (hz : (p : Γ(S, ⊤)) = 0)
    (hA : A.AbVar) (hD : D.AbVar) (h : IsBi A D P)
    {u : S.pt k} {X Y : AGp (Sp k)} (a : Cart u.hom X A) (d : Cart u.hom Y D)
    (du : IsDual X Y (P.base a d)) :
    ∃ U : S.Opens, u.support ∈ U ∧
      ∀ {K : Type} [Field K] (v : S.pt K), v.support ∈ U →
        ∀ {X' Y' : AGp (Sp K)} (b : Cart v.hom X' A) (c : Cart v.hom Y' D),
          IsDual X' Y' (P.base b c) := by
  have opens (ℓ : ℕ) (hl : ℓ.Prime) :
      ∃ V : Set S, IsOpen V ∧ (ℓ ≠ p → IsClosed V) ∧ u.support ∈ V ∧
        ∀ {K : Type} [Field K] (v : S.pt K), v.support ∈ V →
          (P.pull (𝟙 _) (kernel.ι (ℓ • 𝟙 D))).FaithfulAt v.hom := by
    have j := isKernel_ι (ℓ • 𝟙 D)
    have := j.closed
    have := (DualTheory.mul hD ℓ hl.ne_zero).finite_kernel
    obtain ⟨V, ho, hc, iff⟩ := Bi.faithful_open
      (isKernel_ι _) (DualTheory.mul hA ℓ hl.ne_zero) hA
      ((PairAdj.adj_n h ℓ).killed h j) (ℓ ≠ p) (fun hne => by
        have hu : IsUnit (ℓ : Γ(S, ⊤)) :=
          .natCast_of_isNilpotent_of_coprime ⟨1, (pow_one _).trans hz⟩
            ((Nat.coprime_primes hp hl).mpr (Ne.symm hne))
        refine ⟨MorphismProperty.of_isPullback j.pb ?_, ℓ, ?_, hl.ne_zero, hu⟩
        · have := hD.smooth
          rw [show ℓ • 𝟙 D = (ℓ : D.End) from show ℓ • (1 : D.End) = _ from nsmul_one ℓ]
          exact division_etale D hu
        · rw [← cancel_mono (kernel.ι (ℓ • 𝟙 A)), Preadditive.nsmul_comp, Category.id_comp]
          simpa only [zero_comp, Preadditive.comp_nsmul, Category.comp_id] using kernel.condition (ℓ • 𝟙 A))
    exact ⟨V, ho, hc, (iff u).mp (Bi.FaithfulAt.pull_right
        (Bi.Faithful.faithfulAt_base du.faithful) _), fun v => (iff v).mpr⟩
  obtain ⟨V, ho, -, hu, test⟩ := opens p hp
  have : AlgebraicGeometry.IsNoetherian S := {}
  have cc := ConnectedComponents.discreteTopology_iff.mp
    (OAI.AlgebraicGeometry.FunctionFieldBSD.Components.discrete_cc S) u.support
  refine ⟨⟨_, ho.inter cc⟩, ⟨hu, mem_connectedComponent⟩, ?_⟩
  intro K _ v hv X' Y' b c
  apply IsBi.dual_of_torsion hA hD h b c _ p hp
    (by rw [← map_natCast (Sp.global.symm.toRingHom.comp v.hom.appTop.hom), hz, map_zero])
  · intro ℓ hl
    by_cases e : ℓ = p
    · subst ℓ; exact test v hv.1
    obtain ⟨_,o,g,i,t⟩ := opens ℓ hl
    exact t v (IsClopen.connectedComponent_subset ⟨g e,o⟩ i hv.2)
  · rw [fiber_dim_cc hA a b hv.2, fiber_dim_cc hD d c hv.2, du.dim]

end OAI.NumberTheory.Transcendence.AGp

namespace OAI.NumberTheory.Transcendence.AGp

public instance [RigidTheory] [DualTheory] : PairSpreadTheory where
  spread {S} _ p hp hz {A D P} hA hD h {k _ u X Y} a d du := by
    obtain ⟨i, x, hx⟩ := S.affineCover.exists_eq (u default)
    let j := S.affineCover.f i
    have r : Set.range u ⊆ Set.range j := by
      rintro _ ⟨y, rfl⟩; exact ⟨x, hx.trans (congrArg u (Subsingleton.elim ..))⟩
    let w : (S.affineCover.X i).pt k := ⟨IsOpenImmersion.lift j u r⟩
    have e : w.hom ≫ j = u := IsOpenImmersion.lift_fac ..
    obtain ⟨a',ea⟩ := a.exists_factor (A.cart j) e
    obtain ⟨d',ed⟩ := d.exists_factor (D.cart j) e
    rw [← ea, ← ed, Bi.base_cast, Bi.base_comp] at du
    have := LocallyOfFiniteType.isLocallyNoetherian j
    obtain ⟨V,hv,test⟩ := affine p hp (by rw [← map_natCast j.appTop.hom, hz, map_zero])
      (hA.baseChange j) (hD.baseChange j) (h.base ..) a' d' du
    refine ⟨j ''ᵁ V, fun y => ?_, ?_⟩
    · rw [← e, Subsingleton.elim y (IsLocalRing.closedPoint k)]
      exact ⟨_,hv,rfl⟩
    intro T v hmem X' Y' b c
    refine ⟨hA.of_cart b, hD.of_cart c, h.base .., ?_⟩
    intro K _ t B C b' c'
    have r' : Set.range (t ≫ v) ⊆ Set.range j := by
      rintro _ ⟨y,rfl⟩
      obtain ⟨z,-,q⟩ := hmem (t y)
      exact ⟨z,q⟩
    let m : (S.affineCover.X i).pt K := ⟨IsOpenImmersion.lift j (t ≫ v) r'⟩
    have q : m.hom ≫ j = t ≫ v := IsOpenImmersion.lift_fac ..
    obtain ⟨_,eb⟩ := (b'.comp b).exists_factor (A.cart j) q
    obtain ⟨_,ec⟩ := (c'.comp c).exists_factor (D.cart j) q
    rw [← Bi.base_comp, ← eb, ← ec, Bi.base_cast, Bi.base_comp]
    apply test
    have : (t ≫ v) (IsLocalRing.closedPoint K) ∈ j ''ᵁ V := hmem _
    rw [← q] at this
    obtain ⟨z, hz', eq⟩ := this
    exact (show z = m.support from j.isOpenEmbedding.injective eq) ▸ hz'

end OAI.NumberTheory.Transcendence.AGp
