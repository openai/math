module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.FrobeniusPolynomial
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.DetSpec
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleOrientation
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Hopf
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.EtHopf
import OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.GenericRank
import OAI.NumberTheory.Transcendence.PeriodRelations.GoodReduction.Contraction
import OAI.NumberTheory.Transcendence.PeriodRelations.GoodReduction.CycleClasses

/-!
# Degree via determinant

The determinant on H¹ equals the trace in top degree (Hopf + rank
2d), hence equals the degree including the case of degree zero
(nonsurjective). Transfer to Tate via comparison.
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
open Et Module

noncomputable section

variable {k : Type} [Field k]

private lemma generic_of_ne {X : SchFT k} (f : X ⟶ X)
    {x : X.X} (hx : ∀ y, y ≤ x) (h : f.hom.residueDegree x ≠ 0) : f.hom x = x := by
  by_contra e
  have lt : f.hom x < x := lt_of_le_not_ge (hx _) fun ge =>
    e (Specializes.antisymm ge (hx _)).eq
  exact h (f.hom.residueDegree_zero_of_height_lt X.π
    (Order.height_strictMono lt (X.π.height_lt_top _)))


private lemma trace_degree {E : Type} [Field E] {H : Coh k E} {c : H.C1} {t : H.Trace}
    (T : H.Strong c t) {X : SchFT k} (sp : SP X) (conn : ConnectedSpace X.X)
    {d : ℕ} (hd : SmoothOfRelativeDimension d X.π)
    (f : X ⟶ X) {x : X.X} (hx : ∀ y, y ≤ x) :
    LinearMap.trace E _ (H.pull f (2*d)) = f.hom.residueDegree x := by
  have e : H.push t f 1 = f.hom.residueDegree x • (1 : H.Total X) := by
    rw [← T.unit_prime sp x hx,T.push_prime sp sp]
    by_cases h : f.hom.residueDegree x = 0
    · rw [h,zero_smul,zero_smul]
    rw [generic_of_ne f hx h]
  have top := T.trace_top sp conn hd
  have m : H.pull f (2*d) = f.hom.residueDegree x • LinearMap.id := by
    refine LinearMap.ext fun y => top.1 ?_
    have w := T.trace_push_mul sp f 1 (H.incl _ _ y)
    rw [one_mul,Coh.pullTotal_incl,e,smul_mul_assoc,one_mul,map_nsmul] at w
    rw [LinearMap.smul_apply,LinearMap.id_apply,map_nsmul]
    exact w.symm
  have := T.toDuality.finite_g sp (2*d)
  rw [m,map_nsmul,LinearMap.trace_id,(LinearEquiv.ofBijective _ top).finrank_eq]
  simp

variable [EtaleOrientation] [CycleThm.{1}]
  {ℓ : ℕ} [Fact ℓ.Prime] (hl : (ℓ : k) ≠ 0)
  {G : AGp (Sp k)} (a : G.AbVar)
  {d : ℕ}

include a hl

private lemma rank [IsAlgClosed k] (hd : SmoothOfRelativeDimension d G.alg.π) :
    finrank ℚ_[ℓ] (cohomQ G.alg.X ℓ 1) = 2*d := by
  obtain ⟨z⟩ := EtBasis.nonempty hl
  exact ((GoodReduction.PositiveTheory.of_strong (etaleQ.strong z)).coh a).rank

variable [EtLineLocalSurj] [EtLocalBC.{0}] [Finiteness] [Mu.Weil]

private lemma det_degree [IsAlgClosed k] (f : G.alg ⟶ G.alg)
    {x : G.alg.X} (hx : ∀ y, y ≤ x) :
    LinearMap.det (pullQ ℓ 1 f.hom) = f.hom.residueDegree x := by
  obtain ⟨d,h⟩ := exists_dim a.toGood
  have := a.smooth
  have := a.projective
  have hd := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨a.smooth,h⟩
  have b : Hopf.Bounded (etaleQ k ℓ) G.alg (2*d) :=
    ⟨(Finiteness.smooth G.alg.π hl).finiteQ,fun _ hi => hi.elim (fun h => negQ h)
      (fun h => Mu.Weil.high _ hd hl (by omega))⟩
  obtain ⟨z⟩ := EtBasis.nonempty hl
  have m := (etTheory hl).top_trace a.toGood (pullOp ℓ _ f.hom) b (rank hl a hd)
  push_cast at m
  exact m.symm.trans (trace_degree (etaleQ.strong z) (GoodReduction.sp a) (GoodReduction.conn a) hd f hx)

namespace Geometric

local notation "FF" f:arg => (AlgebraicGeometry.IsFinite f)
local notation "FL" f:arg => (AlgebraicGeometry.Flat f)

private lemma result [IsAlgClosed k] (f : G.alg ⟶ G.alg) :
    let r := LinearMap.det (pullQ ℓ 1 f.hom)
    (r ≠ 0 → Surjective f.hom) ∧
    ∀ [FF f.hom] [FL f.hom] {N : ℕ}, (∀ y, f.hom.finrank y = N) → r = N := by
  have := a.smooth
  have := GoodReduction.conn a
  have := G.alg.π.isIntegral_of_smooth
  let x := genericPoint G.alg.X
  have gen := genericPoint_spec G.alg.X
  have hx : ∀ y, y ≤ x := fun _ => gen.specializes (Set.mem_univ _)
  rw [det_degree hl a f hx]
  constructor
  · intro h
    have := a.projective
    have : IsProper (f.hom ≫ G.alg.π) := by rw [f.over]; exact IsProjective.isProper _
    have := IsProper.of_comp f.hom G.alg.π
    exact ⟨fun y => (gen.specializes (Set.mem_univ y)).mem_closed f.hom.isClosedMap.isClosed_range
      ⟨x,generic_of_ne f hx (by exact_mod_cast h)⟩⟩
  · intro _ _ N h
    rw [← f.hom.finrank_generic, h]
    · apply isField_stalk_of_closure_mem_irreducibleComponents
      rw [gen.def]
      exact ⟨gen.isIrreducible,fun _ _ _ => Set.subset_univ _⟩
    · intro z hz
      by_contra ne
      have lt : z < x := lt_of_le_not_ge (hx _) fun ge => ne (Specializes.antisymm ge (hx _)).eq
      exact (f.hom.strictMono_of_locallyQuasiFinite lt).ne hz

end Geometric

variable [Fld.Gysin.Available] [Resolution.Available]
  [Finite k] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (i : k →+* Ω)

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

/-- On rational Tate: dimension 2d and determinant measures degree. -/
public theorem geometry (hd : ∀ x, G.alg.π.rdim x = d) (f : G ⟶ G) :
    let r := LinearMap.det (Tate.map ℓ (f.pt (Sp.pt i)))
    finrank ℚ_[ℓ] (Tate.V (G.pt (Sp.pt i)) ℓ) = 2*d ∧
    (r ≠ 0 → Surjective f.alg.hom) ∧
    ∀ [AlgebraicGeometry.IsFinite f.alg.hom] [AlgebraicGeometry.Flat f.alg.hom] {N : ℕ},
      (∀ y, f.alg.hom.finrank y = N) → r = N := by
  let H := G.baseChange (Sp.map i)
  let c := G.cart (Sp.map i)
  let g := c.liftMap c f
  have b : H.AbVar := a.of_cart c
  have := b.smooth
  have hd' : SmoothOfRelativeDimension d H.alg.π := MorphismProperty.of_isPullback c.alg.pb
    (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨a.smooth,hd⟩)
  have hl' := nonzero hl i
  have := Tate.finiteV _ _ (finite_torsion a.toGood (Sp.pt i) hl)
  have := Tate.finiteV _ _ (finite_torsion b.toGood (Sp.pt (.id Ω)) hl')
  have := (Finiteness.smooth H.alg.π hl').finiteQ
  obtain ⟨τ,ht⟩ := exists_geo i
  have bij := (polynomial c a.toGood hl ht).1
  have cp : (Tate.map ℓ (f.pt (Sp.pt i))).charpoly = (pullQ ℓ 1 g.alg.hom).charpoly := by
    rw [← dual_transfer bij (Kummer.rational_pull hl' b.toGood b.toGood g)]
    exact (charpoly_map_congr (onPoints c).toAddMonoidHom (Tate.map_bijective ℓ (onPoints c).bijective)
      (c.pt_liftMap c f _)).symm
  have rk := congrArg Polynomial.natDegree cp
  rw [LinearMap.charpoly_natDegree,LinearMap.charpoly_natDegree] at rk
  have det : LinearMap.det (Tate.map ℓ (f.pt (Sp.pt i))) = LinearMap.det (pullQ ℓ 1 g.alg.hom) := by
    rw [LinearMap.det_eq_sign_charpoly_coeff,LinearMap.det_eq_sign_charpoly_coeff,cp,rk]
  rw [det]
  have pb := (c.comm_liftMap c f).alg.pb
  have m := Geometric.result hl' b g.alg
  refine ⟨rk.trans (rank hl' b hd'),fun h => ?_,?_⟩
  · have := m.1 h
    have : Surjective c.alg.hom := MorphismProperty.of_isPullback c.alg.pb.flip inferInstance
    have : Surjective (c.alg.hom ≫ f.alg.hom) := by rw [pb.w]; infer_instance
    exact Surjective.of_comp c.alg.hom _
  · intro _ _ N n
    have : AlgebraicGeometry.Flat g.alg.hom := MorphismProperty.of_isPullback pb inferInstance
    have : AlgebraicGeometry.IsFinite g.alg.hom := MorphismProperty.of_isPullback pb inferInstance
    exact m.2 fun y => (Scheme.Hom.finrank_of_isPullback _ _ _ _ pb y).trans (n _)

omit a hl

public instance : Determinant where
  geometry := by intros; apply geometry <;> assumption

end
end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
