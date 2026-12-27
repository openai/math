module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModelExtension.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PanelJoin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Stable

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SeedMetric

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace ModelExtension

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors

variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
variable (G : GS R) [G.IsSmooth] [(G.bc (algebraMap R K)).IsAV]

local notation "a" => algebraMap R K

include K in
lemma integral : AlgebraicGeometry.IsIntegral G.space.scheme.left := by
  let f := Limits.pullback.fst G.space.scheme.hom (spMap a)
  have : AlgebraicGeometry.IsIntegral (G.space.bc a).scheme.left :=
    GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (G.bc a).scheme.hom
  have : AlgebraicGeometry.IsIntegral (Limits.pullback G.space.scheme.hom (spMap a)) :=
    AlgebraicGeometry.IsIntegral.of_isIso (G.space.isPullback_bc a).isoPullback.hom
  have h : DenseRange f := by
    dsimp only [DenseRange,f]
    rw [Scheme.Pullback.range_fst]
    refine Dense.preimage ?_ G.space.scheme.hom.isOpenMap
    change DenseRange (PrimeSpectrum.comap a)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)]
    exact bot_le
  have := h.preconnectedSpace f.continuous
  have : ConnectedSpace G.space.scheme.left := ⟨⟨f (Classical.ofNonempty)⟩⟩
  exact SmoothIntegral.integral G.space.scheme.hom

omit [G.IsSmooth] [(G.bc (algebraMap R K)).IsAV] [IsPrincipalIdealRing R] in
lemma center [AlgebraicGeometry.IsIntegral G.space.scheme.left] :
    Nonempty (Center G.space K) := by
  have h (x : R⁰) : IsUnit (algebraMap R G.space.ff x) := by
    apply isUnit_iff_ne_zero.mpr
    intro e
    have v : algebraMap R G.space.Func x = 0 :=
      Sch.eval_eta_injective (by rw [Sch.eval_algebraMap,map_zero]; exact e)
    apply (nonZeroDivisors.ne_zero x.2)
    exact (Sch.eval_algebraMap (X := G.space) (f := .id R) (0 : G.pt (.id R)) x).symm.trans
      (by rw [v,map_zero])
  exact ⟨⟨IsLocalization.lift h,(IsLocalization.lift_comp h).symm,_,rfl⟩⟩

include K in
lemma origin : Function.Injective (G.space.eval (0 : G.pt (.id R))) := by
  intro u v h
  have := integral K G
  obtain ⟨c⟩ := center K G
  let x : (G.space.bc a).pt (.id K) := G.space.map a rfl (0 : G.pt (.id R))
  have e : G.space.funcBc a u = G.space.funcBc a v := by
    have inj : Function.Injective ((G.space.bc a).eval x) :=
      GS.rigid_eval (G.bc a) (.of (f := .id K) x)
    apply inj
    rw [Sch.eval_funcBc,Sch.eval_funcBc]
    unfold x
    rw [Sch.eval_map_apply,Sch.eval_map_apply,h]
  have eq := congrArg ((G.space.bc a).eval c.point) e
  rw [Sch.eval_funcBc,Sch.eval_funcBc,← c.match_pt,Sch.eval_map_apply,Sch.eval_map_apply] at eq
  exact Sch.eval_eta_injective eq

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] [G.IsSmooth] in
lemma prod_av (H : GS R) [(H.bc a).IsAV] :
    ((G.prod H).bc a).IsAV :=
  inferInstanceAs ((G.bc a).prod (H.bc a)).IsAV

omit [G.IsSmooth] [(G.bc (algebraMap R K)).IsAV] in
lemma rigid_domain :
    ∃ d : RigidDomain R, ∀ (G : GS R) [G.IsSmooth]
      [(G.bc a).IsAV], d.good G := by
  let d : RigidDomain R := {
    good := fun G => G.IsSmooth ∧ (G.bc a).IsAV
    prod := by
      rintro G H ⟨_,_⟩ ⟨_,_⟩
      exact ⟨inferInstance,prod_av K G H⟩
    rigid := by
      rintro G ⟨_,_⟩
      exact origin K G
  }
  exact ⟨d,fun _ _ _ => ⟨‹_›,‹_›⟩⟩

lemma pic_surjective : Function.Surjective (G.space.bcCls a) := by
  have := integral K G
  obtain ⟨c⟩ := center K G
  have : ∀ p, UniqueFactorizationMonoid (G.space.stalk p) := fun p =>
    letI : IsRegularRing (G.space.stalk p) := Regular.stalk R G.space.scheme.hom p
    Regular.factorial _
  intro p
  induction p using Sch.Pics.induction with
  | _ L =>
    obtain ⟨d⟩ := LineBundle.Fraction.nonempty (A := G.bc a) L
    obtain ⟨D,hD⟩ := c.picard d.hs
    obtain ⟨E,hE⟩ := c.picard d.ht
    refine ⟨D.cl - E.cl, ?_⟩
    rw [map_sub,← LineBundle.cl_bc,← LineBundle.cl_bc,← hD,← hE,
      LineBundle.cl_mul,add_sub_cancel_right]

lemma restriction_injective (L : LineBundle G.space) :
    Function.Injective (L.bcSection a) := by
  have := integral K G
  obtain ⟨c⟩ := center K G
  exact c.section_injective

lemma section_clear [G.FiniteType] (L : LineBundle G.space)
    (s : (L.bc a).Section) :
    ∃ r : R, r ≠ 0 ∧ ∃ t : L.Section, t.bc a = (a r) • s := by
  have := integral K G
  obtain ⟨c⟩ := center K G
  obtain ⟨r,t,e⟩ := c.clear s
  exact ⟨r,nonZeroDivisors.ne_zero r.property,t,e⟩

end ModelExtension
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
