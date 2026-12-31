module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Nib
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Spark.Matchbox
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Chern
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Beacon
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Dense

import OAI.NumberTheory.Langlands.ValuationFraction

/-! The root spark, ignition, and touching the crystal. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open ArithmeticGeometry.Langlands NumberTheory.Langlands

open _root_.CategoryTheory AG Space Inf

namespace Wick

-- also in Affine
private lemma transfer {M N P M' N' P' : Ab}
    {f : M →+ N} {g : N →+ P} {f' : M' →+ N'} {g' : N' →+ P'}
    {a : M →+ M'} {b : N →+ N'} {c : P →+ P'}
    (ha : Function.Bijective a) (hb : Function.Bijective b) (hc : Function.Bijective c)
    (fab : ∀ x, b (f x) = f' (a x)) (gbc : ∀ x, c (g x) = g' (b x))
    (s : ShortExact f' g') : ShortExact f g where
  inj _ _ h := ha.1 (s.inj (by rw [← fab,← fab,h]))
  exact y := by
    rw [← hc.1.eq_iff,map_zero,gbc,s.exact]
    exact ⟨fun ⟨x,h⟩ ↦ by
      obtain ⟨x,rfl⟩ := ha.2 x
      exact ⟨x,hb.1 ((fab x).trans h)⟩,
      by rintro ⟨x,rfl⟩; exact ⟨_,(fab x).symm⟩⟩
  surj y := by
    obtain ⟨x,h⟩ := s.surj (c y)
    obtain ⟨x,rfl⟩ := hb.2 x
    exact ⟨x,hc.1 ((gbc x).trans h)⟩

variable {R A : Type} [CommRing R] [CommRing A]

private lemma on_aff (s : R) (x : R →+* A) :
    Cx.SES ((inclU s).extend.app (sp x)) ((projU s).extend.app (sp x)) :=
  fun i => transfer ((gr s 1).ev_bijective x i) ((boxU s).ev_bijective x i) ((redU s).ev_bijective x i)
    (fun y => congrArg (fun w => w.f i y) ((inclU s).ev x))
    (fun y => congrArg (fun w => w.f i y) ((projU s).ev x))
    (ses (dg s 1 x) i)

lemma safePort [Concrete] {X : Spc} [IsScheme X] (u : X ⟶ spec R) : Port u := by
  intro Y v hv s
  have := (Concrete.proper hv).finiteType.locallyFiniteType.representable.scheme
  apply Coeff.localSES_zar
  intro A _ f _
  change Cx.SES ((inclU s).extend.app (f ≫ v ≫ u)) ((projU s).extend.app (f ≫ v ≫ u))
  rw [← AffCoeff.sp_ring (f ≫ v ≫ u)]
  exact on_aff s _

end Wick

variable (p : ℕ) [Fact p.Prime]

lemma prim (n) : IsPrimitiveRoot (root p n) (p^n) where
  pow_eq_one := root_pow ..
  dvd_of_pow_eq_one _ h := (Sen.zeta_primitive p n).dvd_of_pow_eq_one _ (congrArg Subtype.val h)

private lemma inj {D : Type} [CommRing D] [IsDomain D] [CharZero D]
    (u : Inte p →+* D) : Function.Injective u := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => PadicAlg.sep (p:=p) fun n => ?_
  rw [unitBall.dvd_iff_norm_le]
  by_contra! h
  have := map_dvd u (unitBall.dvd_iff_norm_le.mpr h.le)
  rw [hx,map_pow,map_natCast,zero_dvd_iff] at this
  exact pow_ne_zero n (NeZero.ne _) this

def flare (n : ℕ) : Spark (center p) (p^(n+1)) where
  root := Gm.ofBase (𝟙 (center p)) (Additive.ofMul
    (((prim p (n+1)).isUnit (NeZero.ne _)).unit))
  kill := by
    rw [← map_nsmul]
    refine (congrArg _ (Additive.toMul.injective (Units.ext (root_pow (n+1))))).trans (map_zero _)

lemma lit (rz : RZAPI) (n : ℕ) {X : Spc} {v : X ⟶ center p} (hv : properSite.Chart v) (z) :
    ∃ x, ((flare p n).pull v).Lit x z :=
  Spark.ignite rz (flare p n) (fun u => (prim p (n+1)).map_of_injective (inj p u)) rigid_cache hv z

def wheel : Mu.Wheel (spec (QpBar p)) p :=
  .ofRoots (fun n => Sen.zeta p (n+1)) (fun _ => Sen.zeta_primitive ..) (fun _ => Sen.zeta_succ_pow ..)

lemma aligned (n) {X : Spc} (f : X ⟶ spec (QpBar p)) :
    ((flare p n).pull (f ≫ sp (generic p))).Aligned (((wheel p).pull f).b n) := by
  intro q
  apply Additive.toMul.injective
  apply Units.ext
  change ringOfSpec ((q.x ≫ f) ≫ sp (generic p)) (root p (n+1)) =
    ringOfSpec (q.x ≫ f) (Sen.zeta p (n+1))
  rw [ringOfSpec_comp,ringOfSpec_sp]
  rfl

variable {p} [PeriodRings] [PeriodRingModel]

lemma touch (r : Realizer p) (n : ℕ) :
    Wick.Touch (s := level p n) (coeff p) (flare p n)
      ((r.nib 2 n).comp (stash _ (r.dyeMap 2 n r.μ))) := by
  obtain ⟨x,hx,e⟩ := r.rootLift (n+1)
  refine ⟨(r.crystal (n+1)).emb 1 (V 0) x,?_,?_⟩
  · rw [(r.crystal (n+1)).red_emb,Prism.theta,RingHom.comp_apply,hx]
    exact reduce_inc ..
  · change entry _ _ _ _ (((Inf.coeff _ _).ev _).f _
      (item (r.nib 2 n) (r.dyeMap 2 n r.μ 1))) = _
    rw [show r.dyeMap 2 n r.μ 1 = r.token 2 n r.μ from r.dye_one _ _ _,r.nib_token]
    rw [loadBox,AffCoeff.ev_inj]
    erw [(r.crystal (n+1)).entry_put]
    rw [← e,map_sub,map_pow,map_one]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
