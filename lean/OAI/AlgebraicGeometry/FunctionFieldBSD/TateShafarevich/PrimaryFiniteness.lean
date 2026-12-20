module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Lift
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Surface
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Retract
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.SurfaceBr

import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Curve
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.ProperModel


public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open RelPic

lemma Base.infinite_K (B : Base) : Infinite B.K := by
  constructor
  intro h
  obtain ⟨x,-,hx⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := B.X))
  let v : B.V := ⟨x,hx⟩
  have := Finite.of_injective v.incl (IsFractionRing.injective v.O B.K)
  exact IsDiscreteValuationRing.not_isField v.O (Finite.isField_of_domain v.O)

variable [Resolution.Available] [Spread.BasicFacts.{0}] [EtCoherence]
  [SiteTower.Continuity.{1,1,0,0,0}] [SiteTower.Continuity.{1,1,0,1,1}]
  [EtLocalBC.{0}] [EtLocalBC.{1}] [EtIntegralBC.{1}] [RationalEt.{1}]
  [Mu.SurfaceBr]

private lemma finite_primary (B : Base) (A : AGp (Sp B.K))
    (C : SchFT B.K) [IsProjective C.π] [Smooth C.π] [GeometricallyConnected C.π]
    (dim : Order.krullDim C.X = 1) (x : PicCore.star B.K ⟶ C)
    (n : ℕ) (w : Witness C A n)
    (ℓ : ℕ) [l : Fact ℓ.Prime] (c : n.Coprime ℓ) (hp : (ℓ : B.k) ≠ 0) :
    Finite (AddCommGroup.primaryComponent (B.Sha A) ℓ) := by
  obtain ⟨X,f,j,pb,_,_,_,_,_,_,d⟩ := Resolution.curve_model
    (by rw [ringChar.eq B.k B.p]; exact B.prime.pos) B.π
    (B.X.topologicalKrullDim_eq.symm.trans B.dim) B.η.hom C.π
  have := IsProjective.isProper f
  have := IsProjective.comp f B.π
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := strict_flat_mono B.η.hom
  obtain ⟨s,hs,-⟩ := (B.proper_extend f (x.hom ≫ j) (by
    rw [Category.assoc, pb.w, ← Category.assoc, x.over]; exact Category.id_comp _)).exists
  have p := pointed_surface pb s hs
  have q := p.bc pb
  obtain ⟨e,he⟩ := p.low.2
  obtain ⟨a,b,h⟩ := w.retract q
  let v := (EtSite.map B.η.hom).counitAbArrow (R C.π)
  have hv : v.IsPush := (EtSite.map B.η.hom).isPush_counitAbArrow _
  obtain ⟨r,hr⟩ : ∃ r, v.comp (AbSh.Hom.arrow r) = res pb.w :=
    ⟨_, hv.comp_verticalFactor (res pb.w) rfl⟩
  refine Base.finite_sha_primary a b h v rfl hv r (fun z => ?_) ?_ l.out.ne_zero c
    (Base.finite_primary_injective e he
      (Mu.SurfaceBr.finite (f ≫ B.π) (by rw [d,dim,one_add_one_eq_two]) ℓ hp))
  · exact ((res_strictTest pb q
      (fun t => ((f ≫ B.π).smoothAt t).isRegularLocalRing) z).stalk hv rfl r hr).1
  · rw [hr]
    exact isPull_res pb

instance [PicCore.JacobianRetract] : MinSha where
  finite B A h := by
    have := B.infinite_K
    obtain ⟨C,x,n,_,_,_,d,m,w⟩ := PicCore.JacobianRetract.retract A h
    obtain ⟨ℓ,lt,l⟩ := Nat.exists_infinite_primes (n + B.p + 1)
    have : Fact ℓ.Prime := ⟨l⟩
    refine ⟨ℓ,l,by omega,finite_primary B A C d x n w ℓ
      (l.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm ?_⟩
    rw [Ne, CharP.cast_eq_zero_iff B.k B.p, Nat.prime_dvd_prime_iff_eq B.prime l]
    omega

end OAI.AlgebraicGeometry.FunctionFieldBSD
