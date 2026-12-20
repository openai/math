module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Compare
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Extension
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Frobenius
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Smooth
public import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.NumberTheory.Transcendence.MixedTate.AV.FieldDescent
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Descent
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.SpectralAux
import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Arith
import Mathlib.FieldTheory.Finite.Extension
import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb

/-!
# The finite-field polynomial
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
open Et Module

noncomputable section

variable {k K Ω : Type} [Field k] [Field K] [Field Ω]
  {G : AGp (Sp k)} {H : AGp (Sp Ω)}
  {i : k →+* Ω}
  (c : AGp.Cart (Sp.map i) H G)
  {ℓ : ℕ} [Fact ℓ.Prime]


/-- Transfer characteristic polynomials across perfect pairings. -/
public lemma dual_transfer {R V W : Type*} [Field R]
    [AddCommGroup V] [Module R V] [Module.Finite R V]
    [AddCommGroup W] [Module R W] [Module.Finite R W]
    {u : Dual R V →ₗ[R] W} (hu : Function.Bijective u)
    {f : Module.End R V} {g : Module.End R W}
    (e : ∀ x, u (f.dualMap x) = g (u x)) :
    f.charpoly = g.charpoly := by
  let v := LinearEquiv.ofBijective _ hu
  rw [← Spectral.dual, ← v.charpoly_conj]
  congr 1
  exact LinearMap.ext (fun x => (e _).trans (congrArg g (v.apply_symm_apply _)))

variable (a : G.Good) (hl : (ℓ : k) ≠ 0)

include a in
public lemma exists_dim : ∃ d, ∀ x, G.alg.π.rdim x = d := by
  obtain ⟨_,_⟩ := a
  have := GeometricallyConnected.connectedSpace G.alg.π G.alg.π.isOpenMap
  inhabit ↥G.alg.X
  exact ⟨_,fun x => G.alg.π.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace x default⟩

omit [Fact ℓ.Prime] in
include hl in
public lemma nonzero (i : k →+* Ω) : (ℓ : Ω) ≠ 0 := by
  simpa only [map_natCast,map_zero] using (i.injective.ne hl)

/-- Identify points of the pullback with points of the original. -/
@[expose] public def onPoints : H.ratPt ≃+ G.pt (Sp.pt i) :=
  c.pt (by simp [Sp.map_pt])

variable [Finite k] [Finite K]
  {σ τ : Ω →+* Ω} (hs : ∀ x, σ x = x^Nat.card k)
  (w : Sp.map σ ≫ Sp.map i = Sp.map i)
  (ht : ∀ x, (τ x)^Nat.card k = x)

private def geo : AddMonoid.End H.ratPt :=
  (onPoints c).symm.toAddMonoidHom.comp ((G.map τ (fixes_geo i τ ht)).comp (onPoints c).toAddMonoidHom)

private lemma geo_pt (x) : onPoints c (geo c ht x) = G.map τ (fixes_geo i τ ht) (onPoints c x) :=
  (onPoints c).apply_symm_apply _

private lemma fixed {j : K →+* Ω} {v : k →+* K} (e : j.comp v = i)
    (n : ℕ) (hc : Nat.card K = Nat.card k ^ n) :
    ∃ b : G.pt (Sp.pt v) →+ H.ratPt, Function.Injective b ∧ ∀ x, (geo c ht ^ n) (b x) = b x := by
  have w : (Sp.pt v).map j = Sp.pt i := by rw [Sp.pt_map,e]
  have t : (τ ^ n).comp j = j := by
    have := fixes_geo j (τ ^ n) (by rw [hc]; exact geo_pow _ _ ht n)
    rw [Sp.pt_map] at this
    simpa using congrArg Scheme.pt.toRingHom this
  have pow (r : ℕ) (y) : onPoints c ((geo c ht ^ r) y) =
      G.map (τ ^ r) (fixes_pow (fixes_geo i τ ht) r) (onPoints c y) := by
    induction r with
    | zero =>
      rw [pow_zero]
      symm
      exact (DFunLike.congr_fun (AGp.map_congr (pow_zero τ)) _).trans (AGp.map_id _)
    | succ r ih =>
      rw [pow_succ']
      change onPoints c (geo c ht ((geo c ht ^ r) y)) = _
      rw [geo_pt,ih,AGp.map_map]
      exact DFunLike.congr_fun (AGp.map_congr (pow_succ' τ r).symm) _
  refine ⟨(onPoints c).symm.toAddMonoidHom.comp (G.map j w),
    (onPoints c).symm.injective.comp (G.map_field_injective ..),fun x => ?_⟩
  apply (onPoints c).injective
  rw [pow,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.apply_symm_apply,AGp.map_map]
  exact DFunLike.congr_fun (AGp.map_congr t) x

variable [IsAlgClosed Ω]
include hs

local notation "s" => SFT.Cart.hom (c.alg.act _ w)
local notation "κ" => Kummer.rational (nonzero hl i) (a.of_cart c)

private lemma square (x) :
    κ ((Tate.map ℓ (geo c ht)).dualMap x) = pullQ ℓ 1 s (κ x) := by
  obtain ⟨p,n,_,q⟩ := exists_size k
  let f := c.liftMap c (q.frob G)
  have e : (geo c ht : H.ratPt →+ H.ratPt).comp (f.pt _) = AddMonoidHom.id _ := by
    apply AddMonoidHom.ext
    intro y
    apply (onPoints c).injective
    change onPoints c (geo c ht (f.pt _ y)) = _
    rw [geo_pt,onPoints,c.pt_liftMap,q.frob_pt hs,AGp.map_map]
    exact (DFunLike.congr_fun (AGp.map_congr (show τ.comp σ = RingHom.id Ω from
      RingHom.ext fun z => by rw [RingHom.comp_apply,hs,map_pow,ht]; rfl)) _).trans (AGp.map_id _)
  have m := Kummer.rational_pull (nonzero hl i) (a.of_cart c) (a.of_cart c) f
    ((Tate.map ℓ (geo c ht)).dualMap x)
  change κ (((Tate.map ℓ (geo c ht)).comp (Tate.map ℓ (f.pt _))).dualMap x) = _ at m
  have comp := (Tate.map_comp ℓ (geo c ht : H.ratPt →+ H.ratPt)
    (f.pt (Sp.pt (RingHom.id Ω)))).symm.trans
    ((congrArg (Tate.map ℓ) e).trans (Tate.map_id ℓ))
  have m' : κ x = _ := (congrArg (fun F => κ (F.dualMap x)) comp).symm.trans m
  rw [m']
  rw [← pull_comp,q.pull_inv c hs]; rfl

private lemma iso (i : k →+* Ω) : IsIso (Sp.map σ) := by
  obtain ⟨τ,ht⟩ := exists_geo i
  refine ⟨Sp.map τ,?_,?_⟩ <;> rw [← Sp.map_comp,← Sp.map_id] <;>
    exact congrArg Sp.map (RingHom.ext fun x => by simp [hs,ht])

variable [EtLineLocalSurj] [EtLocalBC.{0}] [Finiteness]
  [Mu.Weil] [Fld.Gysin.Available] [Resolution.Available]

include hl

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

omit [Finite k] [EtLineLocalSurj] [EtLocalBC.{0}] in
private lemma power {d : ℕ} (hd : SmoothOfRelativeDimension d G.alg.π)
    (v : k →+* K) (n : ℕ) (hc : Nat.card K = Nat.card k ^ n) :
    (∃ j : K →+* Ω, j.comp v = i) ∧
    alternating ℓ s n = Nat.card (G.pt (Sp.pt v)) / (Nat.card K : ℚ_[ℓ])^d := by
  let B := G.baseChange (Sp.map v)
  let b := G.cart (Sp.map v)
  obtain ⟨j,m,t,g,e,_,ht,g1,g2,E⟩ := Mu.arith_power_lift c.alg σ hs s
    (c.alg.act_hom _ w) (c.alg.act _ w).over hc b.alg
  refine ⟨⟨j,e⟩,?_⟩
  have := iso ht j
  have tw := congrArg Scheme.pt.hom (fixes_arith j t ht)
  have ge : (m.act _ tw).hom = g := m.pb.hom_ext ((m.act_hom _ tw).trans g1.symm)
    ((m.act _ tw).over.trans g2.symm)
  have hd' : SmoothOfRelativeDimension d B.alg.π := MorphismProperty.of_isPullback b.alg.pb hd
  let L : G.pt (Sp.pt v) ≃ B.alg.ratPt := (onPoints b).symm.toEquiv.trans (B.rawEquiv _)
  rw [Nat.card_congr L, ← (smooth_act ht tw (nonzero hl v) hd' m).trace]
  simp_rw [ge,E]
  rfl

include a

private lemma comparison {d : ℕ} (hd : SmoothOfRelativeDimension d G.alg.π) :
    Function.Bijective κ ∧
    ∀ n : ℕ, LinearMap.det (1 - Tate.map ℓ (geo c ht) ^ n) = alternating ℓ s n := by
  have := iso hs i
  refine compare _ _ _ _ ?_ (square c a hl hs w ht)
  intro n hn
  cases nonempty_fintype k
  obtain ⟨p,_,m,hp,_⟩ := FiniteField.card' k
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero n := ⟨hn.ne'⟩
  let v := algebraMap k (FiniteField.Extension k p n)
  have hc := FiniteField.natCard_extension k p n
  obtain ⟨⟨j,e⟩,E⟩ := power c hl hs w hd v n hc
  obtain ⟨b,hb,fix⟩ := fixed c ht e n hc
  have := G.alg.finite_pt (Sp.pt v)
  refine ⟨_,_,Finite.of_equiv _ (G.rawEquiv _).symm,b,hb,fix,?_⟩
  rw [E,norm_div,norm_pow,Padic.norm_natCast_eq_one_iff.mpr (coprime_card (nonzero hl v)).symm,
    one_pow,div_one]

omit hs
open Polynomial

public theorem polynomial :
    letI := Tate.finiteV _ _ (finite_torsion a (Sp.pt i) hl)
    Function.Bijective κ ∧ ByCounts G (poly G) ∧
    (poly G).map (algebraMap ℚ ℚ_[ℓ]) = (Tate.map ℓ (G.map τ (fixes_geo i τ ht))).charpoly := by
  obtain ⟨σ,hs⟩ := exists_arith i
  have := iso hs i
  have w : Sp.map σ ≫ Sp.map i = Sp.map i :=
    congrArg Scheme.pt.hom (fixes_arith i σ hs)
  let t := (c.alg.act _ w).hom
  have := Tate.finiteV _ _ (finite_torsion a (Sp.pt i) hl)
  have := Tate.finiteV _ _ (finite_torsion (a.of_cart c) (Sp.pt (.id Ω)) (nonzero hl i))
  have := (a.of_cart c).smooth
  have := (Finiteness.smooth H.alg.π (nonzero hl i)).finiteQ
  obtain ⟨d,hd⟩ := exists_dim a
  have sm := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨a.smooth,hd⟩
  obtain ⟨bij,tr⟩ := comparison c a hl hs w ht sm
  refine ⟨bij, ?_⟩
  rw [← charpoly_map_congr (onPoints c).toAddMonoidHom
    (Tate.map_bijective ℓ (onPoints c).bijective) (geo_pt c ht)]
  have eq := dual_transfer bij (square c a hl hs w ht)
  refine descend hd (Arith.Local.stdEmb ℓ) _ fun j =>
    ⟨(LinearMap.charpoly_monic _).map _,?_,?_,?_⟩
  · rw [eq,eval_zero_map,map_ne_zero_iff j j.injective,LinearMap.eval_charpoly,map_zero,zero_sub]
    have p : -(pullQ ℓ 1 t : Module.End _ _) * -(pullQ ℓ 1 (inv t) : Module.End _ _) = (1 : Module.End _ _) := by
      rw [Module.End.mul_eq_comp,LinearMap.neg_comp,LinearMap.comp_neg,neg_neg]
      apply LinearMap.ext
      intro x
      rw [LinearMap.comp_apply,← pull_comp,IsIso.hom_inv_id,pullQ,pullTower_id]
      simp
    exact left_ne_zero_of_mul (by rw [← map_mul,p,map_one]; exact one_ne_zero)
  · rw [eq]
    intro z hz
    simpa using (smooth_act hs w hl sm c.alg).weight 1 j (isRoot_of_mem_roots hz)
  · intro d hd K _ _ v n hc
    have sm' := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨a.smooth,hd⟩
    rw [← Spectral.det_one_sub,tr,(power c hl hs w sm' v n hc).2,map_div₀]
    simp

end
end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
