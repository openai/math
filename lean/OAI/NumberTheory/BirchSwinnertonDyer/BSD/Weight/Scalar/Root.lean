module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.CartierLine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

/-!
# Smooth models and maps to finite targets

With connected (including nonempty) generic fiber, the smooth model over a ring approximable
by DVRs is integral and normal. Maps over a fixed base to targets finite
over it extend across dense open immersions and from the generic fiber to the model.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common Sch

set_option backward.isDefEq.respectTransparency false

namespace BSD.Weight.Scalar

variable {R : Type} [CommRing R] {X Y Z : Sch R}
variable [IsDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]

omit [IsDomain R] [IsFractionRing R K] in
public lemma genericIntegral [Smooth X.scheme.hom]
    (h : ConnectedSpace (X.bc (algebraMap R K)).scheme.left) :
    AlgebraicGeometry.IsIntegral (X.bc (algebraMap R K)).scheme.left := by
  have := MorphismProperty.of_isPullback (X.isPullback_bc (algebraMap R K))
    (P := @Smooth) inferInstance
  exact SmoothIntegral.integral (X.bc (algebraMap R K)).scheme.hom

section

variable (K X)

private lemma schDom [Flat X.scheme.hom] :
    IsSchemeTheoreticallyDominant (X.bcProj (algebraMap R K)) ∧
    QuasiCompact (X.bcProj (algebraMap R K)) := by
  have : IsDominant (spMap (algebraMap R K)) := by
    constructor
    change DenseRange (PrimeSpectrum.comap (algebraMap R K))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)]
    exact bot_le
  have := IsSchemeTheoreticallyDominant.of_isDominant (spMap (algebraMap R K))
  exact ⟨.of_isPullback (X.isPullback_bc _).flip,
    MorphismProperty.of_isPullback (X.isPullback_bc _).flip (P := @QuasiCompact) inferInstance⟩

public lemma dom_bcProj [Flat X.scheme.hom] :
    IsDominant (X.bcProj (algebraMap R K)) := by
  obtain ⟨_,_⟩ := schDom X K
  infer_instance

public lemma integral_model [Smooth X.scheme.hom]
    (h : ConnectedSpace (X.bc (algebraMap R K)).scheme.left) :
    AlgebraicGeometry.IsIntegral X.scheme.left := by
  let k := algebraMap R K
  have := genericIntegral h
  obtain ⟨_,_⟩ := schDom X K
  let f := X.bcProj k
  have : IrreducibleSpace X.scheme.left := by
    rw [irreducibleSpace_def,Set.top_eq_univ, ← f.denseRange.closure_range, ← Set.image_univ]
    have h' := (irreducibleSpace_def (X.bc k).scheme.left).mp inferInstance
    exact (h'.image _ f.continuous.continuousOn).closure
  have := IsSchemeTheoreticallyDominant.isReduced f
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- Use a lift of the generic point to the generic fiber, still on the
same field. Its image over the function field of the generic fiber is the
canonical generic point there. -/
public lemma eta_bridge [Flat X.scheme.hom] [AlgebraicGeometry.IsIntegral X.scheme.left]
    [AlgebraicGeometry.IsIntegral (X.bc (algebraMap R K)).scheme.left] :
    let k := algebraMap R K
    let W := X.bc k
    ∃ (a : K →+* X.ff) (ha : a.comp k = algebraMap R X.ff)
      (x : W.pt a), X.map (.id _) ha x = X.eta ∧
      ∃ (b : X.ff →+* W.ff) (hb : b.comp a = algebraMap K W.ff),
        W.map b hb x = W.eta := by
  intro k W
  have g : X.Generic (f := (algebraMap K W.ff).comp k) W.eta := by
    intro p
    rw [← probe_bc k _ W.eta, Scheme.Hom.comp_apply,W.generic_eta p]
    exact (dominant_iff_generic _).mp (dom_bcProj X K)
  obtain ⟨b,h,e⟩ := g.exists_map_eta
  have hinj : Function.Injective (algebraMap R X.ff) := by
    apply Function.Injective.of_comp (f := b)
    change Function.Injective (b.comp _)
    rw [h]
    exact (algebraMap K W.ff).injective.comp (IsFractionRing.injective R K)
  let a : K →+* X.ff := IsFractionRing.lift hinj
  have ha : a.comp k = algebraMap R X.ff := RingHom.ext (IsFractionRing.lift_algebraMap hinj)
  have hb : b.comp a = algebraMap K W.ff := IsLocalization.ringHom_ext (nonZeroDivisors R) (by
    change b.comp (a.comp k) = _
    rw [ha,h])
  refine ⟨a,ha,X.map (.id _) ha.symm X.eta, ?_, b,hb,?_⟩
  · exact (X.map_map (.id _) ha.symm (.id _) ha X.eta).trans (X.map_id _)
  · exact (X.map_map (.id _) ha.symm b (right_whisker k hb) X.eta).trans e

end

section

omit [IsDomain R]

private lemma finite_lift [IsIntegrallyClosed R] (X : Sch R) [IsFinite X.scheme.hom] (x : X.pts K) :
    ∃ y : X.pts R, X.map (algebraMap R K) rfl y = x := by
  have : X.Aff := ⟨isAffine_of_isAffineHom X.scheme.hom⟩
  have : Module.Finite R X.Func := RingHom.finite_algebraMap.mp
    ((IsFinite.SpecMap_iff _).mp ((X.prop_func @IsFinite).mp inferInstance))
  let := (X.eval x).toAlgebra
  have : IsScalarTower R X.Func K := .of_algebraMap_eq' (eval_over x).symm
  let f : X.Func →ₐ[R] R := IsIntegralClosure.lift R R K
  have hf : (algebraMap R K).comp f.toRingHom = X.eval x :=
    RingHom.ext (IsIntegralClosure.algebraMap_lift R R K)
  refine ⟨X.map f.toRingHom f.comp_algebraMap X.gpt,?_⟩
  rw [map_map]
  exact (X.map_congr hf X.gpt).trans (map_eval_gpt x)

private lemma relative {A B : Type} [CommRing A] [IsIntegrallyClosed A]
    [Field B] [Algebra A B] [IsFractionRing A B]
    (v : Y ⟶ Z) [IsFinite v.scheme.left] {a : R →+* A} {b : R →+* B}
    (h : (algebraMap A B).comp a = b) (z : Z.pt a) (y : Y.pt b)
    (e : v.app b y = Z.map _ h z) :
    ∃ t, v.app a t = z ∧ Y.map _ h t = y := by
  subst b
  let V := v.bc a
  let P : trivial A ⟶ Z.bc a :=
    ⟨fun i _ => Z.map i rfl z, fun i hi _ => by subst_vars; exact (map_map ..).symm⟩
  have : IsFinite (fiberSnd V P).scheme.left := MorphismProperty.of_isPullback
    (fiberSquare V P).scheme (P := @IsFinite) (prop_bc @IsFinite v inferInstance a)
  have : IsFinite (trivial A).scheme.hom :=
    (prop_model_iff @IsFinite _ (trivialModel A)).mpr (inferInstanceAs (IsFinite (𝟙 _)))
  have : IsFinite (fiberProd V P).scheme.hom := by
    rw [← Over.w (fiberSnd V P).scheme]; infer_instance
  obtain ⟨t,ht⟩ := finite_lift (fiberProd V P) (K := B) ⟨⟨y,()⟩,e⟩
  exact ⟨_,t.property.trans (Z.map_id _), congrArg ((fiberFst V P).app _) ht⟩

variable [AlgebraicGeometry.IsIntegral X.scheme.left]

private lemma finite_eta (normal : ∀ p, IsIntegrallyClosed (X.stalk p))
    (u : X ⟶ Z) (v : Y ⟶ Z) [IsFinite v.scheme.left]
    (y : Y.pts X.ff) (h : v.app _ y = u.app _ X.eta) :
    ∃ f : X ⟶ Y, f ≫ v = u ∧ f.app _ X.eta = y := by
  apply ExtendsAt.exists_hom
  intro p
  obtain ⟨z,hz,e⟩ := relative v (A := X.stalk p) (X.stalkFF p).comp_algebraMap
    (u.app _ (X.localPt p)) y (by
      rw [← u.naturality,h]
      exact congrArg _ (X.map_stalkFF p).symm)
  exact ⟨z,e,hz⟩

variable {U : Sch R} [AlgebraicGeometry.IsIntegral U.scheme.left]
variable (j : U ⟶ X) [IsOpenImmersion j.scheme.left]

private lemma open_bridge :
    ∃ (x : U.pts X.ff), j.onPts _ x = X.eta ∧
      ∃ (i : X.ff →ₐ[R] U.ff), U.mapPts i x = U.eta := by
  have : IsDominant j.scheme.left :=
    (dominant_iff_generic _).mpr (genericPoint_eq_of_isOpenImmersion _)
  let e := AlgEquiv.ofBijective _ j.ffMap_bijective_of_open
  let a := e.symm.toAlgHom
  have c : a.comp j.ffMap = AlgHom.id _ _ := AlgHom.ext (fun _ => e.symm_apply_apply _)
  have d : j.ffMap.comp a = AlgHom.id _ _ := AlgHom.ext (fun _ => e.apply_symm_apply _)
  refine ⟨U.mapPts a U.eta, ?_, j.ffMap, ?_⟩
  · rw [j.onPts_mapPts, ← j.map_ffMap,mapPts_mapPts,c,mapPts_id]
  · rw [mapPts_mapPts,d,mapPts_id]

public lemma finite_open (normal : ∀ p, IsIntegrallyClosed (X.stalk p))
    (u : X ⟶ Z) (v : Y ⟶ Z) [IsFinite v.scheme.left]
    (w : U ⟶ Y) (h : w ≫ v = j ≫ u) :
    ∃ f : X ⟶ Y, f ≫ v = u ∧ j ≫ f = w := by
  obtain ⟨x,hx,i,e⟩ := open_bridge j
  obtain ⟨f,hf,g⟩ := finite_eta normal u v (w.onPts _ x)
    (by rw [← hx]; exact congr(($h).onPts _ x))
  refine ⟨f,hf,hom_ext_eta_rel v (by rw [h,Category.assoc,hf]) ?_⟩
  rw [← e,(j ≫ f).onPts_mapPts,w.onPts_mapPts]
  rw [← g, ← hx]; rfl

public lemma ext_open (v : Y ⟶ Z) [IsSeparated v.scheme.left] {f g : X ⟶ Y}
    (e : f ≫ v = g ≫ v) (h : j ≫ f = j ≫ g) : f = g := by
  obtain ⟨x,hx,-⟩ := open_bridge j
  apply hom_ext_eta_rel v e
  rw [← hx]
  exact congr(($h).onPts _ x)

end

public lemma DVRApprox.normal (hR : DVRApprox R) (X : Sch R) [Smooth X.scheme.hom]
    (p : X.scheme.left) : IsIntegrallyClosed (X.stalk p) := by
  obtain ⟨_,_,-⟩ := hR.stalk X p
  infer_instance

section

variable [Smooth X.scheme.hom]

public lemma finite_generic (hR : DVRApprox R)
    (conn : ConnectedSpace (X.bc (algebraMap R K)).scheme.left)
    (u : X ⟶ Z) (v : Y ⟶ Z) [IsFinite v.scheme.left]
    (w : X.bc (algebraMap R K) ⟶ Y.bc (algebraMap R K))
    (h : w ≫ v.bc _ = u.bc _) :
    ∃ f : X ⟶ Y, f ≫ v = u ∧ f.bc _ = w := by
  let k := algebraMap R K
  have := integral_model X K conn
  have := genericIntegral conn
  obtain ⟨a,ha,x,hx,b,hb,e⟩ := eta_bridge X K
  have p : v.app _ (Y.map (.id _) ha (w.app a x)) = u.app _ X.eta := by
    rw [← hx,v.naturality,u.naturality]
    exact congrArg _ congr(($h).app a x)
  obtain ⟨f,hf,q⟩ := finite_eta (hR.normal X) u v _ p
  have := prop_bc @IsSeparated v inferInstance k
  have s : f.bc k ≫ v.bc k = w ≫ v.bc k := by
    rw [h, ← hf]
    rfl
  have g : (f.bc k).app a x = w.app a x := by
    rw [← hx,f.naturality] at q
    have q := congrArg (Y.map (.id _) ha.symm) q
    rw [map_map,map_map] at q
    exact (Y.map_id _).symm.trans (q.trans (Y.map_id _))
  refine ⟨f,hf,hom_ext_eta_rel (v.bc k) s ?_⟩
  change (f.bc k).app _ _ = w.app _ _
  rw [← e,(f.bc k).naturality,w.naturality,g]

public lemma ext_generic (conn : ConnectedSpace (X.bc (algebraMap R K)).scheme.left)
    (v : Y ⟶ Z) [IsSeparated v.scheme.left] {f g : X ⟶ Y}
    (e : f ≫ v = g ≫ v) (h : f.bc (algebraMap R K) = g.bc (algebraMap R K)) : f = g := by
  have := integral_model X K conn
  have := genericIntegral conn
  obtain ⟨a,ha,x,hx,-⟩ := eta_bridge X K
  apply hom_ext_eta_rel v e
  change f.app _ X.eta = g.app _ X.eta
  rw [← hx,f.naturality,g.naturality]
  exact congrArg _ congr(($h).app a x)

public lemma finite_iso (hR : DVRApprox R) [Smooth Y.scheme.hom]
    (conn : ConnectedSpace (X.bc (algebraMap R K)).scheme.left)
    (conn' : ConnectedSpace (Y.bc (algebraMap R K)).scheme.left)
    (u : X ⟶ Z) (v : Y ⟶ Z) [IsFinite u.scheme.left] [IsFinite v.scheme.left]
    (w : X.bc (algebraMap R K) ≅ Y.bc (algebraMap R K))
    (h : w.hom ≫ v.bc _ = u.bc _) :
    ∃ e : X ≅ Y, e.hom ≫ v = u ∧ e.hom.bc _ = w.hom := by
  obtain ⟨f,hf,e⟩ := finite_generic hR conn u v w.hom h
  obtain ⟨g,hg,e'⟩ := finite_generic hR conn' v u w.inv (by rw [← h,w.inv_hom_id_assoc])
  refine ⟨⟨f,g,?_,?_⟩,hf,e⟩
  · apply ext_generic conn u (by rw [Category.assoc,hg,hf,Category.id_comp])
    change f.bc _ ≫ g.bc _ = 𝟙 (X.bc (algebraMap R K))
    rw [e,e',w.hom_inv_id]
  · apply ext_generic conn' v (by rw [Category.assoc,hf,hg,Category.id_comp])
    change g.bc _ ≫ f.bc _ = 𝟙 (Y.bc (algebraMap R K))
    rw [e,e',w.inv_hom_id]

end

end BSD.Weight.Scalar
/-!
# Extending roots of line bundles

A smooth model as above, with algebraically closed fraction field.
For n > 0 and a line on the model, every nth root on the generic fiber extends.

The divisor of the rational frame induced by one downstairs is locally
divisible by n. The key calculation is that the line of the root over
a local ring with denominators admits a generator whose power comes
from a generator without denominators.
-/

open AlgebraicGeometry CategoryTheory Filter Topology
open BSD.Common Sch

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace BSD.Weight.Scalar

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X : Sch R} {n : ℕ} {L : LineBundle X}

@[expose] public section

/-- An nth root of a line bundle. -/
structure Radical (n : ℕ) (L : LineBundle X) where
  line : LineBundle X
  power : (line^n).Iso L

namespace Radical

def bc (N : Radical n L) (a : R →+* S) : Radical n (L.bc a) :=
  ⟨N.line.bc a,N.power.bc a⟩

variable {f : R →+* S} {g : R →+* T}

def on (N : Radical n L) (x : X.pt f) (v : (N.line.fiber x).Frame) :
    (L.fiber x).Frame := (v.pow n).map (N.power.app x)

lemma on_smul (N : Radical n L) (x : X.pt f) (v : (N.line.fiber x).Frame) (r : Sˣ) :
    N.on x (r • v) = r^n • N.on x v := by
  simp [on]

lemma on_map (N : Radical n L) {x : X.pt f} {y : X.pt g}
    (i : S →+* T) (h : i.comp f = g) (e : X.map i h x = y)
    (v : (N.line.fiber x).Frame) :
    N.on y ((N.line.map i h e).frame v) = (L.map i h e).frame (N.on x v) := by
  rw [on, ← LineMod.Trans.frame_pow]
  exact LineMod.Frame.ext (N.power.naturality i h e _).symm

structure Iso (N M : Radical n L) where
  iso : N.line.Iso M.line
  square : (iso.pow n).trans M.power = N.power

lemma Iso.comm {N M : Radical n L} (e : Iso N M) (x : X.pt f)
    (v : (N.line.fiber x).Frame) :
    M.on x (v.map (e.iso.app x)) = N.on x v := by
  rw [on, on, ← e.square, LineBundle.Iso.trans_app, LineBundle.Iso.pow_app,
    LineMod.Frame.map_trans, LineMod.Frame.map_powCongr]

end Radical
end

section Div

variable [AlgebraicGeometry.IsIntegral X.scheme.left]

private lemma eqPow (p : X.scheme.left) (f : X.ffˣ) (n : ℕ) :
    eqn p (f^n) = n • eqn p f := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ, eqn_mul, h, succ_nsmul]

private lemma eq_inj (hn : 0 < n) (normal : ∀ p, IsIntegrallyClosed (X.stalk p))
    (p : X.scheme.left) {x y : Equation p} (e : n • x = n • y) : x = y := by
  obtain ⟨f,hf⟩ := eqn_surjective p (x-y)
  have h : eqn p (f^n) = 0 := by rw [eqPow,hf,smul_sub,e,sub_self]
  obtain ⟨hx,hy⟩ := (eqn_zero_iff_regular _).mp h
  rw [← inv_pow] at hy
  have aux (z : X.ff) (hz : RegularFnAt (z^n) p) : RegularFnAt z p :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := X.stalk p) hn
      (IsIntegrallyClosed.isIntegral_iff.mpr hz)
  exact sub_eq_zero.mp (hf.symm.trans ((eqn_zero_iff_regular _).mpr ⟨aux _ hx,aux _ hy⟩))

private lemma divide {D : X.Cartier} (hn : 0 < n)
    (normal : ∀ p, IsIntegrallyClosed (X.stalk p))
    (h : ∀ p, ∃ z : Equation p, n • z = D p) : ∃ E, n • E = D := by
  choose z hz using h
  refine ⟨.mk z ?_, Cartier.ext hz⟩
  intro p
  obtain ⟨f,hf⟩ := eqn_surjective p (z p)
  refine ⟨f, ?_⟩
  have nh := ((Cartier.principal (f^n)).isOpen_eq D).eventually_mem (x := p)
    (show eqn p (f^n) = D p by rw [eqPow,hf,hz])
  filter_upwards [nh] with q hq
  apply eq_inj hn normal
  rw [← eqPow,hz]
  exact hq

private lemma root (hn : 0 < n) (normal : ∀ p, IsIntegrallyClosed (X.stalk p))
    (s : L.RFrame) (h : ∀ p, ∃ z : Equation p, n • z = L.div s p) :
    ∃ N : Radical n L, ∃ t : N.line.RFrame, N.on X.eta t = s := by
  obtain ⟨E,e⟩ := divide hn normal h
  obtain ⟨M,t,rfl⟩ := E.exists_div
  rw [← LineBundle.div_pow,LineBundle.div_eq_iff] at e
  obtain ⟨a,ha⟩ := e
  exact ⟨⟨M,a⟩,t,LineMod.Frame.ext ha⟩

private lemma compare (hn : 0 < n) (normal : ∀ p, IsIntegrallyClosed (X.stalk p))
    {N M : Radical n L} (s : N.line.RFrame) (t : M.line.RFrame)
    (h : N.on X.eta s = M.on X.eta t) : Nonempty (N.Iso M) := by
  unfold Radical.on at h
  have e : n • N.line.div s = n • M.line.div t := by
    rw [← LineBundle.div_pow, ← LineBundle.div_pow,
      ← N.power.div_map, ← M.power.div_map, h]
  have d : N.line.div s = M.line.div t := Cartier.ext fun p =>
    eq_inj hn normal p (congrArg (fun D : X.Cartier => D p) e)
  obtain ⟨a,ha⟩ := LineBundle.div_eq_iff.mp d
  have eq : s.map (a.app X.eta) = t := LineMod.Frame.ext ha
  rw [← eq, ← LineMod.Frame.map_powCongr] at h
  exact ⟨a,LineBundle.Iso.ext_one_eta (s.pow n) (congrArg LineMod.Frame.val h.symm)⟩

end Div

-- variant of root, rational point along id
private lemma rootAt [AlgebraicGeometry.IsIntegral X.scheme.left]
    (hn : 0 < n) (normal : ∀ p, IsIntegrallyClosed (X.stalk p))
    {a : R →+* X.ff} (ha : a = algebraMap R X.ff) {x : X.pt a}
    (hx : X.map (.id _) ha x = X.eta)
    (s : (L.fiber x).Frame)
    (h : ∀ (p : X.scheme.left)
          (hi : (X.stalkFF p).toRingHom.comp (algebraMap R (X.stalk p)) = a)
          (e : X.map _ hi (X.localPt p) = x),
        ∃ v c, s = (c : X.ffˣ)^n • (L.map _ hi e).frame v) :
    ∃ N : Radical n L, ∃ t : (N.line.fiber x).Frame, N.on x t = s := by
  subst a
  rw [X.map_id] at hx
  subst x
  apply root hn normal
  intro p
  obtain ⟨v,c,g⟩ := h p (X.stalkFF p).comp_algebraMap (X.map_stalkFF p)
  refine ⟨eqn p c, ?_⟩
  rw [LineBundle.div_apply s v, ← eqPow]
  exact congrArg _ ((LineMod.Frame.eq_ratio_iff ..).mpr g.symm)

variable {K : Type} [Field K] [IsAlgClosed K] [IsLocalRing S]

-- Calculation after inverting scalars. T admits frames and every unit is
-- from S up to constant. This allows a choice of frame whose power descends.
private lemma frame [IsDomain T] [IsGCDMonoid T] {k : R →+* K}
    (hn : 0 < n) (N : Radical n (L.bc k))
    {f : R →+* S} {y : X.pt f} {a : K →+* T} {x : (X.bc k).pt a}
    (i : S →+* T) (hi : i.comp f = a.comp k) (e : X.map _ hi y = x)
    (h : ∀ u : Tˣ, ∃ k : Kˣ, ∃ s : Sˣ, (u : T) * a k = i s) :
    ∃ w v, N.on x w = (L.map i hi e).frame v := by
  let v : (L.fiber y).Frame := Classical.ofNonempty
  obtain ⟨t⟩ := Module.Invertible.free_iff_linearEquiv.mp
    (inferInstance : Module.Free T (N.line.fiber x))
  let w := LineMod.Frame.ofEquiv t.symm
  let u := (N.on x w).ratio ((L.map i hi e).frame v)
  obtain ⟨z,c,g⟩ := h u
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (z : K) hn
  have dn : d ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hd
    exact z.ne_zero hd.symm
  let r := ((isUnit_iff_ne_zero.mpr dn).map a).unit
  have eq : r^n * u = Units.map i.toMonoidHom c := Units.ext (by
    change (a d)^n * _ = i c
    rw [← map_pow, hd, mul_comm,g])
  refine ⟨r • w,c • v,?_⟩
  rw [N.on_smul, LineMod.Trans.frame_smul, ← eq, mul_smul]
  exact congrArg _ (LineMod.Frame.ratio_smul ..).symm

variable [IsDomain R] [Algebra R K] [IsFractionRing R K]

private lemma localFrame [Algebra R S] {F : Type} [Field F]
    (hp : Primitive R S) (hg : IsGCDMonoid S)
    (hn : 0 < n) (N : Radical n (L.bc (algebraMap R K)))
    {y : X.pts S} {a : K →+* F} {x : (X.bc (algebraMap R K)).pt a}
    (i : S →+* F) (inj : Function.Injective i)
    (hi : i.comp (algebraMap R S) = a.comp (algebraMap R K))
    (e : X.map _ hi y = x) (v : (N.line.fiber x).Frame) :
    ∃ w c, N.on x v = (c : Fˣ)^n • (L.map i hi e).frame w := by
  let k := algebraMap R K
  obtain ⟨A,_,_,_,b,j,d,hj,hd,eq,h⟩ := hp.square hg a i inj hi
  let z : (X.bc k).pt b := X.map j hj y
  obtain ⟨w,t,p⟩ := frame hn N j hj (x := z) (y := y) rfl h
  subst i
  have dz : (X.bc k).map d hd z = x := (X.map_map _ hj d (right_whisker k hd) y).trans e
  let r := v.ratio ((N.line.map d hd dz).frame w)
  have eq : r • (N.line.map d hd dz).frame w = v := LineMod.Frame.ratio_smul ..
  refine ⟨t,r,?_⟩
  rw [← eq,N.on_smul,N.on_map,p]
  exact congrArg _ (LineMod.Frame.ext (L.map_map _ hj rfl d (right_whisker k hd) dz _))

/-- Extension of a root on the generic fiber. -/
public theorem Radical.extend [Smooth X.scheme.hom] (hR : DVRApprox R)
    (conn : ConnectedSpace (X.bc (algebraMap R K)).scheme.left)
    (hn : 0 < n) (N : Radical n (L.bc (algebraMap R K))) :
    ∃ M : Radical n L, Nonempty ((M.bc (algebraMap R K)).Iso N) := by
  let k := algebraMap R K
  have := integral_model X K conn
  have := genericIntegral conn
  obtain ⟨a,ha,x,hx,b,hb,e⟩ := eta_bridge X K
  let v : (N.line.fiber x).Frame := Classical.ofNonempty
  obtain ⟨M,w,p⟩ := rootAt hn (hR.normal X) ha hx (L := L) (N.on x v) (by
    intro p i hi
    obtain ⟨-,hg,hp⟩ := hR.stalk X p
    exact localFrame hp hg hn N _ (IsFractionRing.injective (X.stalk p) X.ff) i hi v)
  have := MorphismProperty.of_isPullback (X.isPullback_bc k) (P := @Smooth) inferInstance
  refine ⟨M,compare hn (fun y => (SmoothIntegral.normal_stalk (X.bc k).scheme.hom y).2)
    (((M.bc k).line.map b hb e).frame w) ((N.line.map b hb e).frame v) ?_⟩
  rw [on_map,on_map]
  exact congrArg _ p

end BSD.Weight.Scalar

end
end OAI.NumberTheory.BirchSwinnertonDyer
