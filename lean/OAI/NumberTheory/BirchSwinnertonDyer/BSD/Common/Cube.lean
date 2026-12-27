module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NilCube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FunctionField
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BiPrimitive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Translate

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K]
namespace Sch
variable {X Y Z : Sch K}

namespace ClosedCondition
variable {P : X.PtPred} (h : ClosedCondition P)
include h

variable [AlgebraicGeometry.IsIntegral X.scheme.left]

lemma of_eta (he : P X.eta) {S : Type} [CommRing S] {f : K →+* S} (x : X.pt f) : P x := by
  obtain ⟨w,hw⟩ := (h.range_app _).mpr he
  have := sd_of_comp (h.locus.ofPt w) h.ι (by
    rw [ofPt_comp,hw]
    exact (prop_probe_iff (@IsSchemeTheoreticallyDominant) _).mp
      (IsSchemeTheoreticallyDominant.of_isDominant _))
  have := isIso_of_sd h.ι
  apply (h.range_app _).mp
  exact ⟨(inv h.ι).app f x, congrArg (fun u => u.app f x) (IsIso.inv_hom_id h.ι)⟩

/-- A closed condition on an integral variety follows from tests in
the infinitesimal neighborhood of one rational point. -/
lemma of_infinitesimal [LocallyOfFiniteType X.scheme.hom] (o : X.Const)
    (hinf : ∀ (S : Test K) (y : X.pt S.ι) (I : Ideal S), IsNilpotent I →
      X.map (Ideal.Quotient.mk I) rfl y = o.app ((Ideal.Quotient.mk I).comp S.ι) → P y)
    {T : Type} [CommRing T] {f : K →+* T} (x : X.pt f) : P x := by
  obtain ⟨c,hc⟩ := X.exists_affChart_contains o.value
  let e := c.lift hc
  have := e.domain_nontrivial
  have : IsNoetherianRing c.S := by
    let := c.a.toAlgebra
    have : Algebra.FiniteType K c.S := c.finiteType
    exact Algebra.FiniteType.isNoetherianRing K _
  obtain ⟨J,w⟩ := h c.pt
  let m := RingHom.ker e
  apply h.of_eta _ x
  suffices j : J ≤ ⨅ n : ℕ, m^n by
    rw [Ideal.iInf_pow_eq_bot_of_isDomain _ (RingHom.ker_ne_top e)] at j
    have p := (w (.id c.S)).mpr (j.trans bot_le)
    rw [map_id] at p
    rw [← c.map_toFF]
    exact h.map p _ _
  refine le_iInf fun n => ?_
  let a := Ideal.Quotient.mk (m^n)
  let I := m.map a
  suffices hy : P (X.map a rfl c.pt) by
    simpa [a,Ideal.mk_ker] using (w a).mp hy
  refine hinf (.of (a.comp c.a)) _ I ⟨n,?_⟩ ?_
  · exact (Ideal.map_pow ..).symm.trans (Ideal.map_quotient_self _)
  · let b := Ideal.Quotient.mk I
    let g := b.comp (a.comp c.a)
    have q : b.comp a = g.comp e := RingHom.ext fun r => by
      change b (a r) = b (a (c.a (e r)))
      rw [← sub_eq_zero,← map_sub,← map_sub]
      refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem a (show _ ∈ m from ?_))
      exact RingHom.mem_ker.mpr (by rw [map_sub,sub_eq_zero]; exact
        (DFunLike.congr_fun (c.lift_a hc) (e r)).symm)
    refine Eq.trans ?_ ((congrArg (X.map (f:=.id K) (g:=g) g rfl) (c.map_lift hc)).trans (o.naturality g rfl))
    rw [X.map_map,X.map_map]
    congr 1

end ClosedCondition

/-- The theorem of the cube, under the hypotheses providing
see-saw in the first variable. -/
theorem SeeSaw.cube
    [AlgebraicGeometry.IsIntegral (Y.prod Z).scheme.left]
    [LocallyOfFiniteType (Y.prod Z).scheme.hom]
    (hx : X.SeeSaw) (hy : Y.OnlyScalars)
    (p : (X.prod (Y.prod Z)).Pics)
    (a : X.Const) (b : Y.Const) (c : Z.Const)
    (ha : (a.left (Y.prod Z)).pullCls p = 0)
    (hb : (cross (𝟙 X) (b.left Z)).pullCls p = 0)
    (hc : (cross (𝟙 X) (c.right Y)).pullCls p = 0) : p = 0 := by
  have := hx.proper
  obtain ⟨H⟩ := SingleCover.nonempty X
  let o : (Y.prod Z).Const := ⟨fun f => (b.app f,c.app f),
    fun i e => Prod.ext (b.naturality i e) (c.naturality i e)⟩
  induction p using Pics.induction with
  | _ M =>
  refine (hx.trivial_iff ha).mpr (fun t => ClosedCondition.of_infinitesimal
    (X := Y.prod Z) (P := fun t => X.sliceCls t M.cl = 0) (hx.closed ha) o ?_ t)
  rintro S ⟨y,z⟩ I hI e
  let C := Const.ofPoint z
  let N := (M.bc S.ι).pull (cross (𝟙 (X.bc S.ι)) (C.right (Y.bc S.ι)))
  refine nilFamily H hx.scalars (hy.bc S.ι) hI (p := N.cl) ?_ (o := b.bc S.ι) ?_
    (Const.ofPoint y)
  · let q := Ideal.Quotient.mk I
    let f := q.comp S.ι
    have r : C.bc q = c.bc f := Const.ext (congrArg Prod.snd e)
    change ((M.bc f).pull (cross (𝟙 (X.bc f)) ((C.bc q).right (Y.bc f)))).cl = 0
    rw [r]
    exact (congrArg ((X.prod Y).bcCls f) hc).trans (map_zero _)
  · exact (congrArg (C.right (X.bc S.ι)).pullCls
      ((congrArg ((X.prod Z).bcCls S.ι) hb).trans (map_zero _))).trans (map_zero _)

end Sch

namespace GS

def originConst {R : Type} [CommRing R] (G : GS R) : G.space.Const :=
  ⟨fun f => (0 : G.pt f),fun i e => (G.map i e).map_zero⟩

open Var Rows

variable {G H : GS K}

lemma hPrimitive_of_normalized
    [AlgebraicGeometry.IsIntegral (G.space.prod H.space).scheme.left]
    [LocallyOfFiniteType (G.space.prod H.space).scheme.hom]
    (h : G.space.SeeSaw) (p : (G.space.prod H.space).Pics)
    (l : ∀ {X : Sch K} (c : H.Var X), pairCls (0 : G.Var X) c p = 0)
    (r : ∀ {X : Sch K} (a : G.Var X), pairCls a (0 : H.Var X) p = 0) :
    G.HPrimitive H p := by
  apply HPrimitive.of_rows
  rw [← sub_eq_zero]
  apply h.cube h.scalars _ G.originConst G.originConst H.originConst
  · rw [show G.originConst.left _ = lift 0 (Var.fst G H.space) (Var.snd _ H) from rfl]
    simp [l]
  · rw [show Sch.cross (𝟙 _) (G.originConst.left _) =
      lift (Var.fst G H.space) 0 (Var.snd _ H) from rfl]
    simp [l]
  · rw [show Sch.cross (𝟙 _) (H.originConst.right _) =
      lift (Var.fst G G.space) (Var.snd _ G) (0 : H.Var _) from rfl]
    simp [r]

end GS
namespace AV

open GS Var

variable (A B : AV K)

lemma hPrimitive_of_normalized_saw
    (h : A.space.SeeSaw) (p : (A.space.prod B.space).Pics)
    (l : ∀ {X : Sch K} (c : B.Var X), pairCls (0 : A.Var X) c p = 0)
    (r : ∀ {X : Sch K} (a : A.Var X), pairCls a (0 : B.Var X) p = 0) :
    A.HPrimitive B.toGS p := by
  have : AlgebraicGeometry.IsIntegral (A.space.prod B.space).scheme.left :=
    (GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (A.prod B).scheme.hom : AlgebraicGeometry.IsIntegral (A.prod B).scheme.left)
  have : LocallyOfFiniteType (A.space.prod B.space).scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType (A.prod B).scheme.hom)
  exact hPrimitive_of_normalized h p l r

lemma cubical_saw (h : A.space.SeeSaw) (p : A.space.Pics) : A.Cubical p :=
  A.hPrimitive_of_normalized_saw A h _
    (fun c => by rw [pair_cross_symm,pair_cross_zero])
    (fun a => pair_cross_zero _ a)

end AV

/-! ## Axes and slices -/

variable {R S : Type} [CommRing R] [CommRing S]

namespace GS
variable {G H : GS R} {p : (G.space.prod H.space).Pics}
open Var

def LeftZero (G H : GS R) (p : (G.space.prod H.space).Pics) : Prop :=
  (G.originConst.left H.space).pullCls p = 0

def RightZero (G H : GS R) (p : (G.space.prod H.space).Pics) : Prop :=
  (H.originConst.right G.space).pullCls p = 0

lemma LeftZero.pair {X : Sch R} (h : G.LeftZero H p) (b : H.Var X) :
    pairCls (0 : G.Var X) b p = 0 :=
  (Sch.pullCls_pullCls b.mor (G.originConst.left _) p).symm.trans
    ((congrArg b.mor.pullCls h).trans (map_zero _))

lemma RightZero.pair {X : Sch R} (h : G.RightZero H p) (a : G.Var X) :
    pairCls a (0 : H.Var X) p = 0 :=
  (Sch.pullCls_pullCls a.mor (H.originConst.right _) p).symm.trans
    ((congrArg a.mor.pullCls h).trans (map_zero _))

lemma HPrimitive.leftZero (h : G.HPrimitive H p) : G.LeftZero H p :=
  h.zero_pull (gen H)

/-- Slice at a point over the base. -/
def atCls (G H : GS R) (y : H.pts R) := pairCls (gen G) (const y)

lemma rightZero_iff : G.RightZero H p ↔ G.atCls H 0 p = 0 := by
  rw [atCls,map_zero]
  rfl

lemma bc_atCls (y : H.pts R) (f : R →+* S) :
    G.space.bcCls f (G.atCls H y p) =
      (G.bc f).atCls (H.bc f) (H.map f rfl y) ((G.space.prod H.space).bcCls f p) := by
  rw [atCls,bcCls_pair,bc_const]
  rfl

lemma slice_atCls {f : R →+* S} (y : H.pt f) :
    G.space.sliceCls (Y := H.space) y p =
      (G.bc f).atCls (H.bc f) y ((G.space.prod H.space).bcCls f p) := by
  rfl

lemma HPrimitive.atCls (h : G.HPrimitive H p) (y : H.pts R) :
    G.Primitive (G.atCls H y p) := h.primitive _

def BiPrimitive.eval (h : G.BiPrimitive H p) : H.pts R →+ G.space.Pics :=
  AddMonoidHom.mk' (fun y => G.atCls H y p)
    (fun _ _ => by simp only [atCls,map_add,h.right_add])

lemma BiPrimitive.rightZero (h : G.BiPrimitive H p) : G.RightZero H p :=
  rightZero_iff.mpr (map_zero h.eval)

end GS

open GS Var

lemma AV.biPrimitive_of_axes_saw (A B : AV K) (ha : A.space.SeeSaw) (hb : B.space.SeeSaw)
    {p : (A.space.prod B.space).Pics}
    (l : A.LeftZero B.toGS p) (r : A.RightZero B.toGS p) :
    A.BiPrimitive B.toGS p :=
  ⟨A.hPrimitive_of_normalized_saw B ha _ l.pair r.pair,
   B.hPrimitive_of_normalized_saw A hb _
    (fun a => (pairCls_swap ..).trans (r.pair a))
    (fun b => (pairCls_swap ..).trans (l.pair b))⟩

namespace GS
variable [IsLocalRing R] {G : GS R} {X : Sch R} {p : G.space.Pics}

lemma const_pullCls (y : G.pts R) :
    (const (X := X) y).pullCls p = 0 := by
  induction p using Sch.Pics.induction with
  | _ M =>
  let u : X ⟶ Sch.spec (.id R) := ⟨fun f _ => ⟨f,rfl⟩,fun _ h _ => Subtype.ext h.symm⟩
  exact ((M.trivializeOfPt y Classical.ofNonempty).pull u).cl

lemma zero_pullCls_local :
    (0 : G.Var X).pullCls p = 0 := by simpa using const_pullCls (X := X) (p := p) 0

lemma at_cross_local (y : G.pts R) :
    G.atCls G y (G.crossCls p) = (G.translate y).pullCls p - p := by
  rw [atCls,pair_cross,gen_pullCls,const_pullCls,zero_pullCls_local,sub_zero,add_zero]
  rfl

lemma Cubical.translate_add_neg (h : G.Cubical p) (y : G.pts R) :
    (G.translate y).pullCls p + (G.translate (-y)).pullCls p = p+p := by
  have e : G.atCls G (-y) (G.crossCls p) = -G.atCls G y (G.crossCls p) :=
    map_neg h.biPrimitive.eval y
  rw [at_cross_local,at_cross_local] at e
  linear_combination (norm := abel) e

lemma Cubical.diagonal_cross (h : G.Cubical p) :
    pairCls (gen G) (gen G) (G.crossCls p) =
      p + (-𝟙 G).space.pullCls p := by
  rw [h.diagonal,gen_pullCls,zero_pullCls_local,smul_zero,sub_zero]
  rfl

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
