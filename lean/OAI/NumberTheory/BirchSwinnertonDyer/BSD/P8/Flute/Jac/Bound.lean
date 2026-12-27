module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac.Divisor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac.Profile
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac.AC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualExistsImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac

open Common CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Sch.proper_curve Sch.integral_curve Sch.smooth_dim_curve

open Sch

namespace Image

variable {K : Type} [Field K]

section
variable {X Y Z : Sch K}

def rev : (X.prod Y).Pics →+ (Y.prod X).Pics :=
  (prodLift (prodSnd Y X) (prodFst Y X)).pullCls

def move (u : Y ⟶ Z) : (X.prod Z).Pics →+ (X.prod Y).Pics :=
  (cross (𝟙 X) u).pullCls

variable {S : Type} [CommRing S] {a : K →+* S}

def alongX (x : X.pt a) : (X.prod Y).Pics →+ (Y.bc a).Pics :=
  (Y.sliceCls x).comp rev

lemma along_move (x : X.pt a) (u : Y ⟶ Z) (p : (X.prod Z).Pics) :
    alongX x (move u p) = (u.bc a).pullCls (alongX x p) := by
  induction p using Pics.induction; rfl

end

variable {X : Sch K} [X.IsCurve] {o : X.pts K} {A B : AV K}

def Additive (p : (X.prod A.space).Pics) : Prop :=
  ∀ {S : Type} [CommRing S] {a : K →+* S} (y z : A.pt a),
    X.sliceCls (Y := A.space) (y + z) p = X.sliceCls y p + X.sliceCls z p

def Separates (p : (X.prod A.space).Pics) : Prop :=
  ∀ {S : Type} [CommRing S] (a : K →+* S),
    Function.Injective fun y : A.pt a => X.sliceCls y p

def family (p : (X.prod A.space).Pics) (hp : Additive p) {S : Type} [CommRing S]
    (a : K →+* S) : A.pt a →+ (X.bc a).Pics :=
  AddMonoidHom.mk' (fun y => X.sliceCls y p) hp

section

open GS.Var

def Law (p : (X.prod A.space).Pics) : Prop :=
  let r := fst A.toGS A.space
  let s := snd A.space A.toGS
  move (r+s).mor p = move r.mor p + move s.mor p

omit [X.IsCurve] in
lemma additive_of_law {p : (X.prod A.space).Pics} (h : Law p) : Additive p := by
  intro S _ a y z
  have e := congrArg (X.sliceCls (Y := A.space.prod A.space) (f := a) (y,z)) h
  simp only [move, map_add, sliceCls_cross] at e
  exact e

omit [X.IsCurve] in
lemma primitive_of_law {p : (X.prod A.space).Pics} (h : Law p)
    {S : Type} [CommRing S] {a : K →+* S} (x : X.pt a) :
    (A.toGS.bc a).Primitive (alongX x p) := by
  have e := congrArg (alongX x) h
  simp only [map_add, along_move] at e
  apply GS.Primitive.of_prod
  exact e

lemma descends_law {p : (X.prod B.space).Pics}
    (hn : Normalized (Const.of o) p)
    (q : A.Hom B) (hq : GS.FpqcEpi q)
    (h : Additive (move q.space p)) : Law p := by
  let r := fst B.toGS B.space
  let s := snd B.space B.toGS
  let i := move (r+s).mor p
  let j := move r.mor p + move s.mor p
  have hi : Normalized (Const.of o) i := hn.pull _
  have hj : Normalized (Const.of o) j := by
    unfold Normalized j move
    rw [map_add, hn.pull, hn.pull, add_zero]
  refine (seeSaw o).ext_slices hi hj ?_
  rintro S _ a ⟨y,z⟩
  obtain ⟨T,_,u,hu,v,w,hv,hw⟩ := FpqcEpi.pair (u := q.space) hq y z
  obtain ⟨I,hI⟩ := (seeSaw o).closed_eq hi hj (f := a) (y,z)
  have good : I ≤ RingHom.ker u := by
    apply (hI u).mp
    let m := (show (B.space.prod B.space).pt (u.comp a) from
      (B.space.map u rfl y, B.space.map u rfl z))
    change X.sliceCls m i = X.sliceCls m j
    unfold m
    rw [← hv, ← hw]
    simp only [i,j,move,map_add,sliceCls_cross]
    change A.pt _ at v w
    have e := h v w
    simp only [move,sliceCls_cross] at e
    rw [show q.space.app _ (v+w) = _ from map_add (q.app _) v w] at e
    exact e
  rw [(RingHom.injective_iff_ker_eq_bot _).mp hu.injective] at good
  have e := (hI (.id S)).mpr (good.trans bot_le)
  rw [map_id] at e
  exact e

end

-- Adaptation of Biext.exists_faithful.
lemma image {p : (X.prod A.space).Pics} (hn : Normalized (Const.of o) p) (hp : Additive p) :
    ∃ (B : AV K) (q : A.Hom B) (b : (X.prod B.space).Pics), Normalized (Const.of o) b ∧
      move q.space b = p ∧ Law b ∧ Separates b := by
  have c : ClosedCondition (X := A.space) (fun y => family p hp _ y = 0) :=
    (seeSaw o).closed hn
  obtain ⟨H,i,_,hi⟩ := c.exists_subgroup (map_zero _) (fun e e' => by rw [map_sub,e,e',sub_self])
  obtain ⟨G,q,hg,hq⟩ := GS.exists_quotient_av i
  let B : AV K := ⟨G,hg⟩
  have iff_q {S : Type} [CommRing S] {a : K →+* S} (y z : A.pt a) :
      q.app a y = q.app a z ↔ X.sliceCls y p = X.sliceCls z p := by
    rw [← sub_eq_zero, ← map_sub, hq.exact, hi, map_sub, sub_eq_zero]
    rfl
  obtain ⟨b,hb,e⟩ := hn.descend ((seeSaw o).scalars.bc _) hq.fpqcEpi (fun y z => (iff_q y z).mp)
  change (X.prod B.space).Pics at b
  refine ⟨B,q,b,hb,e, descends_law hb q hq.fpqcEpi (by unfold move; rwa [e]), ?_⟩
  intro S _ a y z he
  obtain ⟨T,_,u,hu,v,w,hv,hw⟩ := FpqcEpi.pair (u := q.space) hq.fpqcEpi y z
  apply G.map_injective_ff hu rfl
  refine hv.symm.trans (((iff_q v w).mpr ?_).trans hw)
  rw [← e, sliceCls_cross, sliceCls_cross, hv, hw, ← bc_sliceCls, ← bc_sliceCls]
  exact congrArg _ he

lemma classify {p : (X.prod A.space).Pics} (hn : Normalized (Const.of o) p) (hp : Law p) :
    ∃ u : X ⟶ A.dual.space, u.app (.id K) o = (0 : A.dual.pts K) ∧
      ∀ {S : Type} [CommRing S] {a : K →+* S} (x : X.pt a),
        A.poincare.clPt a (u.app a x) = alongX x p := by
  have h : Normalized A.originConst (rev p) := by
    have hh : X.sliceCls (Y := A.space) A.originConst.value p = 0 :=
      map_zero (family p (additive_of_law hp) (.id K))
    erw [sliceCls_const (f := .id K) p A.originConst, id_bcCls] at hh
    rw [Normalized, rev, pullCls_pullCls]
    exact hh
  obtain ⟨u,hu⟩ := A.poincare_complete.classify_pt h (fun x => primitive_of_law hp x)
  refine ⟨u, A.poincare_complete.faithful.inj (.id K) ?_, fun x => hu x⟩
  rw [map_zero, hu]
  refine Eq.trans ?_ hn
  induction p using Pics.induction; rfl

lemma small [CharZero K] (o : X.pts K) {p : (X.prod A.space).Pics}
    (hp : Law p) (hs : Separates p) : A.dim ≤ X.genus := by
  let L := AlgebraicClosure K
  let a := algebraMap K L
  let f := family p (additive_of_law hp) a
  obtain ⟨J,_,hd,e,-⟩ := ac (X := X.bc a) (X.map a rfl o)
  have lift (x : ntors (A.pt a) 2) :
      ∃ y : ntors (J.pts L) 2, (e y.val).val = f x.val := by
    have t : (2 : ℕ) • f x.val = 0 := by
      rw [← map_nsmul, show (2 : ℕ) • x.val = 0 from x.property, map_zero]
    have z := congrArg degreePic t
    rw [map_nsmul, map_zero, two_smul] at z
    obtain ⟨y,hy⟩ := e.surjective ⟨f x.val, AddMonoidHom.mem_ker.mpr (by omega)⟩
    refine ⟨⟨y, ?_⟩, congrArg Subtype.val hy⟩
    change (2 : ℕ) • y = 0
    apply e.injective
    rw [map_nsmul, hy, map_zero]
    exact Subtype.ext t
  choose g hg using lift
  have := J.toGS.finite_ntors (algebraMap L L) 2
  have h := Nat.card_le_card_of_injective g (fun x y h => Subtype.ext (hs a
    (show f x.val = f y.val by rw [← hg, ← hg, h])))
  rw [GS.card_ntors, GS.card_ntors, hd, genus_bc, pow_le_pow_iff_right₀ (by decide)] at h
  omega

end Image

open Image in
public theorem bound {K : Type} [Field K] [CharZero K] {X : Sch K} [X.IsCurve]
    (o : X.pts K) (A : AV K) (f : X ⟶ A.space) (hf : f.app (.id K) o = (0 : A.pts K)) :
    ∃ (B : AV K) (u : X ⟶ B.space) (v : B.Hom A),
      u.app (.id K) o = (0 : B.pts K) ∧ u ≫ v.space = f ∧ B.dim ≤ X.genus := by
  obtain ⟨Y,P,_,h⟩ := AV.exists_dual_impl A
  let p := (cross f (𝟙 Y.space)).pullCls P.line.cl
  have hn : Normalized (Const.of o) p := by
    have e : (Const.of o).left Y.space ≫ cross f (𝟙 Y.space) = A.originConst.left _ := by
      ext S _ a x
      refine Prod.ext ?_ rfl
      change f.app a (X.map a rfl o) = (0 : A.pt a)
      erw [NatHom.naturality, hf]
      exact map_zero (A.toGS.map a rfl)
    unfold Normalized p
    rw [pullCls_pullCls,e]
    exact P.normalized
  have hp : Additive p := by
    intro S _ a y z
    simp only [p,sliceCls_cross_left,P.slice_line,map_add]
  obtain ⟨D,q,b,hb,e,l,s⟩ := image hn hp
  obtain ⟨u,ho,hu⟩ := classify hb l
  obtain ⟨v,hv,-⟩ := h.complete.lift D.poincare q
  refine ⟨D.dual,u,v,ho,?_,(AV.dim_dual D).le.trans (small o l s)⟩
  ext S _ a x
  apply h.complete.faithful.inj a
  refine (hv.clPt (u.app _ x)).trans ?_
  rw [hu, ← along_move, e]
  have w : rev p = move f P.flip.line.cl := rfl
  rw [alongX, AddMonoidHom.comp_apply, w, move, sliceCls_cross]
  exact P.flip.slice_line _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac
