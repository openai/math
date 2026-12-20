module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.RelPic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.ProjectSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGp

import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGpEtExtras
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Field
import OAI.NumberTheory.Transcendence.Deep.Et.LocRegular

/-!
# Retract of the relative Picard sheaf

Using `JacobianRetract` at a separably closed field, identify the stalk
via low-degree Leray and descend by equivariance.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence EtSite

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.RelPic

variable {S X : Scheme.{0}}

open OverPoint Site

private lemma parallel {F : AbSh (EtSite S)} {G : AbSh (EtSite X)}
    {u v : F.Arrow G} (e : u = v) {x : S.GeomPt} (a : F.stalk x) (y : X.GeomPt)
    (g : (EtSite S).Gen x (u.base y)) (h : (EtSite S).Gen x (v.base y))
    (w : g.liftLoc.up = h.liftLoc.up) :
    u.app y (g.act F.sheets a) = v.app y (h.act F.sheets a) := by
  subst v
  rw [Gen.liftLoc_injective (Lift.up_injective w)]

private lemma liftComp {x y z : S.GeomPt} (g : (EtSite S).Gen x y) (h : (EtSite S).Gen y z) :
    (h.comp g).liftLoc.up = h.liftLoc.up.push g.onLoc := by
  have : (h.comp g).liftLoc = h.liftLoc.post g.onLoc g.onLoc_locMap := by
    apply Lift.ext
    rw [Lift.hom_post]
    change z.locPt.hom ≫ (h.comp g).onLoc = (z.locPt.hom ≫ h.onLoc) ≫ g.onLoc
    rw [Gen.comp_onLoc, Category.assoc]
  rw [this]
  rfl


variable {f : X ⟶ S} {x : S.GeomPt} {Y : Scheme.{0}} {f' : Y ⟶ x.loc} {i : Y ⟶ X}

private def liftSec (pb : IsPullback i f' f x.locMap) :
    (R f).stalk x →+ (R f').Sections :=
  (res pb.w).hom.onSection (Sh.const _ Unit) |>.comp
    (.mk' (locSection (R f).sheets x) fun a b =>
      Sheets.Hom.ext (funext₂ fun y _ =>
        map_add ((Gen.ofLift (y.taut x.locMap)).actAdd (R f).sheets) a b))

private lemma liftSec_act (pb : IsPullback i f' f x.locMap) (g : (EtSite S).Gen x x)
    (j : Y ⟶ Y) (w : j ≫ f' = f' ≫ g.onLoc) (e : j ≫ i = i) (a : (R f).stalk x) (y) :
    liftSec pb (g.act (R f).sheets a) y () =
      (res w).app y (liftSec pb a (y.push g.onLoc) ()) := by
  refine Eq.trans ?_ (parallel
    (res_comp pb.w w pb.w e g.onLoc_locMap).symm a y
    ((Gen.ofLift (y.taut x.locMap)).comp g)
    (Gen.ofLift ((y.push g.onLoc).taut x.locMap)) ?_)
  · rw [Gen.comp_act]; rfl
  · rw [liftComp, Gen.liftLoc_ofLift]
    exact (congrArg Lift.up (Gen.liftLoc_ofLift ((y.push g.onLoc).taut x.locMap))).symm

private lemma units_vanish (x : S.GeomPt) : Subsingleton (Mu.HU x.loc 1) := by
  let P := (Mu.units x.loc).single 0
  have z : Subsingleton ((P.stalk x.locPt).H 1) :=
    (AbSh.single.isLE _ _).H _ _ (by decide)
  have t := (P.augment_qiso (AbSh.single.boundedBelow _ _) x.locPt 1).2.subsingleton
  exact (P.god.globalEval_qiso x.strict_loc.etCenter 1).1.subsingleton

variable [EtLocalBC.{0}] [QuasiCompact f] [QuasiSeparated f]

private lemma liftSec_bijective (pb : IsPullback i f' f x.locMap) :
    Function.Bijective (liftSec pb) := by
  apply ((x.strict_loc.etCenter.bijective (R f').sheets).of_comp_iff' _).mp
  exact (isPull_res pb x.locPt).comp
    ((x.strict_loc.etCenter.bijective _).comp (locSection_bijective (R f).sheets x))


lemma strict_stalk (p : Pointed f) (pb : IsPullback i f' f x.locMap) :
    ∃ φ : (R f).stalk x ≃+ Y.Pic,
      ∀ (g : (EtSite S).Gen x x) (j : Y ⟶ Y), j ≫ f' = f' ≫ g.onLoc → j ≫ i = i →
      ∀ a, φ (g.act (R f).sheets a) = j.picMap (φ a) := by
  let e := AddEquiv.ofBijective _ ((p.bc pb).edge_bijective (units_vanish x))
  let φ := (AddEquiv.ofBijective _ (liftSec_bijective pb)).trans e.symm
  have eq (a) : edge f' (φ a) = liftSec pb a := e.apply_symm_apply _
  refine ⟨φ, fun g j w h a => e.injective ?_⟩
  change edge f' _ = edge f' _
  rw [eq]
  ext y
  exact (liftSec_act pb g j w h a y).trans (by rw [← eq]; exact res_edge w _ _)


variable {k : Type} [Field k]

omit [EtLocalBC] in
private lemma field_loc (z : (Sp k).GeomPt) : IsField z.O := by
  have h : IsField ((Sp k).Os z.center) := by
    rw [Subsingleton.elim z.center (genericPoint (Sp k))]
    exact Field.toIsField (Sp k).functionField
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← z.map_maximalIdeal,
    IsLocalRing.isField_iff_maximalIdeal_eq.mp h, Ideal.map_bot]

variable {C : SchFT k} {A : AGp (Sp k)} {n : ℕ}

/-- Property furnished by `JacobianRetract`. -/
def Witness (C : SchFT k) (A : AGp (Sp k)) (n : ℕ) : Prop :=
  ∀ {K : Type} [Field K]
      (i : (Sp k).pt K) {C' : SchFT K} (c : SFT.Cart i.hom C' C),
    ∃ (f : A.pt i →+ C'.X.Pic) (g : C'.X.Pic →+ A.pt i),
      (∀ σ h a, f (A.map σ h a) = PicCore.picAct c σ h (f a)) ∧
      (∀ σ h L, g (PicCore.picAct c σ h L) = A.map σ h (g L)) ∧
      ∀ a, g (f a) = n • a

private lemma witnessStalk (z : (Sp k).GeomPt) (p : Pointed C.π) (w : Witness C A n) :
    ∃ (l : (A.et (𝟙 _)).stalk z →+ (R C.π).stalk z)
      (r : (R C.π).stalk z →+ (A.et (𝟙 _)).stalk z),
      (∀ (g : (EtSite (Sp k)).Gen z z) a,
        l (g.act (A.et (𝟙 _)).sheets a) = g.act (R C.π).sheets (l a)) ∧
      (∀ (g : (EtSite (Sp k)).Gen z z) a,
        r (g.act (R C.π).sheets a) = g.act (A.et (𝟙 _)).sheets (r a)) ∧
      ∀ a, r (l a) = n • a := by
  let := (field_loc z).toField
  let i := Scheme.Hom.pt (𝟙 _) z.locPoint
  let c := C.cart i.hom
  obtain ⟨l,r,L,R',m⟩ := w i c
  have pb := c.pb
  have ei : i.hom = z.locMap := congrArg Scheme.pt.hom (Scheme.pt.pt_id _)
  have pb' : IsPullback c.hom (C.baseChange i.hom).π C.π z.locMap := by
    rw [← ei]; exact pb
  obtain ⟨φ,he⟩ := strict_stalk p pb'
  have e (g : (EtSite (Sp k)).Gen z z) (a) : φ (g.act (R C.π).sheets a) =
      PicCore.picAct c g.onO (AGp.et_genPt (𝟙 _) g) (φ a) :=
    he g _ (c.act _ _).pb.w (c.act_hom ..) a
  refine ⟨φ.symm.toAddMonoidHom.comp l, r.comp φ.toAddMonoidHom, fun g a => φ.injective ?_,
    fun g a => ?_, fun a => ?_⟩
  · change φ (φ.symm (l _)) = φ (g.act (R C.π).sheets (φ.symm (l a)))
    rw [φ.apply_symm_apply, e, φ.apply_symm_apply, AGp.et_gen, L]
  · change r (φ _) = _
    rw [e, R', AGp.et_gen]
    rfl
  · change r (φ (φ.symm (l a))) = _
    rw [φ.apply_symm_apply, m]

open OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Edge in
lemma Witness.retract (w : Witness C A n) (p : Pointed C.π) :
    ∃ (l : (A.et (𝟙 _)).Hom (R C.π)) (r : (R C.π).Hom (A.et (𝟙 _))),
      r.comp l = n • AbSh.Hom.id _ := by
  obtain ⟨l,r,L,R',m⟩ := witnessStalk (pt k (AlgebraicClosure k)) p w
  obtain ⟨l, rfl, -⟩ := (Gen.hom (A.et _) (R C.π) l).mp (fun _ => L _)
  obtain ⟨r, rfl, -⟩ := (Gen.hom (R C.π) (A.et _) r).mp (fun _ => R' _)
  exact ⟨l,r,Gen.hom_ext (AddMonoidHom.ext m)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.RelPic
