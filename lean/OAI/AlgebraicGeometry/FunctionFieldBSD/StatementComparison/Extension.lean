module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.GodementExtension
public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.LineBundles
public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.EtalePullback
public import OAI.ArithmeticGeometry.FunctionField.TateForDivisors
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Kummer

@[expose] public section
noncomputable section
open CategoryTheory Opposite _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.ArithmeticGeometry.FunctionField
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.TateForDivisors
open StatementComparison.Et

variable {X : Scheme.{0}}

def unitSec (U : X.Etale) :
    Additive Γ(U.left, ⊤)ˣ ≃+ (sh (Mu.units X)).obj.obj (op U) :=
  let V := (EtID.importChart X).obj U
  let f := (MulEquiv.toAdditive (Units.mapEquiv (EtO.secEquiv V).toMulEquiv)).trans
    ((EtO X).unitsAbOver ((EtSite X).chart V))
  f.trans (sec (Mu.units X) U)

lemma unitSec_res {U V : X.Etale} (f : U ⟶ V) (r : Additive Γ(V.left, ⊤)ˣ) :
    (sh (Mu.units X)).obj.map f.op (unitSec V r) =
      unitSec U (.ofMul (unitMap f.left r.toMul)) :=
  stalk_ext (Mu.units X) U _ _ fun p t =>
    congrArg (fun x : p.Oˣ => Additive.ofMul x)
      (Units.ext (t.germ_res ((EtID.importChart X).map f) r.toMul.val))

lemma transfer {U V : Type*} [Monoid U] [Monoid V] {A B : Type*}
    [AddMonoid A] [AddMonoid B]
    (u : Additive U ≃+ A) (v : Additive V ≃+ B)
    (f : A → B) (g : U → V)
    (h : ∀ x, f (u x) = v (.ofMul (g x.toMul))) (x : A) :
    (v.symm (f x)).toMul = g (u.symm x).toMul := by
  obtain ⟨x, rfl⟩ := u.surjective x
  rw [h, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  rfl

abbrev gm (X : Scheme.{0}) : Gm X where
  sheaf := sh (Mu.units X)
  sections U := (unitSec U).symm
  res {U V} f :=
    transfer (unitSec V) (unitSec U) _ _ (unitSec_res f)

def picIso (X : Scheme.{0}) : X.Pic ≃+ H (gm X).sheaf 1 :=
  (Mu.lineEquiv X).trans (isoH (Mu.units X) 1)

open OAI.NumberTheory.Transcendence.PeriodRelations.Picard

variable (L : Line X)

def extensionDress : Dress (Mu.units X) where
  k := frameEtCo (framed L)
  ok := δ1_frameEtCo _

def frame (i : X) : (Mu.units X).D0 :=
  (zarUnits X).d0 (frameZero _ ((framing L).u i))

lemma primitive (i : X) (p : X.GeomPt) (t : p.Lift (L.U i).ι) :
    (Mu.units X).δ0 (frame L i) p = (extensionDress L).k p := by
  change (KummerRoot.UnitsSh X).δ0 _ p = frameEtCo (framed L) p
  rw [frameEtCo, frame, AbSh.Arrow.δ0_d0, AbSh.Arrow.d1_apply, AbSh.Arrow.d1_apply]
  exact congrArg _ (frame_criterion.mp ((framing L).reg i t.mem))

abbrev loc (i : X) : (sh (extensionDress L).E).obj.obj (op (et (L.U i))) :=
  sec _ _ (Sheets.mkSec _ _ ((extensionDress L).good _ (primitive L i)))

lemma loc_one (i : X) :
    (Et.proj (extensionDress L).proj).hom.app _ (loc L i) =
      generator (small ℤ) _ ⟨1⟩ :=
  proj_one (extensionDress L).proj _ _ fun _ _ => rfl

lemma stalkUnit {U : X.Opens} (r : Γ(X, U)ˣ) (p : X.GeomPt) (t : p.Lift U.ι) :
    stalk (Mu.units X) (et U) (unitSec (et U) (.ofMul (etUnit r))) p t =
      Additive.ofMul (Units.map p.ofOs.toMonoidHom (germU r p.center t.mem)) :=
  congrArg (fun x : p.Oˣ => Additive.ofMul x)
    (Units.ext (t.germ_appLE U (fun y _ => y.property) r.val t.mem))

lemma transition (i j : X) (p : X.GeomPt) (t : p.Lift (L.U i ⊓ L.U j).ι) :
    frame L j p - frame L i p =
      stalk (Mu.units X) (et (L.U i ⊓ L.U j)) (unitSec _ (.ofMul (etUnit (L.g i j)))) p t := by
  rw [stalkUnit, (framing L).eqn i j _ t.mem.1 t.mem.2, map_div]
  rfl

def ext : Extension (gm X) L where
  E := sh (extensionDress L).E
  incl := shMap (extensionDress L).incl
  proj := Et.proj (extensionDress L).proj
  zero := proj_zero (extensionDress L).ses
  ses := proj_ses (extensionDress L).ses
  lift := loc L
  one := loc_one L
  diff i j := stalk_ext _ _ _ _ fun p t =>
    Prod.ext (transition L i j p t) (sub_self (1 : ℤ))

lemma pic_conn :
    Mu.lineEquiv X (picard.cl L) =
      (extensionDress L).ses.conn (i := 0) (j := 1) rfl ((Z X).hZero (Et.one X)) := by
  change Mu.lineClass X (X.pic (framed L)) = _
  rw [Mu.lineClass_pic, frameEt_cl]
  exact ((extensionDress L).class_eq _ (fun _ => rfl)).symm

theorem picIso_cl :
    ∃ e : Extension (gm X) L, picIso X (picard.cl L) = e.ses.extClass :=
  ⟨ext L,
    (congrArg (isoH (Mu.units X) 1) (pic_conn L)).trans
    (isoH_conn_one (extensionDress L).ses)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.TateForDivisors
