module

public import OAI.ArithmeticGeometry.FunctionField.EtaleCohomology
public import OAI.NumberTheory.Transcendence.Et.KummerComparison

@[expose] public section
noncomputable section
open CategoryTheory Opposite _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.ArithmeticGeometry.FunctionField
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.Et

variable {X Y : Scheme.{0}}

open scoped EtID ToposInterop
open EtID (E Native)

abbrev invImage (f : X ⟶ Y) : InverseImage f where
  continuous := by unfold baseChange; exact inferInstanceAs
      ((EtID.baseChange f).IsContinuous Y.smallEtaleTopology X.smallEtaleTopology)
  star := EtID.pullAb f
  adj := EtID.adj f
  constant := EtID.pulledIso f
  canonical M U := EtID.normalized f M (op U)

abbrev Obj (X : Scheme.{0}) := AbSh.{1,0} (EtSite X)

variable {A B C : Obj X}

@[implicit_reducible]
def big (A : Obj X) : Native X where
  stalk p := AddCommGrpCat.of (ULift (A.stalk p))
  sheets := A.sheets.reindex (fun _ => Equiv.ulift.symm)
  additive := {
    zero := A.sheets.good_zero
    add := fun _ _ _ => Sheets.Good.add (a := A.sheets)
    neg := fun _ _ => Sheets.Good.neg (a := A.sheets) }

def up (A : Obj X) : A.Hom (big A) where
  app _ := AddEquiv.ulift.symm.toAddMonoidHom
  map _ _ h := by exact h

def down (A : Obj X) : (big A).Hom A where
  app _ := AddEquiv.ulift.toAddMonoidHom
  map _ _ h := by exact h

@[implicit_reducible]
def bigger (u : A.Hom B) : (big A).Hom (big B) :=
  (up _).comp (u.comp (down _))

abbrev sh (A : Obj X) : EtSh X := (E X).obj (big A)

def shMap (u : A.Hom B) : sh A ⟶ sh B := (E X).map (bigger u)

def sec (A : Obj X) (U : X.Etale) :
    A.sheets.Sec ((EtID.importChart X).obj U) ≃+ (sh A).obj.obj (op U) :=
  let e : A.sheets.Sec _ ≃+ (big A).sheets.Sec _ :=
    { toFun := (up A).onSection ((EtSite X).yon ((EtID.importChart X).obj U))
      invFun := (down A).onSection ((EtSite X).yon ((EtID.importChart X).obj U))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' := map_add _ }
  e.trans (EtID.chartSec (big A) U)

/-- Germ of a section of `sh`. -/
def stalk (A : Obj X) (U : X.Etale) (s : (sh A).obj.obj (op U))
    (p : X.GeomPt) (t : p.Lift U.hom) : A.stalk p :=
  (EtID.germ (big A) (op U) s p t).down

lemma stalk_ext (A : Obj X) (U : X.Etale) (r s)
    (h : ∀ p t, stalk A U r p t = stalk A U s p t) : r = s :=
  EtID.germ_ext (big A) _ _ _ fun p t => congrArg ULift.up (h p t)

lemma stalk_sec (A : Obj X) (U : X.Etale) (s) (p) (t) :
    stalk A U (sec A U s) p t = s.app p t := rfl

lemma stalk_shMap (u : A.Hom B) (U : X.Etale) (s) (p) (t) :
    stalk B U ((shMap u).hom.app _ s) p t = u.app p (stalk A U s p t) := rfl

lemma stalk_res (A : Obj X) {U V : X.Etale} (f : U ⟶ V) (s) (p) (t) :
    stalk A U ((sh A).obj.map f.op s) p t =
      stalk A V s p (OverPoint.Lift.res t ((EtID.importChart X).map f)) := rfl

lemma stalk_sub (A : Obj X) (U : X.Etale) (s s' : (sh A).obj.obj (op U)) (p) (t) :
    stalk A U (s - s') p t = stalk A U s p t - stalk A U s' p t := rfl

section Pull
variable {D : Obj Y}

abbrev over (f : X ⟶ Y) (D : Obj Y) (A : Obj X) := ((EtSite.map f).pullAb D).Hom A

def bigOver (f : X ⟶ Y) (a : over f D A) :
    (EtID.P f).obj (big D) ⟶ big A :=
  (up _).comp (a.comp ((EtSite.map f).pullAbHom (down _)))

def shPull (f : X ⟶ Y) (a : over f D A) :
    (invImage f).star.obj (sh D) ⟶ sh A :=
  EtID.transport f (bigOver f a)

lemma stalk_shPull (f : X ⟶ Y) (a : over f D A) (U : Y.Etale) (s) (p) (t) :
    stalk A _ ((invImage f).onSections (shPull f a) U s) p t =
      a.app p (stalk D U s (p.push f) (t.map (IsPullback.of_hasPullback U.hom f).toCommSq)) :=
  congrArg ULift.down (EtID.germ_transport f (bigOver f a) (op U) s p t)

end Pull

attribute [local instance] EtID.sheafify
attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

/-- Comparison with Mathlib cohomology for small stalks. -/
def isoH (A : Obj X) (n : ℕ) : A.H n ≃+ H (sh A) n :=
  (AddEquiv.ofBijective _ ((up A).bijective_H (fun _ => Equiv.ulift.symm.bijective) _)).trans
    (EtID.toH (big A) n)

lemma isoH_eq (A : Obj X) (n : ℕ) (x) :
    isoH A n x = EtID.toH (big A) n ((up A).H n x) := rfl

lemma isoH_map (u : A.Hom B) (n : ℕ) (x) :
    isoH B n (u.H n x) = Sheaf.H.map (shMap u) n (isoH A n x) := by
  rw [isoH_eq, isoH_eq, ← AddMonoidHom.comp_apply, ← AbSh.Hom.comp_H,
    show (up B).comp u = (bigger u).comp (up A) from rfl, AbSh.Hom.comp_H]
  exact EtID.toH_map (bigger u) n _

lemma isoH_pull {D : Obj Y} (f : X ⟶ Y) (a : over f D A) (n : ℕ) (x) :
    isoH A n ((AbSh.Arrow.ofHom (EtSite.map f) a).H n x) =
      (invImage f).pull (shPull f a) n (isoH D n x) := by
  have e : (up A).arrow.comp (.ofHom (EtSite.map f) a) =
      (AbSh.Arrow.ofHom (EtSite.map f) (bigOver f a)).comp (up D).arrow :=
    AbSh.Arrow.ext ((Geom.comp_id _).trans (Geom.id_comp _).symm) (fun _ => .refl _)
  rw [isoH_eq, isoH_eq, ← AbSh.Hom.arrow_H, ← AddMonoidHom.comp_apply,
    ← AbSh.Arrow.comp_H, e, AbSh.Arrow.comp_H, AbSh.Hom.arrow_H]
  exact EtID.toH_pull f (bigOver f a) n _

lemma shMap_comp (u : A.Hom B) (v : B.Hom C) :
    shMap u ≫ shMap v = shMap (v.comp u) :=
  ((E X).map_comp (bigger u) (bigger v)).symm

lemma shMap_id (A : Obj X) : shMap (.id A) = 𝟙 _ :=
  (E X).map_id (big A)

lemma shMap_nsmul (u : A.Hom B) (n : ℕ) :
    shMap (n • u) = n • shMap u := rfl

variable {u : A.Hom B} {v : B.Hom C}

lemma shMap_mono (h : ∀ p, Function.Injective (u.app p)) : Mono (shMap u) := by
  have : Mono (X := big A) (Y := big B) (bigger u) :=
    (AbSh.mono_iff _).mpr fun p _ _ e => congrArg ULift.up (h p (congrArg ULift.down e))
  exact (E X).map_mono _

lemma big_exact (h : ∀ p, Function.Exact (u.app p) (v.app p)) (p) :
    Function.Exact ((bigger u).app p) ((bigger v).app p) :=
  Function.Exact.of_ladder_addEquiv_of_exact AddEquiv.ulift.symm AddEquiv.ulift.symm
    AddEquiv.ulift.symm rfl rfl (h p)

lemma big_ses (s : AbSh.ShortExact u v) : AbSh.ShortExact (bigger u) (bigger v) where
  inj p _ _ h := congrArg ULift.up (s.inj p (congrArg ULift.down h))
  exact := big_exact s.exact
  surj p x := by
    obtain ⟨y, hy⟩ := s.surj p x.down
    exact ⟨ULift.up y, congrArg ULift.up hy⟩

private abbrev diagram (h : ∀ p, Function.Exact (u.app p) (v.app p)) :
    ShortComplex (Native X) where
  X₁ := big A
  X₂ := big B
  X₃ := big C
  f := bigger u
  g := bigger v
  zero := AbSh.Hom.ext (funext fun p => AddMonoidHom.ext fun x => (big_exact h p _).mpr ⟨x, rfl⟩)

lemma shMap_zero (h : ∀ p, Function.Exact (u.app p) (v.app p)) :
    shMap u ≫ shMap v = 0 :=
  ((diagram h).map (E X)).zero

lemma shMap_exact (h : ∀ p, Function.Exact (u.app p) (v.app p)) :
    (ShortComplex.mk _ _ (shMap_zero h)).Exact :=
  ((AbSh.exact_iff (diagram h)).mpr fun p y => (big_exact h p y).mp).map (E X)

lemma shMap_ses (s : AbSh.ShortExact u v) :
    (ShortComplex.mk _ _ (shMap_zero s.exact)).ShortExact :=
  EtID.exact (big_ses s)

lemma isoH_conn (s : AbSh.ShortExact u v) (n : ℕ) (x) :
    isoH A (n+1) (s.conn (Nat.cast_succ n).symm x) =
      (isoH C n x).comp (shMap_ses s).extClass rfl := by
  rw [isoH_eq, ← s.conn_natural (big_ses s) (up _) (up _) (up _) rfl rfl]
  exact EtID.toH_conn (big_ses s) n _

abbrev Z (X : Scheme.{0}) : Obj X := AbSh.const (EtSite X) ℤ

def nativeZ (X : Scheme.{0}) : AbSh.intSh (EtSite X) ≅ big (Z X) where
  hom := (up _).comp (.const _ AddEquiv.ulift.toAddMonoidHom)
  inv := (AbSh.Hom.const _ AddEquiv.ulift.symm.toAddMonoidHom).comp (down _)
  hom_inv_id := rfl
  inv_hom_id := rfl

def isoZ (X : Scheme.{0}) : (Const X).obj (small ℤ) ≅ sh (Z X) :=
  EtID.iso X (small ℤ) ≪≫ (E X).mapIso (nativeZ X)

lemma stalk_one (U : X.Etale) (p) (t) :
    stalk (Z X) U ((isoZ X).hom.hom.app _ (generator (small ℤ) U ⟨1⟩)) p t = (1 : ℤ) :=
  congrArg ULift.down (EtID.germ_value (small ℤ) (op U) ⟨1⟩ p t)

def one (X : Scheme.{0}) : (Z X).Sections :=
  ((down (Z X)).onSection (Sh.const _ Unit)) ((big (Z X)).intSection (nativeZ X).hom)

lemma one_app (p : X.GeomPt) : (one X).app p () = (1 : ℤ) := rfl

lemma isoH_one (X : Scheme.{0}) :
    isoH (Z X) 0 ((Z X).hZero (one X)) = Abelian.Ext.mk₀ (isoZ X).hom := by
  rw [isoH_eq]
  refine (congrArg (EtID.toH _ 0) ((up _).H_hZero (one X))).trans ?_
  exact EtID.toH_intClass (nativeZ X).hom

variable {w : B.Hom (Z X)}

abbrev proj (w : B.Hom (Z X)) :
    sh B ⟶ (Const X).obj (small ℤ) :=
  shMap w ≫ (isoZ X).inv

lemma proj_zero (s : AbSh.ShortExact u w) :
    shMap u ≫ proj w = 0 := by
  rw [proj, ← Category.assoc, shMap_zero s.exact, Limits.zero_comp]

private def proj_iso (s : AbSh.ShortExact u w) :
    ShortComplex.mk _ _ (proj_zero s) ≅ ShortComplex.mk _ _ (shMap_zero s.exact) :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (isoZ X)
    (by simp) (by simp [proj])

lemma proj_ses (s : AbSh.ShortExact u w) : (ShortComplex.mk _ _ (proj_zero s)).ShortExact :=
  ShortComplex.shortExact_of_iso (proj_iso s).symm (shMap_ses s)

lemma isoH_conn_one (s : AbSh.ShortExact u w) :
    isoH A 1 (s.conn (i := 0) rfl ((Z X).hZero (one X))) = (proj_ses s).extClass := by
  refine (isoH_conn s 0 _).trans ?_
  rw [isoH_one]
  exact ((Abelian.Ext.comp_mk₀_id _).symm.trans
    ((proj_ses s).extClass_naturality (shMap_ses s) (proj_iso s).hom)).symm

lemma proj_one (w : B.Hom (Z X)) (U : X.Etale) (s)
    (h : ∀ p t, w.app p (stalk B U s p t) = (1 : ℤ)) :
    (proj w).hom.app _ s = generator (small ℤ) U ⟨1⟩ := by
  have e : (shMap w).hom.app _ s =
      (isoZ X).hom.hom.app _ (generator (small ℤ) U ⟨1⟩) :=
    stalk_ext (Z X) U _ _ fun p t => (h p t).trans (stalk_one U p t).symm
  change (isoZ X).inv.hom.app _ ((shMap w).hom.app _ s) = _
  rw [e]
  exact congrArg (fun f => f.hom.app _ (generator (small ℤ) U ⟨1⟩)) (isoZ X).hom_inv_id

end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.Et
