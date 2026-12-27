module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.SkyInjective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sub
import Mathlib.Algebra.Category.Grp.Injective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Gen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Screen.Germ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base

/-! # Sections on tests and the Soft criterion -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.Moon.Screen

namespace Local

open Box Plate

variable {X : Land} {A B C : Box X}

abbrev big (M : Type) [AddCommGroup M] : Ab.{1} := .of (ULift M)

def bigMap {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) :
    big M →+ big N where
  toFun x := ⟨f x.down⟩
  map_zero' := congrArg ULift.up (map_zero f)
  map_add' _ _ := congrArg ULift.up (map_add f ..)

/-- Restriction to tests. -/
def sheet (A : Box X) : Sheet X where
  sec T := big (pull T.f A).sec
  res T _ g _ := bigMap ((pull T.f A).res g).toAddMonoidHom
  res_id _ _ := rfl
  res_comp _ _ _ _ _ _ _ _ := rfl

def path (a : Slide X) (u : (pull a.f A).raw B) :
    Path a (sheet A) (sheet B) where
  app T := bigMap (rs (rp T.f u)).val
  natural _ _ _ _ _ := rfl

def simple (u : A.raw B) : Path .id (sheet A) (sheet B) := path .id u

theorem sep : (sheet A).Sep := by
  intro T x h
  refine ULift.ext _ _ (sec.ext fun y ↦ ?_)
  obtain ⟨Z,g,e,⟨z,rfl⟩,p⟩ := h y
  exact DFunLike.congr_fun (congrArg ULift.down p) z

theorem loc {u : A.raw B} (h : u.Epic) : (simple u).Local := by
  intro T x
  apply (h.loc_lift x.down.glPull).here
  rintro Z g e ⟨s,k,r⟩ z
  exact ⟨_,g,e,⟨z,rfl⟩,⟨⟨s,k⟩⟩,ULift.ext _ _ (sec.ext r)⟩

theorem pair {u : A.raw B} {v : B.raw C} (s : u.SES v) (h : (sheet B).Soft) :
    Pair (simple u) (simple v) where
  mono T _ _ e := ULift.ext _ _ ((s.rp T.f).monic.sec_injective (congrArg ULift.down e))
  exact T x := by
    have k := (s.rp T.f).exact.sec (s.rp T.f).monic x.down
    constructor
    · intro e
      obtain ⟨y,d⟩ := k.mp (congrArg ULift.down e)
      exact ⟨⟨y⟩, ULift.ext _ _ d⟩
    · rintro ⟨y,e⟩
      exact ULift.ext _ _ (k.mpr ⟨y.down, congrArg ULift.down e⟩)
  epi := loc s.epic
  soft := h

def isConstant (X : Land) (M : Type) [AddCommGroup M] :
    Constant (big M) (sheet (constant X M)) where
  val := ⟨fun T ↦ bigMap (constant.η T.Y).toAddMonoidHom, fun _ _ _ _ _ ↦ rfl⟩
  inj _ y _ _ h := ULift.ext _ _ (DFunLike.congr_fun (congrArg ULift.down h) y)
  loc T x := by
    apply (constant.loc x.down.glPull).here
    rintro Z g e ⟨m,r⟩ z
    exact ⟨_,g,e,⟨z,rfl⟩,⟨m⟩,ULift.ext _ _ (sec.ext r)⟩

/-! ## A criterion for softness -/

def probe : Probe where
  R Y := Y.Pt
  map f y := f y
  map_id _ := rfl
  map_comp _ _ _ := rfl
  cone ef eg e := by
    obtain ⟨W,a,b,w,d,q,h,k⟩ := ef.common _ e
    exact ⟨W,a,b,w,.of_comp (by rw [q]; exact d.comp eg) ef,d,q,h,k⟩
  eqz ef e h := ef.equal e h

section

variable {F G : Sheet X} {a : Slide X} {D : X.Pt → DG}
  (ε : ∀ x, A.stalk x →+ D x)

/-- Coordinates of sections. -/
def coord (T : Test X) : (pull T.f A).sec →+ (∀ y, D (T.f y)) :=
  AddMonoidHom.pi fun y ↦ (ε _).comp ((pull T.f A).eval y).toAddMonoidHom

/-- Voice component for one point, via these coordinates. -/
def voice (v : Path a F (sheet A)) (x) :
    probe.Voice x a F (big (D x)) where
  app U := (bigMap <| (alongDG D U.over).toAddMonoidHom.comp <|
    (ε _).comp ((pull U.T.f A).eval U.y).toAddMonoidHom).comp (v.app U.T)
  compat := by
    rintro ⟨T,y,r⟩ Z g e z p s
    change Z ⟶ T.Y at g
    change g z = y at p
    subst y x
    exact congrArg (fun (t : (sheet A).sec (T.pre g e)) ↦
      ULift.up (coord ε (T.pre g e) t.down z)) (v.natural T g e s)

theorem extend_coord [∀ x, Injective (big (D x))]
    (u : Path .id F G) (v : Path a F (sheet A)) (k : v.Kills u) :
    ∃ c : ∀ T : Test X, G.sec (T.post a) →+ (∀ y, D (T.f y)),
      (∀ T s, c T (u.app (T.post a) s) = coord ε T (v.app T s).down) ∧
      ∀ (T : Test X) {Z} (g : Z ⟶ T.Y) (e : Et g) s z,
        c (T.pre g e) (G.res (T.post a) g e s) z = c T s (g z) := by
  choose w hw using fun x ↦ Probe.extend u (voice ε v x) (by
    rintro ⟨T,y,rfl⟩ s h
    change ULift.up (ε _ ((v.app T s).down y)) = 0
    rw [k T s h]
    exact congrArg ULift.up (map_zero _))
  refine ⟨fun T ↦ AddMonoidHom.pi fun y ↦ AddEquiv.ulift.toAddMonoidHom.comp
    ((w _).app ⟨T,y,rfl⟩), ?_, ?_⟩
  · exact fun T s ↦ funext fun y ↦ congrArg ULift.down (hw _ ⟨T,y,rfl⟩ s)
  · exact fun T _ g e s z ↦ congrArg ULift.down
      ((w _).compat ⟨T,g z,rfl⟩ g e z rfl s)

theorem soft [∀ x, Injective (big (D x))]
    (h : ∀ T, Function.Bijective (coord ε T)) : (sheet A).Soft := by
  intro F G a u v k
  obtain ⟨c,ext,nat⟩ := extend_coord ε u v k
  let w (T : Test X) : G.sec (T.post a) →+ (sheet A).sec T :=
    AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((AddEquiv.ofBijective _ (h T)).symm.toAddMonoidHom.comp (c T))
  have m T s : coord ε T (w T s).down = c T s :=
    (AddEquiv.ofBijective _ (h T)).apply_symm_apply _
  refine ⟨⟨w,?_⟩, ?_⟩
  · intro T Z g e s
    refine ULift.ext _ _ ((h (T.pre g e)).injective ?_)
    rw [m]
    exact funext fun z ↦ (nat _ _ _ _ _).trans (congrFun (m T s).symm (g z))
  · exact fun T s ↦ ULift.ext _ _ ((h T).injective ((m ..).trans (ext T s)))

end

/-! ## Packaging the coefficients -/

structure Obj (X : Land) : Type 2 where
  obj : Box X
  single : obj.RawSingle 0

structure Pairing (A : Obj X) where
  I : Obj X
  J : Obj X
  i : A.obj.raw I.obj
  p : I.obj.raw J.obj
  ses : i.SES p
  inj : I.obj.Inj
  soft : (sheet I.obj).Soft

private theorem existsPairing (A : Obj X) : Nonempty (Pairing A) := by
  obtain ⟨D,b,u,s,d,i,m,c⟩ := A.single.sky_embed
  have t := rawSingle_sky D b s
  refine ⟨⟨⟨_,t⟩, ⟨_,t.quot _⟩, u, _, c.ses_range m, i, ?_⟩⟩
  have inj (x) : Injective (big (D x)) := by
    let nat : DivisibleBy (ULift.{1} (D x)) ℕ :=
      divisibleByOfSMulRightSurj _ _ fun hn z ↦
        let ⟨y,r⟩ := d x _ hn z.down
        ⟨⟨y⟩, ULift.ext _ _ r⟩
    let := AddGroup.divisibleByIntOfDivisibleByNat (ULift.{1} (D x))
    exact AddCommGrpCat.injective_of_divisible _
  apply soft (A := sky D b) fun x ↦ (skyEval D b x).toAddMonoidHom
  intro T
  have h := skySample_bijective D b T.et
  constructor
  · exact fun _ _ e ↦ h.1 (DG.prodAll.ext (congrFun e))
  · intro f
    obtain ⟨z,hz⟩ := h.2 ⟨f,DG.joint_of_deg 0 (fun _ ↦ s _ _)⟩
    exact ⟨z, congrArg Subtype.val hz⟩

namespace Obj

variable (A : Obj X)

opaque pair : Pairing A := (existsPairing A).some

def I := A.pair.I
def J := A.pair.J

def i : A.obj.raw A.I.obj := A.pair.i
def p : A.I.obj.raw A.J.obj := A.pair.p

theorem ses : A.i.SES A.p := A.pair.ses
theorem inj : A.I.obj.Inj := A.pair.inj
theorem soft : (sheet A.I.obj).Soft := A.pair.soft

end Obj

end Local
end BSD.Moon.Screen

end OAI.NumberTheory.BirchSwinnertonDyer
