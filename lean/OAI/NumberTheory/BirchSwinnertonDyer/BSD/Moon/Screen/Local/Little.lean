module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bottom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Screen.Book
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Screen.Local.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawMap.SES.SES

/-! # The book of discrete boxes -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.Moon.Screen

namespace Local

open Box Plate

variable {X : Land}

abbrev h (B : Box X) (n : ℕ) := ((constant X ℤ).D B).slice n

namespace Obj

variable (A B : Obj X)

def H (n : ℕ) := big (h A.obj n)

/-- Viewing a cohomology class as an arrow. -/
def take {n : ℕ} : A.H n →+ (constant X ℤ ⟶ A.obj) :=
  (h A.obj n).subtype.comp AddEquiv.ulift.toAddMonoidHom

variable {A B} {n : ℕ}

theorem deg (x : A.H n) : Deg n (A.take x) := x.down.2

theorem ext {x y : A.H n} (e : A.take x = A.take y) : x = y :=
  ULift.ext _ _ (Subtype.ext e)

/-- Twisted raw map. -/
abbrev Via (a : Slide X) (A B : Obj X) := (pull a.f A.obj).raw B.obj

variable {a : Slide X}

theorem closed (u : Via a A B) : u.Closed 0 := by
  have h : ((pull a.f A.obj).raw B.obj).Single 0 := (A.single.pull a.f).raw B.single
  exact ⟨h u,h.d u⟩

def zed (X : Land) : Obj X := ⟨constant X ℤ, constant_rawSingle _ _⟩

abbrev One (A : Obj X) := (constant X ℤ).raw A.obj

theorem one_closed (u : One A) : u.Closed 0 :=
  closed (show Via .id (zed X) A from u)

def oneClass (A : Obj X) : One A →+ A.H 0 where
  toFun u := ⟨⟨dcl u, (one_closed u).deg_dcl⟩⟩
  map_zero' := ext dcl_zero
  map_add' u v := ext (dcl_add (one_closed u).cyc (one_closed v).cyc)

theorem bij (A : Obj X) : Function.Bijective (oneClass A) := by
  have lo := (constant_rawSingle X ℤ).le
  have hi := A.single.ge
  constructor
  · exact fun u v e ↦
      (one_closed u).ext_dcl (one_closed v) lo hi (by decide)
        (show A.take (A.oneClass u) = A.take (A.oneClass v) from congrArg A.take e)
  · intro x
    obtain ⟨u,-,h⟩ := (deg x).exists_dcl lo hi (by decide)
    exact ⟨u, ext h⟩

def gl (A : Obj X) : A.H 0 ≃+ (sheet A.obj).sec .id :=
  (AddEquiv.ofBijective _ (bij A)).symm.trans
    ((AddEquiv.ofBijective atOne.toAddMonoidHom bijective_atOne).trans AddEquiv.ulift.symm)

theorem gl_class (u : One A) :
    A.gl (oneClass A u) = ULift.up (atOne u) :=
  congrArg (fun v : One A ↦ ULift.up (atOne v))
    ((AddEquiv.ofBijective _ (bij A)).symm_apply_apply u)

def via (u : Via a A B) (x : A.H n) : B.H n :=
  ⟨⟨_, ((deg x).pb a.f).compR (closed u).deg_dcl⟩⟩

theorem via_class (u : Via a A B) (v : One A) :
    via u (oneClass A v) = oneClass B (u.comp (rp a.f v)) := by
  apply ext
  change pb a.f (dcl v) ≫ dcl u = dcl _
  rw [pb_dcl_assoc _ (one_closed v).cyc]
  exact ((closed u).dcl_comp ((one_closed v).rp _)).symm

theorem gl_via (u : Via a A B) (x : A.H 0) :
    B.gl (via u x) = (path a u).global (A.gl x) := by
  obtain ⟨v,rfl⟩ := (bij A).surjective x
  rw [via_class, gl_class, gl_class]
  rfl

variable (A)

theorem van {n : ℕ} {f : constant X ℤ ⟶ A.I.obj} (d : Deg (n+1 : ℕ) f) :
    f = 0 := by
  obtain ⟨u,c,rfl⟩ := A.inj.exists_closed d
  have du := (one_closed (show One A.I from u)).deg
  have : u = 0 := du.eq.symm.trans (c.deg.eq_zero (by omega))
  rw [this,dcl_zero]

theorem acyc (n : ℕ) : Subsingleton (A.I.H (n+1)) :=
  ⟨fun x y ↦ ext ((A.van (deg x)).trans (A.van (deg y)).symm)⟩

def δ (n) : A.J.H n →+ A.H (n+1) where
  toFun x := ⟨⟨_, ((deg x).comp A.ses.deg_δ).cast (by omega)⟩⟩
  map_zero' := ext (map_zero (post A.ses.δ))
  map_add' x y := ext (map_add (post A.ses.δ) (A.J.take x) (A.J.take y))

theorem onto (n) : Function.Surjective (A.δ n) := by
  intro x
  obtain ⟨s,d,e⟩ := A.ses.triangle.left.lift_deg A.ses.deg_δ (deg x)
    (A.van ((deg x).compR A.ses.left.deg_dcl))
  exact ⟨⟨⟨s, d.cast (by omega)⟩⟩,ext e⟩

def send (x : A.I.H n) : A.J.H n :=
  via (show Via .id A.I A.J from A.p) x

theorem take_send (x : A.I.H n) :
    A.J.take (A.send x) = A.I.take x ≫ dcl A.p :=
  congrArg (· ≫ dcl A.p) (id_pb _)

theorem ker (x : A.J.H n) : A.δ n x = 0 ↔ x ∈ Set.range A.send := by
  constructor
  · intro z
    obtain ⟨s,d,e⟩ := A.ses.triangle.right.lift_deg A.ses.right.deg_dcl (deg x)
      (congrArg A.take z)
    exact ⟨⟨⟨s, d.cast (by omega)⟩⟩, ext ((A.take_send _).trans e)⟩
  · rintro ⟨y,rfl⟩
    apply ext
    change _ ≫ A.ses.δ = 0
    rw [A.take_send, Category.assoc, A.ses.comp_δ, comp_zero]

theorem injective (n) : Function.Injective (A.δ (n+1)) := by
  refine (injective_iff_map_eq_zero _).mpr fun x z ↦ ?_
  obtain ⟨y,rfl⟩ := (A.ker x).mp z
  apply ext
  rw [A.take_send, A.van (deg y), zero_comp, map_zero]

theorem exact (x : A.J.H 0) :
    A.δ 0 x = 0 ↔ A.J.gl x ∈ Set.range ((simple A.p).app .id) := by
  have k (y : A.I.H 0) :
      A.J.gl (A.send y) = (simple A.p).app .id (A.I.gl y) :=
    gl_via _ y
  rw [A.ker]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,(k y).symm⟩
  · rintro ⟨z,h⟩
    obtain ⟨y,rfl⟩ := A.I.gl.surjective z
    exact ⟨y,A.J.gl.injective ((k y).trans h)⟩

end Obj

def book (X : Land) : Book X where
  Obj := Obj X
  S A := sheet A.obj
  sep _ := sep
  I := Obj.I
  J := Obj.J
  i A := simple A.i
  p A := simple A.p
  pair A := pair A.ses A.soft
  H := Obj.H
  gl := Obj.gl
  δ := Obj.δ
  acyc := Obj.acyc
  onto := Obj.onto
  exact := Obj.exact
  inj := Obj.injective

namespace Obj

def page (A : Obj X) : Page X := ⟨book X,A⟩

variable {a : Slide X} {A B : Obj X}

def run (u : Via a A B) : Path a A.page.S B.page.S := path a u

theorem transfer_eq (n : ℕ) (u : Via a A B) (x : A.H n) :
    transfer n (run u) x = via u x := by
  induction n generalizing A B with
  | zero =>
    exact B.gl.injective ((transfer_gl (run u) x).trans (gl_via u x).symm)
  | succ n ih =>
    obtain ⟨y,rfl⟩ := A.onto n x
    have s := A.ses.rp a.f
    obtain ⟨v,l⟩ := B.inj.extend s.left.deg s.monic (B.i.comp u)
    have z : (B.p.comp v).comp (rp a.f A.i) = 0 := by
      rw [raw.comp_assoc,l,← raw.comp_assoc,B.ses.zero, raw.zero_comp]
    obtain ⟨w,r⟩ := s.exists_desc z
    change Via a A.I B.I at v
    change Via a A.J B.J at w
    let f : Lift (run u) :=
      ⟨run v, run w, fun T x ↦
        congrArg (fun h ↦ (path a h).app T x) l,
        fun T x ↦ congrArg (fun h ↦ (path a h).app T x) r⟩
    refine (transfer_δ n f y).trans ?_
    refine (congrArg (B.δ n) (ih w y)).trans ?_
    apply ext
    change (pb a.f (A.J.take y) ≫ dcl w) ≫ B.ses.δ = pb a.f (A.J.take y ≫ A.ses.δ) ≫ dcl u
    rw [pb_comp, A.ses.pb_δ, Category.assoc, Category.assoc,
      s.δ_nat₀ B.ses (closed u) (closed v) (closed w) l r]

end Obj

def constObj (X : Land) (D : Ab.{0}) : Obj X :=
  ⟨constant X D, constant_rawSingle _ _⟩

def cpage (X : Land) (D : Ab.{0}) :
    Constant (big D) (constObj X D).page.S := isConstant X D

variable (D : Ab.{0}) (a : Slide X)

def shift : Obj.Via a (constObj X D) (constObj X D) := rid (constant X D)

theorem pres : (cpage X D).Pres (cpage X D) (Obj.run (shift D a)) :=
  fun _ _ ↦ rfl

theorem shift_eq (n : ℕ) (x : (constObj X D).H n) :
    (constObj X D).take (transfer n (Obj.run (shift D a)) x) =
      pb a.f ((constObj X D).take x) := by
  rw [Obj.transfer_eq]
  change pb a.f ((constObj X D).take x) ≫ dcl (rid _) = _
  rw [dcl_rid, Category.comp_id]

end Local
end BSD.Moon.Screen

end OAI.NumberTheory.BirchSwinnertonDyer
