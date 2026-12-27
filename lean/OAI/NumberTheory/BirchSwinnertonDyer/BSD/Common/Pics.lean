module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-!
# Picard groups for class computations

We use isomorphism classes when coherence need not be tracked, e.g.
in the setting of the theorem of the cube, where rigidity controls
the remaining coherence issues.

We also introduce the group of variables `G.Var X`: X-points of G
when X need not be affine. For instance `(x+y).pullCls c` is the
evaluation of class c at x+y.
-/

open CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Sch R}

def LineBundle.setoid (X : Sch R) : Setoid (LineBundle X) where
  r L M := Nonempty (L.Iso M)
  iseqv := ⟨fun _ => ⟨.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩

def Sch.Pics (X : Sch R) := Quotient (LineBundle.setoid X)

namespace LineBundle

def cl (L : LineBundle X) : X.Pics := Quotient.mk _ L

variable {L M : LineBundle X}

lemma cl_eq : L.cl = M.cl ↔ Nonempty (L.Iso M) := Quotient.eq

lemma Iso.cl (e : L.Iso M) : L.cl = M.cl := cl_eq.mpr ⟨e⟩

end LineBundle

namespace Sch.Pics

@[elab_as_elim]
lemma induction {P : X.Pics → Prop} (c : X.Pics) (h : ∀ L : LineBundle X, P L.cl) :
    P c := Quotient.inductionOn c h

def rep (c : X.Pics) : LineBundle X := Quotient.out c

@[simp] lemma cl_rep (c : X.Pics) : c.rep.cl = c := Quotient.out_eq c

instance : Zero X.Pics := ⟨(1 : LineBundle X).cl⟩

instance : Add X.Pics := ⟨Quotient.map₂ (· * ·)
  (fun _ _ ⟨e⟩ _ _ ⟨d⟩ => ⟨e.tensor d⟩)⟩

instance : Neg X.Pics := ⟨Quotient.map (·⁻¹) (fun _ _ ⟨e⟩ => ⟨e.dual⟩)⟩

open LineBundle.Iso in
instance : AddCommGroup X.Pics where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by
    induction a using induction; induction b using induction; induction c using induction
    exact (assoc ..).cl
  add_comm a b := by
    induction a using induction; induction b using induction; exact (LineBundle.Iso.comm ..).cl
  zero_add a := by induction a using induction; exact (lid ..).cl
  add_zero a := by induction a using induction; exact (rid ..).cl
  neg_add_cancel a := by induction a using induction; exact (invMul ..).cl

end Sch.Pics

namespace Sch

def NatHom.pullCls (u : X ⟶ Y) : Y.Pics →+ X.Pics where
  toFun := Quotient.map (·.pull u) (fun _ _ ⟨e⟩ => ⟨e.pull u⟩)
  map_zero' := rfl
  map_add' x y := by induction x using Pics.induction; induction y using Pics.induction; rfl

def bcCls (X : Sch R) (a : R →+* S) : X.Pics →+ (X.bc a).Pics where
  toFun := Quotient.map (·.bc a) (fun _ _ ⟨e⟩ => ⟨e.bc a⟩)
  map_zero' := rfl
  map_add' x y := by induction x using Pics.induction; induction y using Pics.induction; rfl

@[simp] lemma id_pullCls (p : X.Pics) :
    (𝟙 X : X ⟶ X).pullCls p = p := by induction p using Pics.induction; rfl

@[simp] lemma pullCls_pullCls (u : X ⟶ Y) (v : Y ⟶ Z) (p : Z.Pics) :
    u.pullCls (v.pullCls p) = (u ≫ v).pullCls p := by induction p using Pics.induction; rfl

lemma id_bcCls (p : X.Pics) : X.bcCls (.id R) p = p := by induction p using Pics.induction; rfl

lemma bcCls_bcCls (a : R →+* S) (b : S →+* T) (p : X.Pics) :
    (X.bc a).bcCls b (X.bcCls a p) = X.bcCls (b.comp a) p := by
  induction p using Pics.induction; rfl

@[simp] lemma bcCls_pullCls (u : X ⟶ Y) (a : R →+* S) (p : Y.Pics) :
    X.bcCls a (u.pullCls p) = (u.bc a).pullCls (Y.bcCls a p) := by
  induction p using Pics.induction; rfl

end Sch

namespace LineBundle

variable (L M : LineBundle X)

@[simp] lemma cl_one : (1 : LineBundle X).cl = 0 := rfl

@[simp] lemma cl_mul : (L * M).cl = L.cl + M.cl := rfl

@[simp] lemma cl_inv : (L⁻¹).cl = - L.cl := rfl

@[simp] lemma cl_pow (n : ℕ) : (L ^ n).cl = n • L.cl := by
  induction n <;> simp [LineBundle.pow_zero, LineBundle.pow_succ, add_smul, *]

@[simp] lemma cl_pull (u : Y ⟶ X) : (L.pull u).cl = u.pullCls L.cl := rfl

@[simp] lemma cl_bc (a : R →+* S) : (L.bc a).cl = X.bcCls a L.cl := rfl

lemma cl_eq_zero : L.cl = 0 ↔ Nonempty (L.Iso 1) := cl_eq

end LineBundle

namespace GS

/-- Variable point of G indexed by scheme X. -/
structure Var (G : GS R) (X : Sch R) where
  app {S : Type} [CommRing S] (f : R →+* S) : X.pt f → G.pt f
  naturality {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (i : S →+* T) (h : i.comp f = g) (x : X.pt f) :
    app g (X.map i h x) = G.map i h (app f x)

namespace Var

variable {G H : GS R} (a b : G.Var X)

@[ext] lemma ext {a b : G.Var X}
    (h : ∀ {S : Type} [CommRing S] (f : R →+* S) (x : X.pt f),
      a.app f x = b.app f x) : a = b := by
  cases a; cases b; congr; funext S _ f x; exact h _ _

def mor : X ⟶ G.space := ⟨a.app, a.naturality⟩

def ofMor (u : X ⟶ G.space) : G.Var X := ⟨u.app, u.naturality⟩

instance : Zero (G.Var X) := ⟨⟨fun _ _ => 0, by intros; simp⟩⟩

instance : Add (G.Var X) := ⟨fun a b =>
  ⟨fun f x => a.app f x + b.app f x, by intros; simp [naturality]⟩⟩

instance : Neg (G.Var X) := ⟨fun b =>
  ⟨fun f x => -b.app f x, by intros; simp [naturality]⟩⟩

instance : Sub (G.Var X) := ⟨fun a b =>
  ⟨fun f x => a.app f x - b.app f x, by intros; simp [naturality]⟩⟩

instance : SMul ℕ (G.Var X) := ⟨fun a b =>
  ⟨fun f x => a • b.app f x, by intros; simp [naturality]⟩⟩

instance : SMul ℤ (G.Var X) := ⟨fun a b =>
  ⟨fun f x => a • b.app f x, by intros; simp [naturality]⟩⟩

instance : AddCommGroup (G.Var X) := Function.Injective.addCommGroup
  (fun (a : G.Var X) (S : Type) (_ : CommRing S) => @a.app S _)
  (fun _ _ h => ext (fun f x => congr($(h) _ _ f x)))
  rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

variable (f : R →+* S) (x : X.pt f)

lemma mor_app : a.mor.app f x = a.app f x := rfl

@[simp] lemma ofMor_mor : ofMor a.mor = a := rfl

@[simp] lemma mor_ofMor (u : X ⟶ G.space) : (ofMor u).mor = u := rfl

@[simp] lemma zero_app : (0 : G.Var X).app f x = 0 := rfl

@[simp] lemma add_app : (a+b).app f x = a.app f x + b.app f x := rfl

@[simp] lemma neg_app : (-a).app f x = - a.app f x := rfl

@[simp] lemma sub_app : (a-b).app f x = a.app f x - b.app f x := rfl

@[simp] lemma nsmul_app (n : ℕ) : (n • a).app f x = n • a.app f x := rfl

@[simp] lemma zsmul_app (n : ℤ) : (n • a).app f x = n • a.app f x := rfl

def pullCls : G.space.Pics →+ X.Pics := a.mor.pullCls

def precomp (u : X ⟶ Y) : G.Var Y →+ G.Var X where
  toFun a := ofMor (u ≫ a.mor)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma precomp_app (u : X ⟶ Y) (a : G.Var Y) :
    (precomp u a).app f x = a.app f (u.app f x) := rfl

@[simp] lemma pull_pullCls (u : Y ⟶ X) (p : G.space.Pics) :
    u.pullCls (a.pullCls p) = (precomp u a).pullCls p :=
  Sch.pullCls_pullCls u a.mor p

@[simp] lemma pullCls_pullCls (v : H.Var G.space) (p : H.space.Pics) :
    a.pullCls (v.pullCls p) = (precomp a.mor v).pullCls p :=
  pull_pullCls v _ p

@[simp] lemma pullCls_pull (u : G.space ⟶ Y) (p : Y.Pics) :
    a.pullCls (u.pullCls p) = (a.mor ≫ u).pullCls p :=
  Sch.pullCls_pullCls ..

@[simp] lemma precomp_id : precomp (𝟙 X) a = a := rfl

@[simp] lemma precomp_precomp (u : Y ⟶ X) (v : Z ⟶ Y) :
    precomp v (precomp u a) = precomp (v ≫ u) a := rfl

def baseChange (f : R →+* S) : G.Var X →+ (G.bc f).Var (X.bc f) where
  toFun a := ofMor (a.mor.bc f)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma bcCls_pull (p : G.space.Pics) :
    X.bcCls f (a.pullCls p) =
      (baseChange f a).pullCls (G.space.bcCls f p) :=
  Sch.bcCls_pullCls _ _ _

@[simp] lemma bc_precomp (u : Y ⟶ X) :
    baseChange f (precomp u a) = precomp (u.bc f) (baseChange f a) := rfl

def push (u : G ⟶ H) : G.Var X →+ H.Var X where
  toFun a := ofMor (a.mor ≫ u.space)
  map_zero' := ext fun f _ => map_zero (u.app f)
  map_add' _ _ := ext fun f _ => map_add (u.app f) _ _

@[simp] lemma push_app (u : G ⟶ H) : (push u a).app f x = u.app f (a.app f x) := rfl

@[simp] lemma precomp_push (u : G ⟶ H) (v : Y ⟶ X) :
    precomp v (push u a) = push u (precomp v a) := rfl

@[simp] lemma bc_push (u : G ⟶ H) :
    baseChange f (push u a) = push (u.bc f) (baseChange f a) := rfl

lemma push_pullCls (u : G ⟶ H) (p : H.space.Pics) :
    (push u a).pullCls p = a.pullCls (u.space.pullCls p) :=
  (a.pullCls_pull u.space p).symm

def const : G.pts R →+ G.Var X where
  toFun y := {
    app := fun f _ => G.map f (g := f) rfl y
    naturality := by intro _ _ _ _ f g i h x; subst g; rw [G.map_map] }
  map_zero' := ext fun _ _ => map_zero _
  map_add' _ _ := ext fun _ _ => map_add _ _ _

@[simp] lemma const_app (y : G.pts R) : (const y).app f x = G.map f rfl y := rfl

@[simp] lemma precomp_const (u : Y ⟶ X) (y : G.pts R) :
    precomp u (const y) = const y := rfl

@[simp] lemma bc_const (y : G.pts R) :
    baseChange (X := X) f (const y) =
      const (G := G.bc f) (G.map f rfl y) :=
  ext fun g _ => (G.map_map f (g := f) rfl g rfl y).symm

variable (G X)

def gen : G.Var G.space := ofMor (𝟙 _)
def fst (G : GS R) (X : Sch R) : G.Var (G.space.prod X) := ofMor (Sch.prodFst ..)
def snd : G.Var (X.prod G.space) := ofMor (Sch.prodSnd ..)

variable {G X}

@[simp] lemma gen_app (y : G.pt f) : (gen G).app f y = y := rfl

@[simp] lemma gen_pullCls (p : G.space.Pics) : (gen G).pullCls p = p :=
  Sch.id_pullCls p

@[simp] lemma precomp_gen : precomp a.mor (gen G) = a := rfl

@[simp] lemma fst_app (y : (G.space.prod X).pt f) : (fst G X).app f y = y.1 := rfl

@[simp] lemma snd_app (y : (X.prod G.space).pt f) : (snd X G).app f y = y.2 := rfl

@[simp] lemma precomp_lift_fst (u : X ⟶ Y) :
    precomp (Sch.prodLift a.mor u) (fst G Y) = a := rfl

@[simp] lemma precomp_lift_snd (u : X ⟶ Y) :
    precomp (Sch.prodLift u a.mor) (snd Y G) = a := rfl

lemma bc_gen (G : GS R) :
    baseChange f (gen G) = gen (G.bc f) := rfl

lemma bc_fst (G : GS R) (X : Sch R) :
    baseChange f (fst G X) = fst (G.bc f) (X.bc f) := rfl

lemma bc_snd (X : Sch R) (G : GS R) :
    baseChange f (snd X G) = snd (X.bc f) (G.bc f) := rfl

end Var

/-- Multiplicative / primitive line bundle class. -/
def Primitive (G : GS R) (p : G.space.Pics) : Prop :=
  ∀ {X : Sch R} (a b : G.Var X), (a+b).pullCls p = a.pullCls p + b.pullCls p

namespace Primitive

open Var

variable {G : GS R} {p q : G.space.Pics}

/-- It suffices to test on the two tautological variables. -/
lemma of_prod
    (h : (fst G _ + snd _ G).pullCls p = (fst G _).pullCls p + (snd _ G).pullCls p) :
    G.Primitive p := by
  intro X a b
  simpa using congrArg (Sch.prodLift a.mor b.mor).pullCls h

lemma bc (h : G.Primitive p) (f : R →+* S) :
    (G.bc f).Primitive (G.space.bcCls f p) := by
  apply of_prod
  have e := congrArg ((G.space.prod G.space).bcCls f) (h (fst G _) (snd _ G))
  simp only [map_add, bcCls_pull] at e
  exact e

lemma zero_pull (h : G.Primitive p) : (0 : G.Var X).pullCls p = 0 :=
  by simpa using (h (0 : G.Var X) 0).symm

def eval (h : G.Primitive p) (X : Sch R) : G.Var X →+ X.Pics where
  toFun a := a.pullCls p
  map_zero' := h.zero_pull
  map_add' := h

lemma neg_pull (h : G.Primitive p) (a : G.Var X) :
    (-a).pullCls p = - a.pullCls p :=
  map_neg (h.eval X) a

lemma add (hp : G.Primitive p) (hq : G.Primitive q) : G.Primitive (p+q) := by
  intro _ a b
  simp [hp a b,hq a b,add_add_add_comm]

lemma neg (hp : G.Primitive p) : G.Primitive (-p) := by
  intro _ a b
  simp only [map_neg,hp a b,neg_add_rev]
  exact add_comm ..

lemma pull {H : GS R} (h : G.Primitive p) (u : H ⟶ G) :
    H.Primitive (u.space.pullCls p) := by
  intro X a b
  simp only [← push_pullCls,map_add]
  exact h ..

end Primitive
end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
