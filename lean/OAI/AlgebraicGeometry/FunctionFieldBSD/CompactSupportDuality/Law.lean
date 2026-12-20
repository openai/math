module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.AGp
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomOver
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Gen
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PB

/-!
# Laws on p-based local rings

Mini-framework to make all pocket diagrams using local point
operations. We work with groups presented with coordinates
(`Album`; either identity, or coordinates on units, scalars or
columns). A `Lead` is an operation, on such points, natural on
the subcategory of local rings with p-basis {t}, all transitions.

At stalks this gives a sheaf morphism on any suitable regular
scheme, in particular the Laurent line and at the ends. We
package that induced morphism too (`Law`), so that all diagrams
can be evaluated in local coordinates.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type} [CommRing R] [CommRing S]

structure Album (p : ℕ) [Fact p.Prime] where
  gp : AGp (Sp (G p))
  val {R : Type} [CommRing R] (s : G p →+* R) : AddCommGrpCat
  code {R : Type} [CommRing R] (s : G p →+* R) : gp.atPt s ≃+ val s

  move {R S : Type} [CommRing R] [CommRing S] {s : G p →+* R} {t : G p →+* S}
    (φ : R →+* S) (e : φ.comp s = t) : val s →+ val t
  natural {R S : Type} [CommRing R] [CommRing S] {s : G p →+* R} {t : G p →+* S}
    (φ : R →+* S) (e : φ.comp s = t) (x : gp.atPt s) :
    code t (gp.mapPt φ e x) = move φ e (code s x)

/-- Present by identity coordinates. -/
abbrev plain (Y : AGp (Sp (G p))) : Album p where
  gp := Y
  val s := .of (Y.atPt s)
  code _ := .refl _
  move := Y.mapPt
  natural _ _ _ := rfl

abbrev Seed (s : G p →+* R) :=
  Syn.PB p (s (LaurentPolynomial.T 1))

omit [Fact p.Prime] in
lemma seed_move {s : G p →+* R} {t : G p →+* S}
    (φ : R →+* S) (e : φ.comp s = t) :
    φ (s (LaurentPolynomial.T 1)) = t (LaurentPolynomial.T 1) := by subst t; rfl

structure Lead (A B : Album p) where
  act {R : Type} [CommRing R] [IsLocalRing R] {s : G p →+* R}
    (h : Seed s) : A.val s →+ B.val s
  move {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    {s : G p →+* R} {t : G p →+* S}
    (h : Seed s) (k : Seed t) (φ : R →+* S) (e : φ.comp s = t)
    (x : A.val s) : act k (A.move φ e x) = B.move φ e (act h x)


namespace Album

variable (A : Album p)

def lens {q : (Sp (G p)).pt R} {s} (e : Sp.pt s = q) :
    A.gp.pt q ≃+ A.val s :=
  e ▸ A.code s

lemma lens_move {q : (Sp (G p)).pt R} {s} (e : Sp.pt s = q)
    {q' : (Sp (G p)).pt S} {t} (e' : Sp.pt t = q')
    (φ : R →+* S) (h : q.map φ = q') (h' : φ.comp s = t) (x : A.gp.pt q) :
    A.lens e' (A.gp.map φ h x) = A.move φ h' (A.lens e x) := by
  subst q; subst q'; exact A.natural φ h' x

end Album

variable {A B D : Album p}
variable {X Y : Scheme.{0}} {s : X ⟶ Sp (G p)} {t : Y ⟶ Sp (G p)}

def mark (s : X ⟶ Sp (G p)) (x : X.GeomPt) : G p →+* x.O :=
  (s.pt x.locPoint).toRingHom

omit [Fact p.Prime] in
lemma marked (s : X ⟶ Sp (G p)) (x : X.GeomPt) :
    Sp.pt (mark s x) = s.pt x.locPoint := Sp.pt_toRingHom _

omit [Fact p.Prime] in
lemma compatible {q : (Sp (G p)).pt R} {s} (e : Sp.pt s = q)
    {q' : (Sp (G p)).pt S} {t} (e' : Sp.pt t = q')
    (φ : R →+* S) (h : q.map φ = q') : φ.comp s = t := by
  subst q; subst q'
  rw [Sp.pt_map] at h
  simpa using congrArg Scheme.pt.toRingHom h


structure Locus (s : X ⟶ Sp (G p)) : Prop where
  noeth : IsLocallyNoetherian X
  regular (x : X) : IsRegularLocalRing (X.Os x)
  rooted (x : X.GeomPt) : Seed (mark s x)

abbrev Album.stamp (A : Album p) (s : X ⟶ Sp (G p)) (x : X.GeomPt) :
    (A.gp.et s).stalk x ≃+ A.val (mark s x) :=
  A.lens (marked s x)

lemma Album.stamp_move {x : X.GeomPt} {y : Y.GeomPt}
    (A : Album p) (φ : x.O →+* y.O)
    (e : (s.pt x.locPoint).map φ = t.pt y.locPoint)
    (a : (A.gp.et s).stalk x) :
    A.stamp t y (A.gp.map φ e a) =
      A.move φ (compatible (marked ..) (marked ..) φ e) (A.stamp s x a) :=
  A.lens_move _ _ _ _ _ _

structure Law (A B : Album p) extends Lead A B where
  et {X : Scheme.{0}} {s : X ⟶ Sp (G p)}
    (h : Locus s) : (A.gp.et s).Hom (B.gp.et s)
  stamp {X : Scheme.{0}} {s : X ⟶ Sp (G p)}
    (h : Locus s) (x : X.GeomPt) (a : (A.gp.et s).stalk x) :
    B.stamp s x ((et h).app x a) =
      act (h.rooted x) (A.stamp s x a)


def stitch (f : Lead A B) (h : Locus s) (x : X.GeomPt) :
    (A.gp.et s).stalk x →+ (B.gp.et s).stalk x :=
  (B.stamp s x).symm.toAddMonoidHom.comp
    ((f.act (h.rooted x)).comp (A.stamp s x).toAddMonoidHom)

lemma stamp_stitch (f : Lead A B) (h : Locus s)
    (x : X.GeomPt) (a : (A.gp.et s).stalk x) :
    B.stamp s x (stitch f h x a) = f.act (h.rooted x) (A.stamp s x a) :=
  AddEquiv.apply_symm_apply ..

def Law.make (f : Lead A B) : Law A B where
  toLead := f
  et {X s} h :=
    { app := stitch f h
      map := by
        have := h.noeth
        have := h.regular
        refine Sheets.map_of_gen _ (fun _ _ => B.gp.et_gen_injective _) _ _
          (fun x y g a => ?_)
        apply (B.stamp s y).injective
        rw [stamp_stitch, AGp.et_gen, AGp.et_gen,
          Album.stamp_move, stamp_stitch, Album.stamp_move]
        exact (f.move ..).symm }
  stamp := stamp_stitch f


namespace Law

lemma pull (f : Law A B) (hs : Locus s) (ht : Locus t)
    (u : Y ⟶ X) (e : u ≫ s = t) :
    (B.gp.etPull u e).comp (f.et hs).arrow =
      (f.et ht).arrow.comp (A.gp.etPull u e) := by
  refine AbSh.Arrow.ext ((Geom.id_comp _).trans (Geom.comp_id _).symm)
    fun y => heq_of_eq (AddMonoidHom.ext fun a => ?_)
  change (A.gp.et s).stalk (OverPoint.push y u) at a
  change B.gp.map _ (AGp.etPullPt u e y) ((f.et hs).app _ a) =
    (f.et ht).app y (A.gp.map _ (AGp.etPullPt u e y) a)
  apply (B.stamp t y).injective
  rw [f.stamp, Album.stamp_move, Album.stamp_move, f.stamp]
  exact (f.move ..).symm


def comp (f : Law B D) (g : Law A B) : Law A D where
  act h := (f.act h).comp (g.act h)
  move h k φ e a := by rw [AddMonoidHom.comp_apply, g.move h, f.move h]; rfl
  et h := (f.et h).comp (g.et h)
  stamp h x a := (f.stamp h x _).trans (congrArg _ (g.stamp h x a))

def zero (A B : Album p) : Law A B where
  act _ := 0
  move _ _ _ _ _ := (map_zero _).symm
  et _ := 0
  stamp _ _ _ := map_zero _

def add (f g : Law A B) : Law A B where
  act h := f.act h + g.act h
  move h k φ e a := by
    rw [AddMonoidHom.add_apply, f.move h, g.move h, ← map_add]; rfl
  et h := f.et h + g.et h
  stamp h x a := by
    change B.stamp _ _ (_ + _) = _
    rw [map_add, f.stamp, g.stamp]
    rfl


section

variable (f : A.gp ⟶ B.gp)
  (F : ∀ {R : Type} [CommRing R] (s : G p →+* R), A.val s →+ B.val s)
  (hF : ∀ {R : Type} [CommRing R] (s : G p →+* R) (x : A.gp.atPt s),
    B.code s (f.pt _ x) = F s (A.code s x))

include hF in
lemma lens_hom {q : (Sp (G p)).pt R} {r} (e : Sp.pt r = q)
    (x : A.gp.pt q) :
    B.lens e (f.pt _ x) = F r (A.lens e x) := by subst q; exact hF ..

def modeled (hF : ∀ {R : Type} [CommRing R] (s : G p →+* R) (x : A.gp.atPt s),
    B.code s (f.pt _ x) = F s (A.code s x)) : Law A B where
  act _ := F _
  move {R S} _ _ _ _ {s t} _ _ φ e x := by
    obtain ⟨x,rfl⟩ := (A.code s).surjective x
    rw [← hF, ← A.natural, ← hF, AGp.Hom.pt_mapPt, B.natural]
  et _ := f.et _
  stamp _ _ x := lens_hom f F hF _ x

end


def raw {A B : AGp (Sp (G p))} (f : A ⟶ B) : Law (plain A) (plain B) :=
  modeled f (fun _ => f.pt _) (by intros; rfl)

def id (A : Album p) : Law A A :=
  modeled (𝟙 _) (fun _ => .id _) (by intros; rfl)

lemma et_eq (f g : Law A B)
    (eq : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : G p →+* R}
      (h : Seed s) (a : A.val s), f.act h a = g.act h a)
    (hs : Locus s) :
    f.et hs = g.et hs := by
  refine AbSh.Hom.app_injective (funext fun x => AddMonoidHom.ext fun a =>
    (B.stamp _ _).injective ?_)
  rw [stamp, stamp, eq]

end Law


end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
