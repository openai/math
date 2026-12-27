module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Show
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Coin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Opens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Identity

/-!
# Calibration and strict coefficients

Identify the client coefficients (`Lyrics`) with primitive cohomologies
on a show with exposure. The calibration can be at:

* internal settings (`Tuning.low`) directly adapted to the span
  calculation; or
* a setting with spectator pins restored (i.e., back to the all-positive
  baseline for vacua & joint terms, and the positive baseline on later
  axes for negative terms), related by connectors.

For P6, we use that certain coefficients in the construction
lift strictly to arrows in the decorated category. We formulate this
using `Credits`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Dawn

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P4.Snake BSD.P4.Maneuver

/-- The coefficient opposite positive degree n. -/
@[ext]
structure Notehead (T : Theme) (p n : ℤ) where
  a : ℝ
  mem : a ∈ T.A
  note_eq : note T p a = n

/-- Calibration timing at one cell (negative primitive or vacuum). -/
@[ext]
structure Beat (T : Theme) (p : ℤ) where
  t : Form
  here : Here T.A t
  n : ℤ
  joint : ℤ
  eq : p+n=joint

structure Tuning (T : Theme) (p : ℤ) where
  vac : Beat T p
  back {n} : Notehead T p n → Beat T p

def d (T : Theme) : ℤ := T.A.card

def Tuning.low (T : Theme) (p : ℤ) : Tuning T p where
  vac := ⟨0, .zero, d T, p+d T, rfl⟩
  back {n} a := ⟨T.scene.prev T.A a.a, .prev a.mem, d T-n, p+(d T-n), rfl⟩


lemma even_d (T : Theme) : Even (d T) := T.trio.evenA.map (Int.ofNatHom)

variable {T : Theme} {p : ℤ} {o : Pit}

instance (n) : Subsingleton (Notehead T p n) where
  allEq a b := by
    refine Notehead.ext ((idx_eq_iff a.mem b.mem).mp ?_)
    have := a.note_eq.trans b.note_eq.symm
    unfold note at this
    omega

lemma Lyrics.off {k} (x : Lyrics T k p) {n} (h : ¬Nonempty (Notehead T p n)) :
    IsZero (x.back n) :=
  x.silence n fun a ha e => h ⟨⟨a,ha,e⟩⟩

abbrev Credit (A : Room) (x : A.P) := Decor A.O (A.rep.obj x)

/-- Credits for the vacuum terms. -/
structure Tips (x : Lyrics T o.key p) where
  u : Credit (o.room .ba) x.u
  w : Credit (o.room .al) x.w

/-- Credits for a negative term and pairs with that term. -/
structure Staff (x : Lyrics T o.key p) (n : ℤ) where
  neg : Credit (o.room .a) (x.back n)
  ba (s : Faces T.B) :
    Credit (o.room .ba) ((o.key.μ .ba).obj (x.right.faces.obj s) (x.back n))
  al (s : Faces T.L) :
    Credit (o.room .al) ((o.key.μ .al).obj (x.back n) (x.left.faces.obj s))

structure Credits (x : Lyrics T o.key p) where
  vac : Tips x
  back {n} : Notehead T p n → Staff x n

section
variable {A C : Type*} [Category* A] [Category* C] {F : A ⥤ C} {X Y : C}

def Same (d d' : Decor F X) : Prop := d.Fits d' (𝟙 X)

namespace Same

variable {d d' d'' : Decor F X}

lemma refl (d : Decor F X) : Same d d := d.fits_id

lemma trans (h : Same d d') (k : Same d' d'') : Same d d'' :=
  by simpa [Same] using Decor.Fits.comp h k

variable [F.ReflectsIsomorphisms]

lemma symm (h : Same d d') : Same d' d := Decor.Fits.symm h

lemma change {e e' : Decor F Y} (h : Same d d') (k : Same e e') {f : X ⟶ Y}
    (p : d.Fits e f) : d'.Fits e' f := by
  simpa using Decor.Fits.comp h.symm (p.comp k)

end Same
end

section
variable {x : Lyrics T o.key p}

structure Tips.Equal (i j : Tips x) : Prop where
  u : Same i.u j.u
  w : Same i.w j.w

structure Staff.Equal {n} (i j : Staff x n) : Prop where
  neg : Same i.neg j.neg
  ba (s) : Same (i.ba s) (j.ba s)
  al (s) : Same (i.al s) (j.al s)

lemma Tips.Equal.refl (u : Tips x) : u.Equal u := ⟨.refl _, .refl _⟩

lemma Staff.Equal.refl {n} (i : Staff x n) : i.Equal i :=
  ⟨.refl _, fun _ => .refl _, fun _ => .refl _⟩

lemma Tips.Equal.trans {i j k : Tips x} (h : i.Equal j) (k' : j.Equal k) : i.Equal k :=
  ⟨h.u.trans k'.u, h.w.trans k'.w⟩

lemma Staff.Equal.trans {n} {i j k : Staff x n} (h : i.Equal j) (k' : j.Equal k) : i.Equal k :=
  ⟨h.neg.trans k'.neg, fun s => (h.ba s).trans (k'.ba s),
    fun s => (h.al s).trans (k'.al s)⟩

namespace Credits

structure Equal (i j : Credits x) : Prop where
  vac : i.vac.Equal j.vac
  back {n} (a : Notehead T p n) : (i.back a).Equal (j.back a)

variable (c : Credits x)

/-- The three kinds of coefficient maps lift to decorated arrows,
i.e., in applications, they respect the actions present. -/
structure Strict (f : x.factors) : Prop where
  neg {n} (a : Notehead T p (n+1)) (b : Notehead T p n) :
    (c.back a).neg.Fits (c.back b).neg ((o.room .a).rep.map (f.δ n))
  co {n} (a : Notehead T p n) (s : Faces T.B) :
    c.vac.u.Fits ((c.back a).ba s) ((o.room .ba).rep.map (x.inFace f n s))
  ev {n} (a : Notehead T p n) (s : Faces T.L) :
    ((c.back a).al s).Fits c.vac.w ((o.room .al).rep.map (x.outFace f n s))

def Encore : Prop := ∃ f, x.Turns f ∧ c.Strict f

variable {c} {c' : Credits x}

lemma Equal.travel (h : c.Equal c') {f} (k : c.Strict f) : c'.Strict f where
  neg a b := (h.back a).neg.change (h.back b).neg (k.neg a b)
  co a s := h.vac.u.change ((h.back a).ba s) (k.co a s)
  ev a s := ((h.back a).al s).change h.vac.w (k.ev a s)

lemma Equal.encore (h : c.Equal c') : c.Encore → c'.Encore :=
  fun ⟨f,t,k⟩ => ⟨f,t,h.travel k⟩

end Credits
end

/-! Calibration. Split into positive coefficients, calibration at
vacuum & endpoints, calibration per negative term. -/

section

open _root_.HomologicalComplex HomologicalComplex

variable {I : Type*} [Category* I]

structure Stamps (A : Room) (U : I ⥤ A.P) (X : I ⥤ A.View) (q : ℤ) where
  cell (i : I) : Stamp A (U.obj i) (X.obj i) q
  comm {i j} (f : i ⟶ j) :
    A.rep.map (U.map f) ≫ (cell j).iso.hom =
      (cell i).iso.hom ≫ homologyMap (X.map f) q

attribute [reassoc] Stamps.comm

namespace Stamps
variable {A : Room} {U : I ⥤ A.P} {X X' : I ⥤ A.View} {q : ℤ}
  (c : Stamps A U X q)

def nat : U ⋙ A.rep ≅ X ⋙ homologyFunctor _ _ q :=
  NatIso.ofComponents (fun i => (c.cell i).iso) c.comm

def move (f : X ≅ X') : Stamps A U X' q where
  cell i := (c.cell i).move (f.app i)
  comm {i j} g := by
    rw [Stamp.move_hom, Stamp.move_hom, c.comm_assoc]
    simp only [Category.assoc, Iso.app_hom, ← homologyMap_comp]
    rw [f.hom.naturality]

end Stamps
end

variable (D : Show T o) (x : Lyrics T o.key p) in
structure Wings where
  left : Stamps _ x.left.faces D.Lpix p
  right : Stamps _ x.right.faces D.Bpix p

variable {D : Show T o} {x : Lyrics T o.key p}

structure Ends (e : D.Exposure) (v : Wings D x) (b : Beat T p) where
  u : Stamp _ x.u (D.upix b.t) b.n
  w : Stamp _ x.w (D.wpix b.t) b.n
  joint : Stamps _ x.joint.faces (D.Ypix b.t) b.joint
  left (s) : Stamp.Cross (o.merge T .bal).rev (v.left.cell s) u
    ((joint.cell _).along (x.r.bell s)) (e.left b.here s).hom
  right (s) : Stamp.Cross (o.merge T .bal').forward (v.right.cell s) w
    ((joint.cell _).along (x.s.bell s)) (e.right b.here s).hom

structure Node (e : D.Exposure) (v : Wings D x) {n : ℤ}
    (a : Notehead T p n) (b : Beat T p) where
  neg : Stamp _ (x.back n) (D.Apix a.mem b.t) b.n
  ba (s : Faces T.B) :
    Stamp _ ((o.key.μ .ba).obj (x.right.faces.obj s) (x.back n))
      ((D.BApix a.mem b.t).obj s) b.joint
  al (s : Faces T.L) :
    Stamp _ ((o.key.μ .al).obj (x.back n) (x.left.faces.obj s))
      ((D.ALpix a.mem b.t).obj s) b.joint
  left (s) : Stamp.Cross (o.merge T .al).rev (v.left.cell s) neg
    (al s) (e.al a.mem b.here s).hom
  right (s) : Stamp.Cross (o.merge T .ba).forward (v.right.cell s) neg
    (ba s) (e.ba a.mem b.here s).hom


structure Calibration (e : D.Exposure) (x : Lyrics T o.key p) (u : Tuning T p) where
  wings : Wings D x
  ends : Ends e wings u.vac
  node {n} (a : Notehead T p n) : Node e wings a (u.back a)

variable {e : D.Exposure} {v : Wings D x} {b : Beat T p} {n : ℤ}
  {a : Notehead T p n} {u : Tuning T p}

abbrev Ends.tips (k : Ends e v b) : Tips x where
  u := k.u.native
  w := k.w.native

abbrev Node.staff (k : Node e v a b) : Staff x n where
  neg := k.neg.native
  ba s := (k.ba s).native
  al s := (k.al s).native

abbrev Calibration.credits (c : Calibration e x u) : Credits x where
  vac := c.ends.tips
  back a := (c.node a).staff

/-- Auxiliary pair stamps on an arbitrary negative term can
always be supplied by Künneth. Useful for P4. -/
lemma Node.exists (e : D.Exposure) (v : Wings D x) (a : Notehead T p n) (b)
    (neg : Stamp _ (x.back n) (D.Apix a.mem b.t) b.n) :
    ∃ k : Node e v a b, k.neg = neg := by
  choose ba hba using fun s =>
    Stamp.exists_cross (o.merge T .ba).forward (v.right.cell s) neg
      (e.ba a.mem b.here s).hom (e.right_mild s) (e.neg_mild ..) b.eq
  choose al hal using fun s =>
    Stamp.exists_cross (o.merge T .al).rev (v.left.cell s) neg
      (e.al a.mem b.here s).hom (e.left_mild s) (e.neg_mild ..) b.eq
  exact ⟨⟨neg,ba,al,hal,hba⟩,rfl⟩

end BSD.P4.Dawn

namespace BSD.P4.Dawn
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P4.Snake BSD.P4.Maneuver

/-- Calibration at the all-positive reset point. Negative vertex
coefficients are at the prior twist with later axes reset. -/
def Tuning.reset (T : Theme) (p : ℤ) : Tuning T p where
  vac := ⟨T.restore, T.crop_restore_a, 0, p, add_zero _⟩
  back a := ⟨(T.scene.prev T.A a.a : Form) + T.raise (after T a.a),
    (Here.prev a.mem).add (T.crop_raise_same (after_sub ..)), 1-p, 1, by omega⟩

namespace Show
variable {T : Theme} {o : Pit} (D : Show T o)

/-- Span vanishing inputs. -/
structure Sound : Prop where
  co : QuasiIso (D.co.back.hom.app 0)
  ev : QuasiIso (D.ev.back.hom.app 0)
  triple : D.triple.Vanish 0

/-- Criteria for repeated connector identifications.
Need these only on View (i.e., after forgetting decorations). -/
structure Restores : Prop where
  u : Opens T (D.u.obj ⋙ (o.room .ba).see) 0 T.A
  w : Opens T (D.w.obj ⋙ (o.room .al).see) 0 T.A
  y (s) : Opens T (D.Y.faces.obj s ⋙ (o.room .joint).see) 0 T.A
  neg {a} (ha : a ∈ T.A) :
    Opens T ((D.A.v ha).obj ⋙ (o.room .a).see) (T.scene.prev T.A a) (after T a)
  ba {a} (ha : a ∈ T.A) (s) :
    Opens T ((D.BA.swap.row ha).faces.obj s ⋙ (o.room .ba).see) (T.scene.prev T.A a) (after T a)
  al {a} (ha : a ∈ T.A) (s) :
    Opens T ((D.AL.row ha).faces.obj s ⋙ (o.room .al).see) (T.scene.prev T.A a) (after T a)

end Show
end BSD.P4.Dawn

end OAI.NumberTheory.BirchSwinnertonDyer
