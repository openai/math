module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Scope
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Sighting

/-!
# Dials

An action on a label `q` is visible through slots outputting in `Y` (a rail).
We read it on a meter with values in `Z`. Each slot, on each meter setting,
should thus line up with a sensor (`scan`) going directly (`J` to `Z`)
from the joint kernel. We separate this data as a dial. A responsive
dial arranges this alignment and can pick the raw arrows to go with it.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory DG DG.Brand

set_option backward.isDefEq.lazyProjDelta false

/-- Dial indexed by slots, meter settings, labels. -/
structure Dial (J Z : DGCat.{0}) (B I r : Type) where
  scan : B → I → Enh J Z
  word : B → I → r → Brand Z.Obj

namespace Dial

variable {J Z Y C : DGCat.{0}} {I r : Type} {R : Rail C Y}
    {m : I → Enh Y Z} {a : r → J.Obj} {f : r → C.Obj}

variable (d : Dial J Z R.shape.Obj I r) (R) (m) (a) (f)

/-- Picking a joint arrow in one slot. -/
def Reads (i) {x y} (u : a x ⟶ a y) (v : R.spot (f x) i ⟶ R.spot (f y) i) : Prop :=
  ∀ t, Across (d.word i t x) (d.word i t y) ((m t).h.map v) ((d.scan i t).h.map u)

def Plays {x y} (u : a x ⟶ a y) : Prop :=
  ∀ i, ∃ v, d.Reads R m a f i u v

structure Hums : Prop where
  fits (x i t) : Fits (d.word i t x) ((m t).ob (R.spot (f x) i)) ((d.scan i t).ob (a x))
  step {i j} (e : R.shape.edge i j) (t) :
    ∃ g : (d.scan i t).h ⟶ (d.scan j t).h,
      ∀ x, Across (d.word i t x) (d.word j t x)
        ((m t).h.map ((R.jump e).app (f x))) (g.app (a x))

/-- Focused, positive and detectable. -/
structure Separated : Prop where
  focus (x y) : R.Focus (f x) (f y)
  neg (x y i j) : Y.NoNeg (R.spot (f x) i) (R.spot (f y) j)
  sep (x y i j) (u v : R.spot (f x) i ⟶ R.spot (f y) j) :
    (∀ t, (m t).h.map u = (m t).h.map v) → u = v
  zneg (x y i j t) : Z.NoNeg ((m t).ob (R.spot (f x) i)) ((m t).ob (R.spot (f y) j))

def Bounded {B : Type} (d : Dial J Z B I r)
    [Stable J] [Stable Z] (U : Price J.triCat) (Q : Price Z.triCat) : Prop :=
  ∀ i t, U.MapBounded Q (d.scan i t).h

variable {d R m a f}

def Hums.scope (h : d.Hums R m a f) :
    Scope R (fun t => (m t).h) (fun i t => (d.scan i t).h) a f where
  read x i t := (h.fits x i t).iso
  step e t := by
    obtain ⟨g,u⟩ := h.step e t
    exact ⟨g,fun x => (u x).comm⟩

lemma Hums.reads (h : d.Hums R m a f)
    {i x y} {u : a x ⟶ a y} {v : R.spot (f x) i ⟶ R.spot (f y) i} :
    h.scope.Matches i u v ↔ d.Reads R m a f i u v :=
  ⟨fun p t => ⟨h.fits x i t,h.fits y i t,p t⟩,fun p t => (p t).comm⟩

lemma Hums.plays (h : d.Hums R m a f) {x y} {u : a x ⟶ a y} :
    h.scope.Picks u ↔ d.Plays R m a f u :=
  forall_congr' fun _ => exists_congr fun _ => h.reads

lemma Hums.reads_zero (h : d.Hums R m a f) (x y i) :
    d.Reads R m a f i (0 : a x ⟶ a y) 0 :=
  fun t => ⟨h.fits x i t,h.fits y i t,by simp⟩

variable [SmallCategory r]

/-- Responsive to raw arrows. -/
structure Resonates (R : Rail C Y) (d : Dial J Z R.shape.Obj I r)
    (m : I → Enh Y Z) (a : r ⥤ J.Obj) (f : r → C.Obj) : Prop where
  hum : d.Hums R m a.obj f
  plays {x y} (u : x ⟶ y) : d.Plays R m a.obj f (a.map u)

/-- The raw action matches the sensor at every slot. -/
def Matches (R : Rail C Y) (d : Dial J Z R.shape.Obj I r) (m : I → Enh Y Z)
    (a : r ⥤ J.Obj) (g : r ⥤ C.Obj) : Prop :=
  ∀ {x y} (u : x ⟶ y) i, d.Reads R m a.obj g.obj i (a.map u) ((R.see i).map (g.map u))

variable {a : r ⥤ J.Obj}

lemma Resonates.action [Preadditive r] [a.Additive]
    (h : d.Resonates R m a f) (s : Separated R m f) :
    ∃ g : r ⥤ C.Obj, g.Additive ∧ g.obj = f ∧ d.Matches R m a g := by
  have p {x y} (u : x ⟶ y) := h.hum.plays.mpr (h.plays u)
  refine ⟨Scope.assembled s.focus s.sep h.hum.scope @p,?_, rfl, fun u i =>
    h.hum.reads.mp (Scope.flows_assembled s.focus s.sep h.hum.scope @p u i)⟩
  infer_instance

variable [Stable J] [Stable Z] {U : Price J.triCat} {Q : Price Z.triCat}

lemma Matches.sighting {g : r ⥤ C.Obj} (h : d.Matches R m a g)
    (bd : d.Bounded U Q) (s : Separated R m g.obj) (i t) :
    Sighting U Q a (g ⋙ R.see i) (m t) (d.scan i t) (d.word i t) where
  bounded := bd i t
  noNeg x y := s.zneg x y i i t
  across f := h f i t

/-- Resume the readings at every joint arrow. -/
theorem Resonates.plays_all [Stable Y] {P : Price Y.triCat}
    [Preadditive r] [Linear ℚ r] [RoofLaw]
    (h : d.Resonates R m a f)
    (s : Separated R m f) (bd : d.Bounded U Q) (rep : Repertoire U a)
    (b : Beacon P Q m) (c : P.DirectComplete) (q : Q.DirectComplete)
    {x y} (u : a.obj x ⟶ a.obj y) :
    d.Plays R m a.obj f u := by
  have := rep.additive
  obtain ⟨g,add,rfl,matchA⟩ := h.action s
  intro i
  exact b.resume c q rep (g := g ⋙ R.see i)
    (fun x y => s.neg x y i i) (matchA.sighting bd s i) u

end Dial

namespace Dial

variable {J Z Y C H : DGCat.{0}} {B I r r' : Type}

/-- Redirect dial along comparison from another joint kernel. -/
def redirect (d : Dial J Z B I r) (G : Enh H J) (χ : r' → r) (w : r' → Brand J.Obj) :
    Dial H Z B I r' where
  scan i t := (d.scan i t).comp G
  word i t x := d.word i t (χ x) * push (d.scan i t) (w x)⁻¹

lemma Bounded.redirect [Stable H] [Stable J] [Stable Z]
    {U : Price J.triCat} {V : Price H.triCat} {Q : Price Z.triCat} {d : Dial J Z B I r}
    (k : d.Bounded U Q) {G : Enh H J} (g : V.MapBounded U G.h) (χ : r' → r) (w) :
    (d.redirect G χ w).Bounded V Q := fun i t => by
  change V.MapBounded Q ((d.scan i t).comp G).h
  rw [DGCat.Obj.comp_h]
  exact g.trans (k i t)

variable {R : Rail C Y} {d : Dial J Z R.shape.Obj I r}
    {m : I → Enh Y Z} {a : r → J.Obj} {f : r → C.Obj}
    {G : Enh H J} {χ : r' → r} {a' : r' → H.Obj} {w : r' → Brand J.Obj}

private lemma natural {A E : Type} [SmallCategory A] [SmallCategory E] {F G : A ⥤ E}
    {x y : A} {w} (h : Fits w x y) (u : F ⟶ G) :
    Across (Brand.map F w) (Brand.map G w) (u.app x) (u.app y) := by
  obtain ⟨e,rfl⟩ := h

  rw [← sig_map, ← sig_map, across]
  exact (u.naturality e.hom).symm

lemma redirect_h (d : Dial J Z B I r) (G : Enh H J) (χ : r' → r) (w) (i t) :
    ((d.redirect G χ w).scan i t).h = G.h ⋙ (d.scan i t).h := DGCat.Obj.comp_h ..

variable (start : ∀ x, Fits (w x) (G.ob (a' x)) (a (χ x)))
include start

lemma Hums.redirect (h : d.Hums R m a f) :
    (d.redirect G χ w).Hums R m a' (f ∘ χ) where
  fits x i t := (h.fits (χ x) i t).trans ((start x).symm.push (d.scan i t))
  step {i j} e t := by
    obtain ⟨g,u⟩ := h.step e t
    rw [redirect_h,redirect_h]
    exact ⟨Functor.whiskerLeft G.h g, fun x => (u (χ x)).trans (natural (start x).symm g)⟩

lemma plays_redirect {x y} (u : a' x ⟶ a' y)
    (h : ∀ v : a (χ x) ⟶ a (χ y), d.Plays R m a f v) :
    (d.redirect G χ w).Plays R m a' (f ∘ χ) u := by
  obtain ⟨v,z⟩ := (start x).reach (start y) (G.h.map u)
  intro i
  obtain ⟨c,p⟩ := h v i
  exact ⟨c,fun t => by
    rw [redirect_h]
    exact (p t).trans (z.symm.push (d.scan i t))⟩

end Dial
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
