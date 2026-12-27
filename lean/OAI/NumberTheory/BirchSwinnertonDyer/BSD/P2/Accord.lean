module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixRebase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlaceAtlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rename99

/-!
# Agreement on ordinary twists

Package an equivalence between the axis and pole restrictions of
two scalar frames, and use it to compare their atoms and projectives.

This gives transactions through the ordinary inclusion at all
windows, point and family. Their coherence includes compatibility
with changes of coefficients (`rebase`, `frebase`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Scalar
open CategoryTheory Log ScalarCore

variable {A C : Type} {P S R : Type*} [Ring R]
  [AddCommGroup P] [Lattice P] [Apart P] [Controls P] [Mass P ℝ]
  [HasOrdinary P] [RefinesPole P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Controls S] [Mass S ℝ] [Apart S] [Nulls S]
variable {r : Pole} {hr : 0 ≤ mass r} {L : Plot R}
  {M : Support A R} {N : Support C R}

structure Accord (k : C ↪ A)
    (W : Scalar (WideLayout A S hr) L M)
    (V : Scalar (WideLayout C S (mass_ord_nonneg P hr)) L N) where
  ok : ∀ s, M (k '' s) ≤ N s
  e : (W.rename (renameAxes k hr) ok).Eqv
    (V.rename (renameOrd P hr) (renameOrd_admits P hr N))

namespace Accord
variable {k : C ↪ A}
variable {W : Scalar (WideLayout A S hr) L M}
  {V : Scalar (WideLayout C S (mass_ord_nonneg P hr)) L N}
variable (g : Accord k W V)

abbrev left : Scalar (WideLayout C S hr) L N :=
  W.rename (renameAxes k hr) g.ok
abbrev right (_g : Accord k W V) : Scalar (WideLayout C S hr) L N :=
  V.rename (renameOrd P hr) (renameOrd_admits P hr N)

def toLeft : g.left.Atom → W.Atom :=
  W.spread (renameAxes k hr) g.ok
def toRight : g.right.Atom → V.Atom :=
  V.spread (renameOrd P hr) (renameOrd_admits P hr N)

theorem injective : Function.Injective g.toLeft :=
  W.spread_injective _ _ (Twist.inflate_injective r k)

def Has (s : Set C) (x : W.Atom) : Prop :=
  ∃ a, g.toLeft a = x ∧ a.Over s

open Classical in
def atom (x : W.Atom) : V.Atom :=
  if h : ∃ a, g.toLeft a = x then g.toRight (g.e.walk h.choose) else V.unitAtom

theorem atom_toLeft (a : g.left.Atom) :
    g.atom (g.toLeft a) = g.toRight (g.e.walk a) := by
  have h : ∃ b, g.toLeft b = g.toLeft a := ⟨a,rfl⟩
  rw [atom, _root_.dite_eq_left h, g.injective h.choose_spec]

theorem atom_unit : g.atom W.unitAtom = V.unitAtom := by
  have h : g.toLeft g.left.unitAtom = W.unitAtom := W.spread_unit _ _
  rw [← h, atom_toLeft, g.e.walk_unit]
  exact V.spread_unit _ _

theorem atom_mul {s t} {x y} (hx : g.Has s x) (hy : g.Has t y) (hd : Disjoint s t) :
    g.atom (W.mulAtom x y) = V.mulAtom (g.atom x) (g.atom y) := by
  obtain ⟨a,rfl,ha⟩ := hx
  obtain ⟨b,rfl,hb⟩ := hy
  have d := hd.mono ha.live hb.live
  have h : g.toLeft (g.left.mulAtom a b) = W.mulAtom (g.toLeft a) (g.toLeft b) :=
    W.spread_mul _ _ d
  rw [← h, atom_toLeft, atom_toLeft, atom_toLeft, g.e.walk_mul ha hb hd]
  exact V.spread_mul _ _ d

section
variable {R' : Type*} [Ring R'] {L' : Plot R'}
  {M' : Support A R'} {N' : Support C R'}
  {W' : Scalar (WideLayout A S hr) L' M'}
  {V' : Scalar (WideLayout C S (mass_ord_nonneg P hr)) L' N'}
  (g' : Accord k W' V') {φ : R →+* R'}

theorem atom_sent (p : ScalarCore.Eqv.Sent φ g.e.toEqv g'.e.toEqv)
    {s} {x x'} (hx : g.Has s x) (hx' : g'.Has s x')
    (e : Atom.Sent φ x x') :
    Atom.Sent φ (g.atom x) (g'.atom x') := by
  obtain ⟨a,rfl,-⟩ := hx
  obtain ⟨a',rfl,-⟩ := hx'
  have h : Atom.Sent φ a a' :=
    .of_spread (renameAxes k hr) _ _ (Twist.inflate_injective r k) e
  rw [atom_toLeft, atom_toLeft]
  exact .spread _ _ _ (p.walk h)

end

section Point
variable {s : Set C} {D D' : Twist C Pole S}
  {X X' : Twist A Pole S} {Y Y' : Twist C P S}
variable (d : (WideLayout C S hr).On s D)
  (x : (WideLayout A S hr).On (k '' s) X)
  (y : (WideLayout C S (mass_ord_nonneg P hr)).On s Y)
  (hx : D.inflate r k = X) (hy : ordTw P D = Y)

abbrev over (s : Set C) := RawOver.enlarge (g.ok s)

include d hx hy

def here : (g.over s).obj (W.here x) ≅ V.here y := by
  subst X Y
  let e := asIso (g.e.hereApp d)
  exact e

theorem here_nat
    (d' : (WideLayout C S hr).On s D')
    (x' : (WideLayout A S hr).On (k '' s) X')
    (y' : (WideLayout C S (mass_ord_nonneg P hr)).On s Y')
    (hx' : D'.inflate r k = X') (hy' : ordTw P D' = Y')
    (h : D ≤ D') (i : X ≤ X') (j : Y ≤ Y') :
    (g.over s).map (W.hereMap x x' i) ≫ (g.here d' x' y' hx' hy').hom =
      (g.here d x y hx hy).hom ≫ V.hereMap y y' j := by
  subst X Y X' Y'
  have z := g.e.hereApp_naturality d d' h
  exact z

theorem atom_here (v : Vec (W.here x)) :
    g.atom (W.localAtom x v) =
      V.localAtom y ((v.push (g.over s)).ap (g.here d x y hx hy).hom) := by
  subst X Y
  have z := g.atom_toLeft (g.left.localAtom d (v.push (g.over s)))
  exact z

omit hy in
theorem has_local (v : Vec (W.here x)) : g.Has s (W.localAtom x v) := by
  subst X
  exact ⟨_,rfl,.localAtom d (v.push (g.over s))⟩

end Point

variable {ι : Type} {b : Budget ι} {s : ι → Set C} {D D' : ι → Twist C Pole S}
  {X X' : ι → Twist A Pole S} {Y Y' : ι → Twist C P S}
variable (d : (WideLayout C S hr).Fits b s D)
  (x : (WideLayout A S hr).Fits b (fun i => k '' s i) X)
  (y : (WideLayout C S (mass_ord_nonneg P hr)).Fits b s Y)
  (hx : (fun i => (D i).inflate r k) = X) (hy : (fun i => ordTw P (D i)) = Y)

abbrev vp (b : Budget ι) (s : ι → Set C) :=
  VP.enlarge (L := L) (b := b) (fun i => g.ok (s i))

def fhere : (g.vp b s).obj (W.obj x) ≅ V.obj y := by
  subst X Y
  let e := asIso (g.e.app d)
  exact e

theorem fhere_nat
    (d' : (WideLayout C S hr).Fits b s D')
    (x' : (WideLayout A S hr).Fits b (fun i => k '' s i) X')
    (y' : (WideLayout C S (mass_ord_nonneg P hr)).Fits b s Y')
    (hx' : (fun i => (D' i).inflate r k) = X') (hy' : (fun i => ordTw P (D' i)) = Y')
    (h : D ≤ D') (i : X ≤ X') (j : Y ≤ Y') :
    (g.vp b s).map (W.map x x' i) ≫ (g.fhere d' x' y' hx' hy').hom =
      (g.fhere d x y hx hy).hom ≫ V.map y y' j := by
  subst X Y X' Y'
  have z := g.e.app_naturality d d' h
  exact z

theorem atom_fhere (v : Vec (W.obj x)) (i : ι) :
    g.atom (W.localAtom (x.on i) (v.push (VP.evalOver i))) =
      V.localAtom (y.on i)
        (((v.push (g.vp b s)).ap (g.fhere d x y hx hy).hom).push (VP.evalOver i)) := by
  subst X Y
  have z := g.atom_here (d.on i) (x.on i) (y.on i) rfl rfl (v.push (VP.evalOver i))
  exact z

end Accord
end BSD.P2.Scalar

namespace BSD.P2
open SharedCat

namespace Twist
variable {I S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable (P : Type*) [AddCommGroup P] [Lattice P] [HasOrdinary P]

abbrev ordMap : TMap (Twist I Pole S) (Twist I P S) := TMap.ofHom (ordTw P)

variable [Controls P] [Mass P ℝ] [Apart P] [RefinesPole P]
variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

theorem ordMap_rays :
    (ordMap P).Rays ((atlas Pole).rays I S) ((atlas P).rays I S) :=
  TMap.rays_axes id (.id _) (fun i b x => ordTw_unary P i ((atlas Pole).ray b x))

variable {ι : Type} (u : ι → ℝ)

abbrev fordMap : TMap (Twist I (Ctrl u Pole) S) (Twist I (Ctrl u P) S) :=
  TMap.ofHom (ordTwCtrl P)

variable [ControlsMass P]

theorem fordMap_rays :
    (fordMap P u).Rays ((atlas (Ctrl u Pole)).rays I S) ((atlas (Ctrl u P)).rays I S) :=
  TMap.rays_axes id (.id _) (fun i b x => ordTwCtrl_unary P i ((atlas (Ctrl u Pole)).ray b x))

end Twist

namespace Scalar.Accord
open CategoryTheory Log ScalarCore
universe coeff
variable {A C : Type} {P S : Type*} {R : Type coeff} [Ring R]
  [AddCommGroup P] [Lattice P] [Apart P] [Controls P] [Mass P ℝ]
  [HasOrdinary P] [RefinesPole P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
  [Controls S] [Mass S ℝ] [Apart S] [Nulls S]
variable {r : Pole} {hr : 0 ≤ mass r} {L : Plot R}
  {M : Support A R} {N : Support C R}
variable [IsOrderedAddMonoid P] [ControlsMass P] [ControlsMass S] [ControlsFlip S]
variable {k : C ↪ A}
variable {W : Scalar (WideLayout A S hr) L M}
  {V : Scalar (WideLayout C S (mass_ord_nonneg P hr)) L N}
variable (g : Accord k W V)
variable [W.Framed] [V.Framed] {I : Type} [Finite I] [LinearOrder I]

section Moves
section Point
variable [SeamSite S] (B : AxBlock C I)

abbrev window : RawOver (M (B.map k).s) ⥤ RawOver (N B.s) :=
  RawOver.enlarge (show M (B.map k).s ≤ N B.s from g.ok B.s)

def move : (W.shoulder (B.map k)).Move (V.shoulder B) (g.window B) (Twist.ordMap P) where
  rays := Twist.ordMap_rays P
  wide p := (wide_ordTw ..).mpr p
  iso p :=
    let d := Twist.Wide.on B p hr
    let x := Twist.Wide.on (B.map k) p hr
    let y := Twist.Wide.on B ((wide_ordTw P _).mpr p) (mass_ord_nonneg P hr)
    g.here d x y (Twist.inflate_inflate ..) (ordTw_inflate ..)
  naturality := by
    intro D E p q h
    exact g.here_nat _ _ _ _ _ _ _ _ _ _ (Twist.inflate_mono r B.k h) _ _

def txn : Txn (Obj.change (g.window B)) (Twist.ordMap P) (W.mat (B.map k)) (V.mat B) :=
  (g.move B).txn

theorem flow :
    Pt.Flow ((atlas Pole).rays I S) ((atlas P).rays I S) (g.txn B).pt :=
  (g.move B).flow

variable {B}

omit [IsOrderedAddMonoid P] [ControlsMass P] [V.Framed] in
theorem has {x a} (p : W.Read (B.map k) x a) : g.Has B.s a := by
  obtain ⟨p,v⟩ := p
  have z := g.has_local (Twist.Wide.on B p hr) (Twist.Wide.on (B.map k) p hr)
    (Twist.inflate_inflate ..) v
  exact z

theorem read {x a} (p : W.Read (B.map k) x a) : V.Read B ((g.txn B).pt x) (g.atom a) := by
  obtain ⟨p,v⟩ := p
  refine V.read_of B ((g.move B).wide p) _ ((g.move B).pt_encode p v) ?_
  have z := g.atom_here (Twist.Wide.on B p hr) (Twist.Wide.on (B.map k) p hr)
    (Twist.Wide.on B ((g.move B).wide p) (mass_ord_nonneg P hr))
    (Twist.inflate_inflate ..) (ordTw_inflate ..) v
  exact z.symm

end Point

variable {ι : Type} (b : Budget ι) [SeamSite (Ctrl b.u S)] (B : ι → AxBlock C I)

abbrev fwindow : VP L b (fun i => M ((B i).map k).s) ⥤ VP L b (fun i => N (B i).s) :=
  VP.enlarge (fun i => show M ((B i).map k).s ≤ _ from g.ok _)

def fmove : (W.fshoulder b (fun i => (B i).map k)).Move
    (V.fshoulder b B) (g.fwindow b B) (Twist.fordMap P b.u) where
  rays := Twist.fordMap_rays P b.u
  wide p := (wide_ordTwCtrl ..).mpr p
  iso p :=
    let d := Twist.Wide.window b B p hr
    let x := Twist.Wide.window b (fun i => (B i).map k) p hr
    let y := Twist.Wide.window b B ((wide_ordTwCtrl P _).mpr p) (mass_ord_nonneg P hr)
    g.fhere d x y (funext fun _ => Twist.inflate_inflate ..)
      (funext fun _ => ordTw_inflate ..)
  naturality := by
    intro D E p q h
    exact g.fhere_nat _ _ _ _ _ _ _ _ _ _
      (fun i => Twist.inflate_mono r (B i).k ((Twist.evalMap b.u i).monotone h)) _ _

def ftxn : Txn (Obj.change (g.fwindow b B)) (Twist.fordMap P b.u)
    (W.fmat b (fun i => (B i).map k)) (V.fmat b B) :=
  (g.fmove b B).txn

theorem fflow :
    Pt.Flow ((atlas (Ctrl b.u Pole)).rays I (Ctrl b.u S))
      ((atlas (Ctrl b.u P)).rays I (Ctrl b.u S)) (g.ftxn b B).pt :=
  (g.fmove b B).flow

variable {b B}

omit [IsOrderedAddMonoid P] [ControlsMass P] [V.Framed] in
theorem fhas {x a} (p : W.FRead b (fun i => (B i).map k) x a) (i : ι) :
    g.Has (B i).s (a i) := by
  obtain ⟨p,v⟩ := p
  have z := g.has_local ((Twist.Wide.window b B p hr).on i)
    ((Twist.Wide.window b (fun i => (B i).map k) p hr).on i)
    (Twist.inflate_inflate ..) (v.push (VP.evalOver i))
  exact z

theorem fread {x a} (p : W.FRead b (fun i => (B i).map k) x a) :
    V.FRead b B ((g.ftxn b B).pt x) (fun i => g.atom (a i)) := by
  obtain ⟨p,v⟩ := p
  refine V.fread_of b B ((g.fmove b B).wide p) _ ((g.fmove b B).pt_encode p v) ?_
  funext i
  have z := g.atom_fhere (Twist.Wide.window b B p hr)
    (Twist.Wide.window b (fun i => (B i).map k) p hr)
    (Twist.Wide.window b B ((g.fmove b B).wide p) (mass_ord_nonneg P hr))
    (funext fun _ => Twist.inflate_inflate ..) (funext fun _ => ordTw_inflate ..) v i
  exact z.symm

end Moves

/-! ### Coherence -/
variable {J K : Type} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]

section Ops

section Point
variable [SeamSite S]
variable (B : AxBlock C I)

theorem unit :
    (g.txn B).pt (W.unitPt (B.map k)) = V.unitPt B :=
  ((g.read (W.read_unitPt (B.map k))).eq_iff (V.read_unitPt B)).mpr g.atom_unit

variable {B} {E : AxBlock C J} {D : AxBlock C K}

theorem grow {e} (h : B.Sub e E)
    (x : Pt (W.mat (B.map k))) :
    (g.txn E).pt ((W.grow e (h.map k)).pt x) =
    (V.grow e h).pt ((g.txn B).pt x) :=
  (W.beacon (B.map k)).test (V.beacon E)
    ((W.flow_grow e (h.map k)).trans (g.flow E))
    ((g.flow B).trans (V.flow_grow e h)) x
    fun _ _ p => (g.read (p.grow e (h.map k))).unique ((g.read p).grow e h)

theorem stack {e f}
    (h : B.Sub e D)
    (l : E.Sub f D)
    (hd : Disjoint B.s E.s)
    (x : Pt (W.mat (B.map k))) (y : Pt (W.mat (E.map k))) :
    (g.txn D).pt ((W.stack e f (h.map k) (l.map k) (AxBlock.disjoint_map k hd)).pt x y) =
    (V.stack e f h l hd).pt ((g.txn B).pt x) ((g.txn E).pt y) := by
  let P := W.combine e f (h.map k) (l.map k) (AxBlock.disjoint_map k hd)
  let Q := V.combine e f h l hd
  refine (W.beacon (B.map k)).test (V.beacon D)
    ((P.flow_right y).trans (g.flow D))
    ((g.flow B).trans (Q.flow_right _)) x ?_
  intro x _ p
  refine (W.beacon (E.map k)).test (V.beacon D)
    ((P.flow_left x).trans (g.flow D))
    ((g.flow E).trans (Q.flow_left _)) y ?_
  intro y _ q
  refine ((g.read (p.stack q e f (h.map k) (l.map k) (AxBlock.disjoint_map k hd))).eq_iff
    ((g.read p).stack (g.read q) e f h l hd)).mpr ?_
  exact g.atom_mul (g.has p) (g.has q) hd
end Point


variable {ι : Type} (b : Budget ι) [SeamSite (Ctrl b.u S)]
variable (B : ι → AxBlock C I)

theorem funit :
    (g.ftxn b B).pt (W.funitPt b (fun i => (B i).map k)) = V.funitPt b B :=
  ((g.fread (W.read_funitPt b (fun i => (B i).map k))).eq_iff (V.read_funitPt b B)).mpr
    (funext fun _ => g.atom_unit)

variable {B} {E : ι → AxBlock C J} {D : ι → AxBlock C K}

theorem fgrow {e} (h : ∀ i, (B i).Sub e (E i))
    (x : Pt (W.fmat b (fun i => (B i).map k))) :
    (g.ftxn b E).pt ((W.fgrow b e (fun i => (h i).map k)).pt x) =
    (V.fgrow b e h).pt ((g.ftxn b B).pt x) :=
  (W.fbeacon b (fun i => (B i).map k)).test (V.fbeacon b E)
    ((W.flow_fgrow b e (fun i => (h i).map k)).trans (g.fflow b E))
    ((g.fflow b B).trans (V.flow_fgrow b e h)) x
    fun _ _ p => (g.fread (p.grow e (fun i => (h i).map k))).unique ((g.fread p).grow e h)

theorem fstack {e f}
    (h : ∀ i, (B i).Sub e (D i))
    (l : ∀ i, (E i).Sub f (D i))
    (hd : ∀ i, Disjoint (B i).s (E i).s)
    (x : Pt (W.fmat b (fun i => (B i).map k))) (y : Pt (W.fmat b (fun i => (E i).map k))) :
    (g.ftxn b D).pt ((W.fstack b e f
      (fun i => (h i).map k) (fun i => (l i).map k) (fun i => AxBlock.disjoint_map k (hd i))).pt x y) =
    (V.fstack b e f h l hd).pt ((g.ftxn b B).pt x) ((g.ftxn b E).pt y) := by
  let P := W.fcombine b e f
      (fun i => (h i).map k) (fun i => (l i).map k) (fun i => AxBlock.disjoint_map k (hd i))
  let Q := V.fcombine b e f h l hd
  refine (W.fbeacon b (fun i => (B i).map k)).test (V.fbeacon b D)
    ((P.flow_right y).trans (g.fflow b D))
    ((g.fflow b B).trans (Q.flow_right _)) x ?_
  intro x _ p
  refine (W.fbeacon b (fun i => (E i).map k)).test (V.fbeacon b D)
    ((P.flow_left x).trans (g.fflow b D))
    ((g.fflow b E).trans (Q.flow_left _)) y ?_
  intro y _ q
  refine ((g.fread (p.stack q e f
      (fun i => (h i).map k) (fun i => (l i).map k) (fun i => AxBlock.disjoint_map k (hd i)))).eq_iff
    ((g.fread p).stack (g.fread q) e f h l hd)).mpr ?_
  funext i
  exact g.atom_mul (g.fhas p i) (g.fhas q i) (hd i)

variable (B)

theorem eval [SeamSite S] (i : ι) (x : Pt (W.fmat b (fun i => (B i).map k))) :
    (g.txn (B i)).pt ((W.eval b (fun i => (B i).map k) i).pt x) =
    (V.eval b B i).pt ((g.ftxn b B).pt x) :=
  (W.fbeacon b (fun i => (B i).map k)).test (V.beacon (B i))
    ((W.flow_eval b (fun i => (B i).map k) i).trans (g.flow (B i)))
    ((g.fflow b B).trans (V.flow_eval b B i)) x
    fun _ _ p => (g.read (p.eval i)).unique ((g.fread p).eval i)

theorem reidx {κ : Type} {b' : Budget κ} [SeamSite (Ctrl b'.u S)]
    (f : κ → ι) (le : (b.comp f).Le b') (lin : Bound.Lin b'.u (b.u ∘ f))
    (x : Pt (W.fmat b (fun i => (B i).map k))) :
    (g.ftxn b' (fun j => B (f j))).pt
      ((W.reidx (fun i => (B i).map k) f le lin).pt x) =
    (V.reidx B f le lin).pt ((g.ftxn b B).pt x) :=
  (W.fbeacon b (fun i => (B i).map k)).test (V.fbeacon b' _)
    ((W.flow_reidx (fun i => (B i).map k) f le lin).trans (g.fflow b' (fun j => B (f j))))
    ((g.fflow b B).trans (V.flow_reidx B f le lin)) x
    fun _ _ p => (g.fread (p.reidx f le lin)).unique ((g.fread p).reidx f le lin)

end Ops

variable {R' : Type coeff} [Ring R'] {L' : Plot R'}
  {M' : Support A R'} {N' : Support C R'}
  {W' : Scalar (WideLayout A S hr) L' M'}
  {V' : Scalar (WideLayout C S (mass_ord_nonneg P hr)) L' N'}
  [W'.Framed] [V'.Framed] (g' : Accord k W' V')
variable (w : Rebase W W') (v : Rebase V V')
  (hv : v.F.f = w.F.f)
  (he : ScalarCore.Eqv.Sent w.F.f g.e.toEqv g'.e.toEqv)
include hv he

theorem rebase [SeamSite S] (B : AxBlock C I) (x : Pt (W.mat (B.map k))) :
    (v.txn B).pt ((g.txn B).pt x) =
    (g'.txn B).pt ((w.txn (B.map k)).pt x) := by
  refine (W.beacon (B.map k)).test (V'.beacon B)
    ((g.flow B).trans (v.flow B))
    ((w.flow (B.map k)).trans (g'.flow B)) x ?_
  intro x a p
  refine ((v.read (g.read p)).eq_iff (g'.read (w.read p))).mpr ?_
  have t := v.atom_sent (g.atom a)
  rw [hv] at t
  exact t.unique (g.atom_sent g' he (g.has p) (g'.has (w.read p)) (w.atom_sent a))

variable {ι : Type} (b : Budget ι) [SeamSite (Ctrl b.u S)] (B : ι → AxBlock C I)

theorem frebase (x : Pt (W.fmat b (fun i => (B i).map k))) :
    (v.ftxn b B).pt ((g.ftxn b B).pt x) =
    (g'.ftxn b B).pt ((w.ftxn b (fun i => (B i).map k)).pt x) := by
  refine (W.fbeacon b (fun i => (B i).map k)).test (V'.fbeacon b B)
    ((g.fflow b B).trans (v.fflow b B))
    ((w.fflow b (fun i => (B i).map k)).trans (g'.fflow b B)) x ?_
  intro x a p
  refine ((v.fread (g.fread p)).eq_iff (g'.fread (w.fread p))).mpr ?_
  funext i
  have t := v.atom_sent (g.atom (a i))
  rw [hv] at t
  exact t.unique (g.atom_sent g' he (g.fhas p i) (g'.fhas (w.fread p) i) (w.atom_sent _))

end Scalar.Accord
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
