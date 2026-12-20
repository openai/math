module

public import OAI.NumberTheory.BSD.AG.Rel.Forms
public import OAI.NumberTheory.BSD.AG.Rel.Sec
public import OAI.NumberTheory.BSD.C11.C.Gauge.Basic

/-!
# Path tests

Over the variable `y` on the auxiliary power, take sections in `r` of the Poincaré
pairing with a path in `t`, twisted by `H`. We read those sections at torsion
parameters with values in the tautological line there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11

open AG AuxGeom
open scoped AuxFast

variable {X Y : Shape} {ι : Type}

/-- Affine path with torsion start. -/
def track (t : ι → Tors) (w : ι → ℤ) : Map M (pow ι) :=
  Map.col ((pow ι).pt t) w

lemma acts_track (t : ι → Tors) (w : ι → ℤ) :
    (track t w).Acts (walk t w) :=
  Map.Acts.col t w

@[simp] lemma proj_track (t : ι → Tors) (w : ι → ℤ) (i : ι) :
    (Map.proj i).comp (track t w) = Map.const (t i).pt + w i • Map.id := rfl

@[simp] lemma track_apply (t : ι → Tors) (w : ι → ℤ) (x : M.K) (i : ι) :
    track t w x i = (t i).pt + w i • x := Map.col_apply ..

@[simp] lemma track_const (t : ι → Tors) :
    track t 0 = Map.const ((pow ι).pt t) := by
  refine Map.ext_proj fun i => ?_
  simp

variable [Fintype ι]

/-- The line P(t,y). -/
def taut (t : ι → Tors) : Line (pow ι).sp :=
  pair (.const ((pow ι).pt t)) .id

-- Not simp: avoid dependent rewrites of the arguments of a gauge iso.
lemma taut_zero : taut (0 : ι → Tors) = 0 := by
  rw [taut, map_zero, Map.const_zero, pair_zero_left]

lemma taut_eq_sum (t : ι → Tors) :
    taut t = ∑ i, P (.const (t i).pt) (Map.proj i) := by
  simp [taut, pair]

lemma form_taut (t : ι → Tors) : Form (taut t) 0 := by
  rw [taut, pair_comm]
  exact FormWith.poincare (fun i => ⟨t i,rfl⟩)

/-- Test line, in arbitrary parameter shape. -/
def queryLine (p : Map X (pow ι)) (H : Line X.sp) : Line (pow ι ×ₛ X).sp :=
  pair (p.comp .snd) .fst + H.pull Map.snd.hom

lemma fiber_queryLine (p : Map X (pow ι)) (H : Line X.sp) (y : (pow ι).K) :
    fiber (queryLine p H) y = pair p (.const y) + H := by
  rw [fiber, queryLine, Line.add_pull, pair_pull]; rfl

lemma atPt_queryLine {p : Map X (pow ι)} {H : Line X.sp} (hH : Rigid H)
    {r : X.T} {t : ι → Tors} (h : p (X.pt r) = (pow ι).pt t) :
    atPt (queryLine p H) r = taut t := by
  rw [atPt, atPt', queryLine, Line.add_pull, pair_pull]
  change pair (p.comp (.const _)) .id + H.pull (Map.const _).hom = _
  rw [Map.comp_const, h, hH.pull_const, add_zero]
  rfl

lemma queryLine_restrict (p : Map X (pow ι)) (H : Line X.sp) (f : Map Y X) :
    (queryLine p H).pull (Map.id.prod f).hom =
      queryLine (p.comp f) (H.pull f.hom) := by
  rw [queryLine, Line.add_pull, pair_pull]; rfl

open Classical in
/-- Identify equal lines; zero on failure. -/
def lineCast (L N : Line X.sp) : L.vb ⟶ᵥ N.vb :=
  if h : L = N then h ▸ L.vb.id else 0

lemma lineCast_refl (L : Line X.sp) : lineCast L L = L.vb.id := by
  rw [lineCast, dite_eq_left rfl]

lemma fib_lineCast {L N : Line X.sp} (h : L = N) (x : X.K) (v : Fib L.vb) :
    fib (lineCast L N) x v = v := by
  subst N; rw [lineCast_refl]; rfl

/-- Evaluation at r, cast to the specified tautological line. -/
def queryRead (p : Map X (pow ι)) (H : Line X.sp) (r : X.T) (t : ι → Tors) :
    sec (queryLine p H) ⟶ᵥ (taut t).vb :=
  (lineCast _ _).comp (secGet _ r)

lemma fib_queryRead {p : Map X (pow ι)} {H : Line X.sp} (hH : Rigid H)
    {r : X.T} {t : ι → Tors} (h : p (X.pt r) = (pow ι).pt t)
    (y : (pow ι).K) (v : Fib (sec (queryLine p H))) (i : Unit) :
    fib (queryRead p H r t) y v i = secRow (queryLine p H) y v r := by
  rw [queryRead, fib_comp_apply, fib_lineCast (atPt_queryLine hH h), fib_secGet]

variable (t : ι → Tors) (w : ι → ℤ) (H : Line M.sp)

/-- The line P(track(t,w)(r),y) + H(r), on the product with coordinates y,r. -/
def testLine : Line (pow ι ×ₛ M).sp :=
  queryLine (track t w) H

lemma testLine_def :
    testLine t w H = pair ((track t w).comp .snd) .fst + H.pull Map.snd.hom := rfl

lemma fiber_testLine (y : (pow ι).K) :
    fiber (testLine t w H) y = pair (track t w) (.const y) + H :=
  fiber_queryLine ..

lemma atPt_testLine (hH : Rigid H) (r : Tors) :
    atPt (testLine t w H) r = taut (walk t w r) :=
  atPt_queryLine hH (acts_track t w r)

/-- The section bundle of the path test. -/
abbrev testVB : VB (pow ι).sp := sec (testLine t w H)

/-- Evaluation at torsion r, valued in the tautological line
(valid when H rigid). -/
def readVB (r : Tors) : testVB t w H ⟶ᵥ (taut (walk t w r)).vb :=
  queryRead (track t w) H r (walk t w r)

lemma fib_readVB (hH : Rigid H) (r : Tors)
    (y : (pow ι).K) (v : Fib (testVB t w H)) (i : Unit) :
    fib (readVB t w H r) y v i = secRow (testLine t w H) y v r :=
  fib_queryRead hH (acts_track t w r) y v i

end OAI.NumberTheory.BSD.C11
