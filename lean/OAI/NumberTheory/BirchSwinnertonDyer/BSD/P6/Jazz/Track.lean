module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase.Warm

/-!
# Positive and negative ingredients for the depth-grid criterion

* A `Riff` is a positive system.
* A `Bass` is a family of negative terms.
* In a `Combo`, positive systems B, L and Y (with Y restricting to B,L
  after vacuum extension), plus the negative terms. This gives lyrics
  on the diagonal (ordinary depth) and on the grid. Grid coefficients
  use positive depth for positives, negative depth for negatives.

`Combo.track` is the grid lyrics. The geometric input to the criterion
consists of factors for these lyrics and identities on them.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat Log P3.Vol
open P4.Dawn P4.Snake P4.Maneuver
open Motion Gear

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C]
  [CostCat C] [CostLinear ℝ C]
  {W : C}
  {r s t : Region W} {K U : Finset ℝ} {T : Theme}

/-- Positive system in PCat. Degrees start at 1. -/
structure Riff (r : Region W) (K : Finset ℝ) where
  arc : Arc (PCat r.stage) 1 K
  drv : Driven arc.frame

namespace Riff

variable (X : Riff r K)

abbrev term (n) := X.arc.curve.X n
abbrev face (i) := X.arc.faces.obj i

lemma go : Going X.arc.curve := X.drv.going

/-- Ordinary cut. -/
abbrev diagonal : Arc (r.pm false).Cat 1 K where
  curve := X.go.cut r.stage.Dcut
  faces := X.drv.drive.lift ⋙ r.stage.Dcut
  frame := X.drv.cut r.stage.Dcut

/-- Grid coefficient: cut reindexed on the positive depth. -/
abbrev track : Arc (Grid.pm r).Cat 1 K :=
  mapArc (Grid.forward r) X.diagonal

lemma track_map : RecordsArc (Grid.forward r) X.diagonal X.track :=
  mapArc_record _ _

lemma diagonal_π (n i) :
    X.diagonal.frame.π n i = r.read (X.drv.π n i) := rfl

lemma diagonal_ι (n i) :
    X.diagonal.frame.ι n i = r.read (X.drv.ι n i) := rfl

lemma track_π (n i) :
    X.track.frame.π n i = (Grid.forward r).map (X.diagonal.frame.π n i) := rfl

lemma track_ι (n i) :
    X.track.frame.ι n i = (Grid.forward r).map (X.diagonal.frame.ι n i) := rfl

end Riff

def Sounds (T : Theme) (n : ℤ) : Prop := ∃ a ∈ T.A, note T 1 a = n

/-- Negative terms in PCat. -/
structure Bass (s : Region W) (T : Theme) where
  term : ℤ → PCat s.stage
  thin (n i) : ((term n).l i).Thin
  empty (n) : (∀ a ∈ T.A, note T 1 a ≠ n) → ∀ i, IsEmpty ((term n).l i)

namespace Bass

variable (N : Bass s T)

abbrev diagonal (n) := s.soft (N.term n)

/-- Grid coefficient: cut reindexed on the negative depth. -/
abbrev track (n) := Grid.lower s (N.term n)

lemma silence (n) (h : ∀ a ∈ T.A, note T 1 a ≠ n) : IsZero (N.diagonal n) := by
  have z : IsZero (FCat.of (N.term n)) := by
    rw [IsZero.iff_id_eq_zero]
    apply FCat.Hom.ext
    ext i x y
    exact (N.empty n h i).elim x
  exact s.stage.Dcut.map_isZero z

lemma silence_track (n) (h : ∀ a ∈ T.A, note T 1 a ≠ n) : IsZero (N.track n) :=
  (Grid.back s).map_isZero (N.silence n h)

lemma off_diagonal {n} (h : ¬ Sounds T n) : IsZero (N.diagonal n) :=
  N.silence n fun a ha e => h ⟨a, ha, e⟩

lemma off_track {n} (h : ¬ Sounds T n) : IsZero (N.track n) :=
  N.silence_track n fun a ha e => h ⟨a, ha, e⟩

end Bass

/-- Regions and Kronecker pairings. -/
structure Backdrop (W : C) where
  region : Voice → Region W
  joint (d : Duet) : (region d.left).Joint (region d.right) (region d.out)

namespace Backdrop

variable (p : Backdrop W)

abbrev b := p.region .b
abbrev a := p.region .a
abbrev l := p.region .l
abbrev ba := p.region .ba
abbrev al := p.region .al
abbrev all := p.region .joint

abbrev key : Tonality where
  P v := ((p.region v).pm false).Cat
  μ d := (p.joint d).k.biAdd
  σ := Kronecker.biAssoc ..

abbrev gridKey : Tonality where
  P v := (Grid.pm (p.region v)).Cat
  μ d := (Grid.k (p.joint d)).biAdd
  σ := Kronecker.biAssoc ..

end Backdrop

/-- Setup for a Tie, without transfers. Hooks for restriction are given
on the diagonal. -/
structure Combo (T : Theme) (p : Backdrop W) where
  B : Riff p.b T.B
  L : Riff p.l T.L
  Y : Riff p.all T.posLists
  u : p.ba.Vacuum Place.cost
  w : p.al.Vacuum Place.cost
  r : Hook T.L_pos (p.key.μ .bal).flip L.diagonal u.softD Y.diagonal
  s : Hook T.B_pos (p.key.μ .bal') B.diagonal w.softD Y.diagonal
  N : Bass p.a T

namespace Grid

lemma loop (r : Region W) : ReturnAlong (forward r) (walk r) where
  arrow f := Records.of_eq
    (((changeAhead r).re.map_map (changeWalk r).re f).trans (Reindex.id_map f))

lemma loopNeg (r : Region W) : ReturnAlong (back r) (walk r) where
  arrow f := Records.of_eq
    (((changeBehind r).re.map_map (changeWalk r).re f).trans (Reindex.id_map f))

end Grid

variable {p : Backdrop W}

namespace Backdrop

variable (p)

lemma upPair (d) : StrictPairing (p.key.μ d) (p.gridKey.μ d)
    (Grid.forward (p.region d.left)) (Grid.forward (p.region d.right))
    (Grid.forward (p.region d.out)) :=
  reindex_strict (p.joint d).k (Grid.k (p.joint d))
    (Grid.changeAhead _).re (Grid.changeAhead _).re (Grid.changeAhead _).re

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Grid in
abbrev descend : KeyShift p.gridKey p.key where
  on v := walk (p.region v)
  strict d := reindex_strict (k (p.joint d)) (p.joint d).k
    (changeWalk _).re (changeWalk _).re (changeWalk _).re
  assoc x y z := Records.of_eq <|
    ((k (p.joint .ba)).assoc (k (p.joint .bal)) (k (p.joint .al)) (k (p.joint .bal')) x y z).pull_hom
      (changeWalk p.all).re

end Backdrop

namespace Combo

variable (X : Combo T p)

abbrev diagonal : Lyrics T p.key 1 where
  right := X.B.diagonal
  left := X.L.diagonal
  joint := X.Y.diagonal
  back := X.N.diagonal
  silence := X.N.silence
  u := X.u.softD
  w := X.w.softD
  r := X.r
  s := X.s

abbrev track : Lyrics T p.gridKey 1 where
  right := X.B.track
  left := X.L.track
  joint := X.Y.track
  back := X.N.track
  silence := X.N.silence_track
  u := (Grid.forward p.ba).obj X.u.softD
  w := (Grid.forward p.al).obj X.w.softD
  r := (p.upPair .bal).flip.lift X.L.track_map rfl X.Y.track_map X.r
  s := (p.upPair .bal').lift X.B.track_map rfl X.Y.track_map X.s

lemma bell_r (i) :
    (X.track.r.bell i).hom = (Grid.forward p.all).map (X.r.bell i).hom :=
  ((p.upPair .bal).flip.lift_bell X.L.track_map rfl X.Y.track_map X.r i).map_eq.symm

lemma bell_s (i) :
    (X.track.s.bell i).hom = (Grid.forward p.all).map (X.s.bell i).hom :=
  ((p.upPair .bal').lift_bell X.B.track_map rfl X.Y.track_map X.s i).map_eq.symm

lemma playback : RecordsLyrics p.descend X.track X.diagonal where
  right := (Grid.loop _).arc X.B.track_map
  left := (Grid.loop _).arc X.L.track_map
  joint := (Grid.loop _).arc X.Y.track_map
  back n := (Grid.loopNeg _).obj (X.N.diagonal n)
  u := (Grid.loop _).obj X.u.softD
  w := (Grid.loop _).obj X.w.softD
  left_pull n := (Grid.loop _).back
    ((p.upPair .bal).flip.lift_pull X.L.track_map rfl X.Y.track_map X.r n)
  right_pull n := (Grid.loop _).back
    ((p.upPair .bal').lift_pull X.B.track_map rfl X.Y.track_map X.s n)

abbrev restrict (f : X.track.factors) : X.diagonal.factors :=
  X.playback.push f

end Combo

namespace Grid

abbrev canvas (V : r.Vacuum Place.cost) := (forward r).obj V.softD

/-- Negative term transition test. -/
abbrev StableNeg (m : Beat.Turn) (X Y : PCat r.stage) (f : lower r X ⟶ lower r Y) :=
  (m.spin r).map f ≫ m.ι r Y = m.ι r X ≫ f

variable (h : r.Joint s t) (X : PCat r.stage) (Y : PCat s.stage)
  (V : t.Vacuum Place.cost)

abbrev Co :=
  canvas V ⟶ (k h).obj (upper r X) (lower s Y)

abbrev Ev :=
  (k h).obj (lower r X) (upper s Y) ⟶ canvas V

variable {h X Y V}

/-- Coevaluation transition test. -/
abbrev StableCo (m : Beat.Turn) (f : Co h X Y V) :=
  (m.spin t).map f ≫ (k h).map (m.π r X) (m.ι s Y) = 𝟙 (canvas V) ≫ f

/-- Evaluation transition test. -/
abbrev StableEv (m : Beat.Turn) (f : Ev h X Y V) :=
  (m.spin t).map f ≫ 𝟙 (canvas V) = (k h).map (m.ι r X) (m.π s Y) ≫ f

variable (R : Ray W) (a : R.On r X) (b : R.On s Y) (v : R.Wire V)

/-- Coevaluation motion test on the diagonal. -/
abbrev MobileCo (f : Co h X Y V) := R.Co h a b v ((walk t).map f)

/-- Evaluation motion test on the diagonal. -/
abbrev MobileEv (f : Ev h X Y V) := R.Ev h a b v ((walk t).map f)

end Grid

namespace Combo

variable (X : Combo T p) (f : X.track.factors)

abbrev coFace (n i) : Grid.Co (p.joint .ba) (X.B.face i) (X.N.term n) X.u :=
  X.track.inFace f n i

abbrev evFace (n i) : Grid.Ev (p.joint .al) (X.N.term n) (X.L.face i) X.w :=
  X.track.outFace f n i

/-- Compatibility required of the geometric coefficients under
reindexing on mixed adjacent depths. Only test the maps projected
to/from each face, and only at the negative vertices. -/
structure Stays (r : Beat.Turn) : Prop where
  delta {n} : Sounds T (n+1) → Sounds T n →
    Grid.StableNeg r (X.N.term (n+1)) (X.N.term n) (f.δ n)
  co {n} : Sounds T n → ∀ i, Grid.StableCo r (X.coFace f n i)
  ev {n} : Sounds T n → ∀ i, Grid.StableEv r (X.evFace f n i)

omit [CostLinear ℝ C] in
lemma allowed (T : Theme) (r : Region W) : (Grid.pm r).Allows T.δ :=
  ((Grid.prec r).allows_of_nonneg T.pos.le).base

/-- Strict positive delay required on these same components. -/
structure Cozy : Prop where
  delta {n} : Sounds T (n+1) → Sounds T n →
    (Grid.pm p.a).Heated (allowed T _) (f.δ n)
  co {n} : Sounds T n → ∀ i, (Grid.pm p.ba).Heated (allowed T _) (X.coFace f n i)
  ev {n} : Sounds T n → ∀ i, (Grid.pm p.al).Heated (allowed T _) (X.evFace f n i)

/-- Compatibility required for motion tests. Again, at faces. -/
structure Moved (R : Ray W)
    (b : ∀ i, R.On p.b (X.B.face i)) (l : ∀ i, R.On p.l (X.L.face i))
    (u : R.Wire X.u) (w : R.Wire X.w)
    (a : ∀ n, Sounds T n → R.On p.a (X.N.term n)) : Prop where
  co {n} (h : Sounds T n) (i) : Grid.MobileCo R (b i) (a n h) u (X.coFace f n i)
  ev {n} (h : Sounds T n) (i) : Grid.MobileEv R (a n h) (l i) w (X.evFace f n i)

end Combo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz
