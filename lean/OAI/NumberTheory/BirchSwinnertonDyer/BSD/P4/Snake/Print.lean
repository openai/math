module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Lace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Thin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Lyrics
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Opens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Shade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Glint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Show


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.P4.Snake BSD.P4.Dawn BSD.SharedCat BSD.P2

universe k l
variable {C : BSD.P4.Context} {T : Theme} {I J : Type} {v : I → ℝ} {u : J → ℝ}
  {X : Perf C T v u}
  {o : Voice} {K : Finset ℝ}

namespace BSD.P4.Snake

/-- Reset pitch for a negative coefficient. Includes the
incoming edges from predecessors, and resets the later axes
to positive widths. -/
def Theme.eve (T : Theme) (a : ℝ) : Form :=
  (T.scene.prev T.A a : Form) + T.raise (after T a)

lemma Theme.crop_eve (T : Theme) {a} (ha : a ∈ T.A) :
    crop T.A (T.eve a) = T.eve a :=
  Here.add (.prev ha) (T.crop_raise_same (after_sub ..))

namespace Perf
variable (X)

lemma pitch_b_zero (i : State T T.B) :
    X.pitch i 0 = X.pitch i T.restore := by
  rw [← X.pitch_crop i T.restore,T.crop_restore_b]

lemma pitch_l_zero (i : State T T.L) :
    X.pitch i 0 = X.pitch i T.restore := by
  rw [← X.pitch_crop i T.restore,T.crop_restore_l]

/-- Actual pitch. A wrapper for `X.pitch σ d` for definitional equality speed. -/
@[reducible] def height {s} (σ : State T s) (d : Form) := X.pitch σ d

abbrev tipPitch (l : Line T o K) (d : Form) (i) := X.height (l.tip i) d

lemma link_l (i : Faces T.L) :
    X.link .bal (X.height .vac T.restore) (X.tipPitch .l 0 i) =
      X.tipPitch .joint T.restore (subfan T.L_pos i) := by
  erw [X.pitch_link (.l (apex_in i)), T.crop_restore_ba, map_zero, add_zero]

lemma link_b (i : Faces T.B) :
    X.link .bal' (X.tipPitch .b 0 i) (X.height .vac T.restore) =
      X.tipPitch .joint T.restore (subfan T.B_pos i) := by
  erw [X.pitch_link (.b (apex_in i)), T.crop_restore_al, map_zero, zero_add]

lemma link_ba {a} (ha : a ∈ T.A) (i : Faces T.B) :
    X.link .ba (X.tipPitch .b 0 i) (X.height (.a ha) (T.eve a)) =
      X.tipPitch (.ba ha) (T.eve a) i := by
  erw [X.pitch_link (.ba (apex_in i) ha), T.crop_eve ha, map_zero, zero_add]

lemma link_al {a} (ha : a ∈ T.A) (i : Faces T.L) :
    X.link .al (X.height (.a ha) (T.eve a)) (X.tipPitch .l 0 i) =
      X.tipPitch (.al ha) (T.eve a) i := by
  erw [X.pitch_link (.al ha (apex_in i)), T.crop_eve ha, map_zero, add_zero]


namespace Player

variable {X} (D : X.Player o)

/-- Direct calibration of a positive line's faces at a formal pitch d. -/
structure Listing (l : Line T o K) (d : Form) (Y : Faces K ⥤ D.P) where
  item (i) : Seal (D.cell l i) (X.tipPitch l d i) (Y.obj i)
  map {i j} (f : i ⟶ j) :
    (item i).Rel (item j) ((D.charts l d).map f) (Y.map f)

/-- Degree-one calibration instead, via corner squares. -/
structure Neon (l : Line T o K) (d : Form) (Y : Faces K ⥤ D.P) where
  star (i) : Glint (D.cell l i) (X.tipPitch l d i) (Y.obj i)
  lit (i) : (star i).Lit
  map {i j} (f : i ⟶ j) :
    (star i).Map (star j) ((D.charts l d).map f) (Y.map f)

abbrev Vac := Seal (D.model .vac) (X.height .vac T.restore)

end Player

namespace Orchestra
variable {X} (M : X.Orchestra)

/-- Underlying musical coordinates. -/
abbrev key : Tonality where
  P := M.P
  μ := M.K
  σ := M.σ

abbrev leftStack (i : Faces T.L) :=
  M.joinR (.l (apex_in i)) (Line.l.lit i) (forest_rays i)
abbrev rightStack (i : Faces T.B) :=
  M.joinL (.b (apex_in i)) (Line.b.lit i) (forest_rays i)

abbrev backComplex {a} (ha : a ∈ T.A) :=
  (RΓ ((M.player .a).model (.a ha))).obj (X.height (.a ha) (T.eve a))

/-- Calibration of the given lyrics, case p=0.
Positive coefficients read directly by seals; vacuum likewise.
Compatibility on endpoint hooks by `repIsoTo`.
Negative coefficients only required to realize degree-one
cohomology at the stated pitch. -/
structure Print (x : Lyrics T M.key 0) where
  L : (M.player .l).Listing .l 0 x.left.faces
  B : (M.player .b).Listing .b 0 x.right.faces
  Y : (M.player .joint).Listing .joint T.restore x.joint.faces
  U : (M.player .ba).Vac x.u
  W : (M.player .al).Vac x.w
  left (i) : x.r.bell i =
    (M.leftStack i).repIsoTo (X.link_l i)
      U.rep (L.item i).rep (Y.item (subfan T.L_pos i)).rep
  right (i) : x.s.bell i =
    (M.rightStack i).repIsoTo (X.link_b i)
      (B.item i).rep W.rep (Y.item (subfan T.B_pos i)).rep
  negative {a} (ha : a ∈ T.A) :
    ThinH (M.backComplex ha) 1 ∧
    Nonempty (RepBy ((M.backComplex ha).homology 1) (x.back (note T 0 a)))

abbrev ResetSeal {a} (ha : a ∈ T.A) :=
  Seal ((M.player .a).model (.a ha)) (X.height (.a ha) (T.eve a))


/-- Calibration p=1, using the high corners on positive faces.
The negative terms at reset are now via seals. -/
structure Flash (x : Lyrics T M.key 1) where
  L : (M.player .l).Neon .l 0 x.left.faces
  B : (M.player .b).Neon .b 0 x.right.faces
  Y : (M.player .joint).Neon .joint T.restore x.joint.faces
  U : (M.player .ba).Vac x.u
  W : (M.player .al).Vac x.w
  left (i) :
    Glint.OverLeft (M.leftStack i)
      U (L.star i) (Y.star (subfan T.L_pos i)) (x.r.bell i).hom
  right (i) :
    Glint.OverRight (M.rightStack i)
      (B.star i) W (Y.star (subfan T.B_pos i)) (x.s.bell i).hom
  A {n a} (ha : a ∈ T.A) (eq : note T 1 a = n) : M.ResetSeal ha (x.back n)

abbrev baStack {a} (ha : a ∈ T.A) (i : Faces T.B) :=
  M.joinL (.ba (apex_in i) ha) (Line.b.lit i) (forest_rays i)
abbrev alStack {a} (ha : a ∈ T.A) (i : Faces T.L) :=
  M.joinR (.al ha (apex_in i)) (Line.l.lit i) (forest_rays i)


namespace Flash

variable {M} {x : Lyrics T M.key 1} (g : M.Flash x)
  {n : ℤ} {a} (ha : a ∈ T.A) (eq : note T 1 a = n)

/-- Calibration on a compound word, from the positive and negative ones. -/
abbrev ba (i : Faces T.B) :
    Glint ((M.player .ba).cell (.ba ha) i) (X.tipPitch (.ba ha) (T.eve a) i)
      ((M.K .ba).obj (x.right.faces.obj i) (x.back n)) :=
  Glint.extendRight (M.baStack ha i) (g.B.star i) (g.A ha eq) (X.link_ba ha i)

abbrev al (i : Faces T.L) :
    Glint ((M.player .al).cell (.al ha) i) (X.tipPitch (.al ha) (T.eve a) i)
      ((M.K .al).obj (x.back n) (x.left.faces.obj i)) :=
  Glint.extendLeft (M.alStack ha i) (g.A ha eq) (g.L.star i) (X.link_al ha i)

end Flash
end Orchestra


namespace Player
variable {X} (D : X.Player o)

/-- An action test. Labels on physical slots in a voice at
the actual pitches indexed by formal twists `d`. Required
compatibilities with increase (`inc`), slot projection,
and the wire at the single edge. Labels on lists that aren't
lit forests irrelevant. -/
structure Reader (v : Viewer D.P) where
  act (σ F d) : v.Look ((D.stave σ F).obj (X.height σ d))
  inc (σ) {d d'} (h : d ≤ d') :
    v.Follows (act σ [] d) (act σ [] d')
      ((D.model σ).map (homOfLE ((X.pitch _).monotone h)))
  π (σ) {F} (l : Lit (o.axes T) F) (fr : Forest F) (d) :
    v.Follows (act σ [] d) (act σ F d) ((D.π σ F).app _)
  wire {e σ τ} (r : Run e σ τ) (d) :
    v.Follows (act σ [e] d) (act τ [e] d)
      ((D.play r).app _ _ (X.pitch_step o r d).le)

namespace Reader

variable {D} {v : Viewer D.P} (R : D.Reader v)

abbrev Hears {y : D.P} (p : D.Vac y) (a : v.Label y) :=
  v.Sees p (R.act _ [] T.restore) a

abbrev face (l : Line T o K) (d) (i) := R.act (l.tip i) (rays i) d

end Reader
end Player

namespace Orchestra.Flash

variable {X} {M : X.Orchestra} {x : Lyrics T M.key 1} (g : M.Flash x)

abbrev Heard {b : Viewer (M.P .a)} (R : (M.player .a).Reader b)
    {n a} (ha : a ∈ T.A) (eq : note T 1 a = n) (t : b.Label (x.back n)) :=
  b.Sees (g.A ha eq) (R.act (.a ha) [] (T.eve a)) t

/-- All the action tests on the factorization:
the negative differential and all individual face
coefficients of `η,e` respect the labels as read out
at appropriately calibrated terms. -/
structure Audible (f : x.factors) : Prop where
  delta {b : Viewer.{k} (M.P .a)} (R : (M.player .a).Reader b)
    {n a a'} (ha : a ∈ T.A) (eq : note T 1 a = n+1)
    (ha' : a' ∈ T.A) (eq' : note T 1 a' = n) {t t'} :
    g.Heard R ha eq t → g.Heard R ha' eq' t' →
      b.Respects t t' (f.δ n)
  co {b : Viewer.{k} (M.P .ba)} (R : (M.player .ba).Reader b)
    {n a} (ha : a ∈ T.A) (eq : note T 1 a = n) (i) {t t'} :
    R.Hears g.U t → b.Reads (g.ba ha eq i) (R.face (.ba ha) (T.eve a) i) t' →
      b.Respects t t' (x.inFace f n i)
  ev {b : Viewer.{k} (M.P .al)} (R : (M.player .al).Reader b)
    {n a} (ha : a ∈ T.A) (eq : note T 1 a = n) (i) {t t'} :
    b.Reads (g.al ha eq i) (R.face (.al ha) (T.eve a) i) t → R.Hears g.W t' →
      b.Respects t t' (x.outFace f n i)

def Encore : Prop := ∃ f, x.Turns f ∧ Audible.{k} g f

end Orchestra.Flash

end Perf
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
