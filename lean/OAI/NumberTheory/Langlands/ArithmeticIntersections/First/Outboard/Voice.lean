module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Ports

/-!
# An operation on every wide image slot

Assume a uniform growth bound and that the operation sends generic slots
to the right slots. We give its action on image-slot bundles and
compatibility with radices. Applies to matrices of all sizes. Also to a
coefficient automorphism acting on colors, once we check generic slots.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
open OrdFrame Mixed
open scoped Ac
variable {o : OrdFrame} {T : PlaceTower} {n : ℕ}
local notation "K" => T.K n


namespace Yoke
open Filter
variable (y : Yoke o T n) (r : Seat (T.K n))
variable {c d : Chart (T.K n)} {U V W : o.Width} {m l k : o.Axes}
local notation "F" => y.see r

variable {p q : Piece (T.K n)}

/-- Cue (on internal sheets), fee in log width. -/
structure Voice (p q : Piece K) (f : Cue K m l) (t : ℝ) : Prop where
  fits {a b : ℝ} (h : b + t ≤ a) : Fits f b a
  honed {U V : o.Width} (h : V.w + t ≤ U.w) :
    (y.L.gen.map (y.act U V f)).push ((y.atAxes m).cut p U) ≤ (y.atAxes l).cut q V

lemma matrix_voice (p : Piece K) {A : Mat K m l} {t : ℝ}
    (g : Bound A t) : y.Voice p p (matrix A) t where
  fits := g.fits
  honed h := y.full.row_slot (g.mono (by linarith)) p.step

abbrev cuff (m : o.Axes) (p : Piece K) (U : o.Width) : y.L.C :=
  (y.atAxes m).tail p U

abbrev hem (m : o.Axes) (p : Piece K) (U : o.Width) :
    Mor (y.cuff m p U) (y.bandTape m U) :=
  (y.atAxes m).inc p U

/-- Arrow on image-slot objects. -/
def taper (p q : Piece K) (U V : o.Width) (f : Cue K m l) :
    Mor (y.cuff m p U) (y.cuff l q V) :=
  Classical.epsilon fun a =>
    a ≫ₐ y.hem l q V = y.hem m p U ≫ₐ y.act U V f

namespace Voice
variable {y} {f : Cue (T.K n) m l} {t : ℝ} (j : y.Voice p q f t)
include j

lemma taper_hem (h : V.w + t ≤ U.w) :
    y.taper p q U V f ≫ₐ y.hem l q V = y.hem m p U ≫ₐ y.act U V f :=
  Classical.epsilon_spec <| ((y.atAxes l).wick q V).lift _ (by
    change (y.L.gen.map (_ ≫ₐ _)).range ≤ _
    rw [AF.map_seq,Mor.range_seq]
    have e : (y.L.gen.map (y.hem m p U)).range = (y.atAxes m).cut p U :=
      (y.atAxes m).wick_range _ _
    rw [e]
    exact j.honed h)

variable {X : o.Width} {i : Ix}

lemma tape_square (h : X.w + t ≤ W.w) (s : Rise V.w X.w i) :
    (y.atAxes m).rod U W i ≫ₐ y.act W X f =
      y.act U V f ≫ₐ (y.atAxes l).rod V X i := by
  change y.act U W (scaleOp (factor i)) ≫ₐ _ = _ ≫ₐ y.act V X (scaleOp (factor i))
  rw [y.act_seq _ _ (j.fits h), y.act_seq _ _ (factor_fits _ _ s.nn s.le)]
  congr 1
  funext N
  exact AddMonoidHom.ext fun z => by simp only [nextCue,AddMonoidHom.comp_apply,scaleOp_apply,map_nsmul]

lemma taper_square (h : X.w + t ≤ W.w) (g : V.w + t ≤ U.w)
    (s : Rise U.w W.w i) (s' : Rise V.w X.w i) :
    y.L.gen.map ((y.atAxes m).arm p p U W i ≫ₐ y.taper p q W X f) =
      y.L.gen.map (y.taper p q U V f ≫ₐ (y.atAxes l).arm q q V X i) := by
  apply (y.atAxes l).ext_tail
  rw [Mor.seq_assoc, j.taper_hem h, ← Mor.seq_assoc,
    (y.atAxes m).arm_inc le_rfl s, Mor.seq_assoc,j.tape_square h s',
    Mor.seq_assoc (y.taper ..), (y.atAxes l).arm_inc le_rfl s',
    ← Mor.seq_assoc (y.taper ..), j.taper_hem g, Mor.seq_assoc]

end Voice
end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
