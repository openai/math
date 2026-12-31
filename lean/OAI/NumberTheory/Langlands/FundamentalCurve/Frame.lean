module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Pool.Word
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Play

/-!
# Framing the pool ring

The pool ring models a direct limit of generic endomorphism rings
with the cylinder inclusions. A frame gives the maps into this direct
limit. We isolate here basic laws about it not requiring the full
tensor coherence machinery: concatenation, motion and comparisons up
to clear isomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Shadow
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]

/-- Object of a word, respecting concatenation definitionally and
unchanged under motion. -/
abbrev Shadow.Pool.Word.obj {W : Wires A k} {P : Pool W.Live} (w : P.Word) : W.C :=
  w.ctx.eval Subtype.val

structure Wires.Frame (W : Wires A k) {P : Pool W.Live} (d : Model k P) where
  put : (w : P.Word) → Mor w.obj w.obj → d.R

variable {W : Wires A k} {P : Pool W.Live} {d : Model k P}

namespace Wires.Frame

variable (F : W.Frame d)

/-- Structural laws for the frame. -/
structure Sound : Prop where
  inj (w) : Function.Injective (F.put w)
  mem (w f) : F.put w f ∈ d.onWord w.rows
  exists_put (w : P.Word) {x} : x ∈ d.onWord w.rows → ∃ f, F.put w f = x
  aid (w : P.Word) : F.put w (aid w.obj) = 1
  add (w f g) : F.put w (f + g) = F.put w f + F.put w g
  seq (w f g) : F.put w (f ≫ₐ g) = F.put w g * F.put w f
  scalar (w a) : F.put w (W.scalar a w.obj) = algebraMap k d.R a
  pair (w v : P.Word) (h) (f : Mor w.obj w.obj) (g : Mor v.obj v.obj) :
    F.put (w.pair v h) (f ⊗ₐ g) = F.put w f * F.put v g
  move (w : P.Word) (p) (f : Mor w.obj w.obj) :
    d.move p (F.put w f) = F.put (w.move p) f
  same {w v : P.Word} : w.rows = v.rows →
    ∃ e : IsoA w.obj v.obj, W.score.Clear e.hom ∧
      ∀ f, F.put v (e.inv ≫ₐ f ≫ₐ e.hom) = F.put w f

/-- Structural and score compatibility. -/
structure Good (s : Scores A d.R) : Prop extends Sound F where
  pres (w : P.Word) : W.score.Pres s (W.size w.obj)⁻¹ (F.put w)

