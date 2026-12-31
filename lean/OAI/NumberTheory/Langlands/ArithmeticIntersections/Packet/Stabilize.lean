module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.RankPP.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit.WordWindow

/-!
# Stabilizing a word kit: interface

Embedding each placed word in a common completed space. Heights and windows lift:
heights by relaxation, windows compatibly (so all lengths of window expressions on
each word are preserved).

Cf. P1 stabilization:union; here we use full-wire extension in normalized units.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped ENNReal

/-- A common ambient space, with relaxed heights and compatible windows. -/
structure WordKit.Stabilization (K : WordKit) where
  space : Space
  put {X : Word} : X.Placement → (K.sys X).Hom space
  put_cyl {X Y : Word} (f : X.Ar Y) (e : Y.Placement) {a} (p : (K.sys X).pred a) :
    put e (K.cyl f p) = put (e.pull f) p
  smul_put {X : Word} (g : Sym) (e : X.Placement) {a} (p : (K.sys X).pred a) :
    g • (put e p) = put (g • e) p
  len_put {X : Word} (e : X.Placement) {a} (p : (K.sys X).pred a) :
    space.len (put e p) = (K.sys X).len p
  dense {a} (p : space.pred a) :
    ∀ ε > 0, ∃ (X : Word) (e : X.Placement) (q : (K.sys X).pred a), dist p (put e q) < ε

  gauge : K.Height → space.Gauge
  upper (h : K.Height) {X : Word} (e : X.Placement) {a} (p : (K.sys X).pred a) :
    gauge h (put e p) ≤ h X p
  recover (h : K.Height) {a} (p : space.pred a) :
    ∀ ε > 0, ∀ c > gauge h p,
      ∃ (X : Word) (e : X.Placement) (q : (K.sys X).pred a), dist p (put e q) < ε ∧ h X q < c

  window : K.Window → space.Window
  window_complete (W) : (window W).dst.Complete
  scale_window (W) : (window W).scale = W.scale
  window_compat (W : K.Window) {X : Word} (e : X.Placement) :
    (W X).Compat (window W) (put e)
  rect {W : K.Window} : W.Rect → (window W).Rect
  depth {U V W : K.Window} : U.Depth V W → (window U).Depth (window V) (window W)
  pays {h : K.Height} {ι : Type} [Fintype ι] {w : ι → ℝ} {W : ι → K.Window} :
    h.Pays w W → (gauge h).Pays w (fun i => window (W i))

namespace WordKit.Stabilization

attribute [simp] len_put scale_window

end WordKit.Stabilization

/-- Existence of stabilization (proof block). -/
class Stabilize : Prop where
  build (K : WordKit) : Nonempty K.Stabilization

noncomputable def WordKit.stabilize [Stabilize] (K : WordKit) : K.Stabilization :=
  Classical.choice (Stabilize.build K)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
