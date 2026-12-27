module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectWire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.MotionDefs

/-!
# Integral rectangular shifts

`Transmitter` is an extension of a unary supported saturated shift to
a supported rectangular shift (compatible across all spectators,
i.e. boxes on the other axes).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open _root_.CategoryTheory CategoryTheory
open SharedCat Log Box

variable {R : Realization}

structure Owes (x : ℝ) (d : Pole) (D E : R.Rect) : Prop where
  hit : D x + d ≤ E x
  off : ∀ y, y ≠ x → D y ≤ E y

variable {x : ℝ} {d e : Pole} {D E F : R.Rect}

theorem Owes.pre (h : Owes x d E F) (e : D ≤ E) : Owes x d D F :=
  ⟨(add_le_add_left (e _) _).trans h.hit, fun y ne => (e _).trans (h.off y ne)⟩

theorem Owes.post (h : Owes x d D E) (e : E ≤ F) : Owes x d D F :=
  ⟨h.hit.trans (e _), fun y ne => (h.off y ne).trans (e _)⟩

theorem Owes.of_le (h : Owes x d D E) (l : e ≤ d) : Owes x e D E :=
  ⟨(add_le_add_right l _).trans h.hit, h.off⟩

theorem Owes.le (h : Owes x d D E) (l : 0 ≤ d) : D ≤ E := by
  intro y
  by_cases hy : y = x
  · simpa [hy] using (h.of_le l).hit
  · exact h.off y hy

theorem owes_iff :
    Owes x d D E ↔ D.update x (D x + d) ≤ E := by
  constructor
  · intro h y
    by_cases hy : y = x
    · simpa [hy] using h.hit
    · simpa [hy] using h.off y hy
  · intro h
    exact ⟨by simpa using h x, fun y hy => by simpa [hy] using h y⟩

theorem owes_update (D : R.Rect) {p q : Pole} (h : p + d ≤ q) :
    Owes x d (D.update x p) (D.update x q) :=
  ⟨by simpa, fun y hy => by simp [hy]⟩

theorem owes_single {p q : Pole} (h : p + d ≤ q) :
    Owes x d (single x p : R.Rect) (single x q) :=
  owes_update .base h

variable (R)

structure Transmitter (x : ℝ) (d : Pole) where
  app (D E : R.Rect) (h : Owes x d D E) : R.rectW.obj D ⟶ R.rectW.obj E
  support {D E : R.Rect} (h : Owes x d D E) {s : Set ℝ} (hx : x ∈ s)
    (u : On s D) (v : On s E) : (app D E h).over (R.palette s)
  pre {D E F : R.Rect} (a : D ≤ E) (h : Owes x d E F) :
    inc R.rectW a ≫ app E F h = app D F (h.pre a)
  post {D E F : R.Rect} (h : Owes x d D E) (a : E ≤ F) :
    app D E h ≫ inc R.rectW a = app D F (h.post a)

namespace Transmitter
variable {R} (T : R.Transmitter x d)
attribute [reassoc] pre post

def relax (h : d ≤ e) : R.Transmitter x e where
  app D E a := T.app D E (a.of_le h)
  support a := T.support (a.of_le h)
  pre l a := T.pre l (a.of_le h)
  post a l := T.post (a.of_le h) l

theorem relax_app (h : d ≤ e) (a : Owes x e D E) :
    (T.relax h).app D E a = T.app D E (a.of_le h) := rfl

variable [R.World] {s : Set ℝ}

def over (hx : x ∈ s) (u : On s D) (v : On s E) (h : Owes x d D E) :
    R.supported.here u ⟶ R.supported.here v :=
  RawOver.liftHom (T.app D E h) (T.support h hx u v)

@[simp]
theorem over_raw (hx : x ∈ s) (u : On s D) (v : On s E) (h : Owes x d D E) :
    (T.over hx u v h).raw = T.app D E h := rfl

@[reassoc]
theorem move_over (hx : x ∈ s) (u : On s D) (v : On s E) (w : On s F)
    (e : D ≤ E) (h : Owes x d E F) :
    R.supported.move u v e ≫ T.over hx v w h = T.over hx u w (h.pre e) :=
  Proj.Hom.raw_ext (T.pre e h)

@[reassoc]
theorem over_move (hx : x ∈ s) (u : On s D) (v : On s E) (w : On s F)
    (h : Owes x d D E) (e : E ≤ F) :
    T.over hx u v h ≫ R.supported.move v w e = T.over hx u w (h.post e) :=
  Proj.Hom.raw_ext (T.post h e)

/-- Unary restriction. -/
def unary : Sat (R.sWire x) (R.sWire x) d where
  app p q h := T.over (Set.mem_singleton x)
    ((R.singleSlice x).onBox p) ((R.singleSlice x).onBox q) (owes_single h)
  pre f h := Proj.Hom.raw_ext (T.pre (R.single_mono x f.le) (owes_single h))
  post h f := Proj.Hom.raw_ext (T.post (owes_single h) (R.single_mono x f.le))

theorem unary_raw (p q : Pole) (h : p+d ≤ q) :
    (T.unary.app p q h).raw = T.app _ _ (owes_single h) := rfl

theorem unary_relax (h : d ≤ e) : (T.relax h).unary = T.unary.relax h := rfl

end Transmitter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
