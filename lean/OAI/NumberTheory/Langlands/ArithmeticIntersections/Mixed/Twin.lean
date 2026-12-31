module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Movement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Panorama

/-!
# Keeping the systems joint through two movements

Tools for the actual-limit recipe. Use the left system for the scalar diagrams,
physical systems and literal diagrams. Use the right system's spindle for the
active family. The other system's physical & literal are auxiliary only.

The extra marking `m` allows for carrying still more comparison data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Suite

variable [HaveSun] {B : Base} [Full B.R] {T : PlaceTower}

def Twin (x y : Raw B T) (m : Marking B) : Prop :=
  Marking.Joint (x.marking ⊔ y.marking ⊔ m)

def useRight (x y : Raw B T) : Raw B T :=
  ⟨_,y.flow,x.physical,x.archive⟩

namespace Twin

variable {x y : Raw B T} {m : Marking B}

theorem diag (h : Marking.Joint (x.marking ⊔ m)) : Twin x x m := by
  rwa [Twin, sup_idem]

theorem scale [Marking.ScaleAPI] {c : PosReal} [Full (B.scale c).R]
    {x' y' : Raw (B.scale c) T} {m' : Marking (B.scale c)}
    (hx : Raw.Scales c x x') (hy : Raw.Scales c y y') (hm : Marking.Resizes B c m m')
    (h : Twin x y m) : Twin x' y' m' :=
  ((hx.marking.sup hy.marking).sup hm).joint h

theorem pass [GoodModelAPI] [Marking.TransportAPI]
    {I : Type} {U : UFrame I} {A : I → Base} [∀ i, Full (A i).R] {Ts : I → PlaceTower}
    {xs ys : ∀ i, Raw (A i) (Ts i)} {s : ∀ i, Marking (A i)}
    {r : Base.Relay U A B}
    (hx : Raw.Passes r xs x) (hy : Raw.Passes r ys y) (hm : Marking.Lifts r s m)
    (h : ∀ i, Twin (xs i) (ys i) (s i)) : Twin x y m :=
  ((hx.marking.sup hy.marking).sup hm).joint (.of_forall h)

theorem both_views (h : Twin x y m) (hx : x.Panorama) {z w : Raw B T}
    (hz : x.View z) (hw : x.View w) : Twin z w m := by
  have k := hx.extend (Marking.Joint.mono h (sup_le_sup_right le_sup_left m))
  exact k.mono (sup_le_sup_right (sup_le hz.inside hw.inside) m)

private theorem le : (useRight x y).marking ≤ x.marking ⊔ y.marking :=
  sup_le (x.archive_le.trans le_sup_left) <|
    sup_le (y.flow_le.trans le_sup_right) (x.physical_le.trans le_sup_left)

theorem valid (h : Twin x y m) (hx : x.Valid) (hy : y.Valid) : (useRight x y).Valid :=
  ⟨hy.spindle,hy.flow,hx.physical,hx.archive,Marking.Joint.mono h (le.trans le_sup_left)⟩

/-- Use this marking as additional input to joint comparison of the left system. -/
theorem extra (h : Twin x y m) (hm : m.Sound) (hp : (useRight x y).Panorama) :
    let g := (useRight x y).wide ⊔ m
    g.Sound ∧ Marking.Joint (x.marking ⊔ g) ∧ (useRight x y).marking ≤ g := by
  refine ⟨hp.sound.sup hm, ?_, (Raw.View.inside .here).trans le_sup_left⟩
  rw [sup_left_comm]
  exact hp.extend <| Marking.Joint.mono h <|
    sup_le (le.trans le_sup_left) (sup_le_sup_right le_sup_left m)

end Twin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
