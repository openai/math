module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Scope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Menu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Spine

/-!
# Ports — the geography

Two pieces of the setup for seeing the Laurent recipe:

* `Sky`, for the arithmetic sections; sensors on all finite rectangles,
  and wiring for label classes on positive rectangles on axes in use.
  The short stars for the determinant recipe (`Test`) are read here as well.
* `Scene`, for the puncture set.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open CategoryTheory Limits
open Laurent SAC

set_option autoImplicit false

variable {P : Plaza}

/-- Landscape of rectangle labels. -/
structure Sky (L : Alphabet P) where
  /-- Weights of the SAC solution. -/
  w : Weights
  /-- Reference width -/
  b : ℝ
  width : b = horizon / 2 - 100
  pos : 0 < b
  /-- Axes in use. -/
  axes : Set ℝ
  /-- Numbered axes for short stars. -/
  axis : ℕ ↪ ℝ
  live (n) : axis n ∈ axes
  spine : Spine axis
  /-- Sensor field for whole sections of positive rectangles. -/
  field (I : Finset ℝ) (_ : ↑I ⊆ axes) (d : Chart w I) : L.S.Signal
  /-- Label classes on that sensor, as a functor of the coefficient. -/
  wires (I : Finset ℝ) (_ : ↑I ⊆ axes) : Rig P w I
  /-- How they embed into the ambient labels modulo quiet. -/
  wire {I} (h) (d) : (wires I h).W d ⟶ L.ambient

attribute [local instance 2000] Preorder.smallCategory

variable {L : Alphabet P}

/-- This landscape arises from the sensors of the solution with stock A.
`calibration` exhibits the full scope and certification (including entropy),
with our fields its whole-section fields (after identifying the alphabets).
And `wire` really presents the label classes for those fields. -/
structure Sky.Compatible (K : Sky L) (A : Stock K.w) : Prop where
  calibration :
    ∃ (G : Scope A P K.b) (e : G.toAlphabet = L),
      ∀ I h, G.Certifies (K.wires I h) ∧
        ∀ d, cast (congrArg (fun M : Alphabet P => M.S.Signal) e) (G.field I d.val ⊤)
          = K.field I h d
  image (I h d M) : Mono (((K.wire (I := I) h d)).app M) ∧
    imageSubobject ((K.wire h d).app M) = L.group (K.field I h d) M
  inc (I h d e) (g : d ≤ e) : (K.wires I h).inc g ≫ K.wire h e = K.wire h d

/-- Localize to a finite set of axes. -/
structure Lookout (L : Alphabet P) extends Sky L where
  I : Finset ℝ
  sub : ↑I ⊆ axes

abbrev Sky.look (K : Sky L) (I : Finset ℝ) (h : ↑I ⊆ K.axes) : Lookout L :=
  ⟨K,I,h⟩

namespace Lookout

variable (N : Lookout L)

abbrev fits (a : Test) : Prop := a.face.map N.axis ⊆ N.I

abbrev shape (a : Test) (h : N.fits a) : Shape N.I := N.spine.shape a N.I h

abbrev rig := N.wires N.I N.sub
abbrev signal := N.field N.I N.sub
abbrev j (d) : N.rig.W d ⟶ L.ambient := N.wire N.sub d

/-- Reference rectangle. Its sensor is independent of the choice of axes,
by the scope enlargement rule. -/
def base : Chart N.w N.I :=
  ⟨fun _ => N.b • H, fun _ => by simpa [N.w.width_H] using N.pos⟩

end Lookout

/-- Reference sensor (using the empty rectangle). -/
def Sky.reference (K : Sky L) : L.S.Signal :=
  let N := K.look ∅ (by simp)
  N.signal N.base

open Classical in
/-- World for a finite puncture set S, with archimedean conventions. -/
structure Scene (M : Menu) (S : Finset Nat.Primes) where
  W : World S
  [fintype : Fintype W.V]
  arch : W.V
  arch_j (x) : (W.ref arch).val x = ‖M.j x‖
  reflect : G → G
  reflect_eq (g) (x) : M.j x = Complex.I →
    reflect g = if g x = x then 1 else M.conjugation

attribute [instance] Scene.fintype

/-- v is the p-adic place. -/
def Scene.range {M S} (s : Scene M S) (v : s.W.V) (p : Nat.Primes) : Prop :=
  Padic p.val (base (s.W.place v).val)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
