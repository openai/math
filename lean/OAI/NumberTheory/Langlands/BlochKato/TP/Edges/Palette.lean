module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Actor

/-!
# Palette API (internal)

Plot assigns a completed pencil to each wide budget; split values modeled
exactly by packet quotients, including the pure rectangle with no seam.
Comparison for increases in budget is injective; from rectangle to seam
is surjective. Atlas packs enough consequences of the extension theorem.

-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges
open ED ED.Torsion

abbrev Wid := Width I

def Tests (f : Fn) (U V : Wid) [Division] [TorsionData] : Prop := f ∈ gamma (V - U)

def step (x : I → P) : Wid := (2 : ℚ) • Width.sq x

def color [Division] [TorsionData] (x : I → P) (i : Bool) : Fn :=
  fun p => col i (x ⬝ᵥ p)

structure Polar where
  cross : (I → P) → (I → P) → ℝ
  symm : ∀ x y, cross x y = cross y x
  add : ∀ x y z, cross (x + y) z = cross x z + cross y z

def Polar.q (m : Polar) (x : I → P) : ℝ := m.cross x x

structure Room (E : Point) where
  El : Type
  [add : AddCommGroup El]
  [module : Module E.R El]
  stone : E.Stone El
  finite : E.h (Set.univ : Set El) {0} ≠ ⊤

instance {E : Point} : CoeSort (Room E) Type := ⟨Room.El⟩
attribute [instance] Room.add Room.module

def Room.size {E} (X : Room E) : ℝ := (E.h (Set.univ : Set X) {0}).toReal

structure Canvas (E : Point) where
  X : Wid → Room E
  act {U} (V : Wid) (f : Fn) : X U →ₗ[E.R] X V
  polar : Polar

namespace Canvas

variable [Division] [TorsionData] {E : Point}

structure Pair (a : Canvas E) (x : I → P) (U V W : Wid) : Prop where
  inj (u : a.X U) : (∀ i, a.act V (color x i) u = 0) → u = 0
  lift (v : Bool → a.X V)
    (h : a.act W (color x false) (v true) = a.act W (color x true) (v false)) :
    ∃ u : a.X U, ∀ i, a.act V (color x i) u = v i
  onto (w : a.X W) :
    ∃ u v : a.X V, a.act W (color x false) v - a.act W (color x true) u = w

structure Laws (a : Canvas E) (G : Wid → Prop) : Prop where
  zero : G 0
  up {U V} : G U → Width.Nonneg (V-U) → G V
  size (x) (r : ℚ) (h : G (r • Width.sq x)) :
    (a.X (r • Width.sq x)).size = (a.X 0).size + r * a.polar.q x
  unit {U} (h : G U) (u : a.X U) : a.act U 1 u = u
  add {U V} (hu : G U) (hv : G V) {f g} (hf : Tests f U V) (hg : Tests g U V) (u : a.X U) :
    a.act V (f+g) u = a.act V f u + a.act V g u
  mul {U V W} (hu : G U) (hv : G V) (hw : G W)
    {f g} (hf : Tests f U V) (hg : Tests g V W) (u : a.X U) :
    a.act W g (a.act V f u) = a.act W (g*f) u
  pair {U V W} (hu : G U) {x} (hv : V-U = step x) (hw : W-V = step x) :
    a.Pair x U V W
  detect {U V} (hu : G U) (h : Width.Nonneg (V-U)) (u : a.X U) :
    (∀ f, Tests f U V → a.act V f u = 0) → u = 0

end Canvas

namespace Box

variable {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ]

variable (b : Box E R Γ) (S : Slot E R Γ)

def rect : Slot E R Γ := ⟨fun _ => ⊥,0,0,0,0,0,0⟩

def toll (d : D) : I → Γ := fun i => ((d i : ℝ) * b.height i) • b.H

def good (C : I → Γ) (U : Wid) : Prop :=
  ∃ d, b.Wide S (C + b.toll d) ∧ Width.Nonneg (U - Width.diag d)

structure At (C : I → Γ) (d : D) (U : Wid) (B : I → Γ) : Prop where
  diag : U = Width.diag d
  shift : B = C + b.toll d
  wide : b.Wide S B

structure Plot extends Canvas E where
  stamp (U : Wid) (B : I → Γ) : b.W B →ₗ[E.R] X U

variable [Division] [TorsionData] {b}

structure Proper (C : I → Γ) (a : b.Plot) : Prop extends
    a.toCanvas.Laws (b.good S C) where
  wide : b.Wide S C
  onto {d U B} (h : b.At S C d U B) : Function.Surjective (a.stamp U B)
  ker {d U B} (h : b.At S C d U B) (u : b.W B) :
    a.stamp U B u = 0 ↔ (u : R) ∈ S.Z B
  action {d U A} (hu : b.At S C d U A) {e V B} (hv : b.At S C e V B)
    {f} (hf : Tests f U V) (u : b.W A) (v : b.W B)
    (he : b.wall.actor (e-d) f * u = (v : R)) :
    a.act V f (a.stamp U A u) = a.stamp V B v

abbrev Bridge (a c : b.Plot) := ∀ U, a.X U →ₗ[E.R] c.X U

structure Coherent (C D' : I → Γ) {a c : b.Plot} (i : Bridge a c) : Prop where
  act {U V} (hu : b.good S C U) (hv : b.good S C V) {f} (hf : Tests f U V) (u : a.X U) :
    i V (a.act V f u) = c.act V f (i U u)
  stamp {d U A} (h : b.At S C d U A) {B} (hb : B = D' + b.toll d)
    (u : b.W A) (v : b.W B) (he : (u : R) = v) :
    i U (a.stamp U A u) = c.stamp U B v

variable (b) [Lattice Γ]

def Track : Prop := S = rect ∨ b.SlotValid S

structure Atlas where
  plot : Slot E R Γ → (I → Γ) → b.Plot
  proper {S : _} (hs : b.Track S) {C} (hc : b.Wide S C) :
    Proper S C (plot S C)
  increase {S : _} (hs : b.Track S) {C B} (hc : b.Wide S C) (h : C ≤ B) :
    ∃ i : Bridge (plot S C) (plot S B),
      Coherent S C B i ∧ ∀ U, b.good S C U → Function.Injective (i U)
  project {S : _} (hs : b.Track S) {C} (hc : b.Wide S C) :
    ∃ i : Bridge (plot rect C) (plot S C),
      Coherent S C C i ∧ ∀ U, b.good S C U → Function.Surjective (i U)

end Box

class PaletteAPI [Division] [TorsionData] : Prop where
  atlas {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
    [AddCommGroup Γ] [Module ℝ Γ] [Lattice Γ] [IsOrderedAddMonoid Γ]
    [PosSMulMono ℝ Γ] (b : Box E R Γ) (h : b.Valid) : Nonempty b.Atlas
