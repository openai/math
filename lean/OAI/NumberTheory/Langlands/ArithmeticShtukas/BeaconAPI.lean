module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.ReseedAPI
public import OAI.NumberTheory.Langlands.ScaleDef

/-!
# Beacon API for signal propagation

`Beacon`: eventually (height sufficiently large compared to path length)
reading bounded by a constant times a full-path rank. The constant may grow
like 2^i on a grid of heights b^i. No uniformity.

`Beam`: quantified version (threshold r for height, cost c before the growth 2^i).

Bootstrap: if rates on the category are good, then a Beacon reading
of reasonable norm automatically has **uniform** Beam bounds, irrespective
of the witnesses used to recognize Beacon.

Used to see uniform bounds on a large class of *normalized* readings,
and to carry across bounded ultraproducts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

variable {C : TriCat.{0}}

def Beam (P : ℝ → Price C) (G : Grid) (a : Bow C) (f : C → ℝ) (r c l : ℝ) : Prop :=
  ∀ (i j : ℕ), 0 < j → r * (256*j)^G.g ≤ G.b^i →
    Estimate (P (G.b^i)) (a^j) f l (c * 2^i) 0

def Beacon (P : ℝ → Price C) (G : Grid) (a : Bow C) (f : C → ℝ) : Prop :=
  ∃ r c, Beam P G a f r c (7/16)

/-- Path ranks of length j. -/
def ρ (P : Price C) (a : Bow C) (j : ℕ) (p : ℝ) (X : C) : ℝ :=
  P.rk p ((a^j).β.app X)

/-- `a.T` has normalized rate `r`. `a.A` is passive with scale factor `s`
(scaling path ranks too in the affordable range, for low inputs). -/
structure Socket (P : ℝ → Price C) (g : ℕ) (a : Bow C) (r s : ℝ) : Prop
    extends Rate P g a r where
  pos : 0 < s
  z (u) : 1 ≤ u → ∀ X, (P u).Z (a.A.obj X) = s • (P u).Z X
  rank (u) : 1 ≤ u → ∀ (j : ℕ), 0 < j → r*(128*j)^g ≤ u → ∀ (p q : ℝ), q < p+3/4 →
    ∀ X, (P u).Low q X → ρ (P u) a j p (a.A.obj X) = s * ρ (P u) a j p X

def Passive (a : Bow C) (f : C → ℝ) (s : ℝ) : Prop :=
  ∀ X, f (a.A.obj X) = s * f X

/-- Bootstrap input style. -/
structure Lamp (P : ℝ → Price C) (G : Grid) (a : Bow C) (f : C → ℝ) (s : ℝ) : Prop where
  charge : IsCharge f
  beacon : Beacon P G a f
  passive : Passive a f s


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

/-!
# Comparing full arrows, with displayed target but intrinsic source

Used to compare path ranks. Only **single-arrow** compatibility needed
throughout, no naturality or coherence through-path.
-/


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory

variable {C D : TriCat.{0}}

def Bow.act (a : Bow C) {X Y : C} (f : X ⟶ Y) :
    a.A.obj X ⟶ a.T.obj Y := a.A.map f ≫ a.β.app Y

namespace Detect.Signal

/-- Scalar display factor. -/
structure Show (P : Price C) (Q : Price D) (F : C ⥤ D) (k : ℝ) : Prop where
  pos : 0 < k
  display : (P.scale k 0).Display Q F

/-- Two arrows agree with one another: using an actual iso in `D` on the
source-side, but only a displayed iso on the target-side. -/
def Half (Q : Price D) {A X B Y : D} (f : A ⟶ X) (g : B ⟶ Y) : Prop :=
  ∃ (e : A ≅ B) (E : TriCat.{0}) (R : Price E) (G : D ⥤ E), Q.Display R G ∧
    ∃ t : G.obj X ≅ G.obj Y, G.map f ≫ t.hom = G.map (e.hom ≫ g)

/-- A scaled display which compares two Bows. -/
structure Plug (P : Price C) (a : Bow C) (Q : Price D) (b : Bow D) (F : C ⥤ D)
    (k : ℝ) : Prop extends Show P Q F k where
  half : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Half Q (F.map (a.act f)) (b.act (F.map f))

/-- Comparing using a family of displays, where taking a step
potentially moves us to another member (depending on an arrow!).
E.g. to carry varying passive spectators through an action. -/
structure Switch (P : Price C) (a : Bow C) (Q : Price D) (b : Bow D) (S : Set (C ⥤ D))
    (k : ℝ) : Prop where
  shows : ∀ F ∈ S, Show P Q F k
  half : ∀ F ∈ S, ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    ∃ F' ∈ S, Half Q (F'.map (a.act f)) (b.act (F.map f))


end Detect.Signal
end OAI.NumberTheory.Langlands.ArithmeticShtukas

/-!
# Limit transfer of signal

Bare input to pass Socket + Beacon to some limit (typically a BUP
activation, or something mapping to it).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

open Filter Topology

variable {I : Type} {C : I → TriCat.{0}} {D : TriCat.{0}}

/-- Compatibility with a limit at one price. -/
structure Sync (l : Filter I) (R : (∀ i, C i) → D → Prop)
    (P : ∀ i, Price (C i)) (a : ∀ i, Bow (C i)) (Q : Price D) (b : Bow D) : Prop where
  src ⦃x y⦄ : R x y → R (fun i => (a i).A.obj (x i)) (b.A.obj y)
  dst ⦃x y⦄ : R x y → R (fun i => (a i).T.obj (x i)) (b.T.obj y)
  z ⦃x y⦄ : R x y → Tendsto (fun i => (P i).Z (x i)) l (𝓝 (Q.Z y))
  mass ⦃x y⦄ : R x y → Tendsto (fun i => (P i).mass (x i)) l (𝓝 (Q.mass y))
  rank ⦃x y⦄ : R x y → ∀ j p, Tendsto (fun i => ρ (P i) (a i) j p (x i)) l (𝓝 (ρ Q b j p y))
  ge ⦃x y p⦄ : R x y → (∀ᶠ i in l, (P i).Ge p (x i)) → Q.Ge p y
  low ⦃x y p⦄ : R x y → (∀ᶠ i in l, (P i).Low p (x i)) → Q.Low p y
  rep ⦃p q v w y⦄ : p < q → v < w → Q.Icc q v y →
    ∃ x, R x y ∧ ∀ᶠ i in l, (P i).Icc p w (x i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
