module

public import OAI.NumberTheory.Langlands.PairHeart
public import OAI.NumberTheory.Langlands.Fock.Wallpaper
public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec
public import OAI.NumberTheory.Langlands.DG.Quiver
public import OAI.NumberTheory.Langlands.Probe.Shape
public import OAI.NumberTheory.Langlands.Probe.Model
public import OAI.NumberTheory.Langlands.Price.Integral
public import OAI.NumberTheory.Langlands.ScaleDef
public import OAI.NumberTheory.Langlands.CompleteDef

/-!
# Interface to the Fock construction

Hypotheses: full quiver seal into a multi-probe over pure integer
coefficients; compatible exterior products on coefficient generators,
with lifts on seed vertices satisfying footprint comparisons at high line
levels.

We seek to extend the vertex moves to reels and to prove pairability.
`HotelLaw` is the API **target** capturing this implication.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Fock

open DG LatticeModifications _root_.CategoryTheory Filter

section

variable {E : Ac.{0}} [Abel E] {C : DGCat.{0}} [Stable C]

/-- Pure integer coefficients. -/
structure Venue (r : Length E ℝ) (P : Price C.triCat) (i : AF E C.triCat.ac) : Prop where
  integral : P.IsIntegral
  pure {p X Y} : P.Low p X → P.High p Y → ∀ f : X ⟶ Y, f = 0
  complete : P.Complete
  full : i.Full
  faithful : i.Faithful
  image (x) : P.Icc 0 0 (C.triCat.unpack (i x))
  onto {X} : P.Icc 0 0 X → ∃ x, Nonempty (C.triCat.unpack (i x) ≅ X)
  charge (x) : P.Z (C.triCat.unpack (i x)) = (r x : ℂ)

end

section

variable {E : Ac.{0}} {S : DGCat.{0}} [Stable S]

/-- The reel admits enhancement of functors, lifting transformations. -/
def Reel.Lifts (A : Reel E S.triCat) : Prop :=
  ∃ (F : E → Enh S S) (e : ∀ x, (F x).h ≅ A.left x),
    ∀ ⦃x y⦄ (f : Mor x y), ∃ α : F x ⟶ F y,
      ∀ X, atV α X ≫ (e y).hom.app X = (e x).hom.app X ≫ A.map f (𝟙 X)

end

variable (Q : DG.Graph) {α : Type} (d : α → ℕ) (C : DGCat.{0}) [Stable C] (I : Type)

/-- A quiver probe sealing base (parameters external). -/
structure VenueBook where
  eval : Diag Q.shape (Probe.cat ℚ d C)
  price : I → Price (Probe.cat ℚ d C).triCat

abbrev Levels (α : Type) := α → ℚ
abbrev Tick (x y : Levels α) := Probe.bundle d x ⟶ Probe.bundle d y

variable {Q d C I} {B : VenueBook Q d C I}

@[instance_reducible] def VenueBook.base (B : VenueBook Q d C I) : SealBase where
  K := Q.shape
  T := Probe.cat ℚ d C
  eval := B.eval
  I := I
  price := B.price

def VenueBook.Tuned [Fintype α] (B : VenueBook Q d C I)
    (P : Price C.triCat) : Prop :=
  ∃ V : (α → ℂ) → Price (Probe.cat ℚ d C).triCat,
    Probe.Model d (Probe.eval ℚ d C) P V ∧
    ∀ i, ∃ z ∈ Probe.upper, ∃ k : ℝ, 0 < k ∧ ∃ θ : ℝ, B.price i = (V z).scale k θ

variable {wire : Q.Obj → Q.Obj → Type}

structure Mural (s : Seal B.base) (wire : Q.Obj → Q.Obj → Type) where
  arrow : ∀ {a b}, wire a b → (s.gen.ob a ⟶ s.gen.ob b)

variable {s : Seal B.base} {E : Ac.{0}}

namespace Mural

/-- Wire arrows include identities and generator arrows. -/
structure Covers (u : Mural s wire) : Prop where
  id (a) : ∃ h : wire a a, u.arrow h = 𝟙 _
  edge {a b} (f : Q.edge a b) : ∃ h : wire a b, u.arrow h = s.gen.arm (Q.arrow_gen f)

variable (u : Mural s wire) (i : AF E C.triCat.ac) (w : Wallpaper E wire (Tick d))

/-- Footprints realized asymptotically by high evaluations. -/
def Fits : Prop :=
  ∃ ink : ∀ (a : Q.Obj) (x : Levels α),
      C.triCat.unpack (i (w.row a x)) ⟶
        (Probe.eval ℚ d C x).obj (s.test.ob (s.gen.ob a)),
    (∀ a, ∀ᶠ x in atTop, IsIso (ink a x)) ∧
    (∀ a, ∃ z, ∀ ⦃x y : Levels α⦄, z ≤ x → z ≤ y → ∀ r : Tick d x y,
      (i.map (w.line a r)).untri ≫ ink a y =
        ink a x ≫ ((Probe.panel ℚ d C).map r).app (s.test.ob (s.gen.ob a))) ∧
    (∀ ⦃a b⦄ (h : wire a b), ∀ᶠ x in atTop,
      (i.map (w.here h x)).untri ≫ ink b x =
        ink a x ≫ (Probe.eval ℚ d C x).map (s.test.h.map (u.arrow h)))

variable [Fintype α] [Abel E]

/-- Shared venue/mural hypotheses. -/
structure Ready (r : Length E ℝ) (w : Wallpaper E wire (Tick d)) : Prop where
  spec : s.Spec .full
  nonempty : Nonempty I
  narrow (a b : Q.Obj) : ∃ j p,
    (s.price j).Ioc p (p+1) (s.gen.ob a) ∧ (s.price j).Ioc p (p+1) (s.gen.ob b)
  covers : u.Covers
  venue : ∃ P i, Venue r P i ∧ B.Tuned P ∧ u.Fits i w

variable {w}

/-- A reel extending a move (on the entire seal). -/
structure Plays (r : Length E ℝ) {m} (f : w.Move m)
    (A : Reel E s.S.triCat) : Prop where
  lifts : A.Lifts
  projects (j : I) : A.Projects (s.price j) r
  on_wire : ∃ e : ∀ x a, A x (s.gen.ob a) ≅ s.gen.ob (f.dest x a),
    ∀ ⦃x y a b⦄ (g : Mor x y) (h : wire a b),
      A.map g (u.arrow h) ≫ (e y b).hom =
        (e x a).hom ≫ u.arrow (f.send g h)

end Mural

variable [Fintype α] [Abel E]

/-- The target at a mural. -/
structure Mural.Solved (u : Mural s wire) (r : Length E ℝ)
    (w : Wallpaper E wire (Tick d)) : Prop where
  extend {m : BiAF E E E} (hr : ∀ x y, r (m x y) = r x * r y)
    {f : w.Move m} (hf : f.Valid) : ∃ A, u.Plays r f A
  pair {Λ : Type} {L : Labels Λ} {m : Λ → BiAF E E E}
      {T : GrSym (L.mul m)} (ht : T.Coherent)
      (hr : ∀ l x y, r (m l x y) = r x * r y)
      {f : ∀ l, w.Move (m l)} (hc : Wallpaper.Compatible T f)
      {A : Λ → Reel E s.S.triCat} (h : ∀ l, u.Plays r (f l) (A l))
      {P : Price s.S.triCat}
      (hP : ∃ (j : I) (k : ℝ), 0 < k ∧ ∃ θ, P = (s.price j).scale k θ)
      (hQ : (A L.pair).Preserves P) (p : ℝ) :
    (reelDuo r A L.pair P hQ p).Pairable

class HotelLaw : Prop where
  solve {Q : DG.Graph} {α : Type} [Fintype α] {d : α → ℕ}
    {C : DGCat.{0}} [Stable C] {I : Type} {B : VenueBook Q d C I}
    {s : Seal B.base} {E : Ac.{0}} [Abel E] [QLinear E]
    {wire} {u : Mural s wire} {r : Length E ℝ} {w} :
    u.Ready r w → u.Solved r w

end OAI.NumberTheory.Langlands.Fock
