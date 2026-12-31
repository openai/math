module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Broker
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auction
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Swivel
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Flick

/-!
# Reel Turnover

Comparison of two purchased (or intermediate, passage-only) camera
pairs, at a common positive guard of widths:

* unary: glowing viewer changes for any common width in guard;
* binary: paired kernels agree by Swivel through changes;
* furnishing matinees for each DMap.

No masses here: those later come statically from Windrose stipends.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

open LatticeModifications Pair Illum Emission Supply DG Aero

variable [Serre.Available.{0}] [Db.Law]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {A : Air g K} {e : A.Spool} {M : Type} {w : Coord g}
    {Y X : Galaxy g K} {q p : Pole g K}
    {b : Spark g} {a : Pilot q p} {s : Droit}

set_option backward.isDefEq.lazyProjDelta false


open _root_.CategoryTheory PIT

/-- Guards on widths in X and Y. -/
structure Channel where
  x : Qty → Prop
  y : Qty → Prop

section
variable (A)
abbrev baseObj (m : A.Logs) (G : Face) :=
  A.f.bare mainU G m A.mode

abbrev DX (m : A.Logs) (w : Coord g) := (A.baseObj m w.lhs).venue.C
abbrev DY (m : A.Logs) (w : Coord g) := (A.baseObj m w.rhs).venue.C
end

structure Port (A : Air g K) (m : A.Logs) (G : Face) where
  star : StarFinder A.f mainU G m A.mode

structure Portrait (A : Air g K) (M : Type) (m : A.Logs) (w : Coord g) where
  x : Port A m w.lhs
  y : Port A m w.rhs
  meal : A.Portion m M

variable {m n l : A.Logs}

namespace Port

variable {G H : Face} (X₁ : Port A m G) (X₂ : Port A n H)

abbrev Eye (_ : Port A m G) := (A.baseObj m G).all.Eye
abbrev wire (i : X₁.Eye) := X₁.star.lens.wire i
abbrev shot (i : X₁.Eye) := X₁.star.lens.shot i

abbrev Change (i : X₁.Eye) (j : X₂.Eye) :=
  IsoA (A.f.see mainU (X₁.wire i)) (A.f.see mainU (X₂.wire j))

def Opens (guard : Qty → Prop) : Prop :=
  ∀ ⦃z⦄, guard z → ∃ i : X₁.Eye, i.w = z

end Port

section
variable {G H : Face}

/-- Reel for one DMap, furnishing mobility between any eyes in the guard. -/
structure Reel
    (guard : Qty → Prop) (X₁ : Port A m G) (X₂ : Port A n H)
    (u : (A.baseObj m G).venue.C ⟶ (A.baseObj n H).venue.C) where
  source : X₁.Opens guard
  target : X₂.Opens guard
  flick : Flick (A.baseObj m G) (A.baseObj n H) u
  flow : ∀ i j, X₁.Change X₂ i j → Prop
  glow ⦃i j δ⦄ : flow i j δ → flick.Glow X₁.star.lens X₂.star.lens i j δ
  guarded ⦃i j δ⦄ : flow i j δ → guard i.w ∧ i.w = j.w
  moves ⦃i : X₁.Eye⦄ ⦃j : X₂.Eye⦄ : guard i.w → i.w = j.w → ∃ δ, flow i j δ

end

abbrev Portrait.neg (P : Portrait A M m w) (i : P.x.Eye) (j : P.y.Eye) (ω : M) :=
  (A.f.see mainU).sub ((P.x.shot i).kernel (P.y.shot j) P.meal ω)

variable {w' w'' : Coord g}

/-- Synchronous turnover of a pair. -/
def Turnover (e : A.Spool) (c : Channel)
    (P : Portrait A M m w) (Q : Portrait A M n w')
    (u : A.DX m w ⟶ A.DX n w')
    (v : A.DY m w ⟶ A.DY n w') : Prop :=
  ∃ f : Reel c.x P.x Q.x u, ∃ g : Reel c.y P.y Q.y v,
    ∀ ⦃i i' δ j j' ε⦄, f.flow i i' δ → g.flow j j' ε →
      ∀ ω, Swivel e.d δ ε (P.neg i j ω) (Q.neg i' j' ω)

namespace Reel

variable {G H J : Face}
    {guard : Qty → Prop} {X₁ : Port A m G} {X₂ : Port A n H} {X₃ : Port A l J}
    {u : (A.baseObj m G).venue.C ⟶ (A.baseObj n H).venue.C}
    {v : (A.baseObj n H).venue.C ⟶ (A.baseObj l J).venue.C}
    (f : Reel guard X₁ X₂ u)

@[instance_reducible]
def seq (f' : Reel guard X₂ X₃ v) : Reel guard X₁ X₃ (u ≫ v) where
  source := f.source
  target := f'.target
  flick := f.flick.seq f'.flick
  flow i k γ := ∃ j δ ε, f.flow i j δ ∧ f'.flow j k ε ∧ γ = δ.trans ε
  glow := by
    rintro i k _ ⟨j,δ,ε,d,e,rfl⟩
    exact Album.Glows.seq (f.glow d) (f'.glow e)
  guarded := by
    rintro i k _ ⟨j,δ,ε,d,e,rfl⟩
    exact ⟨(f.guarded d).1,(f.guarded d).2.trans (f'.guarded e).2⟩
  moves := by
    intro i k g eq
    obtain ⟨j,h⟩ := f.target g
    obtain ⟨δ,d⟩ := f.moves g h.symm
    obtain ⟨ε,e⟩ := f'.moves (h.symm ▸ g) (h.trans eq)
    exact ⟨_,j,_,_,d,e,rfl⟩

lemma turn [IsIso u] : ∃ f' : Reel guard X₂ X₁ (inv u),
    ∀ ⦃i j δ⦄, f'.flow j i δ → f.flow i j δ.symm := by
  obtain ⟨t,r⟩ := f.flick.turn
  exact ⟨{
    source := f.target
    target := f.source
    flick := t
    flow j i δ := f.flow i j δ.symm
    glow _ _ _ h := Album.Glows.back (f.glow h) r
    guarded _ _ _ h := by
      obtain ⟨d,e⟩ := f.guarded h
      exact ⟨e ▸ d,e.symm⟩
    moves _ _ g eq := by
      obtain ⟨δ,d⟩ := f.moves (eq ▸ g) eq.symm
      exact ⟨δ.symm,d⟩
  }, fun _ _ _ h => h⟩

end Reel

namespace Turnover
variable {P : Portrait A M m w} {Q : Portrait A M n w'} {R : Portrait A M l w''}
  {c : Channel}
  {u : A.DX m w ⟶ A.DX n w'}
  {v : A.DY m w ⟶ A.DY n w'}
  {u' : A.DX n w' ⟶ A.DX l w''}
  {v' : A.DY n w' ⟶ A.DY l w''}

lemma seq (h : Turnover e c P Q u v) (h' : Turnover e c Q R u' v') :
    Turnover e c P R (u ≫ u') (v ≫ v') := by
  obtain ⟨f,g,s⟩ := h
  obtain ⟨f',g',t⟩ := h'
  refine ⟨f.seq f',g.seq g',?_⟩
  rintro _ _ _ _ _ _ ⟨_,_,_,d,d',rfl⟩ ⟨_,_,_,e,e',rfl⟩ ω
  exact (s d e ω).trans (t d' e' ω)

lemma turn [IsIso u] [IsIso v] (h : Turnover e c P Q u v) :
    Turnover e c Q P (inv u) (inv v) := by
  obtain ⟨f,g,s⟩ := h
  obtain ⟨f',d⟩ := f.turn
  obtain ⟨g',e⟩ := g.turn
  exact ⟨f',g',fun _ _ _ _ _ _ h k ω => (s (d h) (e k) ω).symm⟩

end Turnover
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
