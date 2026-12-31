module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Test

/-! Tags and verified stamp. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

open FIN CMP Studio
open scoped NNReal

open Layer Filter

structure Trunk where
  J : Finset ℕ
  S : Finset VPlace
  b : Board

abbrev Trunk.r (g : Trunk) (D : ℝ≥0) : FIN.Route :=
  ⟨g.J,g.S,g.b,D⟩

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R I : Type} [Ring R] {M : Ob R}
  (V : Veneer K I M)

def Spits (r : FIN.Route) (w : VPlace) (t : ℝ≥0)
    (l : Layer) (x : ↥r.J) (d : Holes) (X : Ob R)
    (f : etch V x l (r.wide w t) →ₗ[R] X) : Prop :=
  ∀ u, f u = 0 ↔ u.1 ∈ etch V x l (r.hot t) ⊔ etch V x l d

structure Tags (g : Trunk) (w : VPlace) (N : Shelf R g.J) where
  tag (D t : ℝ≥0) (l : Layer) (x : ↥g.J) :
    etch V x l ((g.r D).wide w t) →ₗ[R] (N.seat D).cold l x


/-- Strict form of Test: stake witness only. -/
def Strict [Fintype I] (j : Joint K M) (V : Veneer K I M) (r : FIN.Route)
    (w : Place ℚ) (t' : ℝ≥0) (s : ℝ) (e : Edge r.J) (x y : I → M) : Prop :=
  ∃ c : I → M, seamLeg j V r w s e e.x crown (r.stake w t') c ∧
    ∀ σ i, (apply (V.table σ) y - x - c) i ∈
      j e.x e.y ((r.b.ribbon K e).piece V.field σ)

abbrev Sheets (r : FIN.Route) (w : Place ℚ) (t : ℝ≥0) :=
  ∀ x : ↥r.J, etch V x wood (r.wide w t)

variable [Fintype I] in
def Tests (j : Joint K M) (r : FIN.Route) (w : Place ℚ) (t t' : ℝ≥0)
    (s : ℝ) (u : Sheets V r w t) : Prop :=
  ∀ e : Edge r.J, Test j V r w t t' s e (u e.x).val (u e.y).val

variable [Fintype I] in
def Zeroes (j : Joint K M) (r : FIN.Route) (w : Place ℚ) (t t' : ℝ≥0)
    (s : ℝ) (u : Sheets V r w t) : Prop :=
  ∀ e : Edge r.J, Strict j V r w t' s e (u e.x).val (u e.y).val

section

variable (j : Joint K M) (r : FIN.Route) (w : Place ℚ)

def Pale (e : Edge r.J) (u : I → M) : Prop :=
  ∀ σ i, u i ∈ j e.x e.y ((r.b.ribbon K e).piece V.field σ)

variable [Fintype I]

def Carries (s : ℝ) (e : Edge r.J) (d d' : Holes) : Prop :=
  ∀ u, seamLeg j V r w s e e.y wood d u →
    ∃ v, seamLeg j V r w s e e.x crown d' v ∧
      ∀ σ i, (apply (V.table σ) u - v) i ∈
        j e.x e.y ((r.b.ribbon K e).piece V.field σ)

/-- Edge band interpretation: transport and two faithfulness properties
of the arch target (wide crown legs on colors modulo stake crown legs). -/
structure Carriage (t t' : ℝ≥0) (s : ℝ) (e : Edge r.J) : Prop where
  wide : Carries V j r w s e (r.wide w t) (r.wide w t')
  hot : Carries V j r w s e (r.hot t) (r.hot t')
  stake : Carries V j r w s e (r.stake w t) (r.stake w t')
  root (u v) : u ∈ etch V e.x wood (r.wide w t') →
    seamLeg j V r w s e e.x crown (r.stake w t') v →
    Pale V j r e (u - v) → u ∈ etch V e.x wood (r.stake w t')
  leg (u v) : seamLeg j V r w s e e.x crown (r.hot t') u →
    seamLeg j V r w s e e.x crown (r.stake w t') v →
    Pale V j r e (u - v) → Pale V j r e u

end

namespace Tags

variable {V} {g : Trunk} {w : VPlace} {N : Shelf R g.J}
  (T : Tags V g w N)

def peeled (D t x) := ((N.seat D).peel x).comp (T.tag D t wood x)

structure Full (D t : ℝ≥0) : Prop where
  surj (l x) : Function.Surjective (T.tag D t l x)
  peel (x) : Function.Surjective (T.peeled D t x)


/-- Tags at wide rectangles, with kernels from the narrower rectangles.
Peeled tags computed simply by changing one of the two. All maps on the
shelf exhibited via keeping the pulse. In conjunction with `Full` at
large widths this determines the modules as quotients and the maps. -/
structure Valid : Prop where
  ker (D t l x) :
    Spits V (g.r D) w t l x ((g.r D).stake w t) _ (T.tag D t l x)
  peel (D t x) :
    Spits V (g.r D) w t wood x ((g.r D).sunStake w t) _ (T.peeled D t x)
  step (D t) {l l'} (s : Step l l') (x u v) :
    u.val = v.val → (N.seat D).step s x (T.tag D t l x u) = T.tag D t l' x v
  rel {D D' t t'} (le : D ≤ D') (h : t' ≤ t) (l x u v) :
    u.val = v.val → N.rel le l x (T.tag D' t' l x u) = T.tag D t l x v

abbrev mark (D t) (u : Sheets V (g.r D) w t) := fun x => T.tag D t wood x (u x)

/-- Band reading. -/
structure Literal [Fintype I] (j : Joint K M) (D t t' : ℝ≥0)
    (Z : Submodule R (∀ x, (N.seat D).twig x)) (s : ℝ) : Prop where
  day (x : ↥g.J) : etch V x wood (g.r D).day = ⊥
  stable (u v : Sheets V (g.r D) w t)
      (h : ∀ x : ↥g.J, (u x).val - (v x).val ∈ etch V x wood ((g.r D).stake w t)) :
    (Tests V j (g.r D) w t t' s u ↔ Tests V j (g.r D) w t t' s v) ∧
    (Zeroes V j (g.r D) w t t' s u ↔ Zeroes V j (g.r D) w t t' s v)
  all (v) :
    v ∈ Z ↔ ∃ u, T.mark D t u = v ∧ Tests V j (g.r D) w t t' s u
  split (v) :
    v ∈ Z ∧ (N.seat D).shave v = 0 ↔
    ∃ u, T.mark D t u = v ∧
      (∀ x : ↥g.J, (u x).val ∈ etch V x wood ((g.r D).sunStake w t)) ∧
      Zeroes V j (g.r D) w t t' s u

/-- The stamp gives the PP test at these widths.
Any sufficiently large auxiliary s may be used. -/
structure Verified [Fintype I] (j : Joint K M) (D t t' : ℝ≥0) (U : Stamp (N.seat D)) :
    Prop where
  full : T.Full D t
  prints : U.Prints
  test : ∀ᶠ s in atTop, ∀ e x y,
    ((T.tag D t brick e.x x, T.tag D t brick e.y y) ∈ U.edge e ↔
      Test j V (g.r D) w t t' s e x.val y.val)
  literal : ∀ᶠ s in atTop, T.Literal j D t t' U.result s
  carriage : ∀ᶠ s in atTop, ∀ e, Carriage V j (g.r D) w t t' s e

end Tags


end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
