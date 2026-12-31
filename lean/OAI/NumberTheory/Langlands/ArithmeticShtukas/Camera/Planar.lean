module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Last

/-!
# Seller's assumptions

Tools towards Paper V *Presentations at the last contact*. Here formulate
input conditions for building a Replay ore: we give cell objects, ask
for resolutions by finite direct sums of cells, and test a hypothesis
`Readable` on **each cell separately** (hence can use the geometric
computations done on a single cell!).

Here the layout data is unpacked, permitting us to work coordinate by
coordinate (e.g. one coordinate per rectangle).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac

/-- Unpacked layout at the right factor. -/
structure Rack {T : Ac.{0}} (B : T) where
  J : Type
  [fin : Fintype J]
  D : J → T
  via (j) : Mor B (D j)

attribute [instance] Rack.fin

variable {G : Sweep.Grid} {X Y : RatSlot} {f : ℝ}
    {P : Partner Y f} {h : Colors Y} {E : Edge G X Y 0}

abbrev Heart (Y : RatSlot) (f : ℝ) := (Y.P I).heart f

def Rack.rank {B : Heart Y f} (W : Rack B) : ℝ :=
  ∑ j, (Y.P I).sine f (W.D j)

/-- Tagged reading (plain row entry). -/
def clause (F : Film E P h)
    {V : X.Act} (p : Cooled G X V) (σ : h.Index) (m : E.S ⟶ E.S) :
    (P.op (F.A σ ⟨_,p⟩) F.B).1 ⟶ (h.act σ).obj (E.S.obj V) :=
  (F.iso σ ⟨_,p⟩).hom ≫ (h.act σ).map (E.β.app V ≫ m.app V)

/-- If a tagged row combination vanishes, so does every coordinate combination
up to rank zero. And if all the coordinate combinations vanish, the tagged row
combination is small in rank.

Here every tag is read after a color change σ. Its simulation uses one arrow on
each factor (or rather one pair per coordinate, with precise sharing:
there is one right arrow per j and one left target per i). The layout and
arrows on the right are shared across color changes. -/
def Hears (F : Film E P h) (W : Rack F.B)
    {V : X.Act} (p : Cooled G X V) (σ : h.Index)
    (tests : (E.S ⟶ E.S) → Prop) (η c : ℝ) : Prop :=
  let A := F.A σ ⟨_,p⟩
  ∃ (K : Type) (_ : Fintype K) (C : K → P.Left)
    (l : (E.S ⟶ E.S) → ∀ i : K, W.J → Mor A (C i)),
    (∑ i, P.rank (C i)) ≤ c ∧
    ∀ (ι : Type) [Fintype ι] (m : ι → (E.S ⟶ E.S)), (∀ k, tests (m k)) →
    ∀ (Z : Y.Act) (g : ι → (Z ⟶ (P.op A F.B).1)),
      let a := ∑ k, g k ≫ clause F p σ (m k)
      let b (i : K) (j : W.J) :=
        ∑ k, g k ≫ (P.op.map (l (m k) i j) (W.via j)).unheart
      (a = 0 → ∀ i j, (Y.P I).rk f (b i j) ≤ 0) ∧
      ((∀ i j, b i j = 0) → (Y.P I).rk f a ≤ η)

/-- Cell-wise seller's assumptions, including sensor cardinality budget
with arbitrary spare factor `d`. -/
structure Readable (F : Film E P h) (masks : Set (E.S ⟶ E.S))
    (tags : ℕ → Tags E.S) (n : ℕ → ℕ) (V : X.Act) : Prop where
  cooled : Cooled G X V
  heart : (Y.P I).Ioc f (f+1) (E.S.obj V)
  incoming : ∀ η : ℝ, 0 < η → ∃ s : Finset (E.S ⟶ E.S),
      (s : Set _) ⊆ masks ∧ Incoming E f V s η
  hears : ∀ s : Finset (E.S ⟶ E.S), (s : Set _) ⊆ masks →
    ∀ (d : ℕ) (η : ℝ), 0 < η → ∃ c : ℝ, ∀ᶠ t in atTop,
      ∃ W : Rack F.B,
        d * Fintype.card W.J ≤ 2 ^ bits (n t) ∧ W.rank ≤ c ∧
        ∀ σ, Hears F W cooled σ (fun m => m ∈ s ∨ Tests (tags t) m) η c

def IsRaw {T : TriCat.{0}} (cells : T → Prop) (V : T) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (p : Pack V J), ∀ j, cells (p.obj j)

structure CanCover (E : Edge G X Y 0) (f : ℝ) (cells : X.Act → Prop)
    (carry : Carry X) : Prop where
  data {B} : carry B → (∀ V ∈ B, Dry G X V) →
    ∀ η : ℝ, 0 < η → ∃ s : Set X.Act, s.Finite ∧
      (∀ V ∈ s, IsRaw cells V) ∧
      ∀ U ∈ B, ∃ V₀ ∈ s, ∃ V₁ ∈ s, TwoCells E f η U V₀ V₁

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera
