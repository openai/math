module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Menu

/-!
# Edge-test construction: the middle interface

An engine is a supply of stages of varying shape. It has padding,
erosion, and a gluing law; it controls overlaps and has activated
extensions with slits.

The arithmetic/conditioning block below gives such stages.
A second (outer) block makes tests as projection circuits, with an
additional thin limit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Finset

section Deck

/-- A finite deck of instructions for switches. Each uses one chip. -/
structure Deck (K : Type) [TopologicalSpace K] [MeasurableSpace K] (I C D : Type) where
  i : D → I
  j : D → I
  c : D ↪ C
  A : D → Light K
  F : D → Light K

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [IsTopologicalGroup K] [CompactSpace K] {I C D : Type}

structure Deck.Fits (P : Deck K I C D) (v : Magazine C) : Prop where
  pos (d) : 0 < (P.A d).mass
  width (d) : (P.A d).mass + (P.F d).mass = v (P.c d)

/-- Word internal to a set of axes. -/
def Deck.On (P : Deck K I C D) (s : Set I) (l : List D) : Prop :=
  ∀ d ∈ l, P.i d ∈ s ∧ P.j d ∈ s ∧ P.i d ≠ P.j d

namespace Stage

variable (X : Stage K I C) (P : Deck K I C D)

/-- The meet of the return rails. -/
def mask [Fintype D] : X.L :=
  univ.inf fun d => X.rail (P.c d) true (P.F d).mass

/-- Word image, by pairs of projections. -/
def run (l : List D) (x : X.L) : X.L :=
  l.foldr (fun d y =>
    X.rail (P.c d) true (P.F d).mass ⊓
      (X.packet (P.j d) (P.c d) (P.F d) ⊔
        (X.packet (P.i d) (P.c d) (P.A d) ⊓
          (X.rail (P.c d) false (P.A d).mass ⊔ y)))) x

variable [Fintype I]

/-- Single-menu reading on the mask. -/
def Glues [Fintype D] (m : Menu I) (M : ℝ) (l r : List D) : Prop :=
  let ax i t := X.mask P ⊓ X.axis i t
  let b := m.base ax
  let L := m.clip ax M (X.run P l)
  let R := m.clip ax M (X.run P r)
  Glued (m.inside M) M (gap (X.mask P) ⊥ / m.H)
    (fun t s => gap (L t) (b s))
    (fun t s => gap (R t) (b s))
    (fun t s => gap (L t) (R s))

def Glue (w : Shape I) (v : Magazine C) : Prop :=
  ∀ ⦃D : Type⦄ [Fintype D] (P : Deck K I C D), P.Fits v →
  ∀ (m : Menu I), m.w = w.size → m.z m.i = 1 →
  ∀ (M), 0 ≤ M → ∀ (s t : Set I), s ∩ t ⊆ {m.i} →
  ∀ (l r), P.On s l → P.On t r → X.Glues P m M l r

end Stage
end Deck

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]

/-- The engine. -/
structure Engine (S : Site K) where
  stage : ∀ {I C : Type} [Fintype I] [Fintype C], Shape I → Magazine C → Stage K I C
  basic {I C : Type} [Fintype I] [Fintype C] (w : Shape I) (v : Magazine C) :
    (stage w v).Basic w v
  small {I C : Type} [Fintype I] [Fintype C] (w : Shape I) (v : Magazine C) :
    (stage w v).Small
  counts {I C : Type} [Fintype I] [Fintype C] (w : Shape I) (v : Magazine C) :
    (stage w v).Counts w v S
  glue {I C : Type} [Fintype I] [Fintype C] (w : Shape I) (v : Magazine C) :
    (stage w v).Glue w v
  eye {I C : Type} [Fintype I] [Fintype C] (w : Shape I) (v : Magazine C)
      (i j : I) (ne : i ≠ j) :
    ∃ Y, Nonempty ((stage w v).Extension Y) ∧ Nonempty (Y.Eye w v S i j)
  slice {I C : Type} [Fintype I] [Fintype C] (w : Shape I) (v : Magazine C)
      (u) (R : Shape.Slice u w) :
    Nonempty ((stage u v).Slice (stage w v) R)
  pad {I C : Type} [Fintype I] [Fintype C] (w : Shape I) (v : Magazine C)
      {J D : Type} [Fintype J] [Fintype D] (w' : Shape J) (v' : Magazine D)
      (f : I ↪ J) (g : C ↪ D) (a : I → TimeGroup K)
      (ha : ∀ i, a i ∈ S.D)
      (hw : ∀ i, w' (f i) = TimeGroup.scale (a i) * w i) (hv : ∀ c, v'.label (g c) = v.label c) :
    Nonempty ((stage w v).Pad (stage w' v') f g a)

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
