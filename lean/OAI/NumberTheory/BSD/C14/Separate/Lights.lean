module

public import OAI.NumberTheory.BSD.Central.Arith.Sector
public import OAI.NumberTheory.BSD.C03.Place.Defs
public import OAI.NumberTheory.BSD.C14.Dual.Basic
public import OAI.NumberTheory.BSD.C14.Separate.Market

/-!
# Illuminated markers

Interface to separate the production of marker packets from the
modification and testing arguments. The blocks at a lens live in
the duration-two reduction there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate

open ShaFiniteness Stage Obj RankCircuits.EC

variable {A : AC} [A.Tensor] {V : Type} [Fintype V]

/-- Places and lenses. -/
structure StageLights (A : AC) [A.Tensor] (V : Type) [Fintype V] where
  place : V → A.Place
  lens : V → Pt ≃+ Pt
  root : A.Place
  splits : root.Splits (fun i => (place i).toBarePlace)
  n : root.n = 1

lemma StageLights.weight (s : StageLights A V) : ∑ i, (s.place i).n = 1 :=
  s.splits.wt.trans s.n

variable {u : Param} {d : ℕ} {B : A.Bundle}

/-- Local summand is a full reduction. -/
def Free (v : A.Place) (B : A.Bundle) (p : v.R 2 B ⟶ₒ v.R 2 B) : Prop :=
  ∃ (D : A.Bundle) (f : v.R 2 D ⟶ₒ v.R 2 B) (g : v.R 2 B ⟶ₒ v.R 2 D),
    f ∘ₒ g = p ∧ g ∘ₒ f = (v.R 2 D).id

/-- Peak block decomposition at each lens. -/
structure Lighting (s : StageLights A V) (B : A.Bundle) (u : Param) (d : ℕ) (r : ℝ) where
  Block : Type
  [finite : Fintype Block]
  near : V → Block → Site u d → Prop
  close (i b) {g g'} : near i b g → near i b g' → Close (s.lens i) r g g'
  proj (i : V) : Block → ((s.place i).R 2 B ⟶ₒ (s.place i).R 2 B)
  total (i) : ∑ b, proj i b = ((s.place i).R 2 B).id
  orth (i) : Pairwise fun a b => proj i a ∘ₒ proj i b = 0
  free (i b) : Free (s.place i) B (proj i b)

attribute [instance] Lighting.finite

variable {s : StageLights A V} {r : ℝ}

/-- A packet generator: global cost and vanishing away from relevant blocks. -/
def Lighting.Generator (l : Lighting s B u d r) (err : ℝ) (g : Site u d)
    (J : B.DCut) : Prop :=
  ∃ T : A.Bundle, ∃ f : B ⟶ᵦ T, ∃ c ≤ err, T.Semistable c ∧
    f.fiber.drange = J ∧
    ∀ i b, ¬ l.near i b g → ((s.place i).red 2).map f.obj ∘ₒ l.proj i b = 0

def Lighting.Generated (l : Lighting s B u d r) (err : ℝ) (pkt : Site u d → B.DCut) : Prop :=
  ∀ g, ∃ (ι : Type) (J : ι → B.DCut),
    pkt g = (⨆ j, J j) ∧
    ∀ j, l.Generator err g (J j)

/-- Sufficient condition to build a test against packets in `B`. -/
structure Lighting.Enough (l : Lighting s B u d r) (n : ℕ) (err : ℝ)
    (pkt : Site u d → B.DCut) : Prop where
  lo : 0 ≤ err
  hi : err ≤ 1
  neutral : B.Neutral
  pos : 0 < B.rank
  gen : l.Generated err pkt
  spans (offset) : (⨆ g, ⨆ (_ : GridCell n offset g), pkt g) = ⊤

end OAI.NumberTheory.BSD.C14.Separate
