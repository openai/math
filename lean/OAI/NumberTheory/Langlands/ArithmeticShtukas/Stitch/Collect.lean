module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Poster
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Rental
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid.API

/-!
# Collection and photos
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

open DG _root_.CategoryTheory
open LatticeModifications Cache Sweep Detect Mountain Bill Replay
open Filter _root_.Topology MeasureTheory UpperHalfPlane

variable {d : ℕ} {X Y : Cast}

/-- Permission for a dressed Duplex to collect against a Booth.

Here `p` is the bridge into the cache from the source side X,
`L` is the salary booked at cache→Y, `fx,fy` the post outfits
realizing normalization.
 -/
structure Collect
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
    (lands : ℚ → Set Y.base.C.Obj) {C : Dial} (p : Bridge X.base.toDial C)
    (Ω : Jordan μ) (y : ℚ) (L : Lotron d (Jordan μ) C Y.base.toDial)
    {t} (D : Duplex (Jordan μ) X Y t)
    (fx : X.base.C ⟶ X.base.C)
    (fy : Y.base.C ⟶ Y.base.C) : Prop where
  showsX : X.base.Shows X.base.toDial fx L.line.r
  showsY : Y.base.Shows Y.base.toDial fy L.line.r
  wearsX : Scalary (heights X.base.toDial) fx.h L.line.r
  wearsY : Scalary (heights Y.base.toDial) fy.h L.line.r
  exact : TriCat.Exact D.pin.L
  ticket {u v} (q : u ⟶ v) :
    IsoArrow (D.pin.bow.act q)
      ((p.back ≫ fx).h.map ((cashBow Ω L.T).act (p.send.h.map q)))
  edge (v) : IsoArrow (D.pin.β.app v)
    (fy.h.map (atV ((L.S Ω).cash Ω) (p.send.obj v)))

  shard (ω) : ω ≤ Ω → 0 < μ.real ω → ∀ V,
    ∃ (i : fy.obj ((L.S ω).tgt.h.obj (p.send.obj V)) ⟶ D.pin.S.obj V)
      (j : D.pin.S.obj V ⟶ fy.obj ((L.S ω).tgt.h.obj (p.send.obj V))),
      i ≫ j = 𝟙 _ ∧ j ≫ i = (D.pin.tap ω).app V
  source (u : ℚ) : |(u:ℝ)| ≤ 1 → ∀ V,
    Nonempty (D.pin.L.obj ((X.base.Γ u).obj V) ≅
      fy.obj ((tap d Y.base.C u).obj (L.line.A (p.send.obj V))))
  pure (u : ℚ) : y ≤ u → ∀ V, X.base.Q.Icc 0 0 V →
    Y.base.Q.Icc 0 0 ((Y.base.Γ u).obj (D.pin.L.obj V))
  bare : ∃ m, ∀ V, X.base.Q.Icc 0 0 V →
    (Y.base.price I).mass (D.pin.L.obj V) ≤ m * X.base.Q.mass V
  home (V) : X.base.Q.Icc 0 0 V →
    ∃ Z ∈ lands t, Nonempty (D.pin.L.obj V ≅ Z)

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  {L : Sweep.Grid}

/-- The required movies. We allow skipping camera expenses except in the
final width, and even there, if the aperture mask lacks interior at 1. -/
def Photos (last : Option (Partnering Y)) (f : ℝ) (hf : Floor f) (Ω : Jordan μ) :
    (n : ℕ) → Duplex (Jordan μ) X Y (L.label n) → Prop
| 0, D =>
    ((X.H.P I).MapBounded (Y.C.P I) D.last.S) →
    IsCompact (Ω : Set G) → (Ω : Set G) ∈ 𝓝 1 →
    ∀ t : ℕ → Finpartition Ω, Plaid.Collar Ω t →
      ∀ p ∈ last, D.Movie (p f hf) (fun z => (t z).parts) id
| _+1, _ => True

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
