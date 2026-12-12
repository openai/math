module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FiberConnection
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ChartBounds
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.UniformPeriods

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# LaurentComplex economic coverage
-/
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)

open GrowthBounds

/-- Priced data of `BoundedSeries`. -/
def stock := (Fintype.card n, L.V.grade, L.V.w, L.K.δ, L.K.S, L.K.T, L.K.num, L.K.Q.val)

lemma laurentComplex_fee {a : GrowthTerm} : BoundExists fun u =>
    ∀ {r} {n : Type} [DecidableEq n] [Fintype n] (L : Line G n),
      WithinBound r L.stock a → WithinBound r L.laurentComplex u := by
  start_ticket
  intro r n _ _ L h
  unfold stock at h
  have hd := h.snd.snd.snd.fst
  have hs := h.snd.snd.snd.snd.fst
  have ht := h.snd.snd.snd.snd.snd.fst
  have hm := h.snd.snd.snd.snd.snd.snd
  change WithinBound r
    (Fintype.card n, G.d, L.K.δ, G.poly.toLaurent, (L.K.num none).map toLaurent,
      L.laurentComplex.s, L.laurentComplex.t, L.K.Q.val.map toLaurent, L.V.grade, L.V.w) _
  apply WithinBound.pair h.fst
  apply WithinBound.pair WithinBound.fixed
  apply WithinBound.pair hd
  apply WithinBound.pair WithinBound.fixed
  apply WithinBound.pair
  · exact WithinBound.mat fun i j => toLaurent_cheap.run ((hm.fst.ap none).entry i j)
  apply WithinBound.pair
  · exact WithinBound.unit
      (.mat fun i j => toLaurent_cheap.run (hs.val.entry i j))
      (.mat fun i j => toLaurent_cheap.run (hs.unitInv.val.entry i j))
  apply WithinBound.pair
  · apply WithinBound.unit
    · apply WithinBound.mat; intro i j; rw [laurentComplex, Display.t_val]
      exact (invert_cheap.run (toLaurent_cheap.run (ht.unitInv.val.entry i j))).mul
        (T_cheap.run (hd.ap j).neg)
    · apply WithinBound.mat; intro i j
      change WithinBound r ((L.laurentComplex.t⁻¹).val i j) _
      rw [laurentComplex, Display.t_inv]
      exact (T_cheap.run (hd.ap i)).mul
        (invert_cheap.run (toLaurent_cheap.run (ht.val.entry i j)))
  apply WithinBound.pair
  · exact WithinBound.mat fun i j => toLaurent_cheap.run (hm.snd.entry i j)
  exact h.snd.fst.pair h.snd.snd.fst
