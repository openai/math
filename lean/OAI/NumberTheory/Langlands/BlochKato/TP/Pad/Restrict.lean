module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scroll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Space

/-! # Restriction of the script world -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

open ED

variable {P Q : Type} [AddCommGroup P] [AddCommGroup Q] [Module ℝ P] [Module ℝ Q]
  [Lattice P] [Lattice Q] {g : P →ₗ[ℝ] Q}
  {A : Chart P} {A' : Chart Q}

theorem stamp_restrict {R : Type} [CommRing R] {B : Budget R (Cost Q)}
    {E : Point} [Module E.R R] {x c} (hg : A.Respects g A') :
    Stamp (restrictPole B hg) E c x ↔ Stamp B E (mapCost g c) x :=
  Iff.rfl

variable {V : Type} [Division] [TorsionData] [AddCommGroup V] {h : V → ℝ}

theorem Scroll.restrictPole {R : Type} [CommRing R] {B : Budget R (Cost Q)}
    {E : Point} [Module E.R R] [Algebra K0 R] {m}
    (hs : Scroll A' B E h m)
    (hg : A.Respects g A') (hH : g A.H = A'.H) :
    Scroll A (restrictPole B hg) E h m where
  scalar x := by
    rw [stamp_restrict, map_zero]
    exact hs.scalar x
  eval i v d f := by
    rw [stamp_restrict, mapCost_poi, map_smul, hH]
    exact hs.eval i v d f
  regular := hs.regular
  zero := hs.zero
  sniff := hs.sniff
  pair i v p hp hw := by
    simp only [stamp_restrict, mapCost_poi, map_sub g, map_smul g, hH]
    exact hs.pair i v (g p)
      (by rw [← map_zero g, ← inf_eq_left, ← hg.inf, inf_eq_left.mpr hp])
      (by rwa [hg.width])
  motion c hc := by
    simp only [stamp_restrict, map_neg]
    exact hs.motion _ (fun i => by rw [hg.gw, hc])

abbrev World.restrictPole [IsOrderedAddMonoid Q]
    [IsOrderedAddMonoid P] [PosSMulMono ℝ P] {w}
    (W : World A' w h) (hg : A.Respects g A') (hH : g A.H = A'.H) :
    World A w h where
  toSpace := W.toSpace.restrictPole hg
  m := W.m
  excellent := W.excellent.restrictPole hg
  scroll := W.scroll.restrictPole hg hH

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
