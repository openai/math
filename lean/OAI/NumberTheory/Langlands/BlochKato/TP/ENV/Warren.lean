module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.TechWide
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Seated
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Prints

/-!
# The Wing condition for single coefficients and extensions

Warren records pull-up matrices for vertices (Wing columns can be read out in
peek coordinates after widening by the usual fee); edge-hop availability;
and the crossing formula on localized portions of a seam. The matrices are
level-wise and natural in the vertical direction, and on the extension's
quotient block are the ordinary raise.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Studio Local Fabric DC
open scoped LiftChain

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {k : BKF.Kit p I}
  {T : Staff X I}

open Shader Filter

abbrev VertexPull (O : Coat (ofKit k) T) (x : ℕ) (r : ℝ) :=
  (m : ℕ) → Matrix k.Wide k.Wide (
    (X.F m).cap [timer p (tack K x)] ∅ 0 ⟶d
    (X.F m).cap [timer p (tack K x)] ∅ (O.due x r r m))

section

variable {O : Coat (ofKit k) T} {x : ℕ} {r : ℝ}

local notation "e" => timer p (tack K x)

structure PullLaw (W : k.Wing) (ρ : AbsGal ℚ →* Matrix I I ℤ_[p])
    (g : Gleam p X (tack K)) (P : VertexPull O x r) : Prop where
  tech (m) (h : 0 ≤ O.due x r r m) (u) :
    (ofKit W.over).Tech (pad k ρ) r r m ((g.lit m x).capOne ∅ (O.due x r r m))
      (across ((X.F m).capUp [e] ∅ h) u) (matVec (P m) u)
  right (m) (h : 0 ≤ O.due x r r m) (u j) :
    matVec (P m) u (.inr j) = ((X.F m).capUp [e] ∅ h).f (u (.inr j))
  down {m n} (s : m ≤ n) (h : O.due x r r m ≤ O.due x r r n) (u) :
    across ((X.cap [e] ∅ _).down s) (matVec (P n) u) =
      across ((X.F m).capUp [e] ∅ h) (matVec (P m) (across ((X.cap [e] ∅ 0).down s) u))

end

/-- Localized wing crossing consequence. Assume the discrepancy has been
represented by the left-block column v, with tV a Kit-coordinate pull.
Then a certain expression vanishes locally; this includes both discrepancy and
extension curl term. Localization required: piece and left-face Spot (no
right-face Spot). -/
def EqEth (W : k.Wing) (ρ : AbsGal ℚ →* Matrix I I ℤ_[p]) (V : Venue p X) : Prop :=
  ∀ (g : V.PairGood) (nn : 0 ≤ V.e)
    {r s a c} (_step : (ofKit W.over).Step r r a c)
    {f : Paint K} (le : 0 ≤ f) {H}
    (_hop : (ofKit W.over).Hop V a c s s (d := 0) (d' := f) H)
    (m) (uX uY : k.Wide → V.cap m 0) (v : I → V.cap m f)
    (_eq : matVec (H.map (·.f m)) uY -
      across (V.up m le) (glide (V.capL m 0) ((ofKit W.over).rise r r a c) uX) =
      Sum.elim v 0)
    {t} (hi : f ≤ t) (tX tY : k.Wide → V.cap m t) (tV : I → V.cap m t)
    (_tx : (ofKit W.over).Tech (pad k ρ) r r m (V.capL m t)
      (across (V.up m (le.trans hi)) uX) tX)
    (_ty : (ofKit W.over).Tech (pad k ρ) s s m (g.Ract m t)
      (across (V.up m (le.trans hi)) uY) tY)
    (_tv : (ofKit k).Tech ρ a c m (V.capL m t) (across (V.up m hi) v) tV)
    (gx gy) (A Z) (_p : Prints m A (ρ (gx * gy⁻¹))) (_q : Prints m Z (curl W ρ gx gy)),
    ∀ᶠ F : GField in atTop, ∃ U : Spot p, Face.orbit p gx ∈ U ∧
      ∀ i, (V.pieceMap nn F (F.proj (gx * gy⁻¹)) m t).f
        ((V.capL m t U.sector.ind).f
          (tV i + tX (.inl i) - (∑ j, A i j • tY (.inl j))
            - ∑ j, Z i j • (V.up m (le.trans hi)).f (uY (.inr j)))) = 0

structure Coat.Warren (O : Coat (ofKit k) T) (ρ : AbsGal ℚ →* Matrix I I ℤ_[p])
    (D : Finset (Place ℚ)) (g : Gleam p X (tack K)) (W : k.Wing) : Prop where
  table : (ofKit W.over).Table D O.c g
  pull (x r) : ∃ P : VertexPull O x r, PullLaw W ρ g P
  eqEth {x y} {E : Seam K} {l h b} :
    x ≠ y → E.Sash l h b → 0 < b → EqEth W ρ (g.venue x y E)

end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
