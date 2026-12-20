module

public import OAI.NumberTheory.BSD.C13.Casting.Exposure.System
public import OAI.NumberTheory.BSD.C13.Casting.Exposure.Eval
public import OAI.NumberTheory.BSD.C13.Casting.Raw
public import OAI.NumberTheory.BSD.C13.Casting.Radial
public import OAI.NumberTheory.BSD.C13.Realize.Tile
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Ambient
public import OAI.NumberTheory.BSD.C07.Payload.BoardMask

/-!
# The negative: source data for exposure

Compatible systems of isomorphisms on positive diagonal marker widths:
* `alpha` targets the raw board bundle tensor K; recovers packet
  ingredients and mask projectors on these widths.
* `beta` targets the raw coupled pencil module (tensor K) directly;
  natural generically for pure action steps.
* Postcomposing `beta` by the coupled module's diagonal split
  gives `alpha`.

Here K is a fixed neutral rank-one spectator. Its neutrality is
needed for trades downstream, not for exposure itself.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C13.Casting
open C07 ShaFiniteness Stage AG

variable [RFClosed] {X : Case} {d : ℕ}
    (L : Layout X d) (B : Box) {S : ArithSys} {G : PhaseGroup}
    (D : Kit S X.E G (Fin d))

/-- Diagonal identification data for an inlay and a pattern. -/
structure Negative {F : BLex (widthChart X.E L.total) S.A}
    {T : Tiles} {lg : Light L.totalSplit F}
    (I : Inlay T lg) (p : Pattern d F.gen.Cutᵒᵈ) where
  K : S.A.Bundle
  rank : K.rank = 1
  neutral : K.Neutral
  cells : T.Partition B G
  alpha {a c : Fin d → ℚ} (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    F.eval (L.wt a c) ≅ᵦ (rawBoard D.pkt B a c).obj ⊗ᵦ K
  beta {a c : Fin d → ℚ} (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    F.eval (L.wt a c) ≅ᵦ (L.coupled B D).F.eval (L.wt a c) ⊗ᵦ K
  eq {a c : Fin d → ℚ} (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    (alpha ha hc).hom =
      ((L.coupled B D).splitMap a c ⊗ₕᵦ K.id) ∘ᵦ (beta ha hc).hom
  nat {a c : Fin d → ℚ} (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i)
      {a' c' : Fin d → ℚ} (ha' : ∀ i, 0 < a' i) (hc' : ∀ i, 0 < c' i) (s t : MarkVal)
      (hs : s ∈ marks X.E (diagW (a' ∘ yEquiv X d) - diagW (a ∘ yEquiv X d)))
      (ht : t ∈ marks X.E (diagW (c' ∘ L.zEquiv) - diagW (c ∘ L.zEquiv))) :
    (beta ha' hc').fiber.hom ∘ₒ F.gen.act _ _ (s*t) =
      ((L.coupled B D).F.gen.act _ _ (s*t) ⊗ₕ K.fiber.id) ∘ₒ (beta ha hc).fiber.hom
  carries {a c : Fin d → ℚ} (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    (rawPattern D.pkt B a c).Carries (p.eval (L.wt a c)) B (project (alpha ha hc).fiber)
  mask {a c : Fin d → ℚ} (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) (n i) :
    (alpha ha hc).fiber.hom ∘ₒ (I.mask n i).eval _ =
      ((rawBoard D.pkt B a c).maskProj (D.mask _) (cells.ev n i) ⊗ₕ K.fiber.id) ∘ₒ
        (alpha ha hc).fiber.hom

end OAI.NumberTheory.BSD.C13.Casting
