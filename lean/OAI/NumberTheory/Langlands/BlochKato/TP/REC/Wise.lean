module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Braid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree.RectFloat
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fees

/-!
# Postcard geometry for intertwining
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {d : Shift (HD I K)}

variable [PaletteAPI K] {p : Panel K}

lemma wise_envoy (p : Panel K) {x y} {e : Seam K}
    (xy : x ≠ y) (he : Postcard e) :
    Envoy S x y (HS.const I e) (toll S x) :=
  (he.trial I p.P).familiar.envoy xy (pow_le_pow_right₀ HB.natScale_ge_one (by decide))

lemma cardWise (h : p.Use F) : CardWise S F where
  envoy := wise_envoy p
  monic {x y e} xy he _ h0 flat := by
    have e' := wise_envoy (S:=S) (I:=I) p xy he
    have tree : LoomTree (hRoad I K) {x,y} (edge x y e) :=
      LoomTree.edge xy e'.nonneg e'.short e'.short.turn
    exact (tree.floating_unary h.loom flat).monic h0

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
