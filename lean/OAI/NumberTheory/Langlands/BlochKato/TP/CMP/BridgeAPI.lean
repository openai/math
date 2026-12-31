module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys.Extension
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Brittle
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album.Library
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Brokers
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Deck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Triangles
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Bite
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.PolyRoom

/-!
# Inputs to the finite Euler cell calculation – bridge interface

Internal; not a main result.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC


namespace Bridge

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : Point} {W : Nominal E.R} {B : Album W} {F : Coef → Fabric E.R (Paint K)}

structure Lit (A : Affix F B) (M : Coef) (b : ℕ → ℝ) : Prop where
  localize (L : B.Library) {S h} (s : Scene S h) {α : Dye M} (ha : α.Good S) :
    (L.compact s ha).Local ∧
    (∀ v, (L.laurent h ha.toAction v).Local) ∧
    ∀ {v} (hv : v ∉ S), (L.disk s ha hv).Local
  borrow (L : B.Library) : L.Book → L.Cubes b → A.Brokers →
    ∀ {S h} (s : Scene S h) {α : Dye M} (ha : α.Good S),
      ∃ scope : Cello.Scope (L.compact s ha).extend, Cello.Brittle scope b h

end Bridge

class BridgeAPI : Prop where
  light {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {E : Point} {W : Nominal E.R} {B : Album W} {F : Coef → Fabric E.R (Paint K)}
    (A : Affix F B) (M : Coef) (b : ℕ → ℝ) (ν : ℝ) :
    A.Credible →
    (∀ i, 0 < b i) → 0 ≤ ν →
    (F M).Pos → (F M).Elite → (F M).Triangles →
    (∀ k, Forest (shortRoad K) k → (F M).Reg k) →
    Pixel.ReceiptAPI K → (∃ r : Rates K, r.Valid) →
    Clutch.Bite (F M) b ν → Clutch.PolyRoom (F M) b →
    Bridge.Lit A M b

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
