module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorRes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem

/-! # Sector restriction on local systems -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
open scoped Ac
variable {R : Arith} [LMS.CompletionTheory.{0}] (u v : R.Place)

/-- Restriction of points to a subplace. -/
def res {A} : u.system A → v.system A :=
  IsDenseInducing.extend
    ⟨Lat.isUniformEmbedding_pt.isInducing, denseRange_pt u A⟩ (Lat.pt ∘ u.resLat v)

