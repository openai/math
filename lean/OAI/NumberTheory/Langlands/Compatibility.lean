module

public import OAI.NumberTheory.Langlands.CompanionsDefs
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.GeoSign
public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.WD.Map
public import Mathlib.LinearAlgebra.Semisimple

/-!
# Local compatibility for companions

P8 prop:companions-change. Including the actual Weil–Deligne comparison at all
places. Existence and uniqueness are stated separately (`CompanionsTheorem`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FRep

open _root_.NumberField

variable [PeriodRings] [LocalWDData] {F : Type} [Field F] [NumberField F]
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

structure Companions.Compatible (X : FRep (QpBar p) (AbsGal F)) (j : AlgClosure ℚ →+* QpBar p)
    (Y : FRep (QpBar q) (AbsGal F)) (j' : AlgClosure ℚ →+* QpBar q) : Prop where
  wd (ι : QpBar p ≃+* ℂ) (κ : QpBar q ≃+* ℂ) (h : ∀ x, ι (j x) = κ (j' x)) (v) :
    ((X.wd v).map ι.toRingHom).Iso ((Y.wd v).map κ.toRingHom)
  semisimple (v) (g) : Module.End.IsSemisimple ((X.wd v).r.ρ g)
  ht (τ) : X.ht (j.comp τ) = Y.ht (j'.comp τ)
  arithWeight : X.arithWeight = Y.arithWeight
  plusDim (v) : X.plusDim v = Y.plusDim v
  minusDim (v) : X.minusDim v = Y.minusDim v

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

class CompanionsCompatibility [PeriodRings] [LocalWDData] : Prop where
  result {F : Type} [Field F] [NumberField F] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
    {j : AlgClosure ℚ →+* QpBar p} {j' : AlgClosure ℚ →+* QpBar q}
    (h : X.Companions j Y j') : FRep.Companions.Compatible X j Y j'

end OAI.NumberTheory.Langlands.GaloisReciprocity

namespace OAI.NumberTheory.Langlands.FRep.Companions

open GaloisReciprocity

theorem compatible [PeriodRings] [LocalWDData] [CompanionsCompatibility]
    {F : Type} [Field F] [NumberField F] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
    {j : AlgClosure ℚ →+* QpBar p} {j' : AlgClosure ℚ →+* QpBar q}
    (h : X.Companions j Y j') : Compatible X j Y j' :=
  CompanionsCompatibility.result h

end OAI.NumberTheory.Langlands.FRep.Companions
