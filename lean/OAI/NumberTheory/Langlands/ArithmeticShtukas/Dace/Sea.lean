module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Match
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Aboard
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Scanner
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Patch

/-!
# Calm water for a mask receipt
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable [Db.Law]

/-- Carries yearly swell data. -/
def Buoyant (F : Face) (ℓ : Qty) (b : LotBatch a) : Prop :=
  ∃ y m c, Swell a.bow.M (station a F) ℓ b y m c

structure Calm (a : Room K r) (F : Face) : Prop where
  mini {ℓ} {b : LotBatch a} : Buoyant F ℓ b → Mini b
  iso {b c : LotBatch a} {f : Tape a.bow.M b c} {ℓ} :
    Buoyant F ℓ b → Match a.U f → IsIso (arrow f)

structure Jackpot (ρ : Jacquard a M) (Ω : M) (F : Face) (ℓ : Qty) : Prop where
  rich {b : LotBatch a} :
    Buoyant F ℓ b → Cache.Rich Ω a.br.metal (medal ρ Ω ℓ b)
  slide {b c : LotBatch a} {f : Tape a.bow.M b c} :
    Buoyant F ℓ b → Match a.U f →
      (medal ρ Ω ℓ b).Visa (medal ρ Ω ℓ c) (arrow f)

omit [Db.Law]
variable {F : Face} {ℓ : Qty} {b c : LotBatch a}

lemma Buoyant.match_to (h : Buoyant F ℓ b) {f : Tape a.bow.M b c} (m : Match a.U f) :
    Buoyant F ℓ c := by
  obtain ⟨_,_,_,s⟩ := h
  exact ⟨_,_,_,m.swell s⟩

lemma Buoyant.equal (h : Buoyant F ℓ b) (g : grades c = grades b)
    (w : weight a.bow.M c = weight a.bow.M b) :
    Buoyant F ℓ c := by
  obtain ⟨_,_,_,s⟩ := h
  exact ⟨_,_,_,swell_equal s g w⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
