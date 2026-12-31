module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
public import OAI.NumberTheory.Langlands.LatticeModifications.Silk

/-!
# Horizontal uniforms

The warehouse Silk criterion applies on all horizontal foregrounds
(preparing the year actors). Also existence of simultaneous choices
for Hanger, still conditional on generic dressing capability.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture WireSys

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

namespace Agora

variable (W : Agora g) [W.Equipped] [W.T.ProductLaws]

theorem product_silk (J : Type) [Finite J] : W.Silk (W.T.prod J) where
  independent := inferInstance
  mass := by
    funext A
    rw [W.rank_eq]
    exact (mass_op _ A.unop).trans (W.T.mass_prod _ _)

theorem rsilk : W.Silk W.rsys :=
  (W.product_silk Unit).of_emb (W.T.axis ())

theorem fsilk (s : Stage g.d.N) : W.Silk (W.fsys s) :=
  W.product_silk _

theorem gsilk (S : Finset Nat.Primes) (s : Stage g.d.N) : W.Silk (W.gsys S s) :=
  (W.fsilk _).of_emb (((W.lock S).prodSub _).incl)

end Agora

variable [Serre.Available.{0}] [Brew] [Blend]

theorem Hanger.of_fold [Dresser]
    (W : Olympus g) [W.Equipped] [W.T.ProductLaws]
    (can : ∀ L : W.T.Lock, L.CanFold) :
    ∃ H : Hanger g, H.toOlympus = W :=
  ⟨{
    toOlympus := W
    τ _ := Classical.choice (Hall.Fold.nonempty can)
    rdress := Classical.choice W.rsilk.hasDress
    fdress s := Classical.choice (W.fsilk s).hasDress
    gdress S s := Classical.choice (W.gsilk S s).hasDress
  }, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
