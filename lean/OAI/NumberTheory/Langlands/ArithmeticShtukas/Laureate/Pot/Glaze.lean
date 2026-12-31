module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Chart.Lines
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pot
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Offer.Recognize
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.PorchProof

/-!
# Big enamel via root recognition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}
variable [Probe.PricingAPI]

variable {p} {h : Helm p r d} {Q : Pot h}

namespace Pot

variable {v : Enamel p Q.c}

lemma glaze (e : h.Ready) (q : Q.CuredPot)
    (b : ∀ n, Bright Q.c.priceC (panel Q.c n))
    (u : v.To h.u Q.γ.c Q.γ.blue⁻¹) : v.Gleams h.κ :=
  ⟨q.clear,
    e.offer.recognize (X := Q.c.venue) (v := Q.γ) u q.clear.fits (Chart.fits p d) q.fits
      (fun i => Speed.one.mpr (fun _ => q.clear.pin _ i))
      q.porch.speed b,
    b⟩

end Pot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
