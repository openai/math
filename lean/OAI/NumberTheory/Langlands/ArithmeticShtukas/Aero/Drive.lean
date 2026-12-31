module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Unary

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Currency
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Tender
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Matinee.Welcome

/-!
# Velocity exchange from rush hours
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Lab Emission StarPower

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Depot L} {R : RGov g K L}

structure Mint (R : RGov g K L) (D : Depot L) : Prop where
  bench {v s x i} :
    R.PaidAt v s x i → (R.hub D x.shape i).P.Bench g.clock.totalDim
  nominal {v s x i col} :
    R.PaidAt v s x i → Purse.Painted v x col →
    (R.hub D x.shape i).P.Nominal (polar col x.shape)

lemma Mint.currency [Theme.GrowLaw] {fuel : Fuel}
    (rush : ∀ p : AbsPlan g K, p.OK →
      R.RushHour D mainU fuel (County.absolute p).district)
    (tempo : mainTempo.Valid) (m : Mint R D) : Currency R D where
  paid {v _ _} ok pal := by
    have h := rush v.plain ok.plain
    obtain ⟨i,hi,t⟩ := h.at_exists pal tempo
    exact ⟨i,hi,ok.plain,t⟩
  bench := m.bench
  exchange {v _ _ _ _ _} hi hj le _ _ _ _ _ paint bill charge := by
    have h := rush v.plain hi.ok
    have t := hi.tempo.trans hj.tempo.symm
    have iso := h.inc_iso h.basic h.plus hi.toAt hj.toAt le t
    exact bill.swap (h.inc_passport h.basic hi.toAt hj.toAt le t.le)
      (m.bench hj) (m.nominal hj paint) charge

theorem currency [Theme.GrowLaw] {fuel : Fuel}
    (tempo : mainTempo.Valid)
    (rush : ∀ p : AbsPlan g K, p.OK →
      R.RushHour D mainU fuel (County.absolute p).district)
    (unary : ∀ p : AbsPlan g K, p.OK →
      R.Unary D mainU (County.absolute p).district) : Currency R D :=
  Mint.currency rush tempo {
    bench := by
      intro v s x i hi
      have h := rush v.plain hi.ok
      have dawn := h.dawn hi.pal.eligible
      have gr := Years.Ground.mk (dawn.sunrise ⊤) dawn.nonempty le_rfl
      rw [show g.clock.totalDim = x.shape.light g.dimensions by
        rw [Face.light,hi.pal.slots,Finset.sum_singleton]]
      exact h.basic.base.bench (gr.grown hi.apt)
    nominal := fun hi paint => unary _ hi.ok hi.pal hi.apt paint }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
