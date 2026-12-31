module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.PigmentUL
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.PigmentPull
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pigment.Good.PigmentGood

/-!
# Raw marginal laws pass to one wire of an ultralimit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open ArithmeticGeometry.Langlands.Script ED
open scoped Scalar

variable {V : Type}
variable [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]
open Filter ULPlan

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)]
  [Serre.Available.{0}]
variable (P : ULPlan U C)

variable [∀ i, Scalar (C i)] [∀ i, Measured (C i)]
  [Scalar P.Seq] [Scalar P.cat] [Measured P.cat]
  {Q : Type} {d : Q → ℝ} {h : V → ℝ}
  {a : ∀ i, Raw (C i) Q} {γ : ∀ i, Pigment V (a i).Y}

theorem Raw.PigmentLaw.limitOf (hγ : Raw.PigmentLaw U.f d h a γ)
    (hq : Scalar.Pres P.q) (he : ∀ i, Scalar.Pres (P.eval i))
    (hl : P.Transfers (fun i => len (C i)) (len P.cat))
    (q : Q) (X : P.cat) (f : ∀ i, Mor (X.rep i) (a i).Y)
    (hf : ∀ᶠ i in U.f, (f i).Monic ∧ (f i).range = (a i).w q) :
    (Pigment.limitOf P X (fun i => (γ i).pull (f i))).Good h (d q) 1 := by
  let g i := (γ i).pull (f i)
  have ff : Pigment.Follows U.f g (Pigment.limitOf P X g) :=
    Pigment.follows_limitOf P X hq he g
  constructor
  · intro l hv
    rw [mul_one]
    refine tendsto_nhds_unique (hl.take (P.rowConsole _ X) (fun i => g i l))
      ((hγ.rank q l hv).congr' ?_)
    filter_upwards [hf] with i hi
    rw [← hi.2]
    exact ((γ i).sb_pull hi.1 l).symm
  · intro l hv hw
    rw [Pigment.limitOf, ← l.sub_shadow, ← P.unitConsole_take]
    refine ((P.unitConsole X).take_congr_ae ?_).trans (Console.take_top _)
    filter_upwards [hf, hγ.trace q l hv hw] with i hi hk
    rw [← hi.2] at hk
    exact hk.pull hi.1
  · intro l hv
    apply ff.detect
    filter_upwards [hf, hγ.detect l hv] with i hi hk
    exact hk.pull hi.1
  · intro ι _ _ ls hvs
    apply ff.vanish
    filter_upwards [hf, hγ.vanish ls hvs] with i hi hk
    exact hk.pull hi.1
  · intro ι _ _ ls l hvs hv
    apply ff.hit
    filter_upwards [hγ.hit ls l hvs hv] with i hk
    exact hk.pull (f i)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
