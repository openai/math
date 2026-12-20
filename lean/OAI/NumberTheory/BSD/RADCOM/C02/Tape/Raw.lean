module
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.ModelMaps
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Request
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Maps
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Box

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil AR Ent G Witt OAI.NumberTheory.RankCircuits OAI.NumberTheory.BSD.RADCOM.C02

variable {F : NF} {M : WeightPlan}

/-- Local specialization requirements, both in rooms and on the raw stage. -/
structure Meets (R : Request F M) (N : Modulus) (v : FinPlace F)
    {G : Frame} {W : Web G} {r : Recode (frame M.scale) G}
    {c : ∀ A : Reg M.scale, ℝ → W (r A)} (model : ModelMaps v.1 r c)
    (x : ℝ → W (r (R.reg N))) : Prop where
  emits_zero {t} (ht : 0 < t) : Emits r (x t) (Value.id _) 0
  emits_box {t b} (ht : 0 < t) (hb : Precise v.1 b R.B t) :
    Emits r (x t) (digit R.K R.d N v.1 b)
      (model.send (box (v.2.comp R.σ) R.d b R.B t))

def Raw (F : NF) (M : WeightPlan) (C : ℝ) (A : Finset Nat.Primes)
    {P : Type} {ν : P → ℝ} (j : Local F A → P)
    {T : Stage ν} (a : Anchored M.scale T) : Prop :=
  ∃ model : ∀ v : Local F A, ModelMaps v.val.1 a.r (a.loc (j v)),
    ∀ (R : Request F M) (w : ℝ),
    ∃ N : Modulus, w ≤ N.width ∧
    ∃ x : T.X (a.r (R.reg N)),
      Center x ∧ size x ^ 2 ≤ R.mass ∧ T.h x ≤ (R.budget C N.width : WithTop ℝ) ∧
      ∀ v : Local F A, Meets R N v (model v) (fun t => T.R (j v) (dil t x))

end OAI.NumberTheory.BSD.RADCOM.Tape
