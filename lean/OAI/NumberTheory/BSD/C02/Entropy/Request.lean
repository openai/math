module

public import OAI.NumberTheory.BSD.C02.Entropy.Target
public import OAI.NumberTheory.BSD.C02.Model.Picture

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

abbrev diorama {K : NF} (s : Scale) (a : ∀ v : K.Pl, Tower v) (v : K.Pl) :=
  (a v).diorama s

namespace Target
variable {K : NF} {s : Scale} (T : Target K s) (a : ∀ v : K.Pl, Tower v)

/-- The tests on model boxes in the request for label modulus N. -/
inductive Test (N : Modulus) (v : K.Pl) (d : ℝ) :
    ∀ i : (diorama s a v).I, (diorama s a v).Pt i →
      HeckeWeil.Ent.Value (T.lab N) ((diorama s a v).lab i) → Prop where
  | mk (k : ℕ) (hk : Enough v.1 k T.B d) :
    Test N v d (T.X.base T.F, k)
      ((a v).slot T.le T.X k T.B {T.σ} d)
      ((T.X.base T.F).read N (Modulus.digit v.1 k))

/-- The request. -/
def request (C : ℝ) (N : Modulus) : Request (diorama s a) where
  lab := T.lab N
  mass := T.mass
  price := T.price C N.w
  tests := T.Test a N

/-- A set of options, varying the modulus. -/
def options (C w : ℝ) : Set (Request (diorama s a)) :=
  {r | ∃ N : Modulus, w ≤ N.w ∧ r = T.request a C N}

end Target

variable {K : NF}

/-- The goals (arbitrarily large width). -/
def goals (C : ℝ) (s : Scale) (a : ∀ v : K.Pl, Tower v) :
    Set (Set (Request (diorama s a))) :=
  {g | ∃ (T : Target K s) (w : ℝ), g = T.options a C w}

/-- The targets (precise modulus). -/
def targets (C : ℝ) (s : Scale) (a : ∀ v : K.Pl, Tower v) :
    Set (Request (diorama s a)) :=
  {r | ∃ (T : Target K s) (N : Modulus), T.B.h * Real.log 2 < N.w ∧
    r = T.request a C N}

class RegularizesAPI : Prop where
  regularizes {K : NF} (C : ℝ) (s : Scale) (a : ∀ v : K.Pl, Tower v) :
    Regularizes (goals C s a) (targets C s a)

end OAI.NumberTheory.BSD.C02
