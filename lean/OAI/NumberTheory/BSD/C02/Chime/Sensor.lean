module

public import OAI.NumberTheory.BSD.C02.Rot.Site
public import OAI.NumberTheory.RankCircuits.Config.Syntax
public import OAI.NumberTheory.RankCircuits.Bose.Device

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mill.Lens
open RankCircuits Bose NumberField

variable {K L α : Type} [Field K]

abbrev Idx (M t : ℕ+) := Fin ((M : ℕ) * (t : ℕ) + 1)

def cap (z : Sensor K α) : ℝ :=
  Nat.card (Set.range z.read) + (z.band.b + 4/z.band.b)/z.band.a + 10/z.band.a

def wire (b : Band) (t : ℕ+) : ℝ :=
  -Real.log (1 - Real.exp (-((b.a+b.b)/2/t)))

def normal (t : ℕ+) (z : Sensor K α) : ℝ :=
  2 * z.size * wire z.band t

def plusScore (t : ℕ+) (z : Sensor K α) (lam : ℝ) (j : ℕ) : ℝ :=
  -(z.size * z.band.a / t) * j + lam * (cap z - (j:ℝ) / t)

def minusScore (t : ℕ+) (z : Sensor K α) (k : ℕ) : ℝ :=
  -(z.size * z.band.b / t) * k

variable [Semiring L]

def pascal (x : L) (j k : ℕ) : L :=
  j.choose k * x ^ (j-k)

abbrev layout (σ : K →+* L) (t : ℕ+) (z : Sensor K α) (lam : ℝ)
    {I S : Type} (idx : I → ℕ) (plus minus : S) : Device S (α → L) :=
  ((Device.atom plus (fun i => plusScore t z lam (idx i)) idx).join
    (Device.atom minus (fun i => minusScore t z (idx i)) idx)
    (fun j k a => pascal (σ (z.read a)) j k)).bonus (-normal t z)

abbrev device (σ : K →+* L) (t M : ℕ+) (z : Sensor K α) (lam : ℝ) : Device Site (α → L) :=
  layout σ t z lam (fun i : Idx M t => (i:ℕ)) (scene.core z.plus) (scene.core z.minus)

end OAI.NumberTheory.BSD.C02.Mill.Lens
