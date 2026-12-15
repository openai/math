module

public import OAI.NumberTheory.Beal.ScaledModel.ProfileRealization
public import OAI.NumberTheory.Beal.WindowPrice.TestPrice
public import OAI.NumberTheory.Beal.SectorTap.Definitions

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

namespace WindowPrice
variable {X : Type} {A : Env X}

/-- Top correction before division by frequency. -/
def Win.slope (w : Win K A) (v : FinPlace K) (κ : ℝ) : ℝ :=
  κ * (- Real.log (v.abv w.d))

@[simp] theorem Win.slope_zero (w : Win K A) : w.slope v 0 = 0 := by simp [slope]

@[simp] theorem Win.slope_one {w : Win K A} (h : w.d = 1) : w.slope v κ = 0 := by
  simp [slope, h]

variable [Finite X] [Nonempty X]

def Tap.read (t : Tap K A) (h : ℝ) : Read L.series (fun _ => A) :=
  .tapMod t.cut h t.m t.x

/-- Ask with slope `s`, i.e. top `h+s/r` at frequency `r`, clipped at zero.
No other correction; does *not* use the denominator. -/
def Win.read (w : Win K A) (D : Band) (h s : ℝ) : Read L.series (fun _ => A) :=
  (L.view w.cut Shape.id 0 (D.lid 0 h s)).read (fun j x => L.glob j (w.x x))

@[simp] def Cmd.read : Cmd K A → ℝ → Read L.series (fun _ => A)
  | .tap t, h => t.read L h
  | .win w D, h => w.read L D h (w.slope v κ)

def Test.read (t : Test K A) : Read L.series (fun _ => A) :=
  (t.map (fun ch => ch.1.read L ch.2)).sup

namespace Test

@[simp] theorem read_zero : read L (0 : Test K A) = ⊥ := by simp [read]

@[simp] theorem read_add (t t' : Test K A) : read L (t+t') = t.read L ⊔ t'.read L := by
  simp [read, Multiset.sup_add]

@[simp] theorem read_run (c : Cmd K A) (h : ℝ) : (run c h).read L = c.read L h := by
  simp [read, run]

theorem read_tap (t : Tap K A) (h : ℝ) : (tap t h).read L = t.read L h := by simp

theorem read_win (w : Win K A) (D : Band) (h : ℝ) :
    (win w D h).read L = w.read L D h (w.slope v κ) := by simp

@[simp] theorem read_sum {ι : Type*} (s : Finset ι) (t : ι → Test K A) :
    read L (∑ i ∈ s, t i) = s.sup (fun i => (t i).read L) := by
  classical
  induction s using Finset.induction_on <;> simp_all

end Test
end WindowPrice

/-- Charge for a test according to the cost of the corresponding reading.
We apply `st` here; we'll show later that these costs are standard. -/
def ScaledModel.testPrice : WindowPrice.TestPrice K where
  cost t := Asymptotic.st (t.read L).cost

end OAI.NumberTheory.Beal
