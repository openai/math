module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Legal

/-!
Controlled admissibility for the default gate estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

variable (M : Osc p L) (G : Gate s p L)

def chartVal (l : L) (t : G.I) (i : s.ι) (y : G.dst.Row i) (x : G.src.Row i) :=
  M.chart G.time l (G.val l t i y x)

def Controlled (r : L → L → Prop) : Prop :=
  ∀ᶠ i in s.U, ∀ l l', r l l' → ∀ t y x,
    chartVal M G l t i y x = chartVal M G l' t i y x

def Fit (f : Frame s) (r : L → L → Prop) (cost : ℝ) : Prop :=
  G.Legal M ∧ G.Fits f M cost ∧ Controlled M G r

def UsesSet (S : Set Var) : Prop :=
  ∀ᶠ i in s.U, ∀ l t y x, Uses (chartVal M G l t i y x) S

def FitsChart (f : Frame s) (w : Var → ℝ) (cost : ℝ) : Prop :=
  ∀ c > cost, ∀ᶠ i in s.U, ∀ l t y x,
    Gauss w (chartVal M G l t i y x) ((G.total t i y x - c) * f.k i)

def chartRange (i : s.ι) : Set (Poly p Var) :=
  {P | ∃ l t y x, P = chartVal M G l t i y x}

variable {M G}

theorem fitsChart_iff (hm : M.Valid) (f : Frame s) (cost : ℝ) :
    FitsChart M G f M.base cost ↔ G.Fits f M cost := by
  simp only [FitsChart,Gate.Fits,chartVal,hm.gauss_chart_iff]

theorem tame_chartRange_iff [Finite L] (hm : M.Valid) :
    Tame s (chartRange M G) ↔ Tame s G.range := by
  constructor
  · intro h
    apply (tame_iUnion (h.fromChart M G.time)).subset
    rintro i _ ⟨l,t,y,x,rfl⟩
    exact Set.mem_iUnion.mpr ⟨l,_,⟨l,t,y,x,rfl⟩,hm.lower.from_chart _⟩
  · intro h
    apply (tame_iUnion (h.chart hm G.time)).subset
    rintro i _ ⟨l,t,y,x,rfl⟩
    exact Set.mem_iUnion.mpr ⟨l,_,⟨l,t,y,x,rfl⟩,rfl⟩

theorem Controlled.relate {r r' : L → L → Prop} (h : Controlled M G r)
    (le : ∀ l l', r' l l' → r l l') : Controlled M G r' :=
  h.mono fun _ hi l l' e ↦ hi l l' (le l l' e)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
