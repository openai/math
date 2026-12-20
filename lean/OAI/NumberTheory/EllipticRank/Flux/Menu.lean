module
public import OAI.NumberTheory.EllipticRank.Flux.Rated

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

/-- Word of tests; repetitions allowed. -/
abbrev Menu (p : Job m) := (Page ⟶ᵢ p.tests).El

namespace Menu
variable (d : Menu p)

/-- Common normalization. -/
def denom := Scale.sum fun i => p.target (d i)

/-- Aggregate cost of test cuts. -/
def testCost (a : p.Seat) (U : a.X.Sub) :=
  Scale.sum fun i => charge m (a.test (d i) U)

/-- Aggregate rebate. -/
def rate := Scale.sum fun i => p.rate (d i)

/-- Guard score. -/
def B (a : p.Seat) (U : a.X.Sub) : z.G.R :=
  -a.deficit U / d.denom

/-- Test score. -/
def D (a : p.Seat) (U : a.X.Sub) :=
  (Scale.sum fun i => a.price (d i) U) / d.denom

@[legal] theorem legal_denom : Legal (@denom z _ m p) := by unfold denom; legal
@[legal] theorem legal_rate : Legal (@rate z _ m p) := by unfold rate; legal
@[legal] theorem legal_testCost : Legal (@testCost z _ m p) := by unfold testCost; legal

/-- A page sandwich. -/
theorem page_squeeze (f : Page → z.G.R) (hf : Legal f := by legal) :
    ∃ i j : Page, tier z 19 * f i ≤ Scale.sum f ∧ Scale.sum f ≤ tier z 19 * f j := by
  have := Scale.Small.testable z.G Page
  obtain ⟨i, hi⟩ := hf.exists_min
  obtain ⟨j, hj⟩ := hf.exists_max
  refine ⟨i,j,?_,?_⟩
  · rw [← page_tier, ← Scale.sum_const]
    exact Scale.sum_mono (by legal) hf hi
  · rw [← page_tier, ← Scale.sum_const]
    exact Scale.sum_mono hf (by legal) hj

theorem denom_size :
    0 < d.denom ∧ RealSize compileScale (d.denom / tier z 19) := by
  unfold denom
  obtain ⟨i,j,h⟩ := page_squeeze (fun i => p.target (d i))
  xrtrop
end Menu

attribute [scoped trop_trigger Menu.denom] Menu.denom_size

namespace Menu
variable (d : Menu p)

theorem denom_pos : 0 < d.denom := d.denom_size.1

theorem rate_size : payScale.Mod (d.rate / d.denom).val := by
  unfold rate
  obtain ⟨i,j,h⟩ := page_squeeze (fun i => p.rate (d i))
  xrtrop

@[legal] theorem legal_div_denom :
    Legal (fun (d : Menu p) (y : z.G.R) => y / d.denom) := by
  simp only [div_eq_mul_inv]
  change Legal (fun (d : Menu p) (y : z.G.R) => y * Scale.invNZ d.denom d.denom_pos.ne')
  legal

@[legal] theorem legal_B : Legal (@B z _ m p) := by unfold B; legal
@[legal] theorem legal_D : Legal (@D z _ m p) := by unfold D; legal

theorem score_B : Score d.B := score_deficit.div d.denom_pos.le
theorem score_D : Score d.D :=
  (Score.sum fun i => score_price (d i)).div d.denom_pos.le

variable (a : p.Seat)

theorem B_nonpos (U) : d.B a U ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (a.deficit_nonneg _)) d.denom_pos.le

theorem safe_iff (U) : a.Safe U ↔ payScale.Mod (d.B a U).val := by
  unfold Seat.Safe Seat.security B
  xrtrop

theorem testCost_nonneg (U) : 0 ≤ d.testCost a U :=
  Scale.sum_nonneg (by legal) (fun i => charge_nonneg _)

@[simp] theorem B_bot : d.B a ⊥ = 0 := d.score_B.bot _
@[simp] theorem D_bot : d.D a ⊥ = 0 := d.score_D.bot _
@[simp] theorem B_top : d.B a ⊤ = 0 := by simp [B]

@[simp] theorem testCost_top : d.testCost a ⊤ = 0 := by
  have h (i) : charge m (a.test (d i) ⊤) = 0 := by
    rw [Seat.test_top,(a.bare_src _).charge_top]
  simp only [testCost,h,Scale.sum_const,mul_zero]

theorem D_formula (U) :
    d.D a U = d.testCost a ⊥ / d.denom - d.testCost a U / d.denom -
      (d.rate / d.denom) * U.dim := by
  unfold D Seat.price testCost rate
  simp_rw [mul_comm _ U.dim]
  rw [Scale.sum_sub,Scale.sum_sub,Scale.sum_mul]
  · ring
  all_goals legal

end Menu

attribute [scoped trop_trigger Menu.testCost] Menu.testCost_nonneg
attribute [scoped trop_trigger Menu.B] Menu.B_nonpos
attribute [scoped trop_trigger Menu.rate] Menu.rate_size
