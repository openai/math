module
public import OAI.NumberTheory.RankCircuits.XTrop.Residue
public import OAI.NumberTheory.EllipticRank.Flux.Price
public import OAI.NumberTheory.EllipticRank.Flux.Bounds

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

namespace Seat
variable (a : p.Seat)

def leaks (U : a.X.Sub) := Scale.sum fun i => a.leak i U

/-- Security deficit (not normalized). -/
def deficit (U : a.X.Sub) :=
  tier z 21 * charge m U + (2 * m.lip * tier z 20) * a.leaks U

/-- Security deficit normalized per page. -/
def security (U : a.X.Sub) := a.deficit U / tier z 19

@[legal] theorem legal_leaks : Legal (@leaks z _ m p) := by unfold leaks; legal
@[legal] theorem legal_deficit : Legal (@deficit z _ m p) := by unfold deficit; legal
@[legal] theorem legal_security : Legal (@security z _ m p) := by unfold security; legal

@[simp] theorem deficit_bot : a.deficit ⊥ = 0 := by
  simp only [deficit,leaks,a.bare.charge_bot,leak_bot,Scale.sum_const,mul_zero,add_zero]
@[simp] theorem deficit_top : a.deficit ⊤ = 0 := by
  simp only [deficit,leaks,a.bare.charge_top,leak_top,Scale.sum_const,mul_zero,add_zero]
@[simp] theorem security_bot : a.security ⊥ = 0 := by simp [security]
@[simp] theorem security_top : a.security ⊤ = 0 := by simp [security]

theorem leaks_nonneg (U) : 0 ≤ a.leaks U :=
  Scale.sum_nonneg (by legal) (fun i => a.leak_nonneg i _)

theorem leak_le (U) (i) : a.leak i U ≤ a.leaks U :=
  Scale.single_le_sum (by legal) (fun i => a.leak_nonneg i _) i

theorem deficit_nonneg (U) : 0 ≤ a.deficit U :=
  add_nonneg (mul_nonneg (by xrtrop) (charge_nonneg _))
    (mul_nonneg (by xrtrop) (a.leaks_nonneg U))

theorem security_nonneg (U) : 0 ≤ a.security U :=
  div_nonneg (a.deficit_nonneg _) (by xrtrop)

/-- Affordable security. -/
def Safe (U : a.X.Sub) := payScale.Mod (a.security U).val

theorem safe_bot : a.Safe ⊥ := by rw [Safe,security_bot]; xrtrop
theorem safe_top : a.Safe ⊤ := by rw [Safe,security_top]; xrtrop

end Seat
attribute [scoped trop_trigger Seat.security] Seat.security_nonneg
attribute [scoped trop_trigger Seat.deficit] Seat.deficit_nonneg
attribute [scoped trop_unfold] Seat.Safe

theorem Seat.Safe.sync {U : (p.deck I).X.Sub} (h : (p.deck I).Safe U) :
    p.Sync U := by
  let a := p.deck I
  unfold Safe security deficit at h
  change payScale.Mod ((tier z 21 * charge m U +
    (2 * m.lip * tier z 20) * a.leaks U) / tier z 19).val at h
  have hl := a.leaks_nonneg U
  constructor
  · xrtrop
  intro i
  change synchScale.Tiny (a.leak i U).val
  xrtrop [a.leak_nonneg i U, a.leak_le U i]

theorem score_leaks : Score (p := p) fun a U => -a.leaks U := by
  convert Score.sum (score_leak (p := p)) using 1
  funext a U
  have h := Scale.sum_mul (-1) (show Legal fun i => a.leak i U by legal)
  simpa only [neg_one_mul,Seat.leaks] using h.symm

theorem score_deficit : Score (p := p) fun a U => -a.deficit U := by
  simp only [Seat.deficit, neg_add, ←mul_neg]
  exact (Score.minus_charge.mul (by xrtrop)).add (score_leaks.mul (by xrtrop))

theorem score_security : Score (p := p) fun a U => -a.security U := by
  simp only [Seat.security, ←neg_div]
  exact score_deficit.div (by xrtrop)
