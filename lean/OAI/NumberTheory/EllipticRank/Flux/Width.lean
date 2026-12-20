module
public import OAI.NumberTheory.EllipticRank.Flux.StratumOps

public import OAI.NumberTheory.RankCircuits.HX.DimPi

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

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

/-- XTR normalization. -/
def unit := b.step / 2
theorem unit_pos : 0 < b.unit := by unfold unit; xrtrop

theorem mass_pow (x : p.V.Sector) :
    (x.pow I).mass = z.G.res (hcard I) * x.mass := by
  simp (disch := licit) [Sector.mass,mul_add,Sub.pow,Sub.dim_pi,Scale.sum_const]

theorem bound :
    ((b.n.pow I).lo.leak (b.s.pow I).hi) / b.unit ≤ 16*z.G.res (hcard I) := by
  let n := b.n.pow I
  let s := b.s.pow I
  have m : n.lo.leak s.hi ≤ n.totalLeak s := by
    rw [← Sector.through_dim]; exact s.through_bound n
  have h : b.n.mass - b.s.mass ≤ 16*b.unit := by
    unfold unit
    xrtrop [b.gain']
  rw [Sector.totalLeak_sup,sup_eq_left.mpr (Sector.pow_mono b.le)] at m
  have c : n.mass - s.mass ≤ 16*z.G.res (hcard I)*b.unit := by
    unfold n s; rw [mass_pow,mass_pow, ←mul_sub, mul_comm 16, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by xrtrop [z.G.small_mod I])
  exact (div_le_iff₀ b.unit_pos).mpr (m.trans c)

/-- Test-score gain minus twice width. -/
def excess (_b : d.Band) (x y : (p.V.pow I).Sector) :=
  d.D (p.deck I) (y.lo ⊔ x.hi) - d.D (p.deck I) x.hi - 2*y.lo.leak x.hi

private theorem compete_left (x y : (p.V.pow I).Sector) :
    ∃ w : (p.V.pow I).Sector,
      b.level y - b.level x + b.excess x y/b.step ≤ b.slack x - b.slack w := by
  refine ⟨⟨y.lo ⊓ x.hi, y.lo ⊔ x.hi, inf_le_right.trans le_sup_right⟩,?_⟩
  unfold level slack excess
  rw [← sub_div,← add_div, ← sub_div]
  apply div_le_div_of_nonneg_right _ b.step_pos.le
  simp only [pot,d.right_eq,Sub.leak_eq]
  linarith only [(d.score_left b.tilt).supermod (a := p.deck I) y.lo x.hi]

variable [compileScale.Small I] {b} {x y : (p.V.pow I).Sector}

theorem rated : (p.deck I).Rated := by
  apply p.deck_rated
  rw [Big,hcard_hFin]
  exact_mod_cast (show (hcard I : ℝˢ) ≤ EjN 12 by xrtrop [compileScale.small_mod I])

theorem Crisp.safe (hx : b.Crisp x) : (p.deck I).Safe x.lo ∧ (p.deck I).Safe x.hi := by
  apply d.safe_of_pot rated b.tint.1
  have h := b.peak_n (I := I)
  unfold Crisp slack at hx
  xrtrop only [h.nonneg,hx]

/-- Central accounting: level gain plus normalized excess is at most
  possible normalized potential gain (`compete_left`), so length increase plus
  normalized excess nonpositive through compilation scale. -/
theorem Tight.bank (hx : b.Tight x) (hy : b.Tight y) :
    ((b.length y).val - (b.length x).val) + (b.excess x y/b.step).val
      ≤ₐ[compileScale.v] 0 := by
  obtain ⟨w,h⟩ := b.compete_left x y
  have c := hx.2.2
  unfold Crisp at c
  xrtrop only [hx.same,hy.same,h,c,b.nn w]

theorem Tight.safe_lo (hx : b.Tight x) : (p.deck I).Safe x.lo := hx.2.2.safe.1

theorem Tight.safe_hi (hx : b.Tight x) : (p.deck I).Safe x.hi := hx.2.2.safe.2

/-- Width pays for length gains (using near monotonicity of aggregate price). -/
theorem Tight.width (hx : b.Tight x) (hy : b.Tight y) :
    (b.length y - b.length x).val ≤ₐ[compileScale.v] (y.lo.leak x.hi/b.unit).val := by
  have m := rated.D_mono d hx.safe_hi (hy.safe_lo.sup hx.safe_hi) le_sup_right
  have bank := hx.bank hy
  rw [excess,sub_div (_ - _)] at bank
  rw [unit,div_div_eq_mul_div,mul_comm _ (2 : z.G.R)]
  xrtrop only [m,bank]

/-- If gaining length, width also pays for aggregate price increases, even exactly. -/
theorem Tight.cash (hx : b.Tight x) (hy : b.Tight y) (h : b.length x < b.length y) :
    d.D (p.deck I) (y.lo ⊔ x.hi) - d.D (p.deck I) x.hi ≤ 2*y.lo.leak x.hi := by
  rw [← sub_nonpos]
  change b.excess x y ≤ 0
  xrtrop only [hx.bank hy,h]

/-- Left-component containment up to action precision implies no extra length. -/
theorem Tight.absorb (hx : b.Tight x) (hy : b.Tight y)
    (h : activateScale.Tiny (y.lo.leak x.lo).val) :
    b.length y ≤ b.length x := by
  have g := hx.width hy
  unfold unit at g
  xrtrop only [Sub.leak_anti_right y.lo x.le,h,g]
