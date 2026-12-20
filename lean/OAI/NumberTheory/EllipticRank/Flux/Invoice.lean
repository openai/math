module
public import OAI.NumberTheory.EllipticRank.Flux.Free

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

/-- Deterministic noise distance, omitting tube test and an additive constant. -/
def ask (a : p.Seat) (r s t : z.G.R) (U V : a.X.Sub) :=
  2 * tier z 20 * (a.leaks U + a.leaks V) + r * U.travel V + s * U.dim + t * V.dim

/-- On the base seat, charge of tray trial (layout slot count) with probe as bin cut. -/
def heat (a : p.Seat) (U V : a.X.Sub) :=
  tier z 21 * (charge m U + charge m V) + d.testCost a V

/-- Cost model: heat plus priced travel to layout noise (ignoring constant). -/
def invoice (a : p.Seat) (r s t : z.G.R) (U V : a.X.Sub) :=
  d.heat a U V + m.lip * ask a r s t U V

@[legal] theorem legal_ask : Legal (@ask z _ m p) := by unfold ask; legal
@[legal] theorem legal_heat : Legal (@heat z _ m p) := by unfold heat; legal
@[legal] theorem legal_invoice : Legal (@invoice z _ m p) := by unfold invoice; legal

/-- Desired noise coefficients through payScale. -/
structure Numbers (τ r s t : z.G.R) : Prop where
  edge : (m.lip*r/d.denom).val =ₐ[payScale.v] 1
  lo : (m.lip*s/d.denom).val =ₐ[payScale.v] τ.val
  hi : (m.lip*t/d.denom).val =ₐ[payScale.v] (τ + d.rate/d.denom).val

/-- A quote with upper and lower guarantees. -/
structure Quoted (a : p.Seat) (r s t v : z.G.R) : Prop where
  lower : ∃ U V, d.invoice a r s t U V ≤ v
  upper (U V) : v ≤ d.invoice a r s t U V + m.δ * d.heat a U V

theorem normalized (τ r s t : z.G.R) (a : p.Seat) (U V : a.X.Sub) :
    d.invoice a r s t U V / d.denom =
      d.testCost a ⊥ / d.denom - d.free τ a U V +
      (m.lip * r / d.denom - 1) * U.travel V +
      (m.lip * s / d.denom - τ) * U.dim +
      (m.lip * t / d.denom - (τ + d.rate / d.denom)) * V.dim := by
  rw [free,D_formula]
  unfold B Seat.deficit invoice heat ask
  ring

variable {d} {τ r s t v : z.G.R} {a : p.Seat}

/-- Normalized cost recovers negative free potential through fee scale,
  up to a constant independent of cuts. -/
theorem normalize_approx (n : d.Numbers τ r s t) (ha : a.Rated) (U V) :
    (d.invoice a r s t U V / d.denom).val =ₐ[feeScale.v]
      (d.testCost a ⊥ / d.denom - d.free τ a U V).val := by
  rw [d.normalized τ]
  have m_tr : payScale.Mod (U.travel V).val := by
    rw [Sub.travel_inf]
    xrtrop only [ha.mass]
  xrtrop only [n.edge,n.lo,n.hi,m_tr,ha.mass]

theorem heat_mod (d : Menu p) (ha : a.Rated) {U V} (u : a.Safe U) (w : a.Safe V) :
    payScale.Mod (d.heat a U V / d.denom).val := by
  have b (W) : tier z 21 * charge m W ≤ a.deficit W :=
    le_add_of_nonneg_right (mul_nonneg (by xrtrop) (a.leaks_nonneg _))
  have u' := (d.safe_iff a U).mp u
  have w' := (d.safe_iff a V).mp w
  rw [heat,add_div,mul_add,add_div]
  unfold B at u' w'
  xrtrop only [u',w', b U,b V,ha.test_bound d w]

/-- Turning an invoice contender into a peak: safe challengers can afford
  the boost. -/
theorem Quoted.peak (q : d.Quoted a r s t v) (n : d.Numbers τ r s t)
    (ha : a.Rated) (hτ : 0 ≤ τ) {U V} (h : d.invoice a r s t U V - v ≤ 1) :
    d.Peak τ a (sorted a U V) := by
  apply peak_of_free d ha hτ
  intro x hu hw
  rw [←free_pot]
  have l := div_le_div_of_nonneg_right h d.denom_pos.le
  have k := div_le_div_of_nonneg_right (q.upper x.lo x.hi) d.denom_pos.le
  rw [sub_div] at l
  rw [add_div,mul_div_assoc] at k
  xrtrop only [l,k,d.heat_mod ha hu hw,normalize_approx n ha U V,normalize_approx n ha x.lo x.hi]
