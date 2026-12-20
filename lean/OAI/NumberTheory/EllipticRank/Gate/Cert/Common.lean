module
public import OAI.NumberTheory.EllipticRank.Gate.Measure
public import OAI.NumberTheory.EllipticRank.Gate.Space
public import OAI.NumberTheory.EllipticRank.Apex.Spirit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Housing Wind ANG Apex Apex.Drum

namespace Stage
variable (t : Stage)

/-- Replication cap for activation problems. -/
abbrev hits := t.s⁻¹ ^ 8

def ask (A : Problem (Axis t.d)) (loss : ℝ) :=
  (1 - loss) * Real.log 2 * ∑ᶠ x, (A.sx x).mass

/-- Geometric inputs for standalone activation at the claimed share center. -/
structure Warm (A : Problem (Axis t.d)) (loss pay : ℝ) : Prop where
  pos : 0 < pay
  small : pay ≤ t.eps
  range : A.Range (pay / 2) (2*pay)
  loss_nonneg : 0 ≤ loss
  cert : ACT.Activates A t.hits (t.ask A loss) ∨
    Hop.Activates A t.hits (t.ask A loss)

variable {t} {A : Problem (Axis t.d)} {loss pay : ℝ}

theorem tall (t : Stage) : (t.n:ℝ) ≤ t.k ∧ (t.k:ℝ) ≤ t.I.H^2 :=
  ⟨t.k_large, by gpay t [t.width_le, show (1:ℝ)/2 ≤ Real.log 2 by lcash only]⟩

theorem Warm.peak (h : t.Warm A loss pay) :
    (2*pay - pay/2) * (2*t.k) ≤ t.s^2 := by
  gpay both t [h.pos,h.small,t.width_le, show (1:ℝ)/2 ≤ Real.log 2 by lcash only]

theorem Warm.ready (h : t.Warm A loss pay) :
    Drum.Ready A t.k (pay/2) (2*pay) t.hits (t.ask A loss) where
  cert := h.cert
  range := h.range
  a_pos := by cash [h.pos]
  a_le := by cash [h.pos]
  b_le := by gpay geometry t [h.small]
  narrow := h.peak.trans (by gpay geometry t)
  k_pos := Nat.pos_of_ne_zero (NeZero.ne _)

theorem Warm.value (h : t.Warm A loss pay)
    (E : Studio (Axis t.d)) (R I : Type) :
    (1-loss-t.s^2) * xCap E A R I t.k ≤
      val E R I t.k (pay/2) (2*pay) (t.ask A loss) := by
  let m := (2*pay - pay/2)*(2*t.k)
  have mm : 0 ≤ m := by cash only [h.pos]
  have mp : m ≤ t.s^2 := h.peak
  have nn : 0 ≤ xCap E A R I t.k := by
    have := finsum_nonneg (fun x => (A.sx x).mass_pos.le)
    have := E.D_pos
    have := E.Z_pos
    unfold xCap; positivity
  calc
    _ ≤ (1-m)*(1-loss)*xCap E A R I t.k := by
      apply mul_le_mul_of_nonneg_right _ nn
      nlinarith only [mp,mul_nonneg mm h.loss_nonneg]
    _ = _ := by unfold xCap m val ask; ring

open OAI.NumberTheory.RankCircuits.DeskTheory

theorem Warm.bound (h : t.Warm A loss pay)
    {E : Studio (Axis t.d)} (s : Spirit E)
    {R I : Type} [Finite R] [Finite I]
    {τ : E.lex.Trace} {G : Exact E.Ω}
    {f : E.Ω → X A R I t.k} {g : E.Ω → Y A R}
    (few : Nat.card I * (t.k : ℝ) ≤ t.hits)
    (good : τ.Good G)
    (fx : τ.Live G f) (gy : τ.Live G g)
    (tx : ∀ r i x, Typed (A.sx x) (fun t => f t r i x))
    (ty : ∀ r y, Typed (A.sy y) (fun t => g t r y))
    {L : ℝ} (leak : xCap E A R I t.k + yCap E A R - τ.H G (fun t => (f t, g t)) ≤ L) :
    (1-loss-t.s^2) * xCap E A R I t.k ≤
      τ.H G (output A f g) + (2*t.k+1/(pay/2))*L := by
  refine (h.value E R I).trans
    ((s.lower h.ready few good fx gy tx ty).trans ?_)
  have := h.pos
  gcongr
