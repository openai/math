module

public import OAI.NumberTheory.Langlands.BlochKato.SW.TicketLaw
public import OAI.NumberTheory.Langlands.BlochKato.SW.Launch
public import OAI.NumberTheory.Langlands.BlochKato.SW.Stock
import OAI.NumberTheory.Langlands.BlochKato.SW.Ledger
import Mathlib.Tactic.LinearCombination

/-!
# Small-pressure accounting

Budget per wire, fee formula, and choice of pressure parameter.
The economic seam for the assay calculation: the two-axis velocity
balance and the tilt inequality at any mesh imply solvency, via local
tickets and compactness, provided the pressure parameter was chosen
sufficiently small for the given tolerance.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter
open scoped Classical Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B}

variable [Fintype T]

namespace Drum

variable (d : Drum T)

def feeCap (n) (c : Cable T) (j) := √(2 * block n) * d.mom c.1 j

def weight (n) (j : Bool) :=
  block n * ∑ c : Cable T, d.mom c.1 j

def spec (n) := block n * ∑ c : Cable T, d.q c.1

def value (n) := block n * ∑ c : Cable T, d.mom c.1 false * d.mom c.1 true

def pay (n) := d.value n - d.spec n

lemma fee_zero (n : ℕ) [NeZero n] :
    fee 0 (d.feeCap n) 0 = d.value n := by
  rw [fee, value, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold mixA mixB feeCap
  linear_combination
    d.mom c.1 false * d.mom c.1 true / 2 *
      Real.sq_sqrt (mul_nonneg zero_le_two (block_pos n).le)

/-- Maximum total capacity per axis. -/
def total (H : Hall B T) (j) :=
  d.weight n j + block n * H.cap

end Drum

variable [NeZero n]

/-- Tax adjustment to desk profit. -/
def penalty (S : Shadow H W) :=
  H.tax * (S.leak.velocity false + S.leak.velocity true)

/-- Economic seam of the assay calculation. -/
structure Profit (S : Shadow H W) (D : (p : H.primes) → Till W p T)
    (L : Bool → ℝ) (d : Drum T) (ε : ℝ) : Prop where
  unit : W.Unit
  valid : S.Valid
  till (p) : (D p).Valid S
  balance : mixB ε (L false) (L true) = H.t⁻¹ * bulk n
  revenue (j) : L j ≤ S.leak.velocity j + block n * H.cap
  bounded (j) : L j ≤ d.total H j
  bound (m : Mesh) (t : ∀ p, ((D p).desk S).Trade m) :
    (∀ p, (t p).Valid) →
    d.value n - penalty S + (∑ p : H.primes, W.U.mean (W.leg p) (t p).bill) ≤
      H.t⁻¹ * mixA ε (L false) (L true) + fee ε (d.feeCap n) 0

def Hall.Profitable (H : Hall B T) (d : Drum T) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∃ (W : Wave B) (S : Shadow H W), ∃ D L, Profit S D L d ε

namespace Profit

private structure Small (H : Hall B T) (d : Drum T) (ε δ : ℝ) : Prop where
  pos : 0 < ε
  hor : H.t * ε * mixA ε (d.total H false) (d.total H true) ≤ δ
  ver : H.t * ε * d.total H false + H.t^2 * (fee ε (d.feeCap n) 0 - d.value n) ≤ δ

private lemma small (H : Hall B T) (d : Drum T) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small H d ε δ := by
  have hor : Continuous fun ε => H.t * ε * mixA ε (d.total H false) (d.total H true) := by
    unfold mixA
    fun_prop
  have ver : Continuous fun ε => H.t * ε * d.total H false +
      H.t^2 * (fee ε (d.feeCap n) 0 - d.value n) := by
    unfold fee mixA mixB
    fun_prop
  have e (f : ℝ → ℝ) (h : Continuous f) (z : f 0 = 0) :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≤ δ :=
    h.continuousWithinAt.tendsto.eventually (ge_mem_nhds (z.trans_lt hδ))
  filter_upwards [self_mem_nhdsWithin, e _ hor (by simp), e _ ver (by simp [Drum.fee_zero])]
    with ε he hh hv
  exact ⟨he,hh,hv⟩

variable {S : Shadow H W} {D : (p : H.primes) → Till W p T}
  {L : Bool → ℝ} {d : Drum T} {ε δ : ℝ} (P : Profit S D L d ε)

include P

private lemma rank (h : H.Sound) (he : Small H d ε δ) :
    bulk n ≤ H.target δ (S.leak.velocity false) := by
  have e : 0 < ε := he.pos
  have t := h.pos
  have a := he.hor
  unfold mixA at a
  have b := P.balance
  unfold mixB at b
  unfold Hall.target
  linear_combination H.t * P.revenue false + a + H.t * ε^2 * P.bounded false +
    H.t * ε * P.bounded true - H.t * b - (bulk n) * mul_inv_cancel₀ t.ne'

private lemma bill (h : H.Sound) (he : Small H d ε δ) {R : ℝ}
    (hr : d.value n - penalty S + R ≤
      H.t⁻¹ * mixA ε (L false) (L true) + fee ε (d.feeCap n) 0) :
    H.t^2 * R ≤ H.ceiling δ (S.leak.velocity false) (S.leak.velocity true) := by
  have e : 0 < ε := he.pos
  have t := h.pos
  unfold Hall.ceiling
  unfold mixA penalty at hr
  linear_combination H.t^2 * hr + he.ver + H.t * ε * P.bounded false +
    H.t * P.revenue true + H.t * (ε * L false + L true) * mul_inv_cancel₀ t.ne'

private lemma leak (ticket : TicketLaw) (a : B.SW) (h : H.Sound) (he : Small H d ε δ) :
    S.leak.Valid δ := by
  refine ⟨P.valid.nice, P.rank h he, ?_⟩
  intro q hq
  refine P.bill h he (add_comm _ _ |>.trans_le ?_)
  rw [← le_sub_iff_add_le]
  refine Desk.bound_quotes (fun p => W.leg_real _) (fun p => (P.till p).good)
    (fun m t ht => le_sub_iff_add_le.mpr ((add_comm _ _).trans_le (P.bound m t ht)))
    (fun p => (hq p).calm) ?_
  exact fun p w => ticket a h P.unit P.valid p.2 (P.till p) ((hq p).backed w)

end Profit

theorem Hall.Profitable.solvent {d : Drum T} (p : H.Profitable d)
    (ticket : TicketLaw) (a : B.SW) (h : H.Sound) :
    H.Solvent := by
  intro δ hδ
  obtain ⟨ε,he,W,S,D,L,hp⟩ := ((Profit.small H d hδ).and p).exists
  exact ⟨W,S.leak,hp.leak ticket a h he⟩

end OAI.NumberTheory.Langlands.BlochKato.SW
