module

public import OAI.NumberTheory.BSD.RADCOM.C09.Masks.Portions
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Masked
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.CapAt
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Basic

/-! # Pressure estimate with penalties paid in mesh cells -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Masks
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Core] {J : Type}

abbrev host (B : W.C.Ob) : W.G.Cut := (W.η.ob B).full

/-- Scale cost small enough for the estimate per unit rank. -/
structure Light (B : W.C.Ob) (C : W.G.Cut) (q : ℝ) : Prop where
  reg : W.Reg B C
  cap : (W.D B).H 0 ≤ q * W.r B
  deg : (W.D B).H 0 - W.deg B C ≤ q * W.r B

variable {B : W.C.Ob} {q : ℝ}

private lemma light_of {C : W.G.Cut} (h : W.Reg B C)
    (hall : ∀ X, W.Reg B X → W.deg B X ≤ 0)
    (hC : W.deg B C = 0) (hq : 0 ≤ q * W.r B) :
    Light B C q := by
  have cap : (W.D B).H 0 ≤ 0 := by
    apply h.bundle.good.H_le_iff.mpr
    intro X hx
    rw [Deg.score, zero_mul, sub_zero]
    exact hall X hx
  exact ⟨h, cap.trans hq, by rw [hC, sub_zero]; exact cap.trans hq⟩

lemma light_one {C : W.G.Cut} (h : W.Clear B C) : Light B C 1 :=
  light_of h.reg (fun _ => h.neutral.le) h.eq (by rw [one_mul]; exact W.r_nonneg _)

lemma eventually_light {C : W.G.Cut} (h : W.Reg B C) :
    ∀ᶠ q in atTop, Light B C q := by
  rcases (W.r_nonneg B).eq_or_lt with h0 | h0
  · have hz (X) (hx : W.Reg B X) : W.deg B X = 0 := by
      have hbot := W.tor_iff.mp h0.symm
      rw [show X = ⊥ from le_bot_iff.mp (hx.le.trans hbot.le)]
      exact h.bundle.deg_bot
    exact .of_forall fun q =>
      light_of h (fun X hx => (hz X hx).le) (hz C h) (by rw [← h0, mul_zero])
  · have t := tendsto_id.atTop_mul_const h0
    filter_upwards [t.eventually (eventually_ge_atTop _), t.eventually (eventually_ge_atTop _)]
      with q a b
    exact ⟨h, a, b⟩

namespace Portions
variable (p : Portions J)

abbrev fee (C : J → W.G.Cut) : Pens J W.G.Cut := Weaver.fees p.l p.r C

def targets (n : ℕ) (B : W.C.Ob) (C : J → W.G.Cut) : Spot n → W.G.Cut :=
  p.spread (host B) C

private def cells (n : ℕ) (B : W.C.Ob) (C : J → W.G.Cut) : Pens (Spot n) W.G.Cut :=
  ⟨fun _ => step n, p.targets n B C⟩

private def rounded (n : ℕ) (C : J → W.G.Cut) : Pens J W.G.Cut :=
  ⟨p.round n, C⟩

variable [Fintype J]

/-- Pressure at scale `q`. -/
def value (q : ℝ) (B : W.C.Ob) (Y : W.G.Cut) (C : J → W.G.Cut) (t : ℝ) : ℝ :=
  ((W.D B).restrict (· ≤ Y)).P ((p.fee C).scale q) (q*t) / q

omit [W.Core] in
lemma value_one (B : W.C.Ob) (Y : W.G.Cut) (C : J → W.G.Cut) (t : ℝ) :
    p.value 1 B Y C t = ((W.D B).restrict (· ≤ Y)).P (p.fee C) t := by
  simp [value]

omit [W.Core] in
private lemma round_pressure (q : ℝ) (B : W.C.Ob) (Y : W.G.Cut) (C : J → W.G.Cut)
    (t : ℝ) (n : ℕ) :
    ((W.D B).restrict (· ≤ Y)).P ((p.cells n B C).scale q) t =
      ((W.D B).restrict (· ≤ Y)).P ((p.rounded n C).scale q) t := by
  apply Deg.P_loss_congr
  intro X hx
  have h : W.Reg B X := hx.1
  rw [Pens.loss_scale, Pens.loss_scale]
  congr 1
  exact p.sum_spread n C (gap X) (gap_of_le h.le)

private lemma value_le (hb : W.Bundle B) (hq : 0 < q)
    (Y : W.G.Cut) (C : J → W.G.Cut) (t : ℝ) (n : ℕ) :
    |((W.D B).restrict (· ≤ Y)).P ((p.cells n B C).scale q) (q*t) / q - p.value q B Y C t|
      ≤ p.discrepancy n * W.r B := by
  rw [value, p.round_pressure, ← sub_div, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  apply ((hb.good.cap_feasible Y).abs_P_sub_P_le (R := W.r B) ?_ _ _ _ _).trans
  · rw [sub_self, abs_zero, zero_mul, zero_add, discrepancy, Finset.sum_mul, Finset.sum_mul]
    refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    change _ * d1 (C j) (C j) + |q * p.round n j - q * p.width j| * _ = _
    rw [d1_self, mul_zero, zero_add, ← mul_sub, abs_mul, abs_of_pos hq]
    ring
  · intro X hx
    have h : W.Reg B X := hx.1
    exact len_mono h.le

/-- Main estimate, at arbitrary scale: hard capacity versus genuine pressure
with the exact portion lengths. -/
lemma estimate [SoftHard.Service.{0}]
    {Y : W.G.Cut} {C : J → W.G.Cut} {n : ℕ} {T : Spot n → W.C.Ob} {Z : Spot n → W.G.Cut}
    (hq : 0 < q) (hY : Y ≤ host B)
    (hb : Light B (host B) q) (hc : ∀ j, Light B (C j) q)
    (ha : Pairwise fun i j => (T i).Apart (T j))
    (cell : ∀ i, SoftHard.Cell q (step n) (T i) (Z i)) (t : ℝ) :
    |W.capAt q (B * Finset.univ.ten T) (SoftHard.hard B (p.targets n B C) T Z Y) t
      - p.value q B Y C t| ≤ p.err t n * W.r B := by
  have lc (i) : Light B (p.targets n B C i) q := p.spread_all (Q := fun V => Light B V q) hb hc i
  have setup : SoftHard.Setup B (p.cells n B C) T Z q (step n) (W.r B) (W.r B) :=
    { q_pos := hq
      h_nonneg := (step_pos _).le
      nonneg := fun _ => (step_pos _).le
      mesh := fun _ => le_rfl
      bundle := hb.reg.bundle
      reg := fun i => (lc i).reg
      rank := le_rfl
      cap := hb.cap
      deg := fun i => (lc i).deg
      apart := ha
      cell := cell }
  have mass : (p.cells n B C).mass = 2*(n+1 : ℝ) := by
    rw [← total_step]
    simp [Pens.mass, cells]
  have bound := setup.bounds.approx hY t (chunks_pos n)
  rw [mass, error_eq] at bound
  rw [err, add_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (p.value_le hb.reg.bundle hq Y C t n))
  rw [Coh.capAt, ← sub_div, abs_div, abs_of_pos hq]
  exact (div_le_iff₀' hq).mpr bound

end Portions
end OAI.NumberTheory.BSD.RADCOM.C09.Masks
