module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Season.Curve
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Overdue

/-! Echo sums on a district via LagEcho. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Season

open ArithmeticIntersections LatticeModifications Compression Spool Filter

variable {E : GField} {J ι κ : Type}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype J]
variable {B : Base} {N : Sky finiteKit B.R} {M : Lab finiteKit}
variable {D : BandData ι κ J E} {S} {P : PlaceTower} {mtr : Meter B N}
    {hor : Region N} {w : ℝ} {z : Msg ι Unit M}
variable (m : Season D S P mtr hor w z)
variable {G : Type} (step : G → IdeleClass E) (beat : G → ℝ)
variable (time : ∀ a, ct (step a) = beat a)
variable [DecidableEq J] (j : J)

abbrev glimpse (s : J → G) (a : G) := m.x (m.date step j s a)

def error (i : Cell E) (T η : ℝ) (x y : EN.State N.gen M) :=
  (posts B i).weight * (T * max 0 (lagGap B N i.2 T x y - η) ^ 2)

include time

lemma ink {η : ℝ} (he : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : J → G,
      ∀ᶠ a in comap beat atTop, ∃ y, dist y (m.glimpse step j s a) ≤ η ∧
        N.height y ≤ (C * Real.exp (beat a) : ℝ) := by
  obtain ⟨C,h⟩ := m.resp.height η he
  refine ⟨max C 0 * Real.exp D.bands.size, by positivity, fun s => ?_⟩
  filter_upwards [m.on_time step beat time j s] with a ha
  obtain ⟨y,-,hd,hc⟩ := h _ (m.eligible _) _ ha
  refine ⟨y,hd,hc.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le

lemma royalties [B.Regular] {r η : ℝ} (hr : 0 < r) (he : 0 < η) :
    ∃ (c : District E S) (C : ℝ),
    ∀ (s : J → G) (n : ℕ) (b : Fin n → G), (∀ k, (c.request step beat).low (b k)) →
    ∀ᶠ a in comap beat atTop, ∀ d, (c.request step beat).allows b a d →
      (∑ i ∈ d.entries, error i (d.width i / r) η
        (m.glimpse step j s (b (d.label i))) (m.glimpse step j s a)) ≤
        C * Real.exp (beat a) := by
  obtain ⟨δ,hd,C,h⟩ := m.resp.echo η he
  obtain ⟨c,hc⟩ := m.voucher step beat time j hd hr
  refine ⟨c,C * Real.exp D.bands.size,fun s n b hb => ?_⟩
  let L := Set.range (fun k => m.date step j s (b k))
  have price := h L (Set.finite_range _) (by rintro _ ⟨k,rfl⟩; exact m.eligible _)
  have bt : Tendsto beat (comap beat atTop) atTop := tendsto_comap
  have t : Tendsto (fun a => D.bands.size + beat a) (comap beat atTop) atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left D.bands.size_nonneg) bt
  filter_upwards [m.on_time step beat time j s, t.eventually price,
    bt.eventually (eventually_ge_atTop 2)] with a ha p large d ok

  have pos i hi := div_pos (ok i hi).paid hr
  rw [mul_assoc, ← Real.exp_add]
  apply overdue
  · exact fun i hi => mul_nonneg (pos i hi).le (sq_nonneg _)
  intro W hw hi
  refine p (m.date step j s a) (m.eligible _) ha W
    (fun i => m.date step j s (b (d.label i))) _ (fun i => i.2) _ hi ?_
  intro i hi
  obtain ⟨bound,link⟩ := hc s _ a (hb _) large i _ (ok i (hw hi))
  exact ⟨⟨_,rfl⟩,bound,pos i (hw hi),link⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Season
