module

public import OAI.NumberTheory.EllipticRank.Geo.Tiles

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Rise
open scoped Stage Shape Classical
variable {p : Stage} (r : Rise p)

open Apex Housing Finset

def knots (w : ℝ) {d n : ℕ} (g : Pad d n) := fun i => knot w (g i)

variable {n : ℕ}

def Fine (p : Stage) (n : ℕ) := 1/p.e.s^450 ≤ (n : ℝ)

theorem Fine.pos (h : Fine p n) : 0 < n := by grows [h] unfold [Fine]

theorem z_retention (h : Fine p n) (σ) :
    Close (p.e.s^300)
      (freq (fun g : Pad p.e.d n => r.keepZ σ (knots r.h g))) p.retained := by
  have ratio : r.zone / r.h = p.band := mul_div_cancel_right₀ _ (by grows)
  have e := knotOccClose (w := r.h) (s := r.zone) (e := p.e.s^350) h.pos
    (by grows) (by grows) (by grows) (by grows) (by grows [h] unfold [Fine]) (r.zone_bound σ)
  rw [ratio] at e
  exact e.widen (by grows)

theorem tile_retention (h : Fine p n) (σ a j) :
    Close (p.e.s^300)
      (freq (fun g : Pad p.e.d n => Inside r.side (r.cx σ a j) (knots 1 g)))
      (r.side^p.e.d) := by
  have e := knotOccClose (w := 1) (s := r.side) (e := p.e.s^350) h.pos
    (by grows) (by grows) (by grows) (by grows) (by grows [h] unfold [Fine]) (r.cx_bound σ a j)
  rw [div_one] at e
  exact e.widen (by grows)

/-- At fixed design (translation) and bypass, fraction of fine grid retained. -/
theorem x_retention (h : Fine p n) (σ a) :
    Close (p.e.s^300)
      (freq (fun g : Pad p.e.d n => r.keepX σ a (knots 1 g))) (p.retained*r.alpha) := by
  unfold keepX
  rw [freq_exists_eq (fun j (g : Pad p.e.d n) => Inside r.side (r.cx σ a j) (knots 1 g)) (fun _ _ _ => r.cx_unique)]
  have e := Close.sum (s := univ) (fun j _ => r.tile_retention h σ a j)
  rw [sum_const,card_univ,card_pad,nsmul_eq_mul,Nat.cast_pow,mul_comm,←mul_pow,r.side_volume] at e
  exact e

theorem x_retention_ge (h : Fine p n) (σ a) :
    r.alpha - 1/(p.A:ℝ)^185 ≤
      freq (fun g : Pad p.e.d n => r.keepX σ a (knots 1 g)) := by
  have c : Close (1/(p.A:ℝ)^195) (p.retained*r.alpha) r.alpha := by
    simpa using p.retained_close.mul_right r.alpha_pos.le
  apply le_trans _ ((r.x_retention h σ a).trans c).down.lower
  rw [sub_mul,one_mul]
  apply sub_le_sub_left
  grows

private def window (p : Stage) := p.swing*(1+1/(p.A:ℝ)^250)

@[local lcash_rule lhs] private theorem window_eq (p) :
    window p = p.swing*(1+1/(p.A:ℝ)^250) := rfl

/-- Only tiles near x by regular-grid location can contribute. -/
private theorem candidate {σ a j x} (h : Inside r.side (r.cx σ a j) x) :
    Inside (window p) x (knots p.band j) := by
  intro i
  have sz : r.side/2 + 1/(p.A:ℝ)^495 ≤ p.swing * (1/(p.A:ℝ)^250)/2 := by grows
  have sh : |shift σ i| ≤ p.swing/2 := knot_bound (by grows) _
  cash only [r.cx_track σ a j i,sh,h i,sz] unfold [window,knots]

private theorem candidate_sum (p : Stage) (x : Fin p.e.d → ℝ) :
    Up (1/(p.A:ℝ)^210)
      (∑ j : RID p, yn (Inside (window p) x (knots p.band j)))
      ((p.K * (p.swing/p.band))^p.e.d) := by
  have c := knotOccUp (s := window p) (w := p.band) (e := 1/(p.A:ℝ)^240) (NeZero.pos p.K)
    (by grows) (by grows) (by grows) x
  have w : Up (1/(p.A:ℝ)^250) (window p / p.band) (p.swing/p.band) :=
    Up.of_linear (by grows) (by grows) (by rw [window]; exact le_of_eq (by ring))
  have e := (c.trans (w.pow p.e.d)).mul_left (Nat.cast_nonneg (Fintype.card (RID p)))
  rw [freq,Fintype.card_mul_expect,card_pad,Nat.cast_pow,←mul_pow] at e
  exact e.widen (by grows)

private theorem tile_upper (x a j) :
    Up (1/(p.A:ℝ)^210)
      (freq (fun σ => Inside r.side (r.cx σ a j) x))
      (yn (Inside (window p) x (knots p.band j)) * (r.side/p.swing)^p.e.d) := by
  by_cases h : Inside (window p) x (knots p.band j)
  · rw [yn_eq_one h,one_mul]
    let t i := x i - (knot r.zone (j i) + r.cy (r.assign a j) i)
    have e := knotOccUp (s := r.side) (w := p.swing) (e := 1/(p.A:ℝ)^240)
      (NeZero.pos p.samples) (by grows) (by grows) (by grows) t
    refine (e.widen (by grows)).of_left (freq_nonneg _) (freq_mono (fun σ g i => ?_))
    change |shift σ i - t i| ≤ _
    cash only [g i,r.cx_shift σ a j i] unfold [t]
  · have none (σ) : ¬ Inside r.side (r.cx σ a j) x := fun g => h (r.candidate g)
    simp only [none,freq_false,yn_eq_zero h,zero_mul]
    exact (Up.refl le_rfl).widen (by grows)

/-- Holding point fixed, random translation: upper bound matching
`x_retention_ge` up to small error. -/
theorem shift_retention_le (x a) :
    freq (fun σ => r.keepX σ a x) ≤ r.alpha + 1/(p.A:ℝ)^185 := by
  apply (freq_exists (fun j σ => Inside r.side (r.cx σ a j) x)).trans
  have u := Up.sum (s := univ) (fun j _ => r.tile_upper x a j)
  rw [←sum_mul] at u
  have t := u.trans ((candidate_sum p x).mul_right (by grows))
  have eq : p.K * (p.swing/p.band) * (r.side/p.swing) = r.h/(1+r.t) := by
    calc
      _ = r.side*p.K/p.band := by field_simp [show p.swing ≠ 0 by grows]
      _ = _ := by rw [r.side_K,mul_div_cancel_left₀ _ (by grows)]
  rw [←mul_pow,eq, ←alpha] at t
  apply (t.upper (b := 1/(p.A:ℝ)^190) (by grows) (by grows) (by grows)).trans
  rw [add_mul,one_mul]
  gcongr
  grows

end Rise
end OAI.NumberTheory.EllipticRank.Geo
