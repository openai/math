module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveEchoSolo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Squaring sums of D momenta

Stability on the hood for the multi-beam clearance test of ADS demit.

Even though the momentum of a sum of D phases remains large and aimed,
its square is relatively small (from near parallelism and nullness).
When there are several D leaves the foundry clearance gives a lower bound
at each point. We show here that in fact the (exact) price of this square
is constant throughout the anisotropic hood.

Normalize each leaf momentum by its time frequency, calling this a pulse.
For two pulses, twice their pairing is minus the square of their difference.
Pulses differ by price .13 (in units of ω). All pulse derivatives
cost at most .02. To control how much the difference changes in the long
hood direction Y (price .20), we **differentiate nullness**. It gives
a geodesic equation along approximately the same meridian direction for
both pulses; subtract them, and use the pulse gradient symmetry, to see the
difference has Y derivative with price .11. Mean value now gives change
of difference with price .31. So the pulse pairing varies only at price .44.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J Geo Geo.Meridian Filter

namespace Chance
variable {c : Chance} {z : Place}

/-- Derivative of inverse metric. -/
abbrev tensor (c : Chance) (i) (z) := c.dp i (fun x => (c.gp x)⁻¹) z

theorem Rock.tensor_price [ArcTheory] (r : c.Rock) (h : z ∈ c.rock) (i) :
    Price (-c.flagFee) (c.tensor i z) := by
  simpa only [zero_sub] using Rivets.dp_fee (r.gp_inv.wide h)
    (fun _ hx => r.gp_inv.price (rock_move h hx)) c i

namespace Pillar
variable (s : c.Pillar z)
include s

theorem y_speed : Low 0 (c.fwd z true 3) := by
  have h : c.fwd z true 3 - -1 ≤ 0.01 :=
    (abs_le.mp ((s.frame true).bound 3 0)).2
  refine (show Low 0 (0.1 : K) by zprice []).of_abs_le ?_
  rw [abs_of_pos (by norm_num : (0 : K) < 0.1)]
  exact le_trans (by linarith) (neg_le_abs _)

theorem force [ArcTheory] {P : Covector} (hp : HolAt P z)
    (hg : HolAt (fun x => (c.gp x)⁻¹) z)
    (h : c.square P =ᶠ[nhdsZ z] fun _ => 0) (i) :
    c.meet z (P z) (c.dp i P z) = -(P z ⬝ᵥ (c.tensor i z *ᵥ P z)) / 2 := by
  have e : c.dp i (c.square P) z = 0 := by rw [dp, difZ_congr h, difZ_const]
  have a := hp.hasDifZ (c.velocity i)
  have b := (a.dotZ ((hg.hasDifZ _).mulVecZ a)).difZ
  rw [dotProduct_add] at b
  change c.dp i (c.square P) z = c.meet z (c.dp i P z) (P z) +
    (P z ⬝ᵥ (c.tensor i z *ᵥ P z) + c.meet z (P z) (c.dp i P z)) at b
  rw [e, s.symm] at b
  linear_combination -b/2

end Pillar
end Chance

namespace Gateway.Sturdy
variable [ArcTheory] {f : Gateway} (s : f.Sturdy) {z : Place} {l k : f.Leaf}
include s

omit s [ArcTheory] in
theorem pulse_stationary {x} (e : z.2 = x.2) : f.pulse l z = f.pulse l x := by
  rw [pulse, pulse, dAtom, Chance.momentum, Chance.momentum, e]

omit s [ArcTheory] in
theorem pulse_stop {i} (h : (f.c.velocity i).2 = 0) :
    f.c.dp i (f.pulse l) z = 0 := by
  trans difZ (fun _ => f.pulse l z) z (f.c.velocity i)
  · apply difZ_congr_line
    filter_upwards with t
    exact pulse_stationary (by simp [h])
  · exact difZ_const ..

theorem pulse_diff (hl : f.BeamStage l z) (hk : f.BeamStage k z) :
    Price (0.13 * f.c.ω) (f.pulse l z - f.pulse k z) :=
  (s.pulse_head hl).sub_trans (s.pulse_head hk).sub_symm

variable [MeridianTheory]

theorem pulse_price (hl : f.BeamStage l z) : Price 0 (f.pulse l z) := by
  have h := (s.pillar (s.d_rock hl)).head_price true
  simpa using ((s.pulse_head hl).mono (by xpay f.c.y.pos [])).add h

theorem pulse_meet (hl : f.BeamStage l z) (i) :
    f.c.meet z (f.c.head z true) (f.c.dp i (f.pulse l) z) =
      -(f.c.dp 3 (f.pulse l) z i * f.c.fwd z true 3) := by
  have p := s.pillar (s.d_rock hl)
  have e : f.c.fwd z true 2 = 0 := (p.dir true).tangent
  rw [p.meet_head, dotProduct, Fin.sum_univ_four, e, mul_zero, add_zero,
    s.pulse_symm hl i 0, s.pulse_symm hl i 1, s.pulse_symm hl i 3,
    pulse_stop (i := 0) (by rw [Chance.velocity_eq]; rfl),
    pulse_stop (i := 1) (by rw [Chance.velocity_eq]; rfl)]
  simp only [Pi.zero_apply, zero_mul, zero_add]

theorem pulse_force (hl : f.BeamStage l z) (i) :
    Price (0.11 * f.c.ω)
      (f.c.dp 3 (f.pulse l) z i * f.c.fwd z true 3 -
        (f.c.head z true ⬝ᵥ (f.c.tensor i z *ᵥ f.c.head z true)) / 2) := by
  have rock := s.d_rock hl
  have p := s.pillar rock
  have e := p.force (s.pulse_hol hl)
    ((s.rock.gp_inv.wide rock).atZ (.prod .univ (.disc ..)))
    ((s.near_beam hl).mono fun _ hx => s.pulse_null hx) i
  have a := p.price_meet (s.pulse_head hl) (s.pulse_dp hl i)
  unfold Chance.meet at a
  rw [sub_dotProduct] at a
  change Price _ (f.c.meet z _ _ - f.c.meet z _ _) at a
  rw [e, s.pulse_meet hl, neg_div, neg_sub_neg] at a
  refine (a.mono (by xpay f.c.y.pos [])).sub_trans ?_
  have t := s.rock.tensor_price rock i
  have b := (s.pulse_head hl).dotZ (t.mulVec (s.pulse_price hl))
  have d := (p.head_price true).dotZ (t.mulVec (s.pulse_head hl))
  rw [sub_dotProduct] at b
  rw [Matrix.mulVec_sub, dotProduct_sub] at d
  have w := (b.mono (by xpay f.c.y.pos [])).sub_trans d
  rw [← sub_div]
  exact (w.div (show Low 0 2 by zprice [])).mono (by xpay f.c.y.pos [])

theorem pulse_y (hl : f.BeamStage l z) (hk : f.BeamStage k z) :
    Price (0.11 * f.c.ω) (f.c.dp 3 (f.pulse l) z - f.c.dp 3 (f.pulse k) z) := by
  intro i
  have a := (s.pulse_force hl i).sub_trans (s.pulse_force hk i).sub_symm
  rw [← sub_mul] at a
  rw [Pi.sub_apply]
  zprice [a, (s.pillar (s.d_rock hl)).y_speed]

end Gateway.Sturdy

namespace Road
variable {R : Road} {w : GaugeWidth} {z x : Place}

private theorem hood_wide : WideZ (R.hood w z) :=
  .prod (.disc ..) (.prod (.disc ..) (.disc ..))

/-- Mean value estimate for a stationary quantity through a hood,
with separate derivative bounds in x and y. -/
theorem hood_change [ArcTheory] {P : Chance.Covector} {p r t : ℝ}
    (h : Hol P (R.hood w z))
    (st : ∀ a b : Place, a.2 = b.2 → P a = P b)
    (dx : ∀ a ∈ R.hood w z, Price r (R.c.dp 2 P a))
    (dy : ∀ a ∈ R.hood w z, Price t (R.c.dp 3 P a))
    (hr : p ≤ R.c.normalWidth R.center w z.2.1 + r)
    (ht : p ≤ R.c.yWidth R.center z.2.1 + t)
    (hx : x.2 ∈ R.cellXY w z.2) : Price p (P x - P z) := by
  obtain ⟨u, hu, du⟩ := mem_disc.mp hx.1
  obtain ⟨v, hv, dv⟩ := mem_disc.mp hx.2
  obtain ⟨s, hs, su, sv⟩ : ∃ s : ℝ, 0 < s ∧
      s ≤ u - R.c.normalWidth R.center w z.2.1 ∧ s ≤ v - R.c.yWidth R.center z.2.1 :=
    ⟨_, lt_min (sub_pos.mpr hu) (sub_pos.mpr hv), min_le_left .., min_le_right ..⟩
  rw [st x (z.1, x.2) rfl]
  refine h.price_sub_of_dir (fun a ha => ?_) hs ?_
  · have g := h.atZ (hood_wide.near ha)
    have e : (z.1, x.2) - z = (x.2.1 - z.2.1) • R.c.velocity 2 +
        (x.2.2 - z.2.2) • R.c.velocity 3 := by
      rw [Chance.velocity_eq, Chance.velocity_eq]
      ext <;> simp
    rw [e, g.difZ_dir_add, g.difZ_dir_smul, g.difZ_dir_smul]
    exact ((du.smul (dx a ha)).mono (hr.trans (add_le_add_left hu.le r))).add
      ((dv.smul (dy a ha)).mono (ht.trans (add_le_add_left hv.le t)))
  · intro b hb
    refine ⟨?_, mapsTo_line_disc _ (((Price.mon (-s)).smul du).mono
      (by linarith only [su])) hb, mapsTo_line_disc _ (((Price.mon (-s)).smul dv).mono
      (by linarith only [sv])) hb⟩
    simp

end Road

namespace Gateway.Sturdy

variable [ArcTheory] [MeridianTheory] {f : Gateway} (s : f.Sturdy) {z x : Place}
  {l k : f.Leaf} (hl : f.BeamStage l z) (hk : f.BeamStage k z)

include s hl hk

theorem difference_change (hx : x.2 ∈ f.dCell z) :
    Price (0.31 * f.c.ω) ((f.pulse l x - f.pulse k x) - (f.pulse l z - f.pulse k z)) := by
  have d a (ha : a ∈ f.road.hood .glow z) :
      Price (-0.02 * f.c.ω) (f.c.dp 2 (f.pulse l - f.pulse k) a) ∧
      Price (0.11 * f.c.ω) (f.c.dp 3 (f.pulse l - f.pulse k) a) := by
    have al : f.BeamStage l a := s.won.tube_move le_rfl ha.2 hl
    have ak : f.BeamStage k a := s.won.tube_move le_rfl ha.2 hk
    have e i : f.c.dp i (f.pulse l - f.pulse k) a =
        f.c.dp i (f.pulse l) a - f.c.dp i (f.pulse k) a :=
      (s.pulse_hol al).difZ_sub (s.pulse_hol ak) _
    rw [e, e]
    exact ⟨(s.pulse_dp al 2).sub (s.pulse_dp ak 2), s.pulse_y al ak⟩
  refine Road.hood_change ?_ ?_ (fun a ha => (d a ha).1) (fun a ha => (d a ha).2) ?_ ?_ hx
  · exact ((s.pulse_wide hl).sub (s.pulse_wide hk)).mono fun _ ha => ⟨trivial, ha.2⟩
  · exact fun _ _ e => congrArg₂ (· - ·) (pulse_stationary e) (pulse_stationary e)
  · exact le_trans (by xpay f.c.y.pos []) (add_le_add_left (s.valid.normal_ge ..) _)
  · exact le_trans (by xpay f.c.y.pos []) (add_le_add_left (s.valid.angular_ge ..) _)

/-- Pair via difference squared. -/
theorem pulse_pair :
    f.c.meet z (f.pulse l z) (f.pulse k z) =
      -(f.c.meet z (f.pulse l z - f.pulse k z) (f.pulse l z - f.pulse k z)) / 2 := by
  have p := s.pillar (s.d_rock hl)
  unfold Chance.meet Chance.sharp
  rw [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub]
  change f.c.meet z _ _ = -(f.c.meet z _ _ - f.c.meet z _ _ -
    (f.c.meet z _ _ - f.c.meet z _ _)) / 2
  rw [s.pulse_null hl, s.pulse_null hk, p.symm (f.pulse l z)]
  ring

theorem pulse_pair_change (hx : x.2 ∈ f.dCell z) :
    Price (0.44 * f.c.ω)
      (f.c.meet x (f.pulse l x) (f.pulse k x) - f.c.meet z (f.pulse l z) (f.pulse k z)) := by
  have al : f.BeamStage l x := s.won.tube_move le_rfl hx hl
  have ak : f.BeamStage k x := s.won.tube_move le_rfl hx hk
  have hz := s.d_rock hl
  have b := s.difference_change hl hk hx
  have g := Rivets.delta_fee (s.rock.gp_inv.wide hz)
    (fun _ ha => s.rock.gp_inv.price (Chance.rock_move hz ha)) (by xpay f.c.y.pos [])
    (High.price (dCell_disc s.valid hx))
  have c := (s.pillar (s.d_rock al)).price_meet b (s.pulse_diff al ak)
  have d := (s.pulse_diff hl hk).dotZ (g.mulVec (s.pulse_diff al ak))
  have e := (s.pillar hz).price_meet (s.pulse_diff hl hk) b
  unfold Chance.meet Chance.sharp at c e
  rw [sub_dotProduct] at c
  rw [Matrix.sub_mulVec, dotProduct_sub] at d
  rw [Matrix.mulVec_sub, dotProduct_sub] at e
  rw [s.pulse_pair hl hk, s.pulse_pair al ak, ← sub_div, ← neg_sub']
  have a := (c.sub_trans (d.mono (by xpay f.c.y.pos []))).sub_trans
    (e.mono (by xpay f.c.y.pos []))
  exact (a.neg.div (show Low 0 2 by zprice [])).mono (by xpay f.c.y.pos [])

theorem atom_pair_change (hx : x.2 ∈ f.dCell z) :
    Price (-2 * f.c.Hfreq + 0.44 * f.c.ω)
      (f.c.meet x (f.dAtom l x) (f.dAtom k x) - f.c.meet z (f.dAtom l z) (f.dAtom k z)) := by
  simp only [s.atom_eq, Chance.meet, Chance.sharp, Matrix.mulVec_smul,
    smul_dotProduct]
  rw [dotProduct_smul, dotProduct_smul, ← smul_sub, ← smul_sub]
  exact ((s.time_fee l).price.smul
    ((s.time_fee k).price.smul (s.pulse_pair_change hl hk hx))).mono (by xpay f.c.y.pos [])

omit hl hk

omit s [ArcTheory] [MeridianTheory] in
theorem dSum_pair (w : Word f.Leaf) (v) :
    f.c.meet z (f.dSum w z) v = w.dot fun j => f.c.meet z (f.dAtom j z) v :=
  w.map_dot
    { toFun := fun a => f.c.meet z a v
      map_zero' := zero_dotProduct _
      map_add' := fun _ _ => add_dotProduct .. }
    _

variable {ℓ : f.register.Label} (h : f.RigStage ℓ z)
include h

theorem dSum_change (hx : x ∈ f.road.hood .glow z) :
    Price (-2 * f.c.Hfreq + 0.44 * f.c.ω)
      (f.c.square (f.dSum ℓ.D) x - f.c.square (f.dSum ℓ.D) z) := by
  change Price _ (f.c.meet x _ _ - f.c.meet z _ _)
  rw [dSum_pair, dSum_pair, Rivets.sum_sub]
  refine Rivets.price_sum _ fun i hi => ?_
  rw [(s.pillar (s.move h hx).rock).symm, (s.pillar h.rock).symm,
    dSum_pair, dSum_pair, Rivets.sum_sub]
  exact Rivets.price_sum _ fun _ hj => s.atom_pair_change (h.live.tube hj) (h.live.tube hi) hx.2

omit [MeridianTheory] in
theorem dSum_low (hd : ℓ.D ≠ 0) (ho : ¬ ℓ.OneLeaf) :
    Low (-2 * f.c.Hfreq + 0.402 * f.c.ω) (f.c.square (f.dSum ℓ.D) z) := by
  have e : f.interval (mid z) ℓ.D =
      f.c.brass⁻¹ * (f.c.brass⁻¹ * f.c.square (f.dSum ℓ.D) z) := by
    change _ = _ * (_ * f.c.meet z _ _)
    rw [← Chance.meet_scale, dSum, Rivets.sum_smul]
    have a := fun i (hi : i ∈ ℓ.D.support) => s.won.dAtom_bridge
      (h.live.tube (Finsupp.mem_support_iff.mp hi)) (u := mid z) rfl
    have u := ℓ.D.dot_congr (fun i hi => congrArg (f.c.brass⁻¹ • ·) (a i hi))
    rw [u]; rfl
  have p := (s.cleared h hd).2.resolve_left ho
  rw [e] at p
  zprice [p, (show ExactPrice (-f.c.Hfreq) f.c.brass from ExactPrice.mon _)]

theorem dSum_exact (hd : ℓ.D ≠ 0) (ho : ¬ ℓ.OneLeaf) :
    ∃ q ≤ -2 * f.c.Hfreq + 0.402 * f.c.ω,
      ∀ x ∈ f.road.hood .glow z, ExactPrice q (f.c.square (f.dSum ℓ.D) x) := by
  have b := s.dSum_low h hd ho
  have e := RoadRates.exact_price b.ne_zero
  have p := e.price.le b
  refine ⟨_, p, fun x hx => ?_⟩
  simpa only [add_sub_cancel] using e.add
    ((s.dSum_change h hx).high (p.trans_lt (by xpay f.c.y.pos [])))

end Gateway.Sturdy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
