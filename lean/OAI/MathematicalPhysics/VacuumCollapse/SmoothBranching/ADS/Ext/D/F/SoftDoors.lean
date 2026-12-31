module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Soft.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stitch.Stitch

/-!
# Radial recovery regions and taper

For using the emission soft step. The top sets allow upward (to greater
depth) radial motion and transverse discs. The taper is a function of a
normalized depth variable; its width depends on the local floor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

open Ultra

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Doors -/

namespace Pict.House.Lawful

variable {b : House} (h : b.Lawful) (a : Act) {u : K4}
include h

theorem roi_chart (hu : (b.frame a).workX (u 2)) :
    b.h.ann.pocketChart u ∈ b.roi ↔ Fuzzy b.goal (u 2) := by
  have band := h.chance.halo_band ((b.frame a).workX_halo hu)
  change Fuzzy _ (b.c.b.level (b.c.b.pocketChart u)) ∧ Fuzzy (b.c.b.level (b.c.b.pocketChart u)) _ ↔ _
  rw [Door.level_chart h.chance.regular band, h.dial]
  refine and_iff_left (.of_le ?_)
  have e : |u 2| ≤ 0.6 * b.c.d.Ldiam := (b.frame a).workX_bound hu
  linarith only [e, b.c.L_pos, le_abs_self (u 2)]

theorem ap_chart (hu : (b.frame a).workX (u 2)) :
    b.inAp (b.h.ann.pocketChart u) ↔ b.c.d.Ap b.h.ann 240 (u 3) := by
  rw [Purse.inAp, h.dial]
  exact Dial.admit_pocket h.chance.regular
    (h.chance.halo_band ((b.frame a).workX_halo hu))

theorem roi_top : Soft.Top (b.frame a)
    {u | (b.frame a).workX (u 2) ∧ b.h.ann.pocketChart u ∈ b.roi} where
  work m := m.1
  pos m := (((h.roi_chart a m.1).mp m.2).pos h.goal_pos).le
  thick {u v} m e _ := by
    have n : (b.frame a).workX (v 2) := e.symm ▸ m.1
    exact ⟨n, (h.roi_chart a n).mpr (e.symm ▸ (h.roi_chart a m.1).mp m.2)⟩
  up {u x} m le w := by
    have e : Function.update u 2 x 2 = x := Function.update_self ..
    have n : (b.frame a).workX (Function.update u 2 x 2) := by rwa [e]
    exact ⟨n, (h.roi_chart a n).mpr
      (((h.roi_chart a m.1).mp m.2).trans_right (le.trans_eq e.symm))⟩

theorem outside_top : Soft.Top (b.frame a)
    {u | (b.frame a).workX (u 2) ∧ b.h.ann.pocketChart u ∈ b.outside} where
  work m := m.1
  pos m := (h.roi_top a).pos ⟨m.1, m.2.1⟩
  thick {u v} m e d := by
    have n := (h.roi_top a).thick ⟨m.1, m.2.1⟩ e d
    refine ⟨n.1, n.2, fun g => m.2.2 ((h.ap_chart a m.1).mpr ?_)⟩
    exact ((h.ap_chart a n.1).mp g).perturb b.c.Δ_pos.le b.c.Δ_exact.low
      ((d.sub_symm.apply 3).mono ((b.frame a).sizes.1.le.trans (b.frame a).tang_bounds.1))
  up {u x} m le w := by
    have n := (h.roi_top a).up ⟨m.1, m.2.1⟩ le w
    refine ⟨n.1, n.2, fun g => m.2.2 ((h.ap_chart a m.1).mpr ?_)⟩
    have v := (h.ap_chart a n.1).mp g
    rwa [Function.update_of_ne (by decide : (3:Fin 4) ≠ 2)] at v

end Pict.House.Lawful

/-! ## Taper -/

namespace Frame

variable (p : Frame) {x y : K}

/-- Cut at negative depth. -/
def ramp (x y : K) : K := switch (-p.neg y) (-(p.neg y / 2)) x

theorem ramp_price (x y) : Price 0 (p.ramp x y) := Price.smoothTransition _

theorem ramp_norm (x y) :
    p.ramp x y = ((x / p.neg y + p.neg y / p.neg y)*2).smoothTransition := by
  rw [ramp, switch, sub_neg_eq_add,
    show -(p.neg y / 2) - -p.neg y = p.neg y / 2 by ring,
    ← add_div, div_div_eq_mul_div, mul_div_right_comm]

variable (v : p.Valid)
include v

private theorem ramp_gap (y : K) : 0 < -(p.neg y / 2) - -p.neg y :=
  sub_pos.mpr (neg_lt_neg (half_lt_self (p.neg_pos v y)))

theorem ramp_zero (h : x ≤ -p.neg y) : p.ramp x y = 0 :=
  K.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (p.ramp_gap v y).le)

theorem ramp_one (h : -(p.neg y / 2) ≤ x) : p.ramp x y = 1 := by
  have g := p.ramp_gap v y
  exact K.smoothTransition.one_of_one_le (by rwa [le_div_iff₀ g, one_mul, sub_le_sub_iff_right])

theorem ramp_form (x y) :
    p.ramp x y = ((x / p.neg y + 1)*2).smoothTransition := by
  rw [ramp_norm, div_self (p.neg_pos v y).ne']

theorem ramp_turn (x y) {t} (h : Turn t) :
    p.ramp x (y + p.b.a * t) = p.ramp x y := by rw [ramp, p.neg_turn v y h]; rfl

variable [ArcTheory] [ElemTheory]

theorem ramp_lifts : Lifts (Function.uncurry p.ramp) := by
  change Lifts (fun z : K × K => p.ramp z.1 z.2)
  simp only [p.ramp_form v, div_eq_mul_inv]
  have n : Lifts (fun z : K × K => (p.neg z.2)⁻¹) :=
    (LiftsOn.id.snd.post (p.neg_uniform v).lifts).inv fun _ _ => (p.neg_pos v _).ne'
  exact (((LiftsOn.id.fst.mul n).add (.const _)).mul (.const _)).smoothTransition

theorem neg_exact {y'} {q : ℝ} (e : ExactPrice q (p.neg y)) (d : y' ∈ disc p.dfee y) :
    ExactPrice q (p.neg y') := by
  rw [← div_mul_cancel₀ (p.neg y') e.ne_zero]
  simpa only [zero_add, add_sub_cancel] using
    (ExactPrice.one.add (p.neg_ratio v d)).mul e

/-- The radial motion can also be charged relative to the depth
itself. This is important for tracks ending in positive depth when
the floor on the opposite side can be much thinner. -/
theorem ramp_arc {r} {X Y : K → K} (hX : Arc X) (hY : Arc Y)
    (lo : Low r (max |x| (p.neg y)))
    (dx : ∀ t ∈ delta, High r (X t - x))
    (dy : ∀ t ∈ delta, High p.dfee (Y t - y)) :
    Arc (fun t => p.ramp (X t) (Y t)) := by
  obtain ⟨q, hq⟩ := exists_exact (p.neg_pos v y).ne'
  have py t ht := p.neg_exact v hq (dy t ht)
  by_cases h : Price q x
  · have le : q ≤ r := by
      by_contra! bad
      apply lo
      rcases max_choice |x| (p.neg y) with e|e <;> rw [e]
      · exact h.abs.high bad
      · exact hq.price.high bad
    have px t (ht : t ∈ delta) : Price q (X t) := by
      simpa only [sub_add_cancel] using ((dx t ht).price.mono le).add h
    have g := hX.div ((p.neg_uniform v).hol y hY (fun _ h => dy _ h))
      (fun t ht => (py t ht).price) (py _ zero_mem_delta).low
    have b t (ht : t ∈ delta) : Price 0 ((X t / p.neg (Y t) + 1) * 2) := by
      have d := (px t ht).div (py t ht).low
      rw [sub_self] at d
      simpa only [add_zero] using (d.add .one).mul (Price.ofNat 2)
    simp only [p.ramp_form v]
    exact ((g.add (.const _)).mul (.const _)).smoothTransition fun t ht =>
      (b t ht).sub (b _ zero_mem_delta)
  obtain ⟨s, hs⟩ := exists_exact (Low.of_not h).ne_zero
  have lt : s < q := not_le.mp (hs.price_iff.not.mp h)
  rw [max_eq_left (le_abs_self _ |>.trans ((hq.price.high lt).abs_lt hs.low).le)] at lo
  have le : s ≤ r := hs.abs.low_iff.mp lo
  rcases lt_or_gt_of_ne hs.ne_zero with neg|pos
  · apply (Arc.const 0).congr
    intro t ht
    have e := (((dx t ht).mono le).add ((py t ht).price.high lt)).abs_lt hs.low
    rw [abs_of_neg neg, abs_lt] at e
    exact (p.ramp_zero v (by linarith only [e.2])).symm
  · apply (Arc.const 1).congr
    intro t ht
    have e := ((dx t ht).mono le).abs_lt hs.low
    rw [abs_of_pos pos, abs_lt] at e
    exact (p.ramp_one v (by linarith only [e.1, p.neg_pos v (Y t)])).symm

private theorem ramp_near (u : K4) :
    ∀ᶠ w in nhdsZ u,
      (u 2 ≤ -p.neg (u 3) → p.ramp (w 2) (w 3) = 0) ∧
      (-(p.neg (u 3)/2) ≤ u 2 → p.ramp (w 2) (w 3) = 1) := by
  let f (u : K4) :=
    (u 2 - -p.neg (u 3)) / (-(p.neg (u 3)/2) - -p.neg (u 3))
  have h := p.ramp_gap v (u 3)
  have n : HolAt (fun w : K4 => p.neg (w 3)) u :=
    HolAt.comp ⟨_, (p.neg_uniform v).hol _⟩ (HolAt.id.apply 3)
  have hf : HolAt f u :=
    ((HolAt.id.apply 2).sub n.neg).div
      ((n.div (.const _) (by norm_num)).neg.sub n.neg) h.ne'
  obtain ⟨q, hq⟩ := hf.contAtZ 0
  refine ⟨q, fun w hw => ⟨fun k => ?_, fun k => ?_⟩⟩
  · have low : f u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) h.le
    refine le_antisymm ?_ (K.smoothTransition.nonneg _)
    exact (K.smoothTransition.monotone (show f w ≤ f w - f u by linarith only [low])).trans_eq
      (K.smoothTransition.zero_of_small (hq hw))
  · have hi : 1 ≤ f u := by
      unfold f
      rwa [le_div_iff₀ h, one_mul, sub_le_sub_iff_right]
    refine le_antisymm (K.smoothTransition.le_one _) ?_
    have le : 1 - (f u - f w) ≤ f w := by linarith only [hi]
    refine Eq.trans_le ?_ (K.smoothTransition.monotone le)
    exact (K.smoothTransition.one_of_small (by rw [sub_sub_cancel]; exact
      (mem_disc.mp (hq hw)).sub_symm)).symm

theorem ramp_near_one {u : K4} (h : -(p.neg (u 3)/2) ≤ u 2) :
    ∀ᶠ w in nhdsZ u, p.ramp (w 2) (w 3) = 1 :=
  (p.ramp_near v u).mono fun _ e => e.2 h

theorem ramp_near_zero {u : K4} (h : u 2 ≤ -p.neg (u 3)) :
    ∀ᶠ w in nhdsZ u, p.ramp (w 2) (w 3) = 0 :=
  (p.ramp_near v u).mono fun _ e => e.1 h

/-- Cartesian taper. Also cut off on the positive side beyond Work. -/
theorem taper [Geo.Locate] :
    ∃ χ : K4 → K, Lifts χ ∧ ∀ u : K4, p.workX (u 2) →
      χ (p.b.pocketChart u) = p.ramp (u 2) (u 3) := by
  classical
  let W (x) := switch (-2*p.L) (-p.L) x * switch (2*p.L) p.L x
  have l : -2*p.L < -p.L := by linarith only [p.L_pos]
  have g : p.L < 2*p.L := by linarith only [p.L_pos]
  let χ (X : K4) :=
    if h : ∃ u ∈ p.b.pocketBand, p.b.pocketChart u = X then
      W (h.choose 2) * p.ramp (h.choose 2) (h.choose 3)
    else 0
  have eq (u) (hu : u ∈ p.b.pocketBand) :
      χ (p.b.pocketChart u) = W (u 2) * p.ramp (u 2) (u 3) := by
    have e : ∃ w ∈ p.b.pocketBand, p.b.pocketChart w = p.b.pocketChart u := ⟨u, hu, rfl⟩
    unfold χ
    rw [dite_eq_left e]
    obtain ⟨k, j⟩ := e.choose_spec
    have b := Door.level_chart v.regular k
    rw [j, Door.level_chart v.regular hu] at b
    have t : Turn ((e.choose 3 - u 3)/p.b.a) := by
      rw [sub_div]
      exact ((v.regular.chart_eq (q := p.b.pocket e.choose) (r := p.b.pocket u)
        k hu).mp j).2.2.2
    rw [← b, ← p.ramp_turn v _ (u 3) t, mul_div_cancel₀ _ v.regular.a.pos.ne',
      add_sub_cancel]
  have plain (u : K4) (hu : p.workX (u 2)) :
      χ (p.b.pocketChart u) = p.ramp (u 2) (u 3) := by
    rw [eq u (v.halo_band (p.workX_halo hu))]
    have w := abs_le.mp (p.workX_bound hu)
    rw [show W (u 2) = 1 from window_one l g
      (by linarith only [w.1, p.L_pos]) (by linarith only [w.2, p.L_pos]), one_mul]
  have WL : Lifts W := by
    simp only [W, switch, div_eq_mul_inv]
    exact ((LiftsOn.id.sub (.const _)).mul (.const _)).smoothTransition.mul
      (((LiftsOn.id.sub (.const _)).mul (.const _)).smoothTransition)
  have ext : Lifts (fun z : K × K4 => χ z.2) := by
    apply Stitch.desc v.regular
    · have xy := LiftsOn.id (U := (Set.univ : Set K) ×ˢ p.b.pocketBand)
      exact (((xy.snd.apply 2).post WL).mul
        (((xy.snd.apply 2).pair (xy.snd.apply 3)).post (p.ramp_lifts v))).congr
          fun _ hz => (eq _ hz.2).symm
    · rintro ⟨_, X⟩ (hz : χ X ≠ 0)
      obtain ⟨u, m, rfl⟩ : ∃ u ∈ p.b.pocketBand, p.b.pocketChart u = X :=
        by_contra fun h => hz (dite_eq_right h)
      rw [eq _ m] at hz
      obtain ⟨l', g'⟩ := window_range l g (left_ne_zero_of_mul hz)
      apply v.regular.quiet_near
      apply Door.quiet v.regular
      apply v.halo_le
      change p.halo (p.b.level _)
      rw [Door.level_chart v.regular m]
      apply p.db_halo₂
      have e := (Price.ofNat 2).mul p.L_exact.price
      rw [zero_add] at e
      refine e.of_abs_le ((abs_le.mpr ⟨?_, g'.le⟩).trans (le_abs_self _))
      rw [← neg_mul]; exact l'.le
  exact ⟨χ, ((LiftsOn.const (0 : K)).pair LiftsOn.id).post ext, plain⟩

end Frame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
