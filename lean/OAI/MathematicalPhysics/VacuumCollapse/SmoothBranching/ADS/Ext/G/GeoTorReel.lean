module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorLight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The reel

Geometry and stability of optical apertures during a stage
in the AdS iteration. `Booth.Reel` is defined in `G.Patch`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

open ZoomCalc Set
open scoped FastAdd

variable [Zoom]

open AxK

namespace Booth

/-- Mild conditions used for geometry of the optical apertures at
a stage (no pencil needed). -/
structure Plain (b : Booth K) : Prop where
  ticks : b.Good
  frugal : b.Frugal 0
  boost : Stored 0 (σG/1000) dummy b.boost
  calm : Calm b.boost
  small (y : K) : |y| ≤ 2 → |b.boost y| ≤ 0.1

theorem plain_of_stage {d : Stage} (h : d.Good)
    {A : TS K → K} {e : K}
    (p : Prism d.seed.toBooth A e (d.seed.slack ^ 6)) :
    Plain d.seed.toBooth :=
  ⟨h.ticks, h.frugal, h.ready.boost, h.low.boost, fun y hy =>
    (p.boost y hy).trans ((pow_le_pow_left₀ h.ticks.slack_pos.le h.ticks.slack_le _).trans
      (by norm_num))⟩

end Booth

theorem Ticks.srad_seat {b : Ticks K} (hm : 0 < b.m)
    {z : TS K} (hr : 0 ≤ z.2.1 1) :
    srad (b.seat z) = b.m * z.2.1 1 := by
  have u (x y : K) : unit x y ⬝ᵥ unit x y = 1 := by
    rw [dotProduct, Fin.sum_univ_three]
    change (y.cos * x.cos) * (y.cos * x.cos) + (y.cos * x.sin) * (y.cos * x.sin) + y.sin * y.sin = 1
    karith [K.sin_sq_add_cos_sq y, (K.sin_sq_add_cos_sq x) * y.cos^2]
  rw [srad, Ticks.seat, polar, ksp_smul, ksp_ktx, smul_smul,
    smul_dotProduct, dotProduct_smul, u, smul_eq_mul, smul_eq_mul, mul_one, ← sq]
  exact K.sqrt_sq (mul_nonneg hm.le hr)

private theorem halo_half {x : K} (h : High 0 x) : |x| < 0.5 := by
  have j : High 0 (2*x) := ((Price.ofNat 2).mul_high h).mono (zero_add _).ge
  have g := j.abs_lt_mon
  rw [mon_zero, abs_mul, abs_of_pos (show (0:K)<2 from by karith)] at g
  karith [g]

private theorem halo_ok {e d : K} (h : |e| ≤ 1) (k : High 0 d) : |e-d| ≤ 2 :=
  (abs_sub _ _).trans (by karith [h, halo_half k])

namespace Booth

variable {b : Booth K} {z : TS K} {e d : K}

theorem rink_reel : b.Rink e ⊆ b.Reel e :=
  fun _ hz => ⟨0, .zero, by rw [sub_zero]; exact hz⟩

theorem rink_mono (h : b.Good) (k : e ≤ d) : b.Rink d ⊆ b.Rink e := by
  rintro z ⟨hz, l, u⟩
  refine ⟨band_mono h.scale_pos k hz, ?_, u⟩
  karith [l, h.m_pos * h.gap_pos * k]

theorem reel_mono (h : b.Good) (k : e ≤ d) : b.Reel d ⊆ b.Reel e := by
  rintro z ⟨δ, a, hz⟩
  exact ⟨δ, a, rink_mono h (sub_le_sub_right k _) hz⟩

theorem reel_rink (h : b.Good) (k : e < d) (a : Low 0 (d-e)) : b.Reel d ⊆ b.Rink e := by
  rintro z ⟨δ, hδ, hz⟩
  have l := lt_of_le_of_lt (le_abs_self δ) (hδ.abs_lt a)
  rw [abs_of_pos (sub_pos.mpr k)] at l
  exact rink_mono h (by karith [l]) hz

theorem reel_ice : MapsTo b.seat (b.Reel e) (b.Ice e) := by
  rintro z ⟨δ, a, hz⟩
  exact Or.inl ⟨δ, a, hz.2⟩

theorem reel_dom (h : b.Good) (k : |e| ≤ 1) :
    MapsTo b.seat (b.Reel e) (b.Dom e) := by
  rintro z ⟨δ, a, -, l, u⟩
  obtain ⟨lo,hi⟩ := abs_le.mp k
  have m : 8 + e / 2 ≤ 10 + (e-δ) := by
    karith [lo, (le_abs_self δ).trans (halo_half a).le]
  exact ⟨by karith [l, h.m_pos * h.gap_pos * m],
    by karith [u, h.halo_pos * (show e ≤ 2 from by karith [hi])]⟩

namespace Plain

open Caliper

variable (h : b.Plain)
include h

theorem box {w : Caliper} (ok : w.Ok) {m : Bool} (hz : w.Fits b m z) : z.Box :=
  hz.box ok h.ticks.scale_pos h.ticks.scale_le fun _ =>
    h.small _ ((hz.belt ok).y.trans (by karith))

theorem band (he : |e| ≤ 2) (hz : z ∈ b.Band e) : z.Box :=
  h.box (fine_ok he) ((band_iff h.ticks.scale_pos he).mp hz)

theorem reel (he : |e| ≤ 1) (hz : z ∈ b.Reel e) : z.Box := by
  obtain ⟨_, g, k⟩ := hz
  exact h.band (halo_ok he g) k.1

theorem rink_iff (he : |e| ≤ 2) :
    z ∈ b.Rink e ↔
      (fine e).Fits b true z ∧ 3 + (10+e) * b.gap ≤ z.2.1 1 := by
  change z ∈ b.Band e ∧ (_ ≤ _ ∧ _ ≤ _) ↔ _
  rw [band_iff h.ticks.scale_pos he]
  refine and_congr_right fun hz => ?_
  obtain ⟨l,u⟩ := (h.box (fine_ok he) hz).r
  rw [Ticks.srad_seat h.ticks.m_pos (by karith [l]), mul_le_mul_iff_right₀ h.ticks.m_pos]
  exact and_iff_left (by karith [h.ticks.m_pos * u, h.ticks.m_le, TS.pi_bounds.1])

theorem west (he : |e| ≤ 1) (hz : z ∈ b.Reel e) : z.west ∈ b.Reel e := by
  obtain ⟨δ, g, k⟩ := hz
  have a := halo_ok he g
  obtain ⟨m,n⟩ := (h.rink_iff a).mp k
  exact ⟨δ, g, (h.rink_iff a).mpr ⟨m.west (fine_ok a), n⟩⟩

theorem drift (he : |e| ≤ 1) {d : TS K} (hd : d.Drift)
    (hz : z ∈ b.Reel e) : z+d ∈ b.Reel e := by
  obtain ⟨δ, g, k⟩ := hz
  have a := halo_ok he g
  obtain ⟨m,n⟩ := (h.rink_iff a).mp k
  refine ⟨δ, g, (h.rink_iff a).mpr ⟨hd.fits_add m, ?_⟩⟩
  rw [hd.add_r]
  exact n

theorem west_line (he : |e| ≤ 1) (hz : z ∈ b.Reel e) :
    ∀ t ∈ uIcc 1 (-z.2.2 0), 0 < t ∧ z.west.rise t ∈ b.Reel e := by
  obtain ⟨δ, g, k⟩ := hz
  have a := halo_ok he g
  obtain ⟨m,n⟩ := (h.rink_iff a).mp k
  have ok := fine_ok a
  have f := m.west ok
  intro t ht
  have l := le_trans (le_min ok.bot_hi m.lo) ht.1
  have u := le_trans ht.2 (max_le ok.top_lo m.hi)
  have lo := ok.bot_lo.trans l
  have hi := u.trans ok.top_hi
  have pos : 0 < t := by karith [lo]
  have high : Low 0 t := by
    intro bad
    have j : High 0 (10*t) := ((Price.ofNat 10).mul_high bad).mono (zero_add _).ge
    have j := j.abs_lt_mon
    rw [mon_zero] at j
    karith [lo, (abs_lt.mp j).2]
  have price := (Price.ofNat 3).of_le pos.le hi
  refine ⟨pos, δ, g, (h.rink_iff a).mpr ⟨f.rise pos ⟨price,high⟩ ?_, n⟩⟩
  rw [TS.rise_app, TS.west_eq m.crown.west.ne, mul_neg_one, neg_neg]
  exact ⟨l, u⟩

theorem price_scale : Price 0 b.scale :=
  Price.one.of_le h.ticks.scale_pos.le (by karith [h.ticks.scale_le])

theorem price_m : Price 0 b.m :=
  Price.one.of_le h.ticks.m_pos.le (by karith [h.ticks.m_le])

section
variable [ArcTheory]

theorem high_boost [IntegrationTheory] {x y : K} {p : ℝ} (k : High p (y-x)) :
    High p (b.boost y - b.boost x) := by
  suffices ∀ x y : K, x < y → High p (y-x) → High p (b.boost y - b.boost x) by
    rcases lt_trichotomy x y with l | rfl | l
    · exact this _ _ l k
    · rw [sub_self]; exact .zero
    · exact (this _ _ l k.sub_symm).sub_symm
  intro x y l d
  obtain ⟨t, -, e⟩ := mean_valueZ (f' := fun t => difZ b.boost t 1) l
    (h.boost.lift.mono (subset_univ _))
    (fun u _ => HolAt.hasDifZ ⟨_, h.boost.hol u⟩ 1)
  have a : Price 0 (difZ b.boost t 1) :=
    h.calm (show 1 ≤ 1000 from by decide) t (v := fun _ => 1) (fun _ => Price.one)
  rw [e]
  exact (a.mul_high d).mono (zero_add _).ge

variable [ElemTheory] {y : TS K}

theorem high_rSlot [IntegrationTheory]
    (hz : z.Crown) (k : High 0 (y-z)) :
    High 0 (b.rSlot true y - b.rSlot true z) := by
  have r : High 0 (y.2.1 1 - z.2.1 1) := k.snd.fst.apply 1
  have u := h.high_boost (show High 0 (y.2.1 2 - z.2.1 2) from k.snd.fst.apply 2)
  have c := (h.price_scale.mul_high (hz.high_c le_rfl k)).mono (zero_add _).ge
  simp only [rSlot, Bool.cond_true, div_eq_mul_inv]
  rw [← sub_mul, sub_sub_sub_comm, sub_sub_sub_cancel_right, add_sub_add_comm, ← mul_sub]
  exact (((r.add u).sub c).mul_price h.frugal.scale).mono (zero_add _).ge

theorem high_pSlot (hz : z.Well) (k : High 0 (y-z)) :
    High 0 (b.pSlot y - b.pSlot z) := by
  have c := hz.crown.near k
  have d : High 0 (y.2.2 1 - z.2.2 1) := k.snd.snd.apply 1
  have a := (d.mul_price hz.crown.I_exact.price).mono (zero_add _).ge
  have n := ((hz.mom.apply 1).mul_high (hz.crown.high_I le_rfl k)).mono (zero_add _).ge
  have zi := hz.crown.I_exact.low.inv.mono neg_zero.ge
  have yi := c.I_exact.low.inv.mono neg_zero.ge
  have m := ((a.sub n).mul_price yi).mono (zero_add _).ge
  have m' := (m.mul_price zi).mono (zero_add _).ge
  have q : High 0 (y.2.2 1 / y.I - z.2.2 1 / z.I) := by
    rw [sub_mul _ _ z.I, mul_sub, sub_sub_sub_cancel_right, ← div_eq_mul_inv, ← div_eq_mul_inv] at m'
    rw [div_sub_div _ _ c.I_pos.ne' hz.crown.I_pos.ne', ← div_div]
    rw [mul_comm y.I]
    exact m'
  rw [pSlot, pSlot, mul_comm _ y.I, mul_comm _ z.I, ← div_div, ← div_div,
    ← sub_div, div_eq_mul_inv]
  exact (q.mul_price h.frugal.scale).mono (zero_add _).ge

omit h [ArcTheory] [ElemTheory] in
private theorem gather {u v r p q : K}
    (a : High 0 u) (b : High 0 v) (c : High 0 r) (d : High 0 p) (e : High 0 q) :
    ∃ j, High 0 j ∧ |u| ≤ j ∧ |v| ≤ j ∧ |r| ≤ j ∧ |p| ≤ j ∧ |q| ≤ j := by
  refine ⟨_, a.abs.add (b.abs.add (c.abs.add (d.abs.add e.abs))), ?_⟩
  have aux {x y z : K} (h : 0 ≤ x) (k : y ≤ z) : y ≤ x + z := k.trans (le_add_of_nonneg_left h)
  refine ⟨le_add_of_nonneg_right (by positivity), aux (abs_nonneg _) ?_,
    aux (abs_nonneg _) (aux (abs_nonneg _) ?_),
    aux (abs_nonneg _) (aux (abs_nonneg _) (aux (abs_nonneg _) ?_)),
    aux (abs_nonneg _) (aux (abs_nonneg _) (aux (abs_nonneg _) (aux (abs_nonneg _) le_rfl)))⟩
  all_goals exact le_add_of_nonneg_right (by positivity)

variable [IntegrationTheory]

/-- Stability under perturbations of high price. -/
theorem stable (he : |e| ≤ 1) (hz : z ∈ b.Reel e) (k : High 0 (y-z)) :
    y ∈ b.Reel e := by
  have w := (h.reel he hz).well
  have c := w.crown
  obtain ⟨δ, g, hz'⟩ := hz
  obtain ⟨m,n⟩ := (h.rink_iff (halo_ok he g)).mp hz'
  have dp : High 0 (y.2.2 0 - z.2.2 0) := k.snd.snd.apply 0
  have dr : High 0 ((y.2.1 1 - z.2.1 1) / b.gap) :=
    (by rw [div_eq_mul_inv]; exact
      ((k.snd.fst.apply 1).mul_price h.frugal.gap).mono (zero_add _).ge)
  obtain ⟨j, high, pp, cc, rr, pq, rq⟩ := gather dp
    (c.high_c le_rfl k) (h.high_rSlot c k) (h.high_pSlot w k) dr
  have j0 := (abs_nonneg _).trans pp
  have g' : High 0 (δ + 1000 * j) :=
    g.add (((Price.ofNat 1000).mul_high high).mono (zero_add _).ge)
  refine ⟨_, g', (h.rink_iff (halo_ok he g')).mpr ⟨?_, ?_⟩⟩
  · exact m.remap ((fine_in (by karith [j0])).mono (by karith)) (c.near k) pp cc rr pq
  · karith [n, h.ticks.gap_pos * j0,
      (le_div_iff₀ h.ticks.gap_pos).mp (abs_le.mp rq).1]

theorem cozy (he : |e| ≤ 1) {r : ℝ} (hr : 0 ≤ r) : (Mesh.disc r (b.Reel e)).Cozy :=
  Mesh.cozy_disc fun _ hx _ hy => h.stable he hx ((mem_disc.mp hy).mono hr)

theorem rise (he : |e| ≤ 1) (hz : z ∈ b.Reel e) {c : K} (k : High 0 (c-1)) :
    z.rise c ∈ b.Reel e := by
  apply h.stable he hz
  change High 0 ((z.1 - z.1), z.2.1 - z.2.1, c • z.2.2 - z.2.2)
  have p := (h.reel he hz).well.mom
  rw [sub_self, sub_self]
  have j := (k.smul_price p).mono (zero_add _).ge
  rw [sub_smul, one_smul] at j
  exact .pair .zero (.pair .zero j)

end

section Loft
variable {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B] [IntegrationTheory]

/-- The infinitesimal-dilation test for homogeneity on the reel.
No smoothness hypothesis is necessary in this form. -/
theorem lofted (he : |e| ≤ 1) {f : TS K → A} (hf : LiftsOn f (b.Reel e))
    (k : ∀ x ∈ b.Reel e, ∀ c : K, High 0 (c-1) → f (x.rise c) = c • f x) :
    Lofted (b.Reel e) f := by
  suffices d : ∀ z ∈ b.Reel e, f z = (-z.2.2 0) • f z.west by
    intro z hz c hc hc'
    rw [d _ hc', TS.west_rise z hc.ne', d _ hz, TS.rise_app, ← mul_smul, mul_neg]
  intro z hz
  let p := -z.2.2 0
  have n : p ≠ 0 := (neg_pos.mpr (h.reel he hz).well.crown.west).ne'
  let g (t : K) := t⁻¹ • f (z.west.rise t)
  suffices g p = g 1 by
    simp only [g, TS.rise_one, inv_one, one_smul] at this
    rw [← this, smul_inv_smul₀ n, TS.west, TS.rise_rise, mul_inv_cancel₀ n, TS.rise_one]
  have line := h.west_line he hz
  apply eq_of_hasDifZ_zero
  · have r : LiftsOn (fun t => z.west.rise t) (uIcc 1 p) :=
      .pair (.const _) (.pair (.const _) (.smul .id (.const _)))
    exact (LiftsOn.id.inv (fun _ ht => (line _ ht).1.ne')).smul
      (hf.comp r (fun _ ht => (line _ ht).2))
  intro t ht
  obtain ⟨pos, mem⟩ := line t (uIoo_subset_uIcc_self ht)
  refine (HasDifZ.const (x := t) (v := 1) (g t)).congr_line ?_
  obtain ⟨q, hq⟩ := exists_price t⁻¹
  refine eventually_nhdsZ_iff.mpr ⟨1-q, fun v hv => ?_⟩
  rw [sub_zero] at hv
  let c := 1 + v*t⁻¹
  have hc : High 0 (c-1) := by
    rw [show c - 1 = v*t⁻¹ from add_sub_cancel_left ..]
    exact (hv.mul hq).high (by rw [sub_add_cancel]; exact zero_lt_one)
  have cn : c ≠ 0 := by karith [(abs_lt.mp (halo_half hc)).1]
  have tm : t + v • 1 = c*t := by
    rw [smul_eq_mul, mul_one]
    dsimp only [c]
    rw [add_mul, one_mul, inv_mul_cancel_right₀ pos.ne']
  dsimp only [g]
  rw [tm, mul_inv_rev, ← TS.rise_rise, k _ mem c hc, mul_smul, inv_smul_smul₀ cn]

end Loft

end Plain
end Booth

theorem TS.Box.fold {z : TS K} (h : z.Box) : foldOpt z = z := by
  refine foldOpt_small (TS.three (fun n => (n rfl).elim) (fun _ => ?_) (fun _ => ?_))
    (fun i => (h.mom i).trans (by karith))
  · exact abs_le.mpr ⟨(by karith : (-10000:K) ≤ 2).trans h.r.1, h.r.2.trans (by karith)⟩
  · exact h.belt.y.trans (by karith)

theorem Ticks.drift_trueOpt {b : Ticks K} {d : TS K}
    (h : Slides b.trueOpt d) : d.Drift :=
  ⟨(h.2.1 1).eq_zero, (h.2.1 2).eq_zero, h.2.2.eq_zero⟩

namespace Booth.Plain
open Tor
variable {b : Booth K} (h : b.Plain) {e : K} (he : |e| ≤ 1)
include h he

private theorem rad {x : TS K} (hx : x ∈ b.Reel e) :
    srad (b.seat x) = b.m * x.2.1 1 :=
  Ticks.srad_seat h.ticks.m_pos ((by karith : (0:K) ≤ 2).trans (h.reel he hx).r.1)

theorem seat_z {x : TS K} (hx : x ∈ b.Reel e) :
    1 < z (b.seat x) := by
  rw [z, h.rad he hx]
  karith [TS.pi_bounds.1, h.ticks.m_pos * (h.reel he hx).r.2, h.ticks.m_le]

theorem seat_sea : MapsTo b.seat (b.Reel e) (b.Sea e) := by
  intro x hx
  refine ⟨reel_ice hx, 0, .zero, le_trans ?_ (h.seat_z he hx).le⟩
  have pos : 0 < wallFee := by norm_num [wallFee]
  have l : wallUnit < (1:K) := (mon_strictAnti pos).trans_eq mon_zero
  karith [l]

variable [ArcTheory] [ElemTheory] {r : ℝ}

theorem seat_light (hr : 0 ≤ r) :
    Light (Mesh.disc r (b.Reel e)).pad r b.seat :=
  Light.id.seat hr h.price_m fun _ hx => (h.reel he hx).well.r

theorem seat_cord (hr : 0 ≤ r) {f : ℝ} {S : Set (KV 4)}
    (m : MapsTo b.seat (b.Reel e) S) :
    (Mesh.disc r (b.Reel e)).pad.Map (Mesh.cord r f S).pad b.seat := by
  have u := h.seat_light he hr
  refine ⟨u.lift, fun {g} hg => ⟨⟨u.arc hg, fun t ht => ⟨u.change hg ht, ?_⟩⟩,
    fun _ ht => m (hg.maps ht)⟩⟩
  have i : High r ((g t).2.1 1 - (g 0).2.1 1) :=
    (mem_disc.mp (hg.plot.2 ht)).snd.fst.apply 1
  have v : High 0 (b.m * ((g t).2.1 1 - (g 0).2.1 1)) := (h.price_m.mul_high i).mono (hr.trans (zero_add _).ge)
  let x := b.seat (g 0)
  have l : 1 < z x := h.seat_z he hg.zero
  have p : Low 0 (|z x| + mon f) := by
    intro hp
    have k := (le_abs_self _).trans_lt hp.abs_lt_mon
    rw [mon_zero] at k
    karith [l, k, le_abs_self (z x), mon_pos f]
  have m' : High 0 (z (b.seat (g t)) - z (b.seat (g 0))) := by
    rw [z, z, h.rad he (hg.maps ht), h.rad he hg.zero,
      sub_sub_sub_cancel_left]
    rw [mul_sub] at v
    exact v.sub_symm
  rw [div_eq_mul_inv]
  exact (m'.mul_price (p.inv.mono neg_zero.ge)).mono (zero_add _).ge

theorem seat_map_ice (hr : 0 ≤ r) :
    (Mesh.disc r (b.Reel e)).pad.Map (Mesh.wall r (b.Ice e)).pad b.seat :=
  h.seat_cord he hr reel_ice

theorem seat_map_sea (hr : 0 ≤ r) :
    (Mesh.disc r (b.Reel e)).pad.Map (Mesh.wall r (b.Sea e)).pad b.seat :=
  h.seat_cord he hr (h.seat_sea he)

end Booth.Plain

/-! ### Periods -/

theorem phase_tiles : Tiles (2*K.pi) KC.phase := by
  rintro _ ⟨j, hj, rfl⟩ x
  rw [KC.phase_add, mul_comm j, ← KC.wave, hj.wave_eq_one, mul_one]

namespace Ticks

variable {b : Ticks K} {d : TS K} (h : Slides b.trueOpt d)
include h

private theorem loc_shift (z : TS K) :
    K.cos (TS.loc (z+d) 1) = K.cos (z.loc 1) ∧
    K.sin (TS.loc (z+d) 1) = K.sin (z.loc 1) ∧
    TS.loc (z+d) 2 = z.loc 2 ∧ TS.loc (z+d) 3 = z.loc 3 := by
  have m := drift_trueOpt h
  have e : KC.phase (TS.loc (z+d) 1) = KC.phase (z.loc 1) :=
    phase_tiles (h.2.1 0) (z.loc 1)
  rw [← KC.phase_re, ← KC.phase_re, ← KC.phase_im, ← KC.phase_im, e]
  exact ⟨rfl, rfl, m.add_r z, m.add_y z⟩

theorem jac_shift (z : TS K) :
    polarJac (TS.loc (z+d)) = polarJac z.loc := by
  obtain ⟨a,c,r,y⟩ := loc_shift h z
  simp only [polarJac, a, c, r, y]

theorem seat_shift (z : TS K) :
    b.seat (z+d) = b.seat z + ktx (b.m*d.1) 0 := by
  obtain ⟨a,c,r,y⟩ := loc_shift h z
  have t : TS.loc (z+d) 0 = z.loc 0 + d.1 := rfl
  rw [seat, seat, polar, polar, unit, unit, a,c,r,y,t, ← ktx_smul, ← ktx_smul,
    ← ktx_add, add_zero, mul_add]

theorem space_shift : Slides b.trueSpace (ktx (b.m*d.1) 0) := by
  rw [slides_trueSpace]
  by_cases e : b.m = 0
  · refine ⟨0, .zero, ?_⟩
    rw [e, zero_mul, zero_mul]
    funext i
    fin_cases i <;> rfl
  obtain ⟨j, hj, q⟩ := h.1
  change d.1 = j * (b.period / b.m) at q
  refine ⟨j, hj, ?_⟩
  rw [q, mul_left_comm, mul_div_cancel₀ _ e]
  funext i
  fin_cases i <;> rfl

theorem slides_seat (z : TS K) : Slides b.trueSpace (b.seat (z+d) - b.seat z) := by
  rw [seat_shift h, add_sub_cancel_left]
  exact space_shift h

end Ticks

namespace Booth

open Filter

variable {b : Booth K} {d z : TS K}

theorem freq_shift (h : Slides b.trueOpt d) (hf : Tiles b.trueFreq b.freq)
    (t c : K) : b.freq (t+d.1,c) = b.freq (t,c) := by
  have k : (t+d.1,c) = (t,c) + (d.1,0) :=
    Prod.ext rfl (add_zero _).symm
  rw [k]
  exact hf ⟨h.1,.zero⟩ _

variable {g g' : KV 4 → KMat 4 4} {A Q A' Q' : TS K → K}

theorem sky_shift (h : Slides b.trueOpt d) (hg : g' (b.seat (z+d)) = g (b.seat z)) :
    b.sky g' (TS.loc (z+d)) = b.sky g z.loc := by
  unfold Ticks.seat at hg
  simp only [sky, hg, Ticks.jac_shift h]

theorem kl_shift
    (h : Slides b.trueOpt d)
    (hf : Tiles b.trueFreq b.freq)
    (hg : g' (b.seat (z+d)) = g (b.seat z))
    (ha : ∀ᶠ y in nhdsZ z, A' (y+d) = A y)
    (hq : ∀ y, Q' (y+d) = Q y) :
    b.kl g' A' Q' (z+d) = b.kl g A Q z := by
  rw [kl_def, kl_def]
  exact b.pkl_shift (Ticks.drift_trueOpt h) (freq_shift h hf) (sky_shift h hg) ha hq

theorem tiles_on_kl {U : Set (TS K)} {V : Set (KV 4)}
    (hf : Tiles b.trueFreq b.freq)
    (s : MapsTo b.seat U V)
    (hu : ∀ z ∈ U, U ∈ nhdsZ z)
    (hg : TilesOn b.trueSpace V g)
    (ha : TilesOn b.trueOpt U A)
    (hq : Tiles b.trueOpt Q) :
    TilesOn b.trueOpt U (b.kl g A Q) := by
  intro d h z hz
  refine kl_shift h hf ?_ ?_ (hq h)
  · rw [Ticks.seat_shift h]
    exact hg (Ticks.space_shift h) (s hz)
  filter_upwards [hu z hz] using fun y hy => ha h hy

theorem kl_rise [ArcTheory] (b : Booth K) (g : KV 4 → KMat 4 4)
    (L : TS K → K) {c : K} (hc : 0 < c) (k : HolAt A' (z.rise c))
    (e : ∀ᶠ y : TS K in nhdsZ z, A' (y.rise c) = c * A y) :
    b.kl g A' (clean L) (z.rise c) = c * b.kl g A (clean L) z := by
  rw [kl_def, kl_def]
  exact b.pkl_rise (b.sky g) hc k.hasDifZ e (fun y => clean_rise L y hc.ne')

end Booth

namespace Tiles
variable {b : Ticks K} {f : TS K → K}

theorem rehom (h : Tiles b.trueOpt f) : Tiles b.trueOpt (rehom f) :=
  fun _ k => rehom_shift (Ticks.drift_trueOpt k) (h k)

theorem clean (h : Tiles b.trueOpt f) : Tiles b.trueOpt (clean f) :=
  fun _ k => clean_shift (Ticks.drift_trueOpt k) (h k)

end Tiles

/-! ## Tapering to apertures

Here are global smooth masks, including for the reel at two levels
separated by a gap. First we construct an ordinary rectangular mask
to ensure the angular formulas are well-defined. Then we can multiply
by masks depending on e.g. inclination.
-/

namespace Tor

/-- A softened lower bound with transition thickness d. -/
def guardLow (d a x : K) : K :=
  K.smoothTransition ((x-a)/d)

/-- A softened interval constraint. -/
def guardBox (d a b x : K) : K :=
  guardLow d a x * guardLow d (-b) (-x)

variable {a b d x : K}

theorem low_one (p : 0 < d) (k : a+d ≤ x) : guardLow d a x = 1 :=
  K.smoothTransition.one_of_one_le ((le_div_iff₀ p).mpr (by karith [k]))

theorem low_support (p : 0 < d) (k : guardLow d a x ≠ 0) : a ≤ x :=
  le_of_not_gt fun h => k <| K.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) p.le)

theorem box_one (p : 0 < d) (k : a+d ≤ x) (l : x+d ≤ b) : guardBox d a b x = 1 := by
  rw [guardBox, low_one p k, low_one p (by karith [l]), one_mul]

theorem box_support (p : 0 < d) (k : guardBox d a b x ≠ 0) : x ∈ Icc a b :=
  ⟨low_support p (left_ne_zero_of_mul k), neg_le_neg_iff.mp
    (low_support p (right_ne_zero_of_mul k))⟩

theorem box_abs (p : 0 < d) (k : guardBox d (-b) b x ≠ 0) : |x| ≤ b :=
  abs_le.mpr (box_support p k)

theorem box_abs_one (p : 0 < d) (k : |x| + d ≤ b) : guardBox d (-b) b x = 1 :=
  box_one p (by karith [k, neg_le_abs x]) (by karith [k, le_abs_self x])

variable {A A' : Type} [Reps A A'] {P : Pad A} {f : A → K} {p q r : ℝ}

theorem Light.div_const (h : Light P r f) (l : Low p d) (k : q+p ≤ r) :
    Light P q (fun a => f a / d) := by
  simp only [div_eq_mul_inv]
  refine ⟨h.lift.mul (.const _), fun e => (h.arc e).mul (.const _), ?_⟩
  intro _ e _ ht
  rw [← sub_mul]
  exact ((h.change e ht).mul_price l.inv).mono (by rwa [← sub_eq_add_neg, le_sub_iff_add_le])

variable [ArcTheory] [ElemTheory]

theorem Light.lower (h : Light P p f) (l : Low p d) (a : K) :
    Star P 0 (fun y => guardLow d a (f y)) :=
  ((h.sub (.const a)).div_const l (zero_add _).le).smoothTransition le_rfl

theorem Light.guard (h : Light P p f) (l : Low p d) (a b : K) :
    Star P 0 (fun y => guardBox d a b (f y)) :=
  (h.lower l a).mul (h.neg.lower l (-b))

end Tor
open Tor

private theorem lowK {x : K} (h : 0.01 ≤ x) : Low 0 x := by
  intro k
  have a : |100*x| < 0.5 := halo_half (((Price.ofNat 100).mul_high k).mono (zero_add _).ge)
  karith [h, (abs_lt.mp a).2]

namespace TS

/-- Rectangular mask. -/
def grip (z : TS K) : K :=
  guardBox 0.01 (-1.54) 1.54 (z.2.1 2) *
    (guardBox 0.01 (-100) (-0.05) (z.2.2 0) *
    (guardBox 0.01 (-100) 100 (z.2.1 1) *
    (guardBox 0.01 (-100) 100 (z.2.2 1) *
     guardBox 0.01 (-100) 100 (z.2.2 2))))

variable {z : TS K}

theorem Box.grip (h : z.Box) : z.grip = 1 := by
  have p : (0:K) < 0.01 := by karith
  rw [TS.grip, box_abs_one p (by karith [h.belt.y]),
    box_one p (by karith [h.belt.west_hi]) (by karith [h.belt.west_lo]),
    box_one p (by karith [h.r.1]) (by karith [h.r.2]),
    box_abs_one p (by karith [h.mom 1]), box_abs_one p (by karith [h.mom 2])]
  simp only [one_mul]

theorem grip_support (h : z.grip ≠ 0) : z.Well := by
  simp only [grip, ne_eq, mul_eq_zero, not_or] at h
  obtain ⟨a,b,c,d,e⟩ := h
  have pc {x : K} (h : |x| ≤ 100) : Price 0 x :=
    (Price.ofNat 100).of_abs_le (h.trans (le_abs_self _))
  have p : (0:K) < 0.01 := by karith
  have y := box_abs p a
  have l : |z.2.1 2| < K.pi/2 := by karith [y, pi_bounds.1]
  obtain ⟨lo,hi⟩ := box_support p b
  refine ⟨crown_of_cos l (by karith [hi]) ⟨?_, ?_⟩ ?_ (pc (box_abs p e)),
    pc (box_abs p c), pc (box_abs p d)⟩
  · exact pc (abs_le.mpr ⟨lo, by karith [hi]⟩)
  · rw [← neg_neg (z.2.2 0)]
    exact (lowK (by karith [hi])).neg
  · exact lowK (by karith [y, pi_bounds.1, (lat_cos l).2])

theorem Drift.grip_add {d : TS K} (h : d.Drift) (z : TS K) :
    grip (z+d) = grip z := by
  rw [grip, h.add_y, h.add_r, h.add_p]
  rfl

end TS

namespace Tor
variable {A A' : Type} [Reps A A'] {P : Pad A} {z : A → TS K} {r s : ℝ}

/-- Light, apart from time and longitude. -/
structure Sightline (P : Pad A) (r : ℝ) (z : A → TS K) : Prop where
  rad : Light P r (fun x => (z x).2.1 1)
  y : Light P r (fun x => (z x).2.1 2)
  p : Light P r (fun x => (z x).2.2)

theorem Light.sightline (h : Light P r z) : Sightline P r z :=
  ⟨h.snd.fst.apply 1, h.snd.fst.apply 2, h.snd.snd⟩

namespace Sightline
variable (h : Sightline P r z)
include h

theorem mono (k : s ≤ r) : Sightline P s z :=
  ⟨h.rad.mono k, h.y.mono k, h.p.mono k⟩

theorem comp {C C' : Type} [Reps C C'] {Q : Pad C} {i : C → A}
    (k : Q.Map P i) : Sightline Q r (fun x => z (i x)) :=
  ⟨h.rad.comp k, h.y.comp k, h.p.comp k⟩

theorem restrict {Q : Pad A} (k : Q ≤ P) : Sightline Q r z :=
  h.comp (.of_le k)

theorem mom (k : ∀ x ∈ P.s, (z x).Well) :
    Star P r (fun x => (z x).2.2) :=
  h.p.star fun x hx => (k x hx).mom

theorem sky (hr : 0 ≤ r) (k : ∀ x ∈ P.s, (z x).Well) : Sky P r z :=
  ⟨fun hx => (k _ hx).crown, hr,
    h.y.star fun x hx => (k x hx).crown.y_price,
    (h.mom k).apply 0, (h.mom k).apply 2⟩

omit h in
private theorem nudge {x y : TS K}
    (a : High 0 (y.2.1 1 - x.2.1 1))
    (b : High 0 (y.2.1 2 - x.2.1 2))
    (c : High 0 (y.2.2 - x.2.2))
    (w : x.Well) : y.Well where
  crown := w.crown.nudge b (c.apply 0) (c.apply 2)
  r := by simpa only [add_sub_cancel] using w.r.add a.price
  pr := by
    have d : Price 0 (y.2.2 1 - x.2.2 1) := c.price.apply 1
    simpa only [add_sub_cancel] using w.pr.add d

theorem still (hr : 0 ≤ r) : P.Still {x | (z x).Well} := by
  intro _ e _ ht
  have a := (h.rad.change e ht).mono hr
  have b := (h.y.change e ht).mono hr
  have c := (h.p.change e ht).mono hr
  exact ⟨nudge a.sub_symm b.sub_symm c.sub_symm, nudge a b c⟩

variable [ArcTheory] [ElemTheory]

theorem grip (hr : 0 ≤ r) :
    Hem P {x | (z x).Well} 0 (fun x => (z x).grip) :=
  let k := h.mono hr
  let l := lowK le_rfl
  ⟨((k.y.guard l _ _).mul
    (((k.p.apply 0).guard l _ _).mul
      ((k.rad.guard l _ _).mul
        (((k.p.apply 1).guard l _ _).mul ((k.p.apply 2).guard l _ _))))).fringe,
    fun _ hn => of_not_not fun a => hn (TS.grip_support a)⟩

variable {b : Booth K} {m : Bool} {p : ℝ}

/-- Slot estimates. Lose p on scaling by the inverse band unit. -/
theorem rSlot (hr : 0 ≤ r) (k : ∀ x ∈ P.s, (z x).Well)
    (l : Low p b.scale) (g : s+p ≤ r) (j : Price 0 b.scale)
    (boost : m = true → Light P r (fun x => b.boost ((z x).2.1 2))) :
    Light P s (fun x => b.rSlot m (z x)) := by
  refine Light.div_const ?_ l g
  cases m
  · exact h.rad.sub (.const 3)
  · exact ((h.rad.add (boost rfl)).sub (.const 3)).sub ((h.sky hr k).c.const_mul j)

theorem pSlot (hr : 0 ≤ r) (k : ∀ x ∈ P.s, (z x).Well)
    (l : Low p b.scale) (g : s+p ≤ r) :
    Light P s (fun x => b.pSlot (z x)) := by
  have j := ((h.mom k).apply 1).div (h.sky hr k).I hr
    fun x hx => (k x hx).crown.I_exact.low
  have a := j.div_const l g
  simp only [div_div, mul_comm _ b.scale] at a
  exact a

end Sightline
end Tor

namespace Caliper

/-- Smooth band mask (d = thickness in slot units). -/
def tint (w : Caliper) (b : Booth K) (m : Bool) (d : K) (z : TS K) : K :=
  z.grip *
    (guardBox d w.bot w.top (-z.2.2 0) *
    (guardLow d w.minC z.c *
    (guardBox d (-w.maxR) w.maxR (b.rSlot m z) *
     guardBox d (-w.maxP) w.maxP (b.pSlot z))))

variable {w v : Caliper} {b : Booth K} {m : Bool} {d : K} {z : TS K}

theorem tint_support (p : 0 < d) (h : w.tint b m d z ≠ 0) :
    w.Fits b m z := by
  simp only [tint, ne_eq, mul_eq_zero, not_or] at h
  obtain ⟨a,k,c,r,n⟩ := h
  obtain ⟨l,u⟩ := box_support p k
  exact ⟨(TS.grip_support a).crown, l, u, low_support p c, box_abs p r, box_abs p n⟩

theorem tint_one (p : 0 < d) (n : v.FitsIn w d) (k : z.Box)
    (h : v.Fits b m z) : w.tint b m d z = 1 := by
  rw [tint, k.grip, box_one p (n.bot.trans h.lo)
      ((add_le_add_left h.hi d).trans n.top),
    low_one p (n.c.trans h.c),
    box_abs_one p ((add_le_add_left h.r d).trans n.r),
    box_abs_one p ((add_le_add_left h.p d).trans n.p)]
  simp only [one_mul]

theorem tint_add (w : Caliper) (b : Booth K) (m : Bool) (d : K) {u : TS K}
    (h : u.Drift) (z : TS K) :
    w.tint b m d (z+u) = w.tint b m d z := by
  rw [tint, Booth.rSlot, Booth.pSlot, h.grip_add,
    h.add_p, h.add_r, h.add_y, h.c_add, h.I_add]
  rfl

variable [ArcTheory] [ElemTheory]
variable {A A' : Type} [Reps A A'] {P : Pad A} {Z : A → TS K} {r s q : ℝ}

/-- The taper is regular if shifts are small enough allowing for
the losses in scale and thickness. -/
theorem fringe_tint (w : Caliper)
    (h : Sightline P r Z) (hr : 0 ≤ r)
    (boost : m = true → Light (P.cut {x | (Z x).Well}) r (fun x => b.boost ((Z x).2.1 2)))
    (lo : Low q b.scale) (price : Price 0 b.scale)
    (l : Low s d) (g : s ≤ r) (g' : s+q ≤ r) :
    Fringe P 0 (fun x => w.tint b m d (Z x)) := by
  let D := P.cut {x | (Z x).Well}
  have k : Sightline D r Z := h.restrict Pad.cut_le
  have t : ∀ x ∈ D.s, (Z x).Well := fun _ hx => hx.2
  have a := ((k.p.apply 0).neg.mono g).guard l w.bot w.top
  have c := ((k.sky hr t).c.toLight.mono g).lower l w.minC
  have r' := (k.rSlot hr t lo g' price boost).guard l (-w.maxR) w.maxR
  have p := (k.pSlot hr t lo g').guard l (-w.maxP) w.maxP
  exact ((h.grip hr).mul_cut (a.mul (c.mul (r'.mul p))).fringe
    (h.still hr)).toFringe.mono (zero_add _).ge

end Caliper

namespace Booth
open Caliper

/-- Taper for the optical region during a stage. From reel level e
to level i. Requires the gap to be of low price (Low 0). -/
def tape (b : Booth K) (e i : K) (z : TS K) : K :=
  let d := (i-e)/2000
  (fine e).tint b true d z *
  guardLow (d*b.gap) (3 + (10+e)*b.gap) (z.2.1 1)

theorem tape_tile (b : Booth K) (e i : K) :
    Tiles b.trueOpt (b.tape e i) := by
  intro d g z
  have k := Ticks.drift_trueOpt g
  simp only [tape, tint_add _ _ _ _ k, k.add_r]

namespace Plain
variable {b : Booth K} (h : b.Plain) {z : TS K} {e i : K}
include h

theorem tape_support (he : |e| ≤ 1) (p : e < i)
    (k : b.tape e i z ≠ 0) : z ∈ b.Reel e := by
  have d : 0 < (i-e)/2000 := by karith [p]
  rw [tape] at k
  exact rink_reel ((h.rink_iff (by karith [he])).mpr
    ⟨tint_support d (left_ne_zero_of_mul k),
      low_support (mul_pos d h.ticks.gap_pos) (right_ne_zero_of_mul k)⟩)

theorem tape_one (hi : |i| ≤ 1) (p : e < i) (l : Low 0 (i-e))
    (hz : z ∈ b.Reel i) : b.tape e i z = 1 := by
  have d : 0 < (i-e)/2000 := by karith [p]
  have box := h.reel hi hz
  obtain ⟨δ,a,k⟩ := hz
  obtain ⟨u,v⟩ := (h.rink_iff (halo_ok hi a)).mp k
  have t : 2*δ ≤ i-e := by
    have w : High 0 (2*δ) := ((Price.ofNat 2).mul_high a).mono (zero_add _).ge
    have s := (le_abs_self _).trans_lt (w.abs_lt l)
    rw [abs_of_pos (sub_pos.mpr p)] at s
    exact s.le
  have f : (fine (i-δ)).FitsIn (fine e) ((i-e)/2000) :=
    (fine_in (by karith [p,t])).mono (by karith [t])
  have m : e+(i-e)/2000 ≤ i-δ := by karith [p,t]
  unfold tape
  dsimp only
  rw [tint_one d f box u, one_mul]
  exact low_one (mul_pos d h.ticks.gap_pos) (by karith [h.ticks.gap_pos * m, v])

theorem scale_low : Low 0 b.scale := by
  simpa only [neg_zero, inv_inv] using h.frugal.scale.inv (inv_ne_zero h.ticks.scale_pos.ne')

theorem gap_low : Low 0 b.gap := by
  simpa only [neg_zero, inv_inv] using h.frugal.gap.inv (inv_ne_zero h.ticks.gap_pos.ne')

variable {r : ℝ} {A A' : Type} [Reps A A']
variable {P : Pad A} {Z : A → TS K}

theorem fringe_boost {y : A → K}
    (a : Light P r y) (hr : σG/1000 ≤ r) :
    Fringe P 0 (fun x => b.boost (y x)) :=
  (show Fringe (Mesh.disc (σG/1000) univ).pad 0 b.boost from
    .mesh h.boost.lift (fun x _ => h.boost.price x)
      (fun x _ => h.boost.hol x)).comp ((a.mono hr).map (mapsTo_univ ..))

variable [ArcTheory] [ElemTheory]

theorem fringe_tint (a : Sightline P r Z) (hr : σG/1000 ≤ r)
    (w : Caliper) (m : Bool) {d : K} (l : Low 0 d) :
    Fringe P 0 (fun x => w.tint b m d (Z x)) :=
  w.fringe_tint (a.mono (le_trans (by positivity) hr)) le_rfl
    (fun _ => fringe_light (h.fringe_boost a.y hr).cut)
    h.scale_low h.price_scale l le_rfl (zero_add _).le

theorem fringe_tape (a : Sightline P r Z) (hr : σG/1000 ≤ r)
    (l : Low 0 (i-e)) :
    Fringe P 0 (fun x => b.tape e i (Z x)) := by
  have d : Low 0 ((i-e)/2000) := by
    have p : Price 0 (2000:K) := .ofNat 2000
    simpa only [sub_zero] using l.div p (by karith)
  have k : Low 0 (_ * b.gap) := (zero_add (0:ℝ)) ▸ d.mul h.gap_low
  have c := h.fringe_tint a hr (fine e) true d
  have g := (a.rad.mono (le_trans (by positivity) hr)).lower k (3+(10+e)*b.gap)
  exact (c.mul g.fringe).mono (zero_add _).ge

theorem hem_tape (he : |e| ≤ 1) (p : e < i) (l : Low 0 (i-e)) (hr : σG/1000 ≤ r) :
    Hem (Mesh.disc r univ).pad (b.Reel e) 0 (b.tape e i) :=
  ⟨h.fringe_tape Light.id.sightline hr l,
    fun _ hn => of_not_not fun k => hn (h.tape_support he p k)⟩

variable [IntegrationTheory]

theorem still (he : |e| ≤ 1) (a : Light P 0 Z) :
    P.Still (Z ⁻¹' b.Reel e) := by
  intro _ k _ ht
  have g := a.change k ht
  exact ⟨fun x => h.stable he x g.sub_symm, fun x => h.stable he x g⟩

variable {B B' : Type} [AddCommGroup B] [Module K B] {f : TS K → B}

omit [ArcTheory] [ElemTheory] [IntegrationTheory] in
theorem tape_tiles (he : |e| ≤ 1) (p : e < i)
    (k : TilesOn b.trueOpt (b.Reel e) f) :
    Tiles b.trueOpt (fun z => b.tape e i z • f z) := by
  intro d g z
  dsimp only
  rw [tape_tile b e i g z]
  by_cases n : b.tape e i z = 0
  · rw [n, zero_smul, zero_smul]
  rw [k g (h.tape_support he p n)]

variable [Prices B] [Arcs B] [Cart B] [Reps B B']
  [AddCommGroup B'] [Module ℝ B'] [RepsCart B B']

/-- Global extension from optical region. -/
theorem tape_fringes {q : ℝ} (he : |e| ≤ 1) (p : e < i) (l : Low 0 (i-e))
    (hr : σG/1000 ≤ r) (k : Fringe (Mesh.disc r (b.Reel e)).pad q f) :
    Fringe (Mesh.disc r univ).pad q (fun z => b.tape e i z • f z) := by
  have m : (Mesh.disc r univ).pad.Still (b.Reel e) :=
    h.still he (Light.id.mono (le_trans (by positivity) hr))
  exact (((h.hem_tape he p l hr).smul_cut
    (k.restrict fun _ g => ⟨g.plot, fun _ ht => (g.maps ht).2⟩) m).toFringe).mono
      (zero_add _).ge

end Plain
end Booth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
