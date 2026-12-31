module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Plates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Turn.Itinerary

/-!
# Through horizontal stages

On straight (non-panel) parts we have local identity. On panels
we have the stretch formulas in a core and maintain clearance
there. We track the new axial scale as the derivative of the
backward transition in area. Stability among neighbors is a
consequence of relative regularity of that derivative.
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip.Turn
open Analysis.AsymptoticField Set Filter Topology Stretch
open scoped FastCol
variable [Scale]

open Revolve

def straight (T : Turn) (x : AsymptoticVector3) :=
  ∀ b i, ¬T.panel b i (area x) (x 2)

lemma either (T : Turn) (x : AsymptoticVector3) :
    T.straight x ∨ ∃ b i, T.panel b i (area x) (x 2) := by
  by_cases h : T.straight x
  · exact .inl h
  · unfold straight at h
    push Not at h
    exact .inr h

lemma area_close {x y : AsymptoticVector3} (hx : ‖x‖ ≤ 1) (l : ‖y - x‖ < 1) :
    ‖area y - area x‖ < 1 := by
  rw [show area y - area x =
      ((y 0 - x 0) * (y 0 + x 0) + (y 1 - x 1) * (y 1 + x 1)) / 2 by unfold area; ring]
  have d (i) : ‖y i - x i‖ < 1 := (norm_le_pi_norm (y - x) i).trans_lt l
  trop [hx, norm_le_pi_norm x 0, norm_le_pi_norm x 1, d 0, d 1]

lemma inside_of_side {b z} (s : side b z) (l : 0 < gap b z) : |z| < topZ := by
  rw [side_eq s] at l; linarith

lemma area_pos_jet {x} (hx : Spot x) {v} (hv : ‖v‖ < 1) :
    JetBound (ScalarLine.dirs 1) (fun w => area (pos x w)) v 1 := by
  have j := (jet_hor_pos x hv).mono hx.horiz_le
  unfold area
  simp only [div_eq_mul_inv]
  exact ((((j.apply 0).pow 2).add ((j.apply 1).pow 2)).mul (.const _)).mono (by trop)

lemma axial_guide_jet {x b} (k : ‖K x‖ = ‖x 2 - guideZ b‖) {v} (hv : ‖v‖ < 1) :
    JetBound (ScalarLine.dirs 1) (fun w => pos x w 2 - guideZ b) v ‖K x‖ := by
  simpa only [sub_add_sub_cancel] using ((jet_ax_pos x hv).add (.const (x 2 - guideZ b))).mono
    (max_le le_rfl k.ge)

lemma test_x_val (x : AsymptoticVector3) : dArea x (mk3 (hor x) 0) = L x ^ 2 := by
  rw [L_sq]
  change x 0 * x 0 + x 1 * x 1 = _
  ring

lemma test_z_val (x : AsymptoticVector3) (u) : dArea x (mk3 0 u) = 0 := by
  change x 0 * 0 + x 1 * 0 = 0
  ring

private lemma match_germ {y v : AsymptoticVector3} {f g : AsymptoticVector3 → 𝓡} {df dg}
    (a : HasRegularDerivAlongAt y v f df)
      (b : HasRegularDerivAlongAt y v g dg) (e : f =ᶠ[𝓝 y] g) : df = dg := by
  rw [← a.eqn, ← b.eqn, dirDerivWithin_univ, dirDerivWithin_univ, e.fderiv_eq]

variable [Params]

/-- Location at a horizontal stage `E`, given initial position. -/
def stop (T : Turn) (E) := T.fw false 1 E

namespace Good

variable [FarApart] {T : Turn} (h : T.Good)
include h

lemma stop_one (x) : T.stop 1 x = x := h.fw_self le_rfl false x

section

omit [Params] [FarApart]

lemma side_h {b z} (l : gap b z ≤ T.h) : side b z :=
  l.trans (h.h_le.trans (by norm_num [topZ]))

lemma loss {a b : 𝓡} (l : ‖a - b‖ < 1) : |a| ≤ |b| + T.w / 2 := by
  refine sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans ?_)
  ctrop (mode := fine) [l, h.w_norm, h.w_pos]

lemma halo {a b} (l : ‖b - a‖ < 1) (c) : |a - c| ≤ |b - c| + T.w / 2 :=
  h.loss (by rwa [sub_sub_sub_cancel_right, norm_sub_rev])

end

variable {E F : 𝓡} (he : 1 ≤ E) (hf : E ≤ F)
include he
variable {x : AsymptoticVector3} {da dz : 𝓡} (m : T.Bend (area x) (x 2) da dz)

/-! ## Commit the trajectory -/

section
include m

section
variable (st : T.straight x)
include st

include hf

lemma idle {y} (l : ‖y - x‖ < 1) : T.fw false E F y = y := by
  apply (h.revolve he hf false 1).idle
  apply h.roll_h_out he hf
  by_cases strip : ∃ i, |area x - T.center i| ≤ T.w
  · obtain ⟨i, hi⟩ := strip
    right
    intro b
    have hg : T.h < gap b (x 2) := not_le.mp fun h => st b i ⟨hi, h⟩
    have c := m.clear b i hi
    rw [abs_of_pos (sub_pos.mpr hg)] at c
    have lz : ‖y 2 - x 2‖ < 1 := (norm_le_pi_norm (y - x) 2).trans_lt l
    have a := h.halo lz (guideZ b)
    rw [abs_gap_pos m.inside] at a
    linarith only [a, c]
  · push Not at strip
    left
    intro i
    linarith only [h.halo (area_close (h.entry_seat m).toSpot.norm_le l) (T.center i),
      strip i]

lemma idle_back {y} (l : ‖y - x‖ < 1) :
    T.bw false E F y = y := by
  simpa only [h.idle he hf m st l] using h.bw_fw he hf false y

omit hf

lemma stop_idle : T.stop E x = x := h.idle le_rfl he m st (by simp)

end

section
variable {b i} (p : T.panel b i (area x) (x 2))
include p

lemma stop_panel :
    area (T.stop E x) = T.H.p.φ E (area x) ∧
    gap b (T.stop E x 2) = T.H.p.rate 1 E (area (T.stop E x)) * gap b (x 2) := by
  have e := h.fw_band le_rfl he (x := x) (a := T.H.p.φ E (area x))
    (by rw [h.horiz.duet.back_φ he, h.horiz.duet.φ_one])
    ((abs_gap_pos m.inside b).trans_le p.2)
  have a := congrArg Prod.fst e
  have z := congrArg Prod.snd e
  change area (T.stop E x) = T.H.p.φ E _ at a
  change T.stop E x 2 = guideZ b + _ at z
  refine ⟨a, ?_⟩
  rw [a, z, gap_eq, add_sub_cancel_left, gap_eq (z := x 2), mul_left_comm]

lemma stop_clear : gap b (T.stop E x 2) ≤ T.h - T.w / 2 := by
  have c := m.clear b i p.1
  rw [abs_of_nonpos (sub_nonpos.mpr p.2)] at c
  rw [(h.stop_panel he m p).2]
  have r := h.horiz.duet.rate_le le_rfl he (area (T.stop E x))
  refine (mul_le_mul_of_nonneg_right r (gap_pos m.inside b).le).trans ?_
  change (1 + T.w / 2 / 2) * _ ≤ _
  have l := p.2.trans h.h_le
  linarith only [c, h.w_pos, mul_le_mul_of_nonneg_left l h.w_pos.le]

lemma stop_depth : 0 < gap b (T.stop E x 2) := by
  rw [(h.stop_panel he m p).2]
  exact mul_pos ((rate_rel h.horiz.duet le_rfl he).pos _) (gap_pos m.inside b)

lemma stop_gap_le : gap b (T.stop E x 2) ≤ T.h :=
  (h.stop_clear he m p).trans (by linarith only [h.w_pos])

lemma stop_inside : |T.stop E x 2| < topZ :=
  inside_of_side (h.side_h (h.stop_gap_le he m p)) (h.stop_depth he m p)

lemma stop_K :
    ‖K (T.stop E x)‖ = ‖T.stop E x 2 - guideZ b‖ :=
  side_dist (h.side_h (h.stop_gap_le he m p)) (inside_n (h.stop_inside he m p))

lemma stop_Krate :
    ‖K (T.stop E x)‖ = ‖T.H.p.rate 1 E (area (T.stop E x))‖ := by
  rw [h.stop_K he m p, ← norm_gap, (h.stop_panel he m p).2, norm_mul, m.norm_gap, mul_one]

lemma stop_band : |T.stop E x 2 - guideZ b| ≤ T.h :=
  (abs_gap_pos (h.stop_inside he m p) b).trans_le (h.stop_gap_le he m p)

end

include hf

lemma stop_fw : T.fw false E F (T.stop E x) = T.stop F x := by
  rcases T.either x with st | ⟨b, i, p⟩
  · rw [h.stop_idle he m st, h.stop_idle (he.trans hf) m st]
    exact h.idle he hf m st (by simp)
  exact (h.band_trans le_rfl he hf ((abs_gap_pos m.inside b).trans_le p.2)
    (h.stop_band he m p)).symm

lemma stop_bw : T.bw false E F (T.stop F x) = T.stop E x := by
  rw [← h.stop_fw he hf m, h.bw_fw he hf]

omit hf

lemma stop_seat (hm : E ≤ maxExp) : T.Seat (T.stop E x) := by
  rcases T.either x with st | ⟨b, i, p⟩
  · rw [h.stop_idle he m st]
    exact h.entry_seat m
  have a : |area (T.stop E x) - area x| ≤ 2 * (T.w / 2) := by
    rw [(h.stop_panel he m p).1]
    exact h.horiz.duet.shift he _
  apply h.seat_of_bounds _ _ _ (h.stop_inside he m p)
  · rw [h.stop_Krate he m p]
    exact (show de (-120) ≤ ‖1 / E‖ by ctrop (mode := fine) [he, hm]).trans
      (h.horiz.duet.rate_lo le_rfl he _)
  · have w : T.w ≤ T.R⁻¹ / 2 := by ctrop [h.rp, h.w_arch, h.limited]
    linarith only [w, (abs_le.mp a).1, m.lower]
  · linarith only [(abs_le.mp a).2, m.upper, h.one_le, h.w_small]

lemma stop_short (l : ‖K (T.stop E x)‖ < 1) : ∃ b i, T.panel b i (area x) (x 2) :=
  (T.either x).resolve_left fun st => by
    rw [h.stop_idle he m st, m.norm_K] at l
    exact lt_irrefl _ l

/-- If the axial length is short, it's short at both points;
this forces panels and we use relative rate stability. -/
lemma stop_neighbors (hm : E ≤ maxExp) {y : AsymptoticVector3} {da' dz'}
    (n : T.Bend (area y) (y 2) da' dz') :
    Neighbors (T.stop E x) (T.stop E y) False False := by
  let u := T.stop E x
  let v := T.stop E y
  have s : T.Seat u := h.stop_seat he m hm
  have t : T.Seat v := h.stop_seat he n hm
  intro l
  change ‖v - u‖ < _ at l
  replace l : ‖v - u‖ < 1 := l.trans_eq s.long
  refine ⟨t.unit.trans s.unit.symm, ?_, Iff.rfl⟩
  have a : ‖K v - K u‖ < 1 :=
    (norm_K_sub t.two_le s.two_le).trans_lt
      ((norm_le_pi_norm (v - u) 2).trans_lt l)
  change ‖K v‖ = ‖K u‖
  rcases s.vert_le.eq_or_lt with e | k
  · trop [a, e]
  have k' : ‖K v‖ < 1 := by trop [a, k]
  obtain ⟨_, _, p⟩ := h.stop_short he m k
  obtain ⟨_, _, q⟩ := h.stop_short he n k'
  unfold u v
  rw [h.stop_Krate he m p, h.stop_Krate he n q]
  exact (rate_rel h.horiz.duet le_rfl he).stable (area_close s.toSpot.norm_le l)

end

/-!
## Returning between horizontal stages

At a panel we do not need cheap forward map estimates. From a
later stage to an earlier one, the rate costs its full (possibly
small) size in jets. Thus we can divide vertical gaps by the rate,
and in box units this is precisely a cheap operation. We also check
the formulas actually hold throughout the cells, using clearance.
-/

section
include hf

lemma rel_gain : Relative (T.gain E F) :=
  (rate_rel h.horiz.duet he hf).inv

include m

section
variable {b i} (p : T.panel b i (area x) (x 2))
include p

lemma axial_gain :
    T.gain E F (area (T.stop F x)) * (T.stop F x 2 - guideZ b) =
      T.stop E x 2 - guideZ b := by
  have k := (h.band_transport he hf (h.stop_band he m p)).2
  rw [h.stop_fw he hf m] at k
  rw [k, gain, inv_mul_cancel_left₀
    ((rate_rel h.horiz.duet he hf).pos _).ne']

lemma stop_gain :
    ‖T.gain E F (area (T.stop F x))‖ * ‖K (T.stop F x)‖ = ‖K (T.stop E x)‖ := by
  simp only [h.stop_K he m p, h.stop_K (he.trans hf) m p]
  rw [← norm_mul, h.axial_gain he hf m p]

variable (hm : F ≤ maxExp)
include hm

/-- Back map agrees with core formula throughout the cell.
Indeed in that formula the predicted axial gap varies relatively
little, so we're still in-band. -/
lemma core_cell {y} (l : y ∈ cell (T.stop F x)) :
    T.bw false E F y = T.coreH E F b y := by
  let u := T.stop E x
  let v := T.stop F x
  let g := T.gain E F
  have k := he.trans hf
  have s : Spot v := (h.stop_seat k m hm).toSpot
  have t : Spot u := (h.stop_seat he m (hf.trans hm)).toSpot
  have cz : ‖(y 2 - guideZ b) - (v 2 - guideZ b)‖ < ‖v 2 - guideZ b‖ := by
    have d : ‖K v‖ = ‖v 2 - guideZ b‖ := h.stop_K k m p
    rw [sub_sub_sub_cancel_right, ← d]
    exact (s.coord_lt.mp l).2
  have cx : ‖g (area y) * (y 2 - guideZ b) - (u 2 - guideZ b)‖ < ‖u 2 - guideZ b‖ :=
    (h.rel_gain he hf).close_smul (area_close s.norm_le (s.dist_one l))
      (h.axial_gain he hf m p) cz
  have z : |u 2 - guideZ b| ≤ T.h - T.w / 2 :=
    (abs_gap_pos ((K_pos_iff u).mp t.vert) b).trans_le (h.stop_clear he m p)
  apply h.bw_band he hf
  refine (h.loss (cx.trans_le ?_)).trans (by linarith only [z])
  exact (h.stop_K he m p).symm.trans_le t.vert_le

lemma core_germ :
    T.bw false E F =ᶠ[𝓝 (T.stop F x)] T.coreH E F b :=
  Eventually.mono ((isOpen_cell _).mem_nhds (mem_cell_self _)) (fun _ => h.core_cell he hf m p hm)

lemma panel_return : Returns (T.stop E x) (T.stop F x) (T.bw false E F) := by
  let u := T.stop E x
  let v := T.stop F x
  let g := T.gain E F
  have k := he.trans hf
  have s : Spot v := (h.stop_seat k m hm).toSpot
  refine Returns.of_cell s (h.stop_bw he hf m) (h.regular_bw he hf false)
    (fun _ => h.core_cell he hf m p hm) ?_
  intro t ht
  change JetBound (ScalarLine.dirs 1) (boxMap u v _) t 1
  have near := area_close s.norm_le (s.dist_one (s.pos_mem_cell.mpr ht))
  have a := (area_pos_jet s ht).map
  apply coord_jet
  · simp only [coreH, hor_mk3]
    have l : ‖L u‖ = 1 := (h.stop_seat he m (hf.trans hm)).unit
    exact (((h.jet_band he hf _).comp a).smul (jet_hor_pos v ht)).mono
      (by rw [l, one_mul]; exact s.horiz_le)
  · change JetBound (ScalarLine.dirs 1) (fun w =>
      (guideZ b + g (area (pos v w)) * (pos v w 2 - guideZ b)) - u 2) t ‖K u‖
    simp only [add_sub_right_comm (guideZ b) _ (u 2)]
    have c : ‖K u‖ = ‖u 2 - guideZ b‖ := h.stop_K he m p
    have G : Relative g := h.rel_gain he hf
    refine ((JetBound.const _).add (((G.jet _).comp a).mul
      (axial_guide_jet (x := v) (h.stop_K k m p) ht))).mono (max_le ?_ ?_)
    · rw [c, norm_sub_rev]
    · rw [G.stable near]
      exact (h.stop_gain he hf m p).le

end

/-- All horizontal backward transitions are cheap in box units on this trajectory. -/
lemma stop_return (hm : F ≤ maxExp) :
    Returns (T.stop E x) (T.stop F x) (T.bw false E F) := by
  rcases T.either x with st | ⟨b, i, p⟩
  · rw [h.stop_idle he m st, h.stop_idle (he.trans hf) m st]
    have s := (h.entry_seat m).toSpot
    exact Returns.of_cell s (h.idle_back he hf m st (by simp)) (h.regular_bw he hf false)
      (fun _ l => h.idle_back he hf m st (s.dist_one l))
      (fun _ => (Returns.self s).jet)
  exact h.panel_return he hf m p hm

end

/-!
## The horizontal probe

The panel input tangent runs across the turns, so a vertical
determinant test succeeds both before and throughout the stretch.
For hand-off into the vertical stretch, we need in addition a
horizontal component of the normal. Here we use the quantitative
`transverse` dichotomy. If the component is weak we are guaranteed the
final location will be very close to the corresponding guide (black
at hand-off).
-/

lemma rate_start (a) : T.H.p.rate 1 E (T.H.p.φ E a) = (T.H.p.ρ E a)⁻¹ :=
  (h.horiz.duet.rate_φ he _ _).trans (by rw [h.horiz.duet.ρ_one, one_div])

lemma deriv_gain (a) :
    deriv (T.gain 1 E) (T.H.p.φ E a) * T.H.p.ρ E a = deriv (T.H.p.ρ E) a := by
  have e : (fun x => T.gain 1 E (T.H.p.φ E x)) = T.H.p.ρ E := by
    funext x; rw [gain, h.rate_start he, inv_inv]
  conv => rhs; rw [← e]
  exact (((ScalarLine.mk_line (h.rel_gain le_rfl he).reg).hd _).comp a
    ((h.horiz.duet.road he).hd _)).deriv.symm

omit he [FarApart] in
lemma panel_chart {a i} (l : |a - T.center i| ≤ T.w) : T.H.p.uses i a := by
  apply Duet.Good.chart_of l
  change T.w / 2 + T.w < |T.center true - T.center false|
  ctrop [h.w_arch, h.sep]

lemma dry_deriv {a i} (l : |a - T.center i| ≤ T.w) :
    deriv (T.H.p.ρ E) a = deriv (T.H.p.r.d E) (a - T.center i) := by
  have d := (ScalarLine.mk_line (h.horiz.duet.toGood.line he).regular_d).hd
  have e : T.H.p.ρ E =ᶠ[𝓝 a] (fun x => T.H.p.r.d E (x - T.center i)) :=
    (Duet.Good.uses_open (h.panel_chart l)).mono fun _ s => h.horiz.duet.ρ_eq E s
  rw [e.deriv_eq]
  simpa only [mul_one, Function.comp_def] using
    ((d _).comp a ((hasDerivAt_id' a).sub_const (T.center i))).deriv

include m

lemma signal_idle (st : T.straight x) : LoudX x da dz (T.bw false 1 E) (T.stop E x) := by
  rw [h.stop_idle he m st]
  unfold LoudX arm
  have e : T.bw false 1 E =ᶠ[𝓝 x] id := by
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    exact h.idle_back le_rfl he m st (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  rw [Loud, dirDerivWithin_univ, e.fderiv_eq, fderiv_id,
    ContinuousLinearMap.id_apply, ping, test_x_val]
  change 1 ≤ ‖da * 0 - _‖
  trop [(h.entry_seat m).unit, m.straight st]

section

variable {b i} (p : T.panel b i (area x) (x 2)) (hm : E ≤ maxExp)
include p hm

/-- Explicit form of the determinant signal. -/
lemma signal (v) :
    let y := T.stop E x
    ping x da dz (dirDerivWithin univ v (T.bw false 1 E) y) =
      da * (dArea y v * deriv (T.gain 1 E) (area y) * (y 2 - guideZ b) +
        T.gain 1 E (area y) * v 2) -
        dz * (dArea y v * T.H.p.rate 1 E (area y)) := by
  intro y
  have e : T.bw false 1 E y = x := h.bw_fw le_rfl he _ _
  have j := ((h.regular_bw le_rfl he false).regAt (x := y) univ_mem).cdat v
  have germ : T.bw false 1 E =ᶠ[𝓝 y] T.coreH 1 E b := h.core_germ le_rfl he m p hm
  have a : HasRegularDerivAlongAt y v area (dArea y v) :=
    Asymptotic.CDAt.area HasRegularDerivAlongAt.id
  have d := h.horiz.duet.back_road le_rfl he
  have g := ScalarLine.mk_line (h.rel_gain le_rfl he).reg
  have za := match_germ (Asymptotic.CDAt.area j) ((Asymptotic.ScalarLine.Line.cdat d.toLine).comp a)
    (germ.mono fun y ey => (congrArg area ey).trans (h.core_area le_rfl he b y))
  have zz := match_germ (j.apply 2)
    ((HasRegularDerivAlongAt.const (guideZ b)).add (((Asymptotic.ScalarLine.Line.cdat g).comp a).mul
      ((HasRegularDerivAlongAt.id.apply 2).sub (.const (guideZ b)))))
    (germ.mono fun _ ey => congrFun ey 2)
  rw [e] at za
  rw [ping, za, zz]
  simp

lemma signal_z : LoudZ x da dz (T.bw false 1 E) (T.stop E x) := by
  unfold LoudZ
  have u := h.stop_gain le_rfl he m p
  rw [h.stop_one, m.norm_K] at u
  simp only [Loud, h.signal he m p hm, test_z_val, zero_mul, zero_add, mul_zero, sub_zero,
    mk3_two, norm_mul, m.radial b i p, one_mul]
  exact u.ge

/-- For the radial test: rewrite to expose log-gap slope, i.e.,
`(s*d-d')/d²`. Here `s` is the input log-gap slope w.r.t. area. -/
private lemma horizontal_signal (s : 𝓡)
    (e : dz = s * da * (x 2 - guideZ b)) :
    let a := area x
    let d := T.H.p.ρ E
    let y := T.stop E x
    ping x da dz (dirDerivWithin univ (mk3 (hor y) 0) (T.bw false 1 E) y) =
      da * L y ^ 2 * (x 2 - guideZ b) * (-(s * d a - deriv d a) / d a ^ 2) := by
  intro a d y
  have M : area y = T.H.p.φ E a := (h.stop_panel he m p).1
  have Y : y 2 - guideZ b =
      T.H.p.rate 1 E (area y) * (x 2 - guideZ b) := by
    exact (h.band_transport le_rfl he ((abs_gap_pos m.inside b).trans_le p.2)).2
  have dg : deriv (T.gain 1 E) (T.H.p.φ E a) * d a = deriv d a := h.deriv_gain he _
  have dn : d a ≠ 0 := ((h.horiz.duet.road he).pos a).ne'
  rw [h.signal he m p hm, ← show y = T.stop E x from rfl, mk3_two, mul_zero, add_zero,
    test_x_val, Y, M, h.rate_start he, ← show d = T.H.p.ρ E from rfl, ← dg, e]
  field_simp
  ring

omit he hm [Params] [FarApart] in
private lemma logarithmic :
    ∃ s, dz = s * da * (x 2 - guideZ b) ∧ s ≼ₐ 1 ∧
      (T.cusp ≤ |area x - T.center i| → 1 ≼ₐ s ∧ 0 < (area x - T.center i) * s) := by
  have u := gap_pos m.inside b
  have nz := norm_pos_iff.mp ((m.radial b i p).symm ▸ zero_lt_one)
  have ax := (p.2.trans h.h_le).trans (show (_ : 𝓡) ≤ 1 by norm_num)
  use inward b * (dz / da) / gap b (x 2)
  have e := abs_inward b
  refine ⟨?_, by ctrop [m.bounded b i p, m.depth b, e], ?_⟩
  · field_simp
    rw [gap_eq]
    ring
  intro l
  obtain ⟨k, w⟩ := m.turns b i p l
  constructor
  · ctrop [k, u, ax, e]
  · rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_pos w u

/-- The horizontal test works unless the stretch was at
least a quarter of `E`. -/
lemma panel_transverse (two : 2 ≤ E) :
    LoudX x da dz (T.bw false 1 E) (T.stop E x) ∨
    E / 4 ≤ T.H.p.ρ E (area x) := by
  obtain ⟨s, e, hs, out⟩ := logarithmic h m p
  have r := h.horiz.duet.toGood.transverse he rfl two hs
    (fun l => out (h.cusp_small.le.trans l))
  have a : T.H.p.ρ E (area x) = T.H.p.r.d E (area x - T.center i) :=
    h.horiz.duet.ρ_eq E (h.panel_chart p.1)
  rw [← a, ← h.dry_deriv he p.1] at r
  refine r.imp_left (fun sig => ?_)
  unfold LoudX arm
  rw [Loud, h.horizontal_signal he m p hm s e]
  have n : ‖x 2 - guideZ b‖ = 1 := (norm_gap ..).symm.trans (m.norm_gap b)
  ctrop (mode := fine) [n, sig, (h.horiz.duet.road he).pos (area x), m.radial b i p,
    (h.stop_seat he m hm).unit]

end

lemma stop_probe (hm : E ≤ maxExp) :
    Probe x da dz (T.bw false 1 E) (T.stop E x) := by
  rcases T.either x with st | ⟨b, i, p⟩
  · refine (h.signal_idle he m st).probe ?_
    rw [h.stop_idle he m st, (h.entry_seat m).unit, m.norm_K]
  · have s := h.stop_seat he m hm
    exact (h.signal_z he m p hm).probe (s.vert_le.trans_eq s.unit.symm)

lemma stop_loudZ (hm : E ≤ maxExp) (l : ‖K (T.stop E x)‖ < 1) :
    LoudZ x da dz (T.bw false 1 E) (T.stop E x) := by
  obtain ⟨_, _, p⟩ := h.stop_short he m l
  exact h.signal_z he m p hm

omit he in
lemma final_loudX (l : ¬T.black (T.stop maxExp x 2)) :
    LoudX x da dz (T.bw false 1 maxExp) (T.stop maxExp x) := by
  rcases T.either x with st | ⟨b, i, p⟩
  · exact h.signal_idle maxExp_big m st
  · have two : 2 ≤ maxExp := by ctrop (mode := fine) [maxExp_large, maxExp_pos]
    refine (h.panel_transverse maxExp_big m p le_rfl two).resolve_right (fun a => ?_)
    apply l
    apply h.black_of_gap (b := b)
    obtain ⟨d, g⟩ := h.stop_panel maxExp_big m p
    rw [abs_of_pos (h.stop_depth maxExp_big m p), g, d, h.rate_start maxExp_big, inv_mul_eq_div]
    apply (div_le_div_iff₀ ((h.horiz.duet.road maxExp_big).pos _) maxExp_pos).mpr
    linarith only [a, mul_le_mul_of_nonneg_right (p.2.trans h.h_le) maxExp_pos.le, maxExp_pos]

end Good
end HarmonicTransfer.Tip.Turn

end

end OAI.MathematicalPhysics.NavierStokes
