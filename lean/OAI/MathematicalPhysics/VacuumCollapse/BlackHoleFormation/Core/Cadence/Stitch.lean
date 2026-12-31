module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence.Desk
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreCadenceDrift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools

/-!
Uniform estimates on all three inputs to the E solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix
sb_fix_matrix

open SmoothBranching SmoothBranching.Extensions
open _root_.Set _root_.Filter SmoothBranching.Merger SmoothBranching.BaseStation SmoothBranching.PDE
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open SmoothBranching.Merger.Splice
open scoped SmoothBranching.Assembly.Target
local notation "X" => V 4

/-!
# Building the E prototype

We reuse `Merger.proto`. Away from the buffer of I–E overlap this starts
from a smooth background. Here we can use repeated periods from the station,
simply mollified depending on launch number (there is no moving calendar).
On the buffer we insert the I field via the coordinate switch, renormalized.

Two estimates on these fields are needed:

* The prototype tracks the station through the reserve order.
* For each fixed late launch, the fields have bounded jets through
  a possibly much higher order.

We handle both by the same window composition argument, with the
exponent as a parameter. Essential points:

* On the overlap the switched I field (including the effect of drift)
  and the background both track the same base field.
* Drift enters the window through increments.
* In controlling the cosmological potential, for nonpositive shifts,
  the squared length at the step anchoring the window is contracting.
* The taper disables splice and potential on positive shifts.
-/

open SmoothBranching.World SmoothBranching.Gate SmoothBranching.Gate.Auxiliary ExpansionAux

section

open SmoothBranching.Merger.Mollify

variable [Target] [BaseStation]

public class Stock [ShelfBg] : Prop where
  time (n : ℕ) : Function.Periodic (ShelfBg.bg n) (tx P 0)
  tends (p : X) : TendsCAt (reserve Target.r) atTop ShelfBg.bg e p

variable [BiGauge] [ECore] [EBase]

@[instance_reducible] public def shelf : ShelfBg where
  bg n := avg e (1/(n+1))
  smooth _ := cd EBase.cd.continuous (by positivity)
  per _ := PerOn.mk (fun x _ m => periodic (space_period EBase.per m) _ x)

attribute [local instance] shelf
public theorem stock [BaseOK] : @Stock _ _ shelf where
  time _ := periodic BaseOK.period_e _
  tends p := by
    have h := joint (l := (atTop : Filter ℕ)) (fun _ => EBase.cd.contDiffAt.tendsCAt)
      (fun _ => EBase.cd.continuous) p
    have c := tendsCAt_const (x := p) (n := (reserve Target.r : ℕ∞ω))
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ((c.prodMk tendsCAt_id).andThen h).congr (.of_forall fun _ => rfl)
      (.of_forall fun _ => avg_zero ..)

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Cadence.shelf BlackHoleFormation.Core.Cadence.stock

end

section
variable [Run] [IField] [BaseStation] [Trajectory]

public lemma gentle : ∀ᶠ n in atTop, Gentle (IField.c n) := by
  filter_upwards [Trajectory.drift, Trajectory.near_d _ (half_pos zero_lt_one)]
    with n hd h
  refine ⟨hd.1, hd.2, fun x y => ?_⟩
  have small (x) : ‖deriv (IField.c n) x‖ ≤ 1/2 := by
    have := (h x trivial).2
    rw [sub_zero] at this
    exact (norm_le_jnorm ..).trans this
  rw [div_eq_inv_mul, ← one_div]
  exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun _ _ => hd.2.differentiable (by simp) _) (fun _ _ => small _)
    (mem_univ y) (mem_univ x)

variable [ShelfBg] [IZone]

@[expose] public def row (n : ℕ) : Row := feed (request n)

public lemma regular :
    ∀ᶠ n in atTop, ContDiff ℝ ∞ (row n).σ ∧ ContDiff ℝ ∞ (row n).lam := by
  filter_upwards [Trajectory.drift] with n hn
  have t := (contDiff_apply ℝ ℝ (0 : Fin 4) (n := ∞)).neg
  have cd : ContDiff ℝ ∞ (row n).σ :=
    contDiff_const.mul (t.neg.add (hn.2.comp t))
  exact ⟨cd, (contDiff_const.mul ((cd_taper _).comp (contDiff_apply ..))).mul cd.exp⟩

omit [Trajectory] in
public lemma spatial (n) :
    PerOn univ (row n).σ ∧ PerOn univ (row n).dσ ∧ PerOn univ (row n).lam := by
  have h : PerOn univ (row n).σ := PerOn.mk fun x _ m => by
    simp only [row, feed, time_add_latt4]
  refine ⟨h, (h.fderiv isOpen_univ).comp gradRead, PerOn.mk fun x _ m => ?_⟩
  simp only [Row.lam, row, feed, time_add_latt4]

end

/-! ## Taper on translated windows -/

variable [BaseStation] [IZone]

private def Span (x : X) : Prop := x 0 ∈ Icc (hem-P) hem

private lemma span {x : X} (hx : x ∈ frame (hem-P)) : Span x :=
  ⟨hx.1.1, (hx.1.2.trans_eq (sub_add_cancel ..))⟩

private def tape (j : Slot) (x : X) := taper hem (wake j.2 x 0)

section

variable [BaseOK]

private lemma off {x : X} (hx : Span x) :
    ∀ᶠ y in 𝓝 x, ∀ j : Slot, 0 < j.2 → tape j y = 0 := by
  have hw : hem/2-P < x 0 := lt_of_lt_of_le (by linarith only [hem_pos]) hx.1
  filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds hw)]
    with y hy j hj
  have pos : (1 : ℝ) ≤ j.2 := by exact_mod_cast (show 1 ≤ j.2 from hj)
  rw [tape, time_wake, taper_zero hem_pos (by
    linarith only [mul_le_mul_of_nonneg_right pos BaseOK.P_pos.le, hy])]

private lemma tape_limit (k : ℕ) (u : Ultrafilter Slot) :
    ∃ t, ∀ x, Span x → TendsCAt k u tape t x := by
  rcases u.eventually_or.mp (.of_forall fun j => lt_or_ge 0 j.2) with h|h
  · refine ⟨_, fun x hx => (tendsCAt_fixed (c := (0:ℝ))).congr ?_ (.refl ..)⟩
    filter_upwards [tendsto_snd.eventually (off hx), tendsto_fst.eventually h] with ⟨j, y⟩ hy hj
    exact (hy j hj).symm
  rcases u.eventually_or.mp (h.mono fun _ => lt_or_eq_of_le) with g|g
  · refine ⟨_, fun x hx => (tendsCAt_fixed (c := (1:ℝ))).congr ?_ (.refl ..)⟩
    have hw : ∀ᶠ y : X in 𝓝 x, y 0 < P :=
      (continuous_apply 0).continuousAt.eventually (gt_mem_nhds (hx.2.trans_lt hem_short))
    filter_upwards [tendsto_snd.eventually hw, tendsto_fst.eventually g] with ⟨j, y⟩ hy hj
    have neg : (j.2 : ℝ) ≤ -1 := by exact_mod_cast (show j.2 ≤ -1 by dsimp at hj; omega)
    rw [tape, time_wake, taper_one hem_pos (by
      linarith only [mul_le_mul_of_nonneg_right neg BaseOK.P_pos.le, hy, hem_pos])]
  · have cd : ContDiff ℝ k (fun x : X => taper hem (x 0)) :=
      ((cd_taper _).of_le (finite _)).comp (contDiff_apply ..)
    refine ⟨_, fun x _ => cd.contDiffAt.tendsCAt.congr ?_ (.refl ..)⟩
    filter_upwards [tendsto_fst.eventually g] with ⟨j, y⟩ hj
    rw [tape, time_wake, hj, Int.cast_zero, zero_mul, zero_add]

end

/-! ## Window convergence -/

local notation "M" => Mat 4 4

private structure Sample where
  bg : X → M
  i : X → M
  c : ℝ → ℝ
  tape : X → ℝ
  lam : ℝ

private def strip (b p : X → M) (x : X) := sash (clock x) • (p x - b x)

private def Sample.proto (s : Sample) (x : X) :=
  let y := Cyl.picker x
  symmMat (s.bg x + s.tape y • strip s.bg (cross s.i s.c) y)

private def Sample.rise (s : Sample) (x : X) := 2 * (x 0 + s.c (-(x 0)))

private def Sample.potential (s : Sample) (x : X) := s.tape x * (s.lam * Real.exp (s.rise x))

variable [Run] [IField] [ShelfBg]

private def bg (j : Slot) (x : X) := ShelfBg.bg j.1 (wake j.2 x)

/-- Truncate to work on positive cycles too. Unchanged on nonpositive. -/
private def coeff (j : Slot) :=
  Run.lambda j.1 * Real.exp (min (dbl (IField.c j.1) (j.2*P)) 0)

omit [IZone] [ShelfBg] in
private lemma coeff_bound (j : Slot) : ‖coeff j‖ ≤ ‖Run.lambda j.1‖ := by
  rw [coeff, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (min_le_right ..))

omit [IZone] [IField] in
private lemma bg_eq [Stock] : bg = fun j => ShelfBg.bg j.1 := by
  funext j x
  rw [bg, wake, add_comm, period_z (Stock.time _) _ _]

private structure Sees (k : ℕ) (u : Ultrafilter Slot) (s : Sample) : Prop where
  fresh : ∀ᶠ j in u.toFilter, Fresh (request j.1)
  gentle : ∀ᶠ j in u.toFilter, Gentle (IField.c j.1)
  tape_limit (x : X) : Span x → TendsCAt k u tape s.tape x
  bg_limit (x : X) : TendsCAt k u bg s.bg x
  field (x : X) : x ∈ tunnel → TendsCAt k u.toFilter (fun j => copy (deepen j)) s.i x
  drift (t : ℝ) : TendsCAt k u increment s.c t
  lam : Tendsto coeff u (𝓝 s.lam)

namespace Sees

variable {k : ℕ} {u : Ultrafilter Slot} {s : Sample} (h : Sees k u s)
include h

private lemma rise_limit (p : X) :
    TendsCAt k u (rise IField.c) s.rise p := by
  have ht := (contDiff_apply ℝ ℝ (0 : Fin 4) (n := k)).contDiffAt (x := p)
  refine ((tendsCAt_fixed (c := (2:ℝ))).mul (ht.tendsCAt.add
    (ht.neg.tendsCAt.andThen (h.drift _)))).congr ?_ (.refl ..)
  filter_upwards with ⟨j, x⟩
  rw [rise, dbl, dbl, time_wake, neg_add, ← mul_sub, ← shift_stamp, stamp, neg_neg, increment]

private lemma scale {m : ℕ} (le : m < k) (p : X) :
    TendsCAt m u.toFilter (fun j x => (row j.1).dσ (shift j.2 + x)) (grad s.rise) p := by
  have le' : (m:ℕ∞ω)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt le
  refine (((h.rise_limit p).fderiv_right le').clm gradRead).congr ?_ (.refl ..)
  filter_upwards with ⟨j, y⟩
  have e : rise IField.c j = fun z =>
      (row j.1).σ (shift j.2 + z) - dbl (IField.c j.1) (j.2 * P) := rfl
  rw [e, fderiv_sub_const, fderiv_comp_add_left]
  rfl

variable [BaseOK]

private lemma lambda {p : X} (hp : Span p) :
    TendsCAt k u.toFilter (fun j x => (row j.1).lam (shift j.2 + x)) s.potential p := by
  have a := (h.rise_limit p).post (g := Real.exp) (by fun_prop)
  refine ((h.tape_limit p hp).mul ((tendsCAt_const h.lam).mul a)).congr ?_ (.refl ..)
  filter_upwards [tendsto_fst.eventually h.gentle, tendsto_snd.eventually (off hp)]
    with ⟨j, x⟩ hg hx
  change tape j x * (coeff j * _) =
    Run.lambda j.1 * tape j x * Real.exp (dbl (IField.c j.1) (wake j.2 x 0))
  rcases lt_or_ge 0 j.2 with hj|hj
  · rw [hx _ hj, mul_zero, zero_mul, zero_mul]
  · have neg : (j.2 : ℝ) * P ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hj) BaseOK.P_pos.le
    rw [coeff, min_eq_left ((hg.upper neg).trans neg), mul_assoc,
      ← Real.exp_add, rise, add_sub_cancel, ← mul_assoc, mul_comm (tape ..)]

variable [IRule]

private lemma strip_limit {p : X} (hp : Span p) :
    TendsCAt k u.toFilter (fun j => strip (bg j) (pretend j))
      (strip s.bg (cross s.i s.c)) p := by
  by_cases hx : clock p ∈ Icc (-hem) 2
  · obtain ⟨ht, -, hu⟩ := buffer_ok hp.2 hx
    have ht' : switch p ∈ tunnel :=
      ⟨by rwa [IRule.eq], by simpa only [zone, mem_ofPred, sp_switch]⟩
    have le := finite k
    have a := (contDiff_switch.of_le le).contDiffAt.tendsCAt.andThen (h.field _ ht')
    have b := (cd_τ.of_le le).contDiffAt.tendsCAt.andThen (h.drift (τ p))
    have c := (cd_t'.of_le le).contDiffAt.tendsCAt.andThen (h.drift (t' p))
    have f := (tendsCAt_id.prodMk (a.prodMk (b.prodMk c))).post
      (cd_transfer.of_le le).contDiffAt
    have g := ((cd_sash.comp cd_clock).of_le le).contDiffAt (x := p)
    exact g.tendsCAt.smul (f.sub (h.bg_limit p))
  · refine (tendsCAt_fixed (c := (0:M))).congr ?_ ?_
    · filter_upwards [tendsto_snd.eventually (sash_off hx)] with ⟨j, x⟩ hx
      rw [strip, hx, zero_smul]
    · filter_upwards [sash_off hx] with x hx
      rw [strip, hx, zero_smul]

private lemma prototype {p : X} (hp : Span p) :
    TendsCAt k u.toFilter (fun j x => proto (request j.1) (shift j.2 + x)) s.proto p := by
  have hx : Span (Cyl.picker p) := by rwa [Span, Cyl.time_picker]
  have a := (Cyl.contDiff_picker.of_le (finite k)).contDiffAt.tendsCAt.andThen
    ((h.tape_limit _ hx).smul (h.strip_limit hx))
  refine (((h.bg_limit p).add a).clm symmMat).congr ?_ (.refl ..)
  have near := Cyl.contDiff_picker.continuous.continuousAt.eventually (off hx)
  filter_upwards [tendsto_fst.eventually h.fresh, tendsto_snd.eventually near]
    with ⟨j, x⟩ hj hx
  have eq : Cyl.picker (shift j.2 + x) = wake j.2 (Cyl.picker x) := by
    rw [add_comm, shift, Cyl.picker_add_tx, wake, add_comm]
  rw [proto_eq hj, eq, trim, clock, sp_wake, mul_smul, strip]
  rcases lt_or_ge 0 j.2 with h|h
  · unfold tape at hx ⊢
    rw [hx _ h, zero_smul, zero_smul]
    rfl
  · rw [pretend_eq h]; rfl

end Sees

/-! ## Tracking -/

private def station (t : X → ℝ) : Sample := ⟨e, i, 0, t, 0⟩

section

variable [BaseOK] [IRule] [UniformBase] [Trajectory] [Stock] [IShallow]

private lemma low (u : Ultrafilter Slot) (hu : u.toFilter ≤ shallow) :
    ∃ t, Sees (reserve Run.r) u (station t) := by
  have hn : Tendsto Prod.fst u.toFilter atTop := tendsto_shallower_fst.mono_left hu
  obtain ⟨t, ht⟩ := tape_limit (reserve Run.r) u
  refine ⟨t, hn.eventually fresh_requests, hn.eventually gentle, ht, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [bg_eq]
    exact (Stock.tends p).reindex hn
  · exact fun p hp => Trajectory.slide_i hn
      (.of_forall fun _ => mul_nonneg (Nat.cast_nonneg _) BaseOK.P_pos.le)
      (fun _ => period_n BaseOK.period_i _) hp
  · exact fun p => Trajectory.slide_c hn _ p
  · have h := (Trajectory.small.comp hn).norm
    rw [norm_zero] at h
    exact squeeze_zero_norm' (.of_forall coeff_bound) h

public lemma near_scale :
    Close (high Run.r + 6) univ (fun n => (row n).dσ) (grad stationScale) := by
  let L : X →L[ℝ] ℝ := (2:ℝ) • ContinuousLinearMap.proj 0
  have eq (x) : grad stationScale x = gradRead L := by
    change gradRead (fderiv ℝ L x) = _
    rw [L.fderiv]
  refine close_frame (a := 0) (fun x => (eq _).trans (eq _).symm)
    (PerOn.mk fun x _ m => (eq _).trans (eq _).symm) ?_ ?_
  · exact regular.mono fun n h => ⟨((gradRead (d := 4) (F := ℝ)).contDiff.comp
      (h.1.fderiv_right (by decide))).of_le (finite _), (spatial n).2.1⟩
  · intro x _
    refine .of_ultrafilter fun u hu => ?_
    obtain ⟨t,h⟩ := low u hu
    have e : stationScale = (station t).rise := by
      funext y
      simp [stationScale, station, Sample.rise]
    rw [e]
    exact h.scale (by unfold high order reserve; omega) _

public lemma near_lam :
    Close (reserve Run.r) univ (fun n => (row n).lam) 0 := by
  refine close_frame (a := hem-P) (fun _ => rfl) (PerOn.const _)
    (regular.mono fun n h => ⟨h.2.of_le (finite _), (spatial n).2.2⟩) ?_
  intro p hp
  refine .of_ultrafilter fun u hu => ?_
  obtain ⟨t,h⟩ := low u hu
  have e : (station t).potential = 0 := by
    funext x
    simp [Sample.potential, station]
  exact e ▸ h.lambda (span hp)

variable [BiGauge] [ECore] [Level]

public lemma near_proto [EBase] :
    Close (reserve Run.r) univ (fun n => proto (request n)) e := by
  refine close_frame (a := hem-P) BaseOK.period_e EBase.per
    (.of_forall fun n => ⟨(proto_smooth _).of_le (finite _), proto_per _⟩) ?_
  intro p hp
  refine .of_ultrafilter fun u hu => ?_
  obtain ⟨t,h⟩ := low u hu
  have sash_eq (x : X) : strip e (cross i 0) x = 0 := by
    by_cases hx : clock x ∈ Icc (-hem) 2
    · obtain ⟨-, hl, hu⟩ := buffer_ok (p := tx 0 (sp x)) hem_pos.le
        (by rw [sp_tx]; exact hx)
      rw [sp_tx] at hl hu
      rw [strip, cross_zero, Level.overlap _
          ⟨le_trans (by norm_num) hl.le, hu.le.trans (by norm_num)⟩,
        sub_self, smul_zero]
    · rw [strip, (sash_off hx).self_of_nhds, zero_smul]
  have eq : (station t).proto = e := by
    funext x
    simp [Sample.proto, station, sash_eq, symmMat_of_isSymm (EBase.sliced x).isSymm]
  exact eq ▸ h.prototype (span hp)

end

/-! ## High bounds -/

section

variable [BaseOK]

omit [Run] [IField] [ShelfBg] in
private lemma bounds_frame {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) {k : ℕ} {f : ℕ → X → F} (per : PerOn univ (f n))
    (h : ∀ u : Ultrafilter Slot, (∀ᶠ j in u.toFilter, j.1 = n) → ∀ x, Span x →
      ∃ g, TendsCAt k u.toFilter (fun j y => f j.1 (shift j.2 + y)) g x) :
    ∃ C, ∀ x, jnorm k (f n) x ≤ C := by
  suffices ∀ᶠ C : ℝ in atTop, ∀ x, jnorm k (f n) x ≤ C from this.exists
  refine ev_all_ultra fun u hu x => ?_
  choose m r y hy e using fun c => show_frame (hem-P) (x c)
  obtain ⟨p, hp, t⟩ := compact_lim (compact_frame _) (u := u) (.of_forall hy)
  let v := u.map (fun c => (n, m c))
  have he : ∀ᶠ j in v.toFilter, j.1 = n := show ∀ᶠ _ in u.toFilter, n = n from .of_forall fun _ => rfl
  obtain ⟨g,hg⟩ := h v he _ (span hp)
  have hv : Tendsto (fun c => (n, m c)) u v := le_rfl
  filter_upwards [((hg.tendsto_jnorm le_rfl).comp (hv.prodMk t)).eventually
      (ge_mem_nhds (lt_add_one _)),
    eventually_ge_atTop (jnorm k g p + 1) |>.filter_mono hu] with c ht hc
  rw [e, j_period (space_period per _), ← jnorm_comp_add_left]
  exact le_trans ht hc

omit [BaseStation] [IZone] [Run] [IField] [ShelfBg] [BaseOK] in
private lemma fixed_limit {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {s : Set E} (hs : IsOpen s) {k : ℕ} {f : ℕ → E → F}
    {n : ℕ} (hb : Bounded (k+1) s (f n)) {u : Ultrafilter Slot} (hn : ∀ᶠ j in u.toFilter, j.1 = n)
    (a : Slot → E) (ha : ∀ j, MapsTo (fun y => a j + y) s s) :
    ∃ g, ∀ x ∈ s, TendsCAt k u.toFilter (fun j y => f j.1 (a j + y)) g x := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨_, fun x hx => TendsCAt.ascoli (B := C) ?_⟩
  filter_upwards [tendsto_fst.eventually hn, tendsto_snd.eventually (hs.eventually_mem hx)]
    with ⟨j,y⟩ hj hy
  rw [hj, jnorm_comp_add_left, ← Nat.cast_add_one]
  obtain ⟨h,b⟩ := hC _ (ha j hy)
  exact ⟨h.comp _ (contDiffAt_const.add contDiffAt_id), b⟩

variable [Stock]

private lemma fixed {k : ℕ} {n : ℕ} (hi : Bounded (k+1) tunnel (IField.i n))
    (hd : Bounded (k+1) univ (deriv (IField.c n)))
    (fresh : Fresh (request n)) (hg : Gentle (IField.c n))
    (u : Ultrafilter Slot) (hn : ∀ᶠ j in u.toFilter, j.1 = n) :
    ∃ s, Sees k u s := by
  obtain ⟨t,ht⟩ := tape_limit k u
  obtain ⟨i',hi'⟩ := fixed_limit open_tunnel hi hn
    (fun j => tx ((deepen j).2 * P) 0)
    (fun _ => tunnel_maps (mul_nonneg (Nat.cast_nonneg _) BaseOK.P_pos.le))
  obtain ⟨d,hd⟩ := fixed_limit (f := fun n => deriv (IField.c n)) isOpen_univ hd hn
    (fun j => -(j.2 * P)) (fun _ _ _ => trivial)
  have ha : ∀ᶠ j in u.toFilter, coeff j ∈ Metric.closedBall 0 ‖Run.lambda n‖ :=
    hn.mono fun j h => mem_closedBall_zero_iff.mpr (by rw [← h]; exact coeff_bound j)
  obtain ⟨a,-,ha⟩ := compact_lim (isCompact_closedBall ..) ha
  have hg : ∀ᶠ j in u.toFilter, Gentle (IField.c j.1) :=
    hn.mono fun j h => by rwa [h]
  refine ⟨⟨ShelfBg.bg n, i', potential d, t, a⟩,
    hn.mono (fun j h => by rwa [h]), hg, ht, ?_, hi', ?_, ha⟩
  · intro x
    rw [bg_eq]
    refine ((ShelfBg.smooth n).of_le (finite k)).contDiffAt.tendsCAt.congr ?_ (.refl ..)
    filter_upwards [tendsto_fst.eventually hn] with ⟨j,y⟩ hj
    rw [hj]
  · exact increments' (hg.mono fun _ h =>
      ⟨(cd_d h.smooth).continuous, fun _ =>
        (h.smooth.differentiable (by simp) _).hasDerivAt⟩)
      (fun t => hd t trivial)

variable [Trajectory] [IRule] [IShallow]

attribute [local instance] worker
open scoped SmoothBranching.Assembly.Worker

public lemma high_cd [ECore] [BiGauge] [Plus] [BulkReady] [Desk] :
    ∀ᶠ n in atTop, ContDiff ℝ (Plus.j + 45 : ℕ) (EField.phys n) := by
  let k := Plus.j + 50 + 6
  have le : k + 1 + 1 ≤ ⌈P⌉₊ + 100 := by
    have := BulkReady.upper
    unfold k
    omega
  filter_upwards [regular, fresh_requests, gentle, Trajectory.higher]
    with n r hr hg hb
  have h := fixed (hb.1.of_le le) (hb.2.of_le le) hr hg
  suffices e : ContDiff ℝ (Plus.j + 50 : ℕ) (EField.e n) from
    ((r.1.exp.of_le (finite _)).smul e).of_le (Nat.cast_le.mpr (by omega))
  refine Desk.valid.higher (p := row n) (proto_smooth _) r.1 r.2
    (bounds_frame n (f := fun n => (row n).g) (proto_per _) ?_)
    (bounds_frame n (f := fun n => (row n).dσ) (spatial n).2.1 ?_)
    (bounds_frame n (f := fun n => (row n).lam) (spatial n).2.2 ?_)
  · intro u hu x hx
    obtain ⟨s,hs⟩ := h u hu
    exact ⟨_, (hs.prototype hx).of_le (Nat.cast_le.mpr (Nat.le_succ k))⟩
  · intro u hu x _
    obtain ⟨s,hs⟩ := h u hu
    exact ⟨_, hs.scale (Nat.lt_succ_self k) _⟩
  · intro u hu x hx
    obtain ⟨s,hs⟩ := h u hu
    exact ⟨_, (hs.lambda hx).of_le (Nat.cast_le.mpr (Nat.le_succ k))⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Cadence
