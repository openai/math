module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Global.Interface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearWaveDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierWeight
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Global

/-!
# Foundations for global wedge smoothing

The geometric facts on dips (including a covering trick), and
quantitative machinery including an abstract version of the
discrete telescope.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
# Geometry for global wedge smoothing

Domains for the two steps. A little useful consequence of the dip geometry:
in Step II, to estimate at a point where the fields can differ, one can
restrict to a roomy domain where *everywhere*:

* the model and field separately have estimates with losses computed
  from one fixed scale d;
* one is within spatial distance O(d) from an open region of agreement.

This lets us pick up smallness in low norms by Taylor expansion based on
whatever smoothness of the difference we have established so far.

See `Shape.cover`.
-/

section
open scoped Extensions.Matrix SmoothBranching.RealArith
open SmoothBranching SmoothBranching.Wedge
open Set Filter Branching.Stab SmoothBranching.Stab SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ

open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast

sb_fix_matrix

variable {θ : Turf}

variable {M : Mold} {τ : Take θ}

open scoped Topology

/-- Admissible (positive) dip scales. -/
abbrev scales (M : Mold) := Ioc (0:ℝ) M.d₀

/-- Package geometry at one sample. `ε` is the cone parameter for all
roomy sets; `C` controls the chart speed along the outgoing coordinate. -/
structure Shape (s : Show θ) (τ : Take θ) (M : Mold) (ε C : ℝ) : Prop where
  fit : M.Fit s.ref τ.view ε
  period : τ.P = s.P
  periodic : Function.Periodic τ.frame τ.P
  maps : M.Maps s.ref τ.rates τ.frame
  chart (t) : (τ.frame t).c ≤ C

variable {s : Show θ} {ε C d d' : ℝ}

private lemma two : |(2:ℝ)| ≤ 2 := by norm_num

private lemma plus : |M.lo + 1 - M.lo| ≤ 2 := by
  rw [add_sub_cancel_left]
  norm_num

private lemma minus : |M.lo - 1 - M.lo| ≤ 2 := by
  rw [sub_right_comm, sub_self]
  norm_num

namespace Shape

variable (h : Shape s τ M ε C)
include h

lemma pos : 0 < ε := h.fit.pos

lemma valid : (M.core τ.view 2).Valid := h.fit.valid two

lemma κ : 0 < τ.rates.κ := h.valid.κ

lemma dp : 0 < M.d₀ := h.fit.built.pos

lemma small : M.d₀ < 1 := by
  have : M.R < 1 := h.valid.R.2
  unfold Mold.d₀
  rarith [this]

lemma lo : M.lo < -5 := h.fit.built.lo

lemma hi : 5 < M.hi := h.fit.built.hi

lemma ρ (x : V 4) : 0 ≤ τ.view.ρ x := h.valid.weights.rho_nonneg _

private lemma big (hd : d ∈ scales M) : d ∈ Icc 0 (2 * M.d₀) :=
  ⟨hd.1.le, hd.2.trans (by rarith [h.dp])⟩
lemma roomy : Roomy ε (full τ M) := h.fit.roomy_D two two

lemma roomy_high (hd : d ∈ scales M) : Roomy ε (high τ M d) :=
  (h.fit.dip two two plus (h.big hd)).toRoomy

lemma roomy_low (hd : d ∈ scales M) : Roomy ε (low τ M d) :=
  (h.fit.dip two two minus (h.big hd)).toRoomy

lemma anti_high : Antitone (high τ M) := by
  intro a b hl x hx
  exact ⟨hx.1, fun hy => (hx.2 hy).trans_le
    (Mold.bar_tip_anti (h.fit.built.level_le two plus) hl (h.ρ x))⟩

lemma anti_low : Antitone (low τ M) := by
  intro a b hl x hx
  exact ⟨hx.1, fun hy => (hx.2 hy).trans_le
    (Mold.bar_tip_anti (h.fit.built.level_le two minus) hl (h.ρ x))⟩

lemma high_full : high τ M d ⊆ full τ M := by
  intro x hx
  exact (M.mem_D ..).2 ⟨hx.1, fun hy => (hx.2 hy).trans_le
    (Mold.bar_le (h.fit.built.level_le two plus) _ _ (h.ρ x))⟩

lemma low_high : low τ M d ⊆ high τ M d := by
  intro x hx
  refine ⟨hx.1, fun hy => (hx.2 hy).trans_le ?_⟩
  unfold Mold.bar Mold.drop
  split
  · exact le_rfl
  rename_i hd
  have hw := Mold.Shape.tip.win_nonneg (div_nonneg (h.ρ x) (not_le.mp hd).le)
  rarith [(h.ρ x) * hw]

lemma low_full : low τ M d ⊆ full τ M := h.low_high.trans h.high_full

lemma ki {x : V 4} (hx : x ∈ full τ M) : sp x ∈ Ha.ki :=
  (h.fit.built.inside x (show M.f x < 2 from hx.1).le).le

lemma Z : 0 < M.Z := by
  unfold Mold.Z
  rarith [h.lo, h.hi]

private lemma zsmall {z : ℝ} (hz : z ≤ 2 * M.d₀) : z ≤ M.R := by
  have : 0 < M.R := h.valid.R.1
  unfold Mold.d₀ at hz
  rarith [this, hz]

private lemma pow {z : ℝ} (hz : 0 ≤ z) (hh : z ≤ M.R) : z ^ M.δ ≤ 1 :=
  Real.rpow_le_one hz (hh.trans h.valid.R.2.le) h.valid.δ.1.le

/-- Size estimates in the region removed by a tip dip. -/
lemma omission (hd : d ∈ scales M) {x : V 4} (hx : x ∈ full τ M)
    (hx' : x ∉ low τ M d) :
    0 < τ.view.ρ x ∧ τ.view.ρ x < 2 * d ∧
      |τ.view.v x| ≤ τ.view.ρ x * M.Z ∧
      ‖τ.view.coord x‖ ≤ M.rad := by
  let z := τ.view.ρ x
  have hc : ‖τ.view.coord x‖ ≤ M.rad := by
    by_contra h'
    exact hx' ⟨hx.1, fun hc => (h' hc).elim⟩
  have up : τ.view.v x < z * (M.hi + 2 - z ^ M.δ) :=
    ((M.mem_D ..).1 hx).2 hc
  have dn : M.bar 2 (M.lo - 1) .tip d z ≤ τ.view.v x :=
    le_of_not_gt fun hc' => hx' ⟨hx.1, fun _ => hc'⟩
  have bound := dn.trans_lt up
  have pos : 0 < z := by
    refine (h.ρ x).lt_of_ne ?_
    change (0:ℝ) ≠ z
    intro he
    simp [← he, Mold.bar] at bound
  have small : z < 2 * d := by
    by_contra! hz
    have hw := Mold.Shape.tip_win_zero ((le_div_iff₀ hd.1).2 hz)
    simp [Mold.bar, Mold.drop, hw] at bound
  refine ⟨pos, small, ?_, hc⟩
  have one := h.pow pos.le (h.zsmall (by rarith [small, hd.2]))
  change _ ≤ z * _
  rw [abs_le, ← mul_neg]
  unfold Mold.Z
  refine ⟨le_trans ?_ ((Mold.le_bar (h.fit.built.level_le two minus) _ _ pos.le).trans dn),
    up.le.trans ?_⟩
  · exact mul_le_mul_of_nonneg_left (by rarith [one, h.hi]) pos.le
  · exact mul_le_mul_of_nonneg_left
      (by rarith [h.lo, Real.rpow_nonneg pos.le M.δ]) pos.le

omit h in
private lemma invs {a : ℕ} {f : Frame.Slot a} (hf : f.OK) (x : V 3) :
    f.inv (f.X x) = x ∧ f.X (f.inv x) = x := by
  have hu : IsUnit f.A.det := isUnit_iff_ne_zero.mpr hf.positive.det.ne'
  have hn := hf.c_pos.ne'
  unfold Frame.Slot.X Frame.Slot.inv Frame.Slot.y
  simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
    Matrix.mul_nonsing_inv _ hu, hn]
  rw [mul_div_cancel₀ _ hn, add_sub_cancel, tx_sp]

private lemma shift {x : V 4} (hx : x ∈ full τ M) (hx' : x ∉ low τ M M.d₀) :
    ∃ y ∈ low τ M M.d₀, y 0 = x 0 ∧
      ‖sp y - sp x‖ ≤ C * (τ.view.ρ x * (2 * M.Z)) := by
  let t := x 0
  let f := τ.frame t
  let z := τ.view.ρ x
  let v := z * (M.lo - 3)
  let q := τ.view.coord x
  let r := tx v (sp q)
  let y := tx t (f.X r)
  have xt : f.X q = sp x := (invs (h.maps.ok t) _).2
  have yc : τ.view.coord y = r := by
    change (τ.frame (y 0)).inv (sp y) = r
    rw [show y 0 = t by simp [y], show sp y = f.X r by simp [y]]
    exact (invs (h.maps.ok t) _).1
  have sr : sp r = sp q := by simp [r]
  have zr : τ.view.r.rho (sp r) = z := by rw [sr]; rfl
  have vr : r 0 = v := by simp [r]
  obtain ⟨pos, small, hv, -⟩ := h.omission ⟨h.dp,le_rfl⟩ hx hx'
  change 0 < z at pos
  have hR : z ≤ M.R := h.zsmall small.le
  have av : |v| ≤ z * M.Z := by
    unfold v
    rw [abs_mul, abs_of_pos pos]
    apply mul_le_mul_of_nonneg_left _ pos.le
    unfold Mold.Z
    rw [abs_le]
    constructor <;> rarith [h.lo, h.hi]
  have box : r ∈ M.box τ.view :=
    ⟨vr ▸ av.trans (mul_le_mul_of_nonneg_right hR h.Z.le), zr ▸ hR⟩
  have ych : y ∈ s.ref.chamber := by
    have hmap := h.maps.map_box (z := tx t r) (by rw [sp_tx]; exact box)
    simpa [Frame.chart] using hmap
  refine ⟨y, ⟨?_, fun _ => ?_⟩, by simp [y,t], ?_⟩
  · have hm := (h.fit.box_fits ych (yc ▸ box)).2
    exact lt_trans hm (by norm_num)
  · rw [View.ρ, View.v, yc, zr, vr]
    refine lt_of_lt_of_le ?_ (Mold.le_bar (h.fit.built.level_le two minus) _ _ pos.le)
    exact mul_lt_mul_of_pos_left (by rarith [h.pow pos.le hR]) pos
  · rw [show sp y = f.X r by simp [y], ← xt]
    unfold Frame.Slot.X
    rw [← tx_sub, norm_tx, Real.norm_eq_abs, sr, vr, sub_self, norm_zero,
      add_sub_add_left_eq_sub, ← mul_sub, max_eq_left (abs_nonneg _), abs_mul,
      abs_of_pos (show 0 < f.c from (h.maps.ok t).c_pos)]
    have vl : |v - q 0| ≤ z * (2 * M.Z) := (abs_sub _ _).trans <|
      (add_le_add av (show |q 0| ≤ z * M.Z from hv)).trans (by rarith)
    exact (mul_le_mul_of_nonneg_left vl (h.maps.ok t).c_pos.le).trans
      (mul_le_mul_of_nonneg_right (h.chart t) ((abs_nonneg _).trans vl))
omit h in
private lemma inter {D E : Set (V 4)} (hD : Roomy ε D) (hE : Roomy ε E) :
    Roomy ε (D ∩ E) where
  isOpen := hD.isOpen.inter hE.isOpen
  small hx := hD.small (closure_mono inter_subset_left hx)
  cone := fun hx _ hv _ ht =>
    ⟨hD.cone (closure_mono inter_subset_left hx) hv ht,
     hE.cone (closure_mono inter_subset_right hx) hv ht⟩

private abbrev ring (τ : Take θ) (M : Mold) :=
  M.dip τ.view 2 2 (M.lo - 1) .ring

private lemma narrow {x : V 4} (hx : x ∈ full τ M) (hx' : x ∉ low τ M M.d₀)
    (hd : d ∈ scales M) (hx₀ : x ∈ low τ M d) :
    ∃ D, Roomy ε D ∧ x ∈ D ∧ D ⊆ low τ M d ∧
      ∀ y ∈ D, y ∉ low τ M M.d₀ → τ.view.ρ y < 4 * τ.view.ρ x := by
  let z := τ.view.ρ x
  let I := Icc (4*z) (2*M.d₀)
  have zp : 0 < z := (h.omission ⟨h.dp,le_rfl⟩ hx hx').1
  let band (i : I) := Ioo (i.val / 2) (4 * (i.val / 2))
  have bands : I ⊆ ⋃ i, band i := by
    intro a ha
    refine mem_iUnion.mpr ⟨⟨a,ha⟩, ?_⟩
    change a / 2 < a ∧ a < 4 * (a / 2)
    constructor <;> rarith [ha.1,zp]
  have ok (i : I) : i.val / 2 ∈ scales M :=
    ⟨by rarith [zp, i.property.1], by rarith [i.property.2]⟩
  have construct (F : Finset I) : ∃ D, Roomy ε D ∧ x ∈ D ∧ D ⊆ low τ M d ∧
      ∀ i ∈ F, D ⊆ ring τ M (i.val / 2) := by
    classical
    induction F using Finset.induction_on with
    | empty => exact ⟨_, h.roomy_low hd, hx₀, .rfl, by simp⟩
    | @insert i F _ ih =>
      obtain ⟨D, hr, hm, hs, hi⟩ := ih
      refine ⟨D ∩ ring τ M (i.val / 2),
        inter hr (h.fit.dip two two minus (h.big (ok i))).toRoomy,
        ⟨hm,hx.1,fun hc => ?_⟩, inter_subset_left.trans hs, ?_⟩
      · have sz : z ≤ 0.5 * (i.val / 2) := by
          rw [show (0.5:ℝ) = 1/2 by norm_num]
          rarith [i.property.1]
        rw [M.bar_ring_small _ _ sz]
        exact ((M.mem_D ..).1 hx).2 hc
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact inter_subset_right
        · exact inter_subset_left.trans (hi j hj)
  obtain ⟨F,hF⟩ := isCompact_Icc.elim_finite_subcover band (fun _ => isOpen_Ioo) bands
  obtain ⟨D,hr,hm,hs,hi⟩ := construct F
  refine ⟨D, hr, hm, hs, fun y hy hy' => ?_⟩
  by_contra! he
  have hy₀ := h.low_full (hs hy)
  have he' := (h.omission ⟨h.dp,le_rfl⟩ hy₀ hy').2.1
  obtain ⟨i,hif,hi₁,hi₂⟩ := mem_iUnion₂.mp (hF ⟨he,he'.le⟩)
  refine hy' ⟨hy₀.1,fun hc => ?_⟩
  have hf := (hi i hif hy).2 hc
  rw [M.bar_ring _ _ (ok i).1 hi₁.le hi₂.le] at hf
  exact hf.trans_le (Mold.le_bar (h.fit.built.level_le two minus) _ _ (h.ρ y))

/-- A special cover for Step II. -/
lemma cover {x : V 4} (hx : x ∈ full τ M) :
    ∃ d ∈ scales M, ∃ D, Roomy ε D ∧ x ∈ D ∧ D ⊆ low τ M d ∧
      ∀ y ∈ D, ∃ z ∈ low τ M M.d₀, z 0 = y 0 ∧
        ‖sp z - sp y‖ ≤ C * (128 * M.Z) * d := by
  have hd₀ : M.d₀ ∈ scales M := ⟨h.dp,le_rfl⟩
  have hc : 0 < C := (h.maps.ok 0).c_pos.trans_le (h.chart 0)
  by_cases hx' : x ∈ low τ M M.d₀
  · refine ⟨_, hd₀, _, h.roomy_low hd₀, hx', .rfl, fun y hy => ⟨_,hy,rfl,?_⟩⟩
    rw [sub_self, norm_zero]
    rarith [hc * (h.Z) * (h.dp)]
  let d := τ.view.ρ x / 16
  obtain ⟨pos,small,-⟩ := h.omission hd₀ hx hx'
  have hd : d ∈ scales M := ⟨by unfold d; rarith [pos], by unfold d; rarith [pos,small]⟩
  have hx₀ : x ∈ low τ M d := by
    by_contra hf
    have he := (h.omission hd hx hf).2.1
    unfold d at he
    rarith [he,pos]
  obtain ⟨D,hr,hm,hs,hf⟩ := h.narrow hx hx' hd hx₀
  refine ⟨d,hd,D,hr,hm,hs,fun y hy => ?_⟩
  by_cases hy' : y ∈ low τ M M.d₀
  · refine ⟨_,hy',rfl,?_⟩
    rw [sub_self, norm_zero]
    rarith [hc * (h.Z) * hd.1]
  obtain ⟨z,hz,ht,hp⟩ := h.shift (h.low_full (hs hy)) hy'
  refine ⟨z,hz,ht,hp.trans ?_⟩
  unfold d
  rarith [hc * (h.Z) * (hf y hy hy')]

lemma cover_high {x : V 4} (hx : x ∈ full τ M) :
    ∃ d ∈ scales M, x ∈ high τ M d := by
  obtain ⟨d,hd,_,_,hm,hs,_⟩ := h.cover hx
  exact ⟨d,hd,h.low_high (hs hm)⟩

lemma high_periodic (x : V 3) (t : ℝ) (n : ℤ) :
    tx (t + n * s.P) x ∈ high τ M d ↔ tx t x ∈ high τ M d := by
  suffices hp : Function.Periodic (fun t => tx t x ∈ high τ M d) s.P by
    simpa only [zsmul_eq_mul] using (hp.zsmul n t).to_iff
  intro t
  apply propext
  have hf : M.f (tx (t + s.P) x) = M.f (tx t x) := by
    rw [show tx (t + s.P) x = tx t x + tx s.P 0 by rw [← tx_add, add_zero]]
    exact h.fit.built.periodic _
  have he : τ.view.coord (tx (t + s.P) x) = τ.view.coord (tx t x) := by
    change (τ.frame _).inv _ = (τ.frame _).inv _
    simp [← h.period, h.periodic _]
  simp only [high, Mold.dip, Mold.region, Mold.cap, mem_ofPred_eq, View.v, View.ρ, hf, he]

lemma full_periodic (x : V 3) (t : ℝ) (n : ℤ) :
    tx (t + n * s.P) x ∈ full τ M ↔ tx t x ∈ full τ M := by
  simpa [high, full] using h.high_periodic (d:=0) x t n

end Shape

/-! ## External consequences of vocal geometry -/

section
open SmoothBranching.Ultra.Extensions
variable [Cusp.Engine] [Gear.Climate] [VocalGeometryAPI] [MoldAPI]
variable {τ : Hy (Take θ)}

lemma get_shape (h : Vocal s τ M) : ∃ ε C : ℝ, Ev (Shape s τ M ε C) := by
  have ha := h.built.ok.aligned
  have hc : IsCompact (range s.ref.s) := by
    rw [← ha.periodic.image_Icc ha.pos 0]
    exact isCompact_Icc.image <|
      continuous_iff_continuousAt.mpr fun t => (ha.hasDerivAt t).continuousAt
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hc.isBounded
  have he : Ev (∀ t, (τ.frame t).c ≤ C + 1) := by
    refine ev_forall.mpr fun t => ?_
    refine (h.closeSlots.value t).lt.mono ?_
    intro _ hd
    rw [abs_norm, abs_one] at hd
    have hn : ‖τ.frame t‖ ≤ C + 1 := by
      rarith [norm_sub_norm_le (τ.frame t) (s.ref.s t), hd, hC _ (mem_range_self t)]
    exact le_trans (le_abs_self _) <| (norm_le_pi_norm (τ.frame t) .scale).trans hn
  obtain ⟨ε,_,hf⟩ := h.fit
  refine ⟨ε,C+1,?_⟩
  filter_upwards [hf, h.near.period, h.on, h.maps, he] with _ hf hp ho hm he
  exact ⟨hf,hp,ho.aligned.periodic,hm,he⟩
omit [Cusp.Engine] [Gear.Climate] [VocalGeometryAPI] [MoldAPI] in
lemma near_of_short {E : Type} [NormedAddCommGroup E] {x : Hy E} {p : E}
    (h : ‖x - p‖ ≺ 1) : Near (𝓝 p) x := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  change Ev (dist x p < δ)
  simpa [dist_eq_norm] using h.lt_mul hδ

/-- At the seam the high dip can only omit points near the red ray,
as its scale tends to zero. -/
private lemma near_red (h : Vocal s τ M)
    {d : Hy ℝ} (hd : Ev (d ∈ scales M)) (hn : Near (𝓝 0) d)
    {x : Hy (V 3)} (hx : Ev (tx 0 x ∈ full τ M))
    (hx' : Ev (tx 0 x ∉ high τ M d)) :
    Near (𝓝 s.red.1) x := by
  obtain ⟨_,_,hs⟩ := get_shape h
  let q : Hy (V 3) := τ.view.coord (tx 0 x)
  let z : Hy ℝ := τ.rates.rho (sp q)
  have hom : Ev (0 < z ∧ z < 2 * d ∧ |q 0| ≤ z * M.Z ∧ ‖q‖ ≤ M.rad) := by
    filter_upwards [hs,hd,hx,hx'] with _ hs hd hx hx'
    exact hs.omission hd hx fun he => hx' (hs.low_high he)
  have hm : Ev (x ∈ Ha.ki) := by
    filter_upwards [hs,hx] with _ hs hx
    simpa using hs.ki hx
  obtain ⟨w,hw',hn'⟩ := (show IsCompact Ha.ki from isCompact_rad_le _).exists_near hm
  have chamber {w} (hw : w ∈ Ha.ki) : tx 0 w ∈ s.ref.chamber :=
    ⟨rad_nonneg _, by rw [sp_tx]; exact hw⟩
  have hn'' : Near (𝓝 (tx 0 w)) (tx 0 x) :=
    ((Near.const (0:ℝ)).prodMk hn').map_nhds (txCLE 3).continuous.continuousAt
  let y := s.ref.view.coord (tx 0 w)
  have hy : Near (𝓝 y) q := by
    have hc := ev_const.mp (h.built.ok.close.diff (tx 0 w) (ev_const.mpr (chamber hw')))
    refine (hn''.map_nhds hc.continuousAt).trans_dist (near_of_short ?_)
    simp only [sub_zero, Real.norm_eq_abs, dist_eq_norm', abs_norm]
    exact h.close.value _ (hm.mono fun h => chamber h)
  have hw := h.base_on.aligned.valid.weights
  have hr : Near (𝓝 s.rates) τ.rates := near_of_short h.closeSlots.rates
  have hz : Near (𝓝 (s.rates.rho (sp y))) z :=
    (hr.prodMk (hy.map_nhds continuous_sp.continuousAt)).map_nhds (hw.continuousAt_rho _)
  have ha := hz.le ((Near.const 2).mul hn) (hom.mono fun h => h.2.1.le)
  rw [mul_zero] at ha
  have hb := ((hy.apply 0).map_nhds continuous_abs.continuousAt).le
    (hz.mul (Near.const M.Z)) (hom.mono fun h => h.2.2.1)
  have he : y = 0 := by
    have hw' : sp y = 0 := not_not.mp fun h => (hw.rho_pos h).not_ge ha
    rw [ha.antisymm (hw.rho_nonneg _), zero_mul, abs_nonpos_iff] at hb
    rw [← tx_sp y, hw', hb]
    simp
  have ht : s.red.1 = w := by
    change (s.ref.s 0).X 0 = w
    rw [← he]
    change (s.ref.s 0).X ((s.ref.s _).inv _) = w
    rw [tx_zero, sp_tx]
    exact (Shape.invs (h.built.ok.aligned.good _).ok _).2
  exact ht ▸ hn'

lemma red_mask (h : Vocal s τ M) {p : Hy (V 3 → Prop)}
    (hp : ∀ x : Hy (V 3), Near (𝓝 s.red.1) x → Ev (p x)) :
    ∃ d ∈ scales M, Ev (∀ x, tx 0 x ∈ full τ M → tx 0 x ∉ high τ M d → p x) := by
  let f : Hy (ℝ → Prop) := fun d => d ∈ scales M →
    ∀ x, tx 0 x ∈ full τ M → tx 0 x ∉ high τ M d → p x
  have he : ∀ᶠ z in uf ×ˢ 𝓝 (0:ℝ), @f z.1 z.2 := by
    refine (eventually_prod_near f).mpr fun d hn =>
      ev_imp.mpr fun hd => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
        ev_imp.mpr fun hx' => hp x (near_red h hd hn hx hx')
  have hh : ∀ᶠ d in 𝓝[>] (0:ℝ), Ev (f d) :=
    ((tendsto_snd.prodMk tendsto_fst).eventually he).curry.filter_mono nhdsWithin_le_nhds
  obtain ⟨d, hf, hd⟩ := (hh.and (Ioc_mem_nhdsGT h.built.pos)).exists
  exact ⟨d, hd, hf.mono fun h => h hd⟩

end

/-! ## The fan of domains for propagation

Through the high dip at scale `d` and time `b` we use a spacetime
region whose slices for earlier times are high dips with scale
shrinking at the red rate. We also allow scale zero (full wedge).
-/

def back (τ : Take θ) (d lag : ℝ) :=
  d * Real.exp (-τ.rates.κ * lag)

def fan (τ : Take θ) (M : Mold) (d b : ℝ) :=
  M.moving τ.view 2 2 (M.lo + 1) .tip (back τ d b)

/-- Past-step condition on fans for a metric. -/
def Fans (τ : Take θ) (M : Mold) (g : Bichar.Met) : Prop :=
  ∀ d ∈ Icc 0 M.d₀, ∀ b, ∀ x ∈ closure (fan τ M d b), x 0 ≤ b →
    PDE.PastStep g (closure (fan τ M d b)) x

variable {b t : ℝ}

@[simp] lemma back_zero : back τ d 0 = d := by simp [back]

lemma back_add : back τ d (t + b) = back τ (back τ d t) b := by
  rw [back, back, back, mul_add, Real.exp_add, mul_assoc]

lemma back_nonneg (hd : 0 ≤ d) : 0 ≤ back τ d b :=
  mul_nonneg hd (Real.exp_pos _).le

lemma back_pos (hd : 0 < d) : 0 < back τ d b :=
  mul_pos hd (Real.exp_pos _)

lemma back_mono (hd : d ≤ d') : back τ d b ≤ back τ d' b :=
  mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le

lemma back_sub : back τ d b * Real.exp (τ.view.r.κ * t) = back τ d (b - t) := by
  rw [back, back, mul_assoc, ← Real.exp_add]
  congr 2
  change (_ + τ.rates.κ * t) = _
  rarith

namespace Shape

variable (h : Shape s τ M ε C)
include h

lemma back_le (hd : 0 ≤ d) (ht : 0 ≤ t) : back τ d t ≤ d :=
  mul_le_of_le_one_right hd (Real.exp_le_one_iff.mpr (by rarith [(h.κ) * ht]))

lemma back_mem (hd : d ∈ scales M) (ht : 0 ≤ t) : back τ d t ∈ scales M :=
  ⟨back_pos hd.1, (h.back_le hd.1.le ht).trans hd.2⟩

lemma roomy_fan (hd : 0 ≤ d) : Roomy ε (fan τ M d b) :=
  (h.fit.moving two two plus (back_nonneg hd)).toRoomy

private lemma small_fan (hd : d ∈ Icc 0 M.d₀) (ht : t ≤ b) :
    back τ d b * Real.exp (τ.view.r.κ * t) ≤ M.d₀ := by
  rw [back_sub]
  exact (h.back_le hd.1 (sub_nonneg.mpr ht)).trans hd.2

lemma mem_fan (hd : d ∈ Icc 0 M.d₀) (ht : t ≤ b) {x : V 3} :
    tx t x ∈ fan τ M d b ↔ tx t x ∈ high τ M (back τ d (b - t)) := by
  simp only [fan, Mold.moving, high, Mold.dip, Mold.region, mem_ofPred_eq, tx_zero,
    h.fit.built.scale_eq (h.small_fan hd ht), back_sub]

lemma ki_fan (hd : 0 ≤ d) {x : V 4} (hx : x ∈ closure (fan τ M d b)) : sp x ∈ Ha.ki := by
  have hb := ((h.fit.moving two two plus (back_nonneg hd)).closed x).mp hx
  exact (h.fit.built.inside x hb.1).le

end Shape

lemma get_fans [Cusp.Engine] [Gear.Climate] [VocalGeometryAPI] [MoldAPI]
    {τ : Hy (Take θ)} (h : Vocal s τ M) : Ev (Fans τ M τ.I) := by
  obtain ⟨_,_,hs⟩ := get_shape h
  refine ev_forall.mpr fun d => ev_imp.mpr fun hd => ev_forall.mpr fun b =>
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun ht => ?_
  refine MoldAPI.step_moving h.built h.close
    (ev_const.mpr two) (ev_const.mpr two) (ev_const.mpr plus)
    (hd.mono fun hd => back_nonneg hd.1) ?_ hx (fun _ => h.honed ?_)
  · filter_upwards [hs,hd,ht] with _ hs hd ht
    exact hs.small_fan hd ht
  · filter_upwards [hs,hd,hx] with _ hs hd hx
    exact ⟨rad_nonneg _, hs.ki_fan hd.1 hx⟩

lemma Fans.change {g g' : Bichar.Met} (hf : Fans τ M g)
    (h : Shape s τ M ε C)
    (hn : ∀ x : V 4, sp x ∈ Ha.ki → ∀ v, bil (g' x) v v < 0 → bil (g x) v v < 0) :
    Fans τ M g' :=
  fun _ hd _ _ hx ht _ hv he =>
    hf _ hd _ _ hx ht _ hv (hn _ (h.ki_fan hd.1 hx) _ he)

end

/-!
# Telescope estimates

Abstract seam estimate with dip-dependent subspaces (`Discrete.upgrade`).

There is one time-step operator T and many powers of it. Propagating
data with (dip size)⁻q losses by **T** can be too expensive: the dip
must shrink exponentially towards the past. Instead split off a
cold step S, with two traits:

* S itself has very rapid decay of powers at high level.
* The difference T−S leaks only outside the delicate region: it only
  needs inputs restricted to a **fixed** dipped domain, even to give
  outputs on the entire domain.

One application is when T includes a mask and S replaces the mask
by one supported near the missing ray on the seam (both masks equal
to one there).

No data/result in the argument needs to be known a priori in the high
level, even at a fixed dip. Only increments do.

For obtaining the increments we also give an interpolation trick
(`Mixed.gain`).
-/

open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Wedge

open Branching.Micro SmoothBranching.Micro SmoothBranching.Ultra Set Filter
open scoped Topology

variable {I : Type}

local notation "O" => OBall Budget.base
local notation "B" => OBd Budget.base

namespace Discrete
open scoped SmoothBranching.FilterAll

section Sum

variable {l h : Wt I}

private lemma sum_limit {x : ℕ → Arr I} {u v : ℕ → ℝ}
    (hx : ∀ n, Ball l (x n) (u n))
    (hy : ∀ n, Ball h (x n - x (n+1)) (v n))
    (hu : Tendsto u atTop (𝓝 0)) (hv : Summable v) : Ball h (x 0) (∑' n, v n) := by
  refine Ball.of_tendsto (f := fun n => x 0 - x n) (l:=atTop)
    (tendsto_pi_nhds.mpr (fun i => ?_)) (.of_forall (fun n => ?_))
  swap
  · rw [← Finset.sum_range_sub' x]
    exact (Ball.sum (fun i _ => hy i)).mono
      (hv.sum_le_tsum _ (fun i _ => (hy i).nonneg))
  have ht : Tendsto (fun n => x n i) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hx n).coord_le i)
      (by simpa using hu.div_const (l i))
  simpa using ht.const_sub (x 0 i)

private lemma series {x : Hy (ℕ → Arr I)} {U A : Hy ℝ} {r : ℝ} (hr : r ∈ Ioo 0 1)
    (hx : ∀ n : Hy ℕ, O l (x n) (r^n * U))
    (hy : ∀ n : Hy ℕ, O h (x n - x (n+1)) ((n + 1 : ℝ) * r^n * A)) :
    O h (x 0) A := by
  let e (n : ℕ) := (n + 1 : ℝ) * r^n
  have hp (n : ℕ) : 0 ≤ e n := mul_nonneg (by positivity) (pow_nonneg hr.1.le _)
  have hs : Summable e := by
    have ht := fun k => summable_pow_mul_geometric_of_norm_lt_one k
      (r:=r) (by rw [Real.norm_eq_abs,abs_of_pos hr.1]; exact hr.2)
    simpa [e,add_mul] using (ht 1).add (ht 0)
  obtain ⟨D,_,_,hd⟩ := (wg_evValid l).uniform (fun _ : ℕ => True) x (fun n => r^n * U)
    (fun n _ => hx n)
  obtain ⟨C,hC,_,hc⟩ := (wg_evValid h).uniform (fun _ : ℕ => True)
    (fun n => x n - x (n+1)) (fun n => e n * A) (fun n _ => hy n)
  refine ⟨C * ((∑' n, e n) * |A|), ?_, ?_⟩
  · filter_upwards [hd,hc] with _ hd hc
    rw [← tsum_mul_right, ← tsum_mul_left]
    refine sum_limit (l:=l) (fun n => hd n trivial) (fun n => ?_) ?_
      ((hs.mul_right _).mul_left _)
    · simpa only [abs_mul, abs_of_nonneg (hp n)] using! hc n trivial
    · simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).mul_const U).abs.const_mul D)
  · ugrow [hC]
/-- Finite telescope at an internal number of steps. -/
private lemma finite {x : Hy (ℕ → Arr I)} {U : Hy ℝ} {n : Hy ℕ}
    (hx : O h (x 0) U)
    (hy : ∀ k : Hy ℕ, Ev (k < n) → O h (x (k+1) - x k) U) :
    O h (x n) ((n + 1 : ℝ) * U) := by
  have hd : O h (x n - x 0) (n * U) := by
    obtain ⟨C,hC,_,hc⟩ := (wg_evValid h).uniform (fun k => k < n)
      (fun k => x (k+1)-x k) (fun _ => U) hy
    refine ⟨n * (C * |U|), ?_, by ugrow [hC]⟩
    filter_upwards [hc] with _ hc
    have hp (k) (hk : k ∈ Finset.range n) :
        Ball h (x (k+1)-x k) (C * |U|) := hc k (Finset.mem_range.mp hk)
    simpa [-Finset.sum_sub_distrib, Finset.sum_range_sub] using! Ball.sum hp
  have ha : ↑n ≲ ↑n + 1 :=
    Bound.of_le (Ev.of_forall (by simp)) (Ev.of_forall (by simp))
  have hb : 1 ≲ ↑n + 1 :=
    Bound.of_le (Ev.of_forall (by simp)) (Ev.of_forall (by simp))
  simpa only [sub_add_cancel] using (hd.trans_base (ha.mul .rfl)).add
    (hx.trans_base (by simpa only [one_mul] using hb.mul (.refl U)))

end Sum

/-! ## Locality -/

/-- Compatibility of projections `E d` with the hot step `T`, cold
step `S`, and leak `T - S`. `z` is the one-step shrinkage factor.
Scale 0 retains the most data. -/
structure Local (R z η : ℝ) (w : Wt I) (E : ℝ → Op I I)
    (T S : Op I I) : Prop where
  unit : R ≤ 1
  shrink : z ∈ Ioc 0 1
  port : η ∈ Ioc 0 R
  total {x} (hx : Fits w x) : Fits w (T x) ∧ Fits w (S x)
  project {d} (hd : d ∈ Icc 0 R) {x} (hx : Fits w x) :
    Fits w (E d x) ∧ E d (E d x) = E d x
  rest {d} (hd : d ∈ Icc 0 R) {x} (hx : Fits w x) :
    E 0 x = 0 → E d x = 0
  hot {x} (hx : Fits w x) :
    E 0 x = 0 → E 0 (T x) = 0
  cold {d} (hd : d ∈ Ioc 0 R) {x} (hx : Fits w x) :
    E (z*d) x = 0 → E d (S x) = 0
  leak {x} (hx : Fits w x) :
    E η x = 0 → E 0 ((T - S) x) = 0

namespace Local

variable {R z η d : ℝ} {w : Wt I} {E : ℝ → Op I I} {T S : Op I I}
  {x : Arr I} (h : Local R z η w E T S)
include h

lemma smaller (hd : d ∈ Ioc 0 R) (n : ℕ) : z^n * d ∈ Ioc 0 R :=
  ⟨mul_pos (pow_pos h.shrink.1 _) hd.1,
   (mul_le_of_le_one_left hd.1.le (pow_le_one₀ h.shrink.1.le h.shrink.2)).trans hd.2⟩

lemma zero : 0 ∈ Icc (0:ℝ) R :=
  left_mem_Icc.mpr (h.port.1.le.trans h.port.2)

private lemma diff (hd : d ∈ Icc 0 R) (hx : Fits w x) :
    Fits w (E d x - x) ∧ E d (E d x - x) = 0 :=
  ⟨(h.project hd hx).1.sub hx, by rw [map_sub,(h.project hd hx).2, sub_self]⟩

private lemma hot_pow (hx : Fits w x) (he : E 0 x = 0) (n : ℕ) :
    Fits w ((T^n) x) ∧ E 0 ((T^n) x) = 0 := by
  induction n with
  | zero => exact ⟨hx,he⟩
  | succ n ih =>
    rw [pow_succ']
    exact ⟨(h.total ih.1).1, h.hot ih.1 ih.2⟩

private lemma cold_pow (hx : Fits w x) (hd : d ∈ Ioc 0 R) (n : ℕ)
    (he : E (z^n*d) x = 0) :
    Fits w ((S^n) x) ∧ E d ((S^n) x) = 0 := by
  induction n generalizing d with
  | zero => exact ⟨hx, by simpa using he⟩
  | succ n ih =>
    rw [pow_succ']
    have hi := ih (d:=z*d) (by simpa using h.smaller hd 1)
      (by rwa [← mul_assoc,← pow_succ])
    exact ⟨(h.total hi.1).2, h.cold hd hi.1 hi.2⟩

lemma hot_insert (hx : Fits w x) (hd : d ∈ Ioc 0 R) (n : ℕ) :
    E d ((T^n) (E 0 x)) = E d ((T^n) x) := by
  have df := h.diff h.zero hx
  have hh := h.hot_pow df.1 df.2 n
  simpa [sub_eq_zero] using h.rest (Ioc_subset_Icc_self hd) hh.1 hh.2

lemma cold_insert (hx : Fits w x) (hd : d ∈ Ioc 0 R) (n : ℕ) :
    E d ((S^n) (E (z^n*d) x)) = E d ((S^n) x) := by
  have df := h.diff (Ioc_subset_Icc_self (h.smaller hd n)) hx
  simpa [sub_eq_zero] using (h.cold_pow df.1 hd n df.2).2

lemma leak_insert (hx : Fits w x) (hd : d ∈ Ioc 0 R) (k n : ℕ) :
    E d ((T^k) ((T - S) ((S^n) (E (z^n*η) x)))) = E d ((T^k) ((T - S) ((S^n) x))) := by
  have df := h.diff (Ioc_subset_Icc_self (h.smaller h.port n)) hx
  have hc := h.cold_pow df.1 h.port n df.2
  have hh := h.hot_pow (x:=(T-S) _) ((h.total hc.1).1.sub (h.total hc.1).2)
    (h.leak hc.1 hc.2) k
  simpa only [map_sub,sub_eq_zero] using h.rest (Ioc_subset_Icc_self hd) hh.1 hh.2

end Local

/-! ## Quantitative bounds -/

/-- Hot and cold power estimates. There is a base level `w` for locality.
The hot powers are bounded with possible losses at two levels (`l` low,
`h` high). The cold powers are bounded at high level with no losses,
with an additional gain per step for the shrinking scale to a given
power `q`. -/
structure Prices (R : ℝ) (z : Hy ℝ) (q : ℕ) (a : ℝ)
    (w l l' h h' : Wt I)
    (E : Hy (ℝ → Op I I)) (T S : Hy (Op I I)) : Prop where
  locality : ∃ η : ℝ, Ev (Local R z η w E T S)
  pos : 0 < a
  low (n : Hy ℕ) : B l l' (T^n) (a^n)
  high (n : Hy ℕ) : B h h' (T^n) (a^n)
  cold (n : Hy ℕ) : B h h (S^n) (a^n * (z^n)^q)
  step : B h h (T - S) 1
  proj (d : Hy ℝ) (hd : Ev (d ∈ Ioc 0 R)) :
    B l' l' (E d) 1 ∧ B h' h' (E d) 1

variable {R a : ℝ} {z : Hy ℝ} {q : ℕ} {w l l' h h' : Wt I}
  {E : Hy (ℝ → Op I I)} {T S : Hy (Op I I)}
  (p : Prices R z q a w l l' h h' E T S)
include p

section
variable {x : Hy (Arr I)} {A d : Hy ℝ}
  (hx : Ev (Fits w x))
  (cost : ∀ d : Hy ℝ, Ev (d ∈ Ioc 0 R) → O h (E d x) (A / d^q))
include cost

private lemma ice (n : Hy ℕ) (hd : Ev (d ∈ Ioc 0 R)) :
    O h ((S^n) (E (z^n*d) x)) (a^n * (A / d^q)) := by
  obtain ⟨_,hp⟩ := p.locality
  refine ((p.cold n).ap (cost _ ?_)).trans_base (.of_ev_eq ?_)
  · exact filter_all _ => (¡hp).smaller ¡hd _
  · filter_upwards [hp] with _ hp
    have hz : (z^n)^q ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp.shrink.1.ne')
    rw [mul_pow, mul_assoc, mul_comm _ (d^q), ← div_div,
      mul_div_cancel₀ _ hz]
include hx

private lemma propagate (n : Hy ℕ) (hd : Ev (d ∈ Ioc 0 R)) :
    O h' (E d ((T^n) x)) ((n + 1 : ℝ) * (a^n * (A / d^q))) := by
  obtain ⟨η,hp⟩ := p.locality
  let f : Hy (ℕ → Arr I) := fun k => E d ((T^k) ((S^(n-k)) x))
  have start : O h' (f 0) (a^n * (A / d^q)) := by
    have hit : B h h' (T^0) 1 := by simpa only [pow_zero] using p.high 0
    refine ((p.proj d hd).2.ap₁ (hit.ap₁ (ice p cost n hd))).congr ?_
    filter_upwards [hp,hd,hx] with _ hp hd hx
    simpa [f] using hp.cold_insert hx hd n
  suffices finish : O h' (f n) ((n + 1 : ℝ) * (a^n * (A / d^q))) by
    simpa [f] using finish
  refine finite start (fun k hk => ?_)
  let m : Hy ℕ := n - (k+1)
  have hiel := ice p cost (d:=η) m (hp.mono fun h => h.port)
  refine (((p.proj d hd).2.ap₁ ((p.high k).ap (p.step.ap₁ hiel))).congr ?_).trans_base ?_
  · filter_upwards [hp,hx,hd,hk] with _ hp hx hd hk
    rw [hp.leak_insert hx hd]
    unfold f
    rw [LinearMap.sub_apply, map_sub, map_sub, pow_succ,
      show n-k = n-(k+1)+1 by omega, pow_succ']
    rfl
  · have dd : d ≲ 1 := Bound.of_le (hd.mono fun h => h.1.le)
      (filter_all _ => (¡hd).2.trans (¡hp).unit)
    have he : Ev (a^k * (a^m * (A / η^q)) =
        (a⁻¹ * (η^q)⁻¹ * d^q) * (a^n * (A / d^q))) := by
      filter_upwards [hk,hd,hp] with _ hk hd hp
      have hd := hd.1
      have hη := hp.port.1
      have ha := p.pos
      rw [show n = k + m + 1 by dsimp [m]; omega, pow_succ, pow_add]
      field_simp
    have hb : a⁻¹ * (η^q)⁻¹ * d^q ≲ 1 := by
      simpa using (Bound.const (a⁻¹ * (η^q)⁻¹)).mul (dd.pow q)
    refine (Bound.of_ev_eq he).trans ?_
    simpa only [one_mul] using hb.mul (.refl (a^n * (A / d^q)))

end

/-- Upgrade a sequence on the seam, indexed **towards the past**.

* It extends well at low level on the whole domain (scale zero).
* Its increments under the hot step extend well at high level on
  positive dips, with loss (scale)⁻q.

Amplitudes may grow slowly, by a factor `b` per step. Conclusion:
high-level extension bound on positive dips. -/
theorem upgrade {y : Hy (ℕ → Arr I)} {A : Hy ℝ} {b : ℝ}
    (rate : a * b ∈ Ioo 0 1)
    (fit : ∀ n : Hy ℕ, Ev (Fits w (y n)))
    (low : ∀ n : Hy ℕ, O l (E 0 (y n)) (b^n * A))
    (high : ∀ (n : Hy ℕ) (d : Hy ℝ), Ev (d ∈ Ioc 0 R) →
      O h (E d (y n - T (y (n+1)))) (b^n * A / d^q))
    (d : Hy ℝ) (hd : Ev (d ∈ Ioc 0 R)) :
    O h' (E d (y 0)) (A / d^q) := by
  let f : Hy (ℕ → Arr I) := fun n => E d ((T^n) (y n))
  obtain ⟨_,hp⟩ := p.locality
  have lo (n : Hy ℕ) : O l' (f n) ((a*b)^n * A) := by
    simp only [mul_pow, mul_assoc]
    exact ((p.proj d hd).1.ap₁ ((p.low n).ap (low n))).congr
      (filter_all _ => (¡hp).hot_insert (¡(fit n)) ¡hd n)
  suffices O h' (f 0) (A / d^q) by simpa [f] using this
  refine series rate lo (fun n => ?_)
  have hh := propagate p (x:=y n - T (y (n+1)))
    (filter_all _ => (¡(fit n)).sub ((¡hp).total (¡(fit (n+1)))).1)
    (high n) n hd
  simpa [f, map_sub, pow_succ, mul_pow, mul_assoc, mul_div_assoc] using hh

end Discrete
section

variable {v w : Hy (Wt I)} {x : Hy (Arr I)} {a c : Hy ℝ}

lemma reduce (hx : O w x a) (hle : Ev (v ≤ w)) : O v x a := by
  obtain ⟨r,h,hr⟩ := hx
  refine ⟨r, ?_, hr⟩
  filter_upwards [h,hle] with _ h hle
  exact Ball.wmono h hle

private lemma reduce_times (hx : O w x a) (hc : Ev (0 ≤ c))
    (hle : Ev (∀ i, v i ≤ c * w i)) : O v x (c * a) := by
  obtain ⟨r,h,hr⟩ := hx
  refine ⟨c*r, ?_, by ugrow [hr]⟩
  filter_upwards [h,hc,hle] with _ h hc hle
  exact Ball.wmono_mul h hc hle

private lemma unify (hv : O v x a) (hw : O w x a) : O (v ⊔ w) x a := by
  obtain ⟨r,h,hr⟩ := hv
  obtain ⟨s,j,hs⟩ := hw
  refine ⟨r+s, ?_, by ugrow [hr,hs]⟩
  filter_upwards [h,j] with _ h j
  exact Ball.sup h j

end

/-! ## Two different high-level contributions

Suppose a displacement at a given time is well bounded at low level
`l`, say with unit cost. To estimate it at level `l+q` at cost
`d^-(q+1)`, we don't need to control everything there separately.
In addition to terms paying that cost we can accept terms obeying a
*crude* cost `d^-(n+r+1)` at a sufficiently high level `n`.
-/

namespace Mixed

def scaled (d : ℝ) (w : Wt I) : Wt I where
  val i := if 0 < d then d * w i else 1
  pos' i := by split; exact mul_pos ‹_› (w.pos i); exact zero_lt_one

private lemma app {d : ℝ} (hd : 0 < d) (w : Wt I) (i : I) :
    scaled d w i = d * w i := ite_eq_left hd

private lemma rescale {d a : Hy ℝ} (hd : Ev (0 < d))
    {w : Hy (Wt I)} {x : Hy (Arr I)} :
    O (scaled d w) x a ↔ O w x (a / d) := by
  refine ⟨fun h => (reduce_times h (c:=d⁻¹) ?_ ?_).trans_base ?_,
    fun h => (reduce_times h (hd.mono fun h => h.le) ?_).trans_base ?_⟩
  · exact hd.mono fun h => (inv_pos.mpr h).le
  · exact hd.mono fun h i => by rw [app h, inv_mul_cancel_left₀ h.ne']
  · exact Bound.of_ev_eq (hd.mono fun _ => by rw [div_eq_inv_mul])
  · exact hd.mono fun h i => (app h _ _).le
  · exact Bound.of_ev_eq (hd.mono fun h => mul_div_cancel₀ _ h.ne')

/-- Mixed wave weight for target `j=l+q` and crude level `n`. -/
def weight (j q n r : ℕ) (d : ℝ) : Wt (WaveIdx 3 I) :=
  scaled (d^(q+1)) (waveWt j) ⊓ scaled (d^(n+r+1)) (waveWt n)

def level (l q r : ℕ) := l + (1 + l + r) * q

lemma target_le_level (l q r : ℕ) : l+q ≤ level l q r := by
  unfold level
  rw [add_mul,add_mul,one_mul]
  omega

variable {l j q n r : ℕ}

private lemma compare {d : ℝ} (hd : 0 < d) (hj : j = l+q) (hn : n = level l q r) :
    scaled (d^(q+1)) (waveWt j) ≤
      waveWt l ⊔ weight j q n r d (I := I) := by
  intro i
  rw [Wt.sup_apply]
  by_cases h : scaled (d^(q+1)) (waveWt j) i ≤ waveWt l i
  · exact le_max_of_le_left h
  refine le_max_of_le_right ?_
  rw [weight, Wt.inf_apply]
  refine le_min le_rfl ?_
  rw [app (pow_pos hd _)] at h
  rw [app (pow_pos hd _), app (pow_pos hd _)]
  have he (m t : ℕ) :
      waveWt (m + q*t : ℕ) i = (vsob q i)^t * waveWt m i := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, ← add_assoc, Nat.cast_add, add_comm _ (q:ℝ),
        ← vsob_mul_waveWt, Wt.mul_apply, ih, pow_succ', mul_assoc]
  have he₁ : waveWt j i = vsob q i * waveWt l i := by
    simpa [hj] using he l 1
  have hlo : 1 ≤ d^(q+1) * vsob q i :=
    le_of_not_gt fun hf => h <| by
      rw [he₁, ← mul_assoc]
      exact mul_le_of_le_one_left (waveWt _ |>.pos i).le hf.le
  calc
    _ ≤ d^(q+1) * waveWt j i * ((d^(q+1)*vsob q i)^(l+r)) :=
      le_mul_of_one_le_right
        (mul_nonneg (pow_pos hd _).le ((waveWt _).pos i).le)
        (one_le_pow₀ hlo)
    _ = _ := by
      rw [mul_pow,
        show n+r+1 = q+1+(q+1)*(l+r) by rw [hn,level]; ring,
        pow_add d (q+1), pow_mul,
        show n = j+q*(l+r) by rw [hn,level,hj]; ring, he]
      ac_rfl

variable {x : Hy (Arr (WaveIdx 3 I))} {d a : Hy ℝ}

lemma fine (hd : Ev (0 < d))
    (h : O (waveWt j) x (a / d^(q+1))) :
    O (weight j q n r d) x a :=
  reduce ((rescale (hd.mono fun h => pow_pos h _)).mpr h)
    (Ev.of_forall (by intro; exact inf_le_left))

lemma crude (hd : Ev (0 < d))
    (h : O (waveWt n) x (a / d^(n+r+1))) :
    O (weight j q n r d) x a :=
  reduce ((rescale (hd.mono fun h => pow_pos h _)).mpr h)
    (Ev.of_forall (by intro; exact inf_le_right))

lemma gain (hd : Ev (0 < d)) (hj : j = l+q) (hn : n = level l q r)
    (hl : O (waveWt l) x a)
    (h : O (weight j q n r d) x a) :
    O (waveWt j) x (a / d^(q+1)) :=
  (rescale (hd.mono fun h => pow_pos h _)).mp
    (reduce (unify hl h) (hd.mono fun h => compare h hj hn))

end Mixed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Global
