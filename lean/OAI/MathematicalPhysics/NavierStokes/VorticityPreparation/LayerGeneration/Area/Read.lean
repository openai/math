module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Area.Static.Weights
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import OAI.Analysis.Calculus.JetBounds.VectorCalculus


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Area.Static

open Set Filter VortexLayer Purify
open scoped ContDiff Topology FastVector

/-!
## Making requests

The actual request is a weighted sampling and phase change.
Prove the support and all-order jet budgets and give the
exact local horizontal formula (including the phase).
-/

section Request

/-- On U, sample at the mark and adjust for the port phase.
Specification in terms of a room side b and a mark m. -/
def stampAt (d : Rigging) (r : Ripple) (g : Target)
    (b : Bool) (m a : ℝ) (x : R3) :=
  rate d r b m (x 2) •
    (g a (put (hor x) m) * phase a (slipX d b (x 2)))

def stamp (d : Rigging) (r : Ripple) : Target →ₗ[ℝ] Target where
  toFun g a x := stampAt d r g (side d x) (nearest d (x 2)) a x
  map_add' f g := by
    funext a x
    simp only [stampAt, Pi.add_apply, add_mul, smul_add]
  map_smul' c f := by
    funext a x
    simp only [stampAt, Pi.smul_apply, smul_mul_assoc, RingHom.id_apply]
    rw [smul_comm]

def entry (d : Rigging) (y x : R3) := x ∈ d.U.dom ∧ tile d x = y

/-- Deposit a sample program in Cartesian port cells. -/
def send (d : Rigging) (r : Ripple) : Target →ₗ[ℝ] Target where
  toFun g a := emit (entry d) (stamp d r g a)
  map_add' _ _ := by funext; simp
  map_smul' _ _ := by funext; simp

/-! ### The request under a good program -/

/-- A program with a given payout in U and stocked envelopes
whose signal (derivative on carrier zero) spells the payout.
`req` is our request. -/
structure Project (d : Rigging) (r : Ripple) where
  k : ℕ
  Λ : Carriers
  f : Target
  up : Target
  g : Target
  ok : d.OK
  palette : Palette d.p Λ
  pantry : Pantry d k Λ f up g
  good : r.GoodArea d
  spell : Spell k d.p

namespace Project
variable {d : Rigging} {r : Ripple} (P : Project d r)
variable {a m : ℝ} {x y : R3} {b : Bool}

abbrev req := send d r P.g

lemma req_at (a : ℝ) : P.req a = emit (entry d) (stamp d r P.g a) := rfl

lemma home (ha : a ∈ P.Λ.base) (hx : Own d b x) (hne : P.g a (put (hor x) m) ≠ 0) :
    x ∈ room d b ∧ (a ≠ 0 → b = false) := by
  have e := hor_put (hor x) m
  rw [← room_vert e]
  exact P.pantry.support a ha (hx.vert e) (.inr hne)

lemma stamp_eq (ha : a ∈ P.Λ.base) (hx : Own d b x) (hm : Here d m (x 2)) :
    stamp d r P.g a x = stampAt d r P.g b m a x := by
  let n := nearest d (x 2)
  have hn : Here d n (x 2) := at_nearest P.ok _
  have side_ok := hx.settle (fun c => stampAt d r P.g c n a x) (fun c hc he =>
    (P.home (m := n) ha hc (fun hz => he (by simp [stampAt, hz]))).1)
  apply side_ok.trans
  by_cases e : n = m
  · rw [e]
  have zn : rate d r b n (x 2) = 0 :=
    by_contradiction fun h => e (overlap P.ok hn hm (rate_support P.ok h))
  have zm : rate d r b m (x 2) = 0 :=
    by_contradiction fun h => e (overlap P.ok hm hn (rate_support P.ok h)).symm
  simp [stampAt, zn, zm]

lemma stamp_per (ha : a ∈ P.Λ.base) : ZPer d.U.per (stamp d r P.g a) := by
  intro x
  have own := own_side d x
  have hm := at_nearest P.ok (x 2)
  have e : hor (x + d.U.per • ez) = hor x := by simp
  have ez' : (x + d.U.per • ez) 2 = x 2 + d.U.per := by simp
  rw [P.stamp_eq ha own hm, P.stamp_eq ha (own.vert e) (ez'.symm ▸ hm.period P.ok)]
  simp only [stampAt, ez', e, rate_period P.ok, slip_period P.ok, put_add_right,
    P.pantry.per a ha _]

lemma entry_point (ha : a ∈ P.Λ.base) (hx : x ∈ d.U.dom) :
    P.req a (tile d x) = stamp d r P.g a x := by
  rw [P.req_at]
  refine emit_eq ⟨x, hx, rfl⟩ (fun y hy => ?_)
  have hr : d.U.Rel y x := (P.ok.chartU.chart.rel_iff (rel_time P.ok) hy.1 hx).mpr (by
    rw [← scale_tile P.ok, ← scale_tile P.ok, hy.2])
  exact hr.eq (P.stamp_per ha)

lemma request_support (ha : a ∈ P.Λ.base)
    (hn : P.req a y ≠ 0) :
    y ∈ canvas d ∧ (a ≠ 0 → d.h * y 0 ≤ 1.1 * d.port.e) := by
  rw [P.req_at] at hn
  obtain ⟨x, ⟨_, rfl⟩, s⟩ := emit_support hn
  have hx := own_side d x
  have hm := at_nearest P.ok (x 2)
  rw [P.stamp_eq ha hx hm, stampAt, smul_ne_zero_iff, mul_ne_zero_iff] at s
  obtain ⟨hy, left⟩ := P.home ha hx s.2.1
  exact ⟨seat P.ok hy hm.1 s.1, fun hab => tile_high P.ok (left hab ▸ hy)⟩

lemma outside (ha : a ∈ P.Λ.base)
    (hy : ¬∃ x, entry d y x) :
    P.req a =ᶠ[𝓝 y] 0 := by
  filter_upwards [Metric.ball_mem_nhds y zero_lt_one] with z hz
  by_contra hn
  have hb := (P.request_support ha hn).1.2.2
  refine hy (hb.inside P.ok ?_)
  rw [← dist_eq_norm_sub, dist_comm]
  exact (Metric.mem_ball.mp hz).le

lemma request_star (ha : a ∈ P.Λ.base) :
    P.req (-a) y = star (P.req a y) := by
  rw [P.req_at, P.req_at]
  apply emit_star
  intro x
  unfold stamp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, stampAt, P.pantry.conj a ha, phase_neg,
    star_smul, star_mul', star_trivial]

/-! ### Local formula

On U's image we have one formula in a neighborhood, using a
fixed room and page. Off window it gives zero there. On window
it transfers along horizontals without deformation. -/

lemma tile_open (h : d.OK) (hx : x ∈ d.U.dom) :
    map (tile d) (𝓝 x) = 𝓝 (tile d x) := by
  have ht := rel_time h
  have hc := h.chartU.chart.toIsChart
  have hi := (hc.smooth.smooth (t := release) ⟨ht, hx⟩).hasStrictFDerivAt (by simp)
  let g := Homeomorph.smulOfNeZero (α := R3) (d.h⁻¹) (inv_ne_zero (pitch_pos h).ne')
  change map (g ∘ d.U.F release) (𝓝 x) = _
  rw [← map_map, hi.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr (hc.inv_fderiv ht hx).surjective), g.map_nhds_eq]
  rfl

lemma local_stamp (hx : x ∈ d.U.dom) (hb : Own d b x) (hm : Here d m (x 2)) :
    ∀ᶠ y in 𝓝 x, ∀ a ∈ P.Λ.base,
      P.req a (tile d y) = stampAt d r P.g b m a y := by
  filter_upwards [P.ok.chartU.chart.dom_open.eventually_mem hx, hb.loc,
    (EuclideanSpace.proj 2).continuous.continuousAt.eventually hm.open_right]
    with y hy hb' hm' a ha
  exact (P.entry_point ha hy).trans (P.stamp_eq ha hb' hm')

lemma quiet (hx : x ∈ d.U.dom) (hb : Own d b x) (hm : Here d m (x 2))
    (hw : ¬ |x 2 - m| ≤ window d) :
    ∀ᶠ y in 𝓝 (tile d x), ∀ a ∈ P.Λ.base, P.req a y = 0 := by
  rw [← tile_open P.ok hx, eventually_map]
  filter_upwards [P.local_stamp hx hb hm,
    (EuclideanSpace.proj 2).continuous.continuousAt.eventually
      (rate_cold (r := r) (b := b) P.ok hw)] with y e cold a ha
  rw [e a ha, stampAt, show rate d r b m (y 2) = 0 from cold, zero_smul]

/-- Modulated request envelopes near x equal modulated stock near y
up to c (as germs on the horizontal slices). -/
def Matches (c : ℝ) (x y : R3) : Prop :=
  ∀ᶠ u in 𝓝 0, ∀ a ∈ P.Λ.base,
    P.req a (x + put u 0) * wave a (x + put u 0) =
    c • (P.g a (y + put u 0) * wave a (y + put u 0))

lemma horizontal (hx : x ∈ d.U.dom) (hb : Own d b x) (hm : Here d m (x 2)) :
    P.Matches (rate d r b m (x 2)) (tile d x) (put (hor x) m) := by
  by_cases hw : |x 2 - m| ≤ window d
  swap
  · filter_upwards [pan.eventually (P.quiet hx hb hm hw)] with u e a ha
    rw [e a ha, (rate_cold P.ok hw).self_of_nhds, zero_mul, Pi.zero_apply, zero_smul]
  filter_upwards [pan_tile P.ok hx hm.1 hw, pan.eventually (P.local_stamp hx hb hm),
    pan.eventually hb.loc] with u htile he hu a ha
  rw [← htile.2, he a ha, stampAt,
    show put (hor x) m + put u 0 = put (hor (x + put u 0)) m by simp [← put_add]]
  by_cases hz : P.g a (put (hor (x + put u 0)) m) = 0
  · rw [hz]; simp
  rw [smul_mul_assoc, mul_assoc, phase_wave (slip_tile P.ok (P.home ha hu hz).1)]
  simp [wave]

/-! ### Jet budget

Cost in chart axes (width = radius): horizontal price of stock;
z-only rate and phase, controlled by mask and slope estimates
respectively. Then transfer to Cartesian via chart jet bounds.
-/

abbrev radius (d : Rigging) := d.h * d.p.κ ^ (-0.9807 : ℝ)
abbrev cost (d : Rigging) := d.p.D ^ (0.99 : ℝ)

lemma horizontal_axes (h : d.OK) :
    ‖hor.comp (d.U.ax release)‖ * radius d ≤ width d.p := by
  have h₁ := hor.opNorm_comp_le (d.U.ax release)
  have h₂ := h.chartU.chart.toIsChart.norm_ax (rel_time h)
  payfund [norm_hor_le_one, h₁, h₂, cell_scale h, h.pitch]

lemma vertical_axes (h : d.OK) :
    ‖(EuclideanSpace.proj 2).comp (d.U.ax release)‖ * radius d ≤ unit d := by
  let R := d.U.R release
  let L : R3 →L[ℝ] ℝ := EuclideanSpace.proj 2
  have e : L.comp (d.U.ax release) = R • ((R ^ 3)⁻¹ • L) := by
    ext y : 1
    rfl
  rw [e, norm_smul, norm_smul]
  have n : ‖L‖ ≤ 1 := norm_euc_proj_le 2
  payfund [n, cell_scale h, h.pitch]

lemma latitude (h : d.OK) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {k : ℕ} {C : ℝ} (hf : JetBoundAt k 2 (unit d) f (x 2) C) :
    JetBoundAt k 2 (radius d) (fun y => f ((x + d.U.ax release y) 2)) 0 C := by
  refine JetBoundAt.pull (a := x 2) (f := f) ((EuclideanSpace.proj 2).comp (d.U.ax release))
    ?_ (vertical_axes h)
  rwa [map_zero, add_zero]

lemma stamp_jet (ha : a ∈ P.Λ.base) (hm : Mark d m)
    (hw : |x 2 - m| ≤ window d) (k : ℕ) :
    JetBoundAt k 2 (radius d)
      (fun y => stampAt d r P.g b m a (x + d.U.ax release y)) 0 (cost d) := by
  have base : JetBoundAt k 2 (radius d)
      (fun y => P.g a (put (hor (x + d.U.ax release y)) m)) 0 (d.p.tierBudget 221000) := by
    simp_rw [map_add]
    exact JetBoundAt.pull (a := hor x) (hor.comp (d.U.ax release))
      (P.pantry.budget a ha m k _ trivial) (horizontal_axes P.ok)
  have fac := latitude (x := x) P.ok (rate_jet (b := b) P.ok P.good hm k)
  have modulate := latitude (x := x) P.ok (slip_phase (b := b) P.ok hm hw k (P.palette.freq _ ha))
  exact (fac.smul (base.mul modulate)).weaken (by payfund [])

abbrev request_width (d : Rigging) := d.p.κ ^ (-0.981 : ℝ)

lemma cartesian (h : d.OK) (hx : x ∈ d.U.dom)
    {f : R3 → ℂ} {k : ℕ}
    (hf : JetBoundAt k 2 (radius d) (fun y => f (tile d (x + d.U.ax release y))) 0 (cost d)) :
    JetBoundAt k 2 (request_width d) f (tile d x) (cost d) := by
  let v y := f (d.h⁻¹ • y)
  have j := h.chartU.chart.jet_physical (rel_time h) hx (v := v) le_rfl
    (by payfund [h.pitch]) (by payfund [h.pitch]) hf
  rw [← scale_tile h] at j
  have e : (fun y => v (d.h • y)) = f := funext fun y =>
    congrArg f (inv_smul_smul₀ (pitch_pos h).ne' _)
  rw [← e]
  exact j.precomp_smul (pitch_pos h).le (by payfund [h.pitch])

lemma budget (ha : a ∈ P.Λ.base) (k : ℕ) :
    JetBoundOn k 2 (request_width d) (P.req a) univ (cost d) := by
  have zero (y : R3) : JetBoundAt k 2 (request_width d) (0 : R3 → ℂ) y (cost d) :=
    JetBoundAt.zero.weaken (by payfund [])
  intro y _
  by_cases hy : ∃ x, entry d y x
  swap
  · exact (zero y).congr (P.outside ha hy)
  obtain ⟨x, hx, rfl⟩ := hy
  have hb := own_side d x
  have hm := at_nearest P.ok (x 2)
  by_cases hw : |x 2 - nearest d (x 2)| ≤ window d
  swap
  · exact (zero _).congr ((P.quiet hx hb hm hw).mono (fun _ h => h a ha))
  apply cartesian P.ok hx
  have c : Tendsto (fun y => x + d.U.ax release y) (𝓝 0) (𝓝 x) := by
    simpa using! ((continuous_const (y := x)).add (d.U.ax release).continuous).tendsto 0
  exact (P.stamp_jet (b := side d x) ha hm.1 hw k).congr
    (c.eventually ((P.local_stamp hx hb hm).mono (fun _ h => h a ha)))

lemma request :
    RequestOK d.p d.port (canvas d) P.Λ.base P.req where
  budget _ := P.budget
  conj _ h _ := P.request_star h
  support _ h _ := P.request_support h

end Project

end Request

/-!
## Calibration

We have exact recovery on each window up to a scalar weight and
freezing to the mark. Thanks to normalization its integral against
area on a full page gives the desired message to high accuracy
(the only sources of error are freezing and the horizontal
variation of area).
-/

section Read

namespace Project

variable {d : Rigging} {r : Ripple}
variable (P : Project d r)
variable {x : R3} {a m : ℝ} {b : Bool}

/-- The message in U. -/
abbrev goal := letter (profile P.Λ P.up)

/-- Horizontal curl signal. -/
abbrev C := signal P.Λ.base P.req

/-! ### Signal estimates -/

lemma C_jet : JetBoundOn 2 1 1 P.C univ (d.p.D ^ (0.9 : ℝ)) := by
  intro x _
  let w := d.p.P⁻¹
  have j : JetBoundAt 2 2 w P.C x (d.p.D ^ (0.92 : ℝ)) := by
    unfold C signal
    refine (JetBoundAt.sum (B := fun _ => d.p.D ^ (0.93 : ℝ)) ?_).weaken ?_
    · intro a ha
      have env : JetBoundAt 2 2 w
          (fun y => if a = 0 then partialDeriv 0 (P.req 0) y else P.req a y) x
            (d.p.D ^ (0.95 : ℝ)) := by
        by_cases e : a = 0
        · subst a
          simp only [↓reduceIte]
          refine (((P.budget ha 3 x trivial).partialDeriv 0 (by payfund [])).shrink
            (by payfund [])).weaken ?_
          norm_num [pdCost]
          payfund []
        · simp only [ite_eq_right e]
          exact ((P.budget ha 2 x trivial).shrink (by payfund [])).weaken (by payfund [])
      have wave_ok : JetBoundAt 2 2 w (wave a) x 3 :=
        wave_jet (by payfund []) (by payfund [P.palette.freq a ha])
      refine ((env.mul wave_ok).map Complex.reCLM).weaken ?_
      rw [Complex.reCLM_norm]
      payfund []
    · rw [Finset.sum_const, nsmul_eq_mul]
      payfund [Tuned.few (listOK P.palette)]
  refine (((j.lower 1).scale (show 1 ≤ 10 * d.p.P by payfund [])).shrink ?_).weaken ?_
  · norm_num; payfund []
  · payfund []

lemma letter_jet : JetBoundOn 1 1 1 (letter P.C) univ 1 := by
  intro x _
  have j := P.C_jet x trivial
  refine (JetBoundAt.of_coord_three
    (A := pdCost 1 1 1 * (d.p.D ^ (0.9 : ℝ))) ?_).weaken (by norm_num; payfund [])
  intro i
  fin_cases i
  · exact j.partialDeriv 1 zero_lt_one
  · exact (j.partialDeriv 0 zero_lt_one).neg
  · exact (j.order (by decide)).weaken (by norm_num; payfund [])

/-! ### Message variation -/

abbrev scale (d : Rigging) := (d.p.tierBudget 222000)⁻¹

lemma soft : Soft d.p (scale d) (d.p.tierBudget 221000) := by
  exact ⟨by payfund [], by payfund [], by payfund []⟩

lemma goal_jet (x : R3) :
    DJetAt 1 (scale d) P.goal x (d.p.tierBudget 171000) :=
  ((P.spell P.palette P.pantry.lift.letters soft).letter x trivial).order (Nat.succ_pos _)

lemma goal_cont : Continuous P.goal :=
  continuous_iff_continuousAt.mpr fun x => ((P.goal_jet x).smooth soft.1.ne').continuousAt

lemma goal_support (hb : Own d b x) (hn : P.goal x ≠ 0) : x ∈ room d b := by
  contrapose! hn
  refine letter_zero ?_
  filter_upwards [hb.loc, room_closed.isOpen_compl.eventually_mem hn] with y own hy
  exact profile_zero fun a ha => not_ne_iff.mp fun ne => hy (P.pantry.support a ha own (.inl ne)).1

lemma freeze (hm : Here d m (x 2)) :
    ‖P.goal (put (hor x) m) - P.goal x‖ ≤ d.p.V ^ (-1 : ℝ) := by
  refine (stretch_mvt soft.1.ne' (fun z _ => P.goal_jet z)).trans ?_
  have e : put (hor x) m - x = (m - x 2) • ez := by
    apply coord_ext <;> simp
  rw [e, map_smul, vertScale_ez, norm_smul, norm_smul, norm_ez, Real.norm_eq_abs, abs_sub_comm]
  payfund [hm.2, span_range P.ok, P.ok.pitch]

/-! ### Decoding -/

/-- The x-derivative on carrier zero reads the low desired profile,
while higher carriers are read directly. -/
lemma decode {y : R3} {c : ℝ} (h : P.Matches c x y) :
    P.C x = c * profile P.Λ P.up y := by
  rw [C, signal, profile, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have read :
      (if a = 0 then partialDeriv 0 (P.req 0) x else P.req a x) * wave a x =
        c • (P.up a y * wave a y) := by
    split
    next e =>
      subst a
      have low : ∀ᶠ u in 𝓝 0,
          P.req 0 (x + put u 0) = c • P.g 0 (y + put u 0) :=
        h.mono (fun _ hu => by simpa [wave] using hu _ ha)
      suffices partialDeriv 0 (P.req 0) x = c • P.up 0 y by simp [this, wave]
      refine (Pantry.axis_deriv ((P.budget ha 1).contDiff.differentiable (by simp)) x 0).unique
        (((P.pantry.low y).const_smul c).congr_of_eventuallyEq ?_)
      exact Pantry.focus (P := fun v => P.req 0 (x + v) = c • P.g 0 (y + v)) low (by decide)
    next e =>
      simpa [P.pantry.high a e] using h.self_of_nhds a ha
  rw [read]
  simp

/-- Readback as a *letter*, since the formula is exact
on horizontal slices. -/
lemma read (hx : x ∈ d.U.dom) (hb : Own d b x) (hm : Here d m (x 2)) :
    letter P.C (tile d x) = rate d r b m (x 2) • P.goal (put (hor x) m) := by
  apply Pantry.letter_slice (P.C_jet.contDiff.differentiable (by simp))
    ((smooth_profile P.pantry.lift.smooth).differentiable (by simp))
  filter_upwards [(P.horizontal hx hb hm).eventually_nhds] with u hu
  apply P.decode
  have t : Tendsto (fun v => u + v) (𝓝 0) (𝓝 u) := (map_add_left_nhds_zero u).le
  filter_upwards [t.eventually hu] with v hv
  have e : put (u + v) 0 = put u 0 + put v 0 := by simp [← put_add]
  simpa only [e, add_assoc] using hv

/-! ### Page estimate -/

def loss (x : R3) :=
  ink d (r.area d) (letter P.C) x - P.goal x

lemma loss_cont : ContinuousOn P.loss d.U.dom :=
  ((charge_cont P.ok P.good).smul
    (P.letter_jet.contDiff.continuous.comp_continuousOn
      (fun _ hx => ContinuousAt.continuousWithinAt (tile_open P.ok hx).le))).sub
    P.goal_cont.continuousOn

lemma size (hx : x ∈ d.U.dom) :
    ‖P.loss x‖ ≤ d.p.E := by
  unfold loss ink
  apply (norm_sub_le ..).trans
  change ‖charge d r x • _‖ + _ ≤ _
  rw [norm_smul]
  payfund [charge_bounds P.ok P.good hx,
    (P.letter_jet (tile d x) trivial).norm_le, (P.goal_jet x).norm_le]

/-- Approximate loss by mean-zero model. -/
lemma model (hx : x ∈ d.U.dom) (hb : Own d b x) (hm : Here d m (x 2)) :
    ‖P.loss x - (charge d r (axis d b (x 2)) * rate d r b m (x 2) - 1) • P.goal (put (hor x) m)‖ ≤
      d.p.D := by
  have err : ‖((charge d r x - charge d r (axis d b (x 2))) * rate d r b m (x 2)) •
      P.goal (put (hor x) m)‖ ≤ d.p.V ^ (-0.3 : ℝ) := by
    by_cases hz : P.goal (put (hor x) m) = 0
    · rw [hz, smul_zero, norm_zero]; payfund []
    have home := P.goal_support (hb.vert (hor_put (hor x) m)) hz
    have hr : x ∈ room d b := (room_vert (hor_put (hor x) m)).mp home
    rw [norm_smul, norm_mul]
    have rate_bound := (rate_jet (z := x 2) (b := b) P.ok P.good hm.1 0).norm_le
    payfund [charge_axis P.ok P.good hr, rate_bound, (P.goal_jet (put (hor x) m)).norm_le]
  rw [loss, ink, P.read hx hb hm, smul_smul, sub_smul, one_smul,
    sub_sub_sub_comm, ← sub_smul, ← sub_mul]
  exact (norm_sub_le ..).trans ((add_le_add err
    ((norm_sub_rev ..).le.trans (P.freeze hm))).trans (by payfund []))

variable {X : R2} {s t : ℝ}

lemma line_cont (hd : MapsTo (put X) (Icc s t) d.U.dom) :
    ContinuousOn (fun z => P.loss (put X z)) (Icc s t) :=
  P.loss_cont.comp (continuous_put.comp (continuous_const.prodMk continuous_id)).continuousOn hd

lemma full (hm : Mark d m) (hd : MapsTo (put X) (Icc (lo d m) (hi d m)) d.U.dom) :
    ‖∫ z in lo d m..hi d m, P.loss (put X z)‖ ≤ d.p.D * d.span := by
  let b := side d (put X m)
  let f (z : ℝ) := charge d r (axis d b z) * rate d r b m z
  let g (z : ℝ) := (f z - 1) • P.goal (put X m)
  have fc : Continuous f := (axis_charge_cont P.ok P.good).mul (rate_cont P.ok P.good hm)
  have gc : Continuous g := (fc.sub continuous_const).smul continuous_const
  have len : hi d m - lo d m = d.span := by unfold lo hi; ring
  have gz : ∫ z in lo d m..hi d m, g z = 0 := by
    unfold g
    rw [intervalIntegral.integral_smul_const,
      intervalIntegral.integral_sub (fc.intervalIntegrable ..) (intervalIntegrable_const),
      intervalIntegral.integral_const, len, normalize P.ok P.good hm, smul_eq_mul, mul_one,
      sub_self, zero_smul]
  have cmp := compare_cell (B := d.p.D) (sequence P.ok m) (P.line_cont hd) gc.continuousOn
  rw [gz, norm_zero, add_zero, len] at cmp
  refine cmp (fun z hz => ?_)
  have hb : Own d b (put X z) := (own_side d _).vert (by simp)
  simpa only [hor_put, put_2, f, g] using P.model (hd hz) hb (on_page P.ok hm hz)

/-! ### Interval test

Allow endpoint fees for partial pages. `till`: start on page boundary.
`total`: prepend an initial partial page.
-/

abbrev fee (p : TierBudgets) := p.V ^ (-1.27 : ℝ) / 2

lemma short (hst : s ≤ t) (hl : t - s ≤ d.span) (hd : MapsTo (put X) (Icc s t) d.U.dom) :
    ‖∫ z in s..t, P.loss (put X z)‖ ≤ d.p.D * (t - s) + fee d.p := by
  have hh : uIoc s t ⊆ Icc s t := uIoc_of_le hst ▸ Ioc_subset_Icc_self
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun z hz => P.size (hd (hh hz)))).trans
  payfund [sub_nonneg.mpr hst, hl, span_range P.ok, P.ok.pitch]

def Start (d : Rigging) (s : ℝ) : Prop :=
  ∃ m, Mark d m ∧ s = lo d m

lemma start_next (hm : Mark d m) : Start d (hi d m) :=
  ⟨_, hm.next, by unfold hi lo; ring⟩

lemma till (hst : s ≤ t) (hd : MapsTo (put X) (Icc s t) d.U.dom) (hs : Start d s) :
    ‖∫ z in s..t, P.loss (put X z)‖ ≤ d.p.D * (t - s) + fee d.p := by
  apply concat (span_pos P.ok) hst (P.line_cont hd) (Start d) hs
  rintro a ha ⟨m, hm, rfl⟩ u hu he
  have hd' := hd.mono_left (Icc_subset_Icc ha he)
  constructor
  · simpa using P.short (le_add_of_nonneg_right hu.1) (by simpa using hu.2) hd'
  · rintro rfl
    rw [show lo d m + d.span = hi d m by unfold lo hi; ring] at hd' ⊢
    exact ⟨start_next hm, P.full hm hd'⟩

lemma total (hst : s ≤ t) (hd : MapsTo (put X) (Icc s t) d.U.dom) :
    ‖∫ z in s..t, P.loss (put X z)‖ ≤ d.p.D * (t - s) + d.p.V ^ (-1.27 : ℝ) := by
  let cut := hi d (nearest d s)
  have hc : s ≤ cut := (nearest_page P.ok s).2
  have hl : cut - s ≤ d.span :=
    (sub_le_sub_left (nearest_page P.ok s).1 cut).trans (le_of_eq (by unfold cut lo hi; ring))
  rcases le_total t cut with ht | ht
  · exact (P.short hst ((sub_le_sub_right ht _).trans hl) hd).trans
      (add_le_add le_rfl (by payfund []))
  exact (recentre (P.line_cont hd) hc ht
    (P.short hc hl (hd.mono_left (Icc_subset_Icc le_rfl ht)))
    (P.till ht (hd.mono_left (Icc_subset_Icc hc le_rfl))
      (start_next (at_nearest P.ok s).1))).trans (le_of_eq (by unfold fee; ring))

theorem paint : Painted d P.k P.Λ (r.area d) P.f P.up (letter P.C) where
  toLifted := P.pantry.lift
  jet := P.letter_jet
  calibrate x l hl hd := by
    have h : MapsTo (put (hor x)) (Icc (x 2 + 0) (x 2 + l)) d.U.dom := by
      intro z hz
      rw [← add_sub_cancel (x 2) z, put_add_right, put_hor]
      exact hd _ ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    have g := P.total (by simpa using hl.1) h
    rw [← intervalIntegral.integral_comp_add_left] at g
    simp_rw [put_add_right, put_hor] at g
    rwa [add_zero, add_sub_cancel_left] at g

end Project

end Read

end VorticityPreparation.LayerGeneration.Area.Static

namespace VorticityPreparation.LayerGeneration.Area

open Set VortexLayer Static

/-- Static programming theorem. -/
theorem program (k : ℕ) :
    ∀ᶠ p in funded, ∀ d : Rigging, d.p = p → d.OK →
    ∃ K : Set R3, Purify.CanvasOK d.p d.port K ∧ Dock d K ∧
      ∀ r : Ripple, r.OK d → ∀ Λ : Carriers, Palette d.p Λ →
        ∃ g : Scheme, g.Good d k Λ r K := by
  filter_upwards [spell k, Bind.price k] with p sp hp
  rintro d rfl ok
  refine ⟨canvas d, (canvas_good d).1, (canvas_good d).2, ?_⟩
  intro r ripple Λ palette
  let P f hf : Project d r :=
    { k, Λ, f, up := upload d f, g := stock d f, ok, palette
      pantry := pantry ok hp palette hf, good := ripple.good, spell := sp }
  refine ⟨⟨upload d, (send d r).comp (stock d)⟩, ?_⟩
  exact ⟨fun f hf => (P f hf).request, fun f hf => (P f hf).paint⟩

end VorticityPreparation.LayerGeneration.Area

end

end OAI.MathematicalPhysics.NavierStokes
