module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase.Open
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Fit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Conormal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Erasing the launch pulse

Produce the Melt by feeding the aligned exterior and pulse into
the erasure program. Use the conformal normal-coordinate identity
from alignment near the annulus, so the thin covectors fit
the cones well enough even on the narrowest scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

section
open scoped RealLinear

open Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

-- Avoid costly delta during instance unification

attribute [local irreducible] Matrix.det

attribute [local irreducible] warp slope openUp

open Ultra Matrix
open scoped Real

open scoped Price Tips

open Years Align Canvas

def inside (x : X) : Prop := 1 * rad (sp x) < π / 2
def Ω (x : X) := Canvas.factor 1 x ^ 2
def boost (x : X) := (Ω x)⁻¹

lemma inside_zero : inside 0 := by
  simp [inside, Real.pi_pos]

lemma smooth_Ω [Canvas.API] : ContDiff ℝ ∞ Ω :=
  (Canvas.API.smooth_factor.comp (contDiff_const.prodMk contDiff_id)).pow _

lemma smooth_boost [Canvas.API] {x} (hx : inside x) : ContDiffAt ℝ ∞ boost x :=
  smooth_Ω.contDiffAt.inv (pow_pos (factor_pos one_pos hx) _).ne'

lemma center : phys 1 emptyMetric 0 = eta 4 := by
  simp [phys, factor, emptyMetric_zero]

variable [Request] [Design]

section
variable [Moment]

structure Window : Prop where
  small : r0 < 0.01
  gap : 10^6 * r1 < r0
  sparse : 10^8 * m < r0
  tiny : h < 0.5
  log : 0 ≤ maxSq

lemma Window.spaced (w : Window) : Spaced := by
  rw [Spaced]
  rlinear [w.gap, r1_pos]

structure Placement (x : X) : Prop where
  central : x ∈ central
  outer : x ∈ short
  far : r0 / 1000 ≤ rad (sp x)
  time : r0 / 2 ≤ x 0
  spark : x ∈ sparkSlab
  front : |u x| ≤ r0 / 100
  inside : inside x

lemma Window.place (w : Window) {x} (hx : x ∈ wide) : Placement x := by
  have a : plus (-4) ≤ x 0 ∧ x 0 ≤ plus 4 :=
    ⟨plus_le.mpr (abs_lt.mp hx.1).1.le, le_plus.mpr (abs_lt.mp hx.1).2.le⟩
  have h : |ρ x| ≤ 84 := by rlinear [wide_rad hx]
  have b : plus (-84) ≤ rad (sp x) ∧ rad (sp x) ≤ plus 84 :=
    ⟨plus_le.mpr (abs_le.mp h).1, le_plus.mpr (abs_le.mp h).2⟩
  constructor <;>
    rlinear (expand := [plus, short, central, u, inside, sparkSlab, slab])
      [a, b, w.small, w.gap, r1_pos, Real.two_le_pi]

def LocalVac (g : Loft) : Prop :=
  ∀ x ∈ wide, Valid 1 ∞ g x

lemma LocalVac.fresh [Canvas.API] [PDE.Ein.Reduction] (w : Window) {g}
    (hg : LocalVac g) : Fresh (phys 1 g) := by
  have h {x} (hx : x ∈ wide) :=
    Canvas.API.phys_regular (hg x hx).toBasic (w.place hx).inside
  intro x hx
  have r : Regular (phys 1 g) x := {
    contDiffAt := (h hx).1
    det_ne := (h hx).2.det_ne
    eventually_isSymm := (wide_open.eventually_mem hx).mono fun _ hy => (h hy).2.isSymm
  }
  refine ⟨r, (stress_zero r).mpr ?_⟩
  simpa only [one_pow, mul_one] using (hg x hx).ricci (w.place hx).inside

end

section
variable [Scene] [Sparse]

lemma window : Ev Window := by
  have a : Ev (r0 < 0.01 ∧ 10^6 * r1 < r0 ∧ 10^8 * m < r0 ∧ h < 0.5 ∧ 1 ≤ r1 / m) := by price []
  exact a.mono fun a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, Real.log_nonneg a.2.2.2.2⟩

namespace Test
open scoped Ultra.Auction
variable (t : Test)

lemma placed : Ev (Placement (t.x t.point)) :=
  (window.and t.here).mono fun a => a.1.place a.2

lemma clock : Exact t.spot cr (fun z => t.x z 0) :=
  ⟨t.time_cost, by
    aprice [t.placed.mono fun p => p.time, t.bank.cost_r, t.bank.positive cr]⟩

abbrev centerSpot : Spot X := ⟨t.bank, t.x t.point⟩

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma track {f : Hy (X → F)} {c} (h : Paid t.centerSpot c f) :
    Paid t.spot c (fun z => f (t.x z)) :=
  t.x_cost.up.next h

lemma bump (s : Hy E) (f : Hy (E → F)) (h : AllJetAt b0 m f s) :
    Paid ⟨t.bank, s⟩ pulseSize f := by
  intro k
  refine ⟨(h k).cd, ?_⟩
  change jnorm k f s ≲[cheap] t.bank.cost (cm / cj)
  price [(h k).bound, t.bank.div cm cj, t.bank.cost_j, t.bank.cost_m]

lemma landmark {f : Hy (X → M4)}
    (h : AllJetAt .base (M ^ (0.4 : ℝ)) f (t.x t.point)) :
    Paid t.centerSpot cr f := by
  intro k
  refine ⟨(h k).cd, ?_⟩
  price [(h k).bound, t.bank.cost_r]

variable [Canvas.API]

lemma boost_cost : Paid t.centerSpot 1 boost :=
  Paid.one_iff.mpr (AllJetAt.of_near (smooth_boost inside_zero) t.x_zero)

lemma phys_cost {g f : Hy Loft} {c}
    (h : Paid t.centerSpot c (fun x => g x - f x)) :
    Paid t.centerSpot c (fun x => phys 1 g x - phys 1 f x) := by
  have a := one_mul c ▸ (t.boost_cost.smul h)
  simp only [smul_sub] at a
  exact a

variable {g f : Hy Loft} {b : Hy (X → ℝ)} {μ : Hy ℝ}

lemma far (h : Alignment g f b μ) :
    Paid t.centerSpot pulseSize (fun x => phys 1 g x - phys 1 f x) :=
  t.phys_cost (t.bump _ _ (h.far (t.placed.mono fun p => ⟨p.outer, p.far⟩)))

lemma fill_diff (h : Alignment g f b μ) :
    Paid t.centerSpot cr (fun x => phys 1 f x - phys 1 emptyMetric x) :=
  t.phys_cost (t.landmark (h.fill_close (t.placed.mono fun p => p.outer)))

omit [Canvas.API] in
lemma normal_germ (h : Alignment g f b μ) :
    Ev (∀ᶠ z in 𝓝 t.point,
      phys 1 f (t.x z) *ᵥ t.x z = b (t.x z) • (eta 4 *ᵥ t.x z)) := by
  filter_upwards [t.near, window, h.centered] with i a w c
  exact a.mono fun _ ha => c.normal _ (w.place ha.2).central

variable [EmptyAPI]

omit [Request] [Design] [Scene] [Sparse] in
private lemma smooth_base : ContDiffAt ℝ ∞ (phys 1 emptyMetric) 0 :=
  (smooth_boost inside_zero).smul EmptyAPI.smooth.contDiffAt

lemma body (h : Alignment g f b μ) : Paid t.centerSpot 1 (phys 1 g) := by
  have a : Paid t.centerSpot 1 (phys 1 emptyMetric) :=
    Paid.one_iff.mpr (AllJetAt.of_near smooth_base t.x_zero)
  refine (((t.far h).add ((t.fill_diff h).add a)).up).congr ?_
  exact .of_forall (.of_forall fun _ => by simp only [sub_add_cancel])

lemma close_fill (h : Alignment g f b μ) :
    Close t.spot (fun z => phys 1 f (t.x z)) := by
  have a : Close t.spot (fun z => phys 1 emptyMetric (t.x z)) := by
    unfold Close
    rw [← center]
    exact t.x_cost.up.post_center (by simpa using t.x_cost) smooth_base t.x_zero
  exact a.step (t.track (t.fill_diff h))

lemma normal_size (h : Alignment g f b μ) :
    Paid t.spot cr (fun z => b (t.x z) - 1) := by
  have a := ((t.close_fill h).diff.mv t.x_cost).idx 0
  refine (a.neg.div t.clock).up.congr ?_
  filter_upwards [t.normal_germ h, t.near, window] with i e d w
  filter_upwards [e, d] with z he hz
  have hp := half_pos r0_pos |>.trans_le (w.place hz.2).time
  rw [sub_mulVec, he, eta_act, eq_div_iff hp.ne']
  simp only [Pi.sub_apply, Pi.smul_apply, clk_0, smul_eq_mul]
  ring

lemma aligned_d (h : Alignment g f b μ) :
    Paid t.spot 1 (fun z => grad (phys 1 g) (t.x z)) :=
  t.track (Paid.pi fun i => ((t.body h).deri.ev (Paid.std (Energy.unit i))).up)

omit [EmptyAPI] in
lemma pulse_cost {z : Hy Loft} (hs : Spark g f z) (ha : t.Active) :
    Paid t.spot pulseSize (fun v => phys 1 z (t.x v) - phys 1 g (t.x v)) := by
  have u := t.u_cost.jets.mono ha
  have c := hs.rel (t.placed.mono fun p => ⟨p.spark, p.front⟩)
  have a := c.comp (t.x_cost.up.just.mono_budget cheap_le) (.of_forall rfl)
    (fun _ => u.mono_budget cheap_le)
  exact (((t.track t.boost_cost).smul (t.bump _ _ a)).up).every
    (.of_forall fun _ => (smul_sub ..).symm)

lemma input (h : Alignment g f b μ) {z : Hy Loft}
    (hs : Spark g f z)
    (hg : Ev (t.p.flat = phys 1 g))
    (hz : Ev (t.p.pulse = phys 1 z))
    (hd : Ev t.p.Seeds) : Input t (fun v => b (t.x v)) := by
  have df : Paid t.spot pulseSize (fun v => t.p.flat (t.x v) - phys 1 f (t.x v)) :=
    (t.track (t.far h)).every (hg.mono fun e _ => by rw [e])
  exact {
    seeds := hd
    base := (t.close_fill h).step df.up
    base_d := (t.aligned_d h).every (hg.mono fun e _ => by rw [e])
    pulse ha := (t.pulse_cost hs ha).every ((hg.and hz).mono fun e _ => by rw [e.1, e.2])
    near_one := t.normal_size h
    normal := (df.mv t.x_cost).up.congr ((t.normal_germ h).mono fun a => a.mono fun _ e => by
      dsimp only; rw [sub_mulVec, e])
  }

end Test

omit [Sparse] in
private lemma swap_ext {g g' f : Hy Loft} {b : Hy (X → ℝ)} {μ}
    (h : Alignment g' f b μ) (e : Ev (g = g')) : Alignment g f b μ :=
  { h with
    far a := (h.far a).congr (e.mono fun d => by rw [d])
    annular a c := (h.annular a c).congr (e.mono fun d => by rw [d])
    leading a c := (h.leading a c).congr (e.mono fun d => by rw [d]) }

variable [Arenas] [ArenaAPI]

omit [Sparse] in
lemma ext_aligned {g : Hy Loft} (hg : Exterior g) :
    Alignment g arena.fill arena.gauss arena.mass := by
  rcases hg with h|h
  · exact swap_ext (ArenaAPI.alignment .cap) h
  · exact swap_ext (ArenaAPI.alignment (.seed .past)) h

lemma ext_vac {g : Hy Loft} (hg : Exterior g) : Ev (LocalVac g) := by
  obtain ⟨u, he⟩ : ∃ u, Ev (g = arena.ext u) := by
    rcases hg with h|h
    · exact ⟨.cap, h⟩
    · exact ⟨.seed .past, h⟩
  have hu : u.bottomRadius Arenas.δ ≤ 12000 := by
    cases u
    · simp only [Use.bottomRadius]; rlinear [ArenaAPI.δ_pos]
    · exact le_rfl
  filter_upwards [window, he, ArenaAPI.valid u] with i w e h
  rw [e]
  intro x hx
  apply h x (w.place hx).outer
  rlinear [mul_le_mul_of_nonneg_left hu m_pos.le, w.sparse, (w.place hx).far, m_pos]

end

variable [Dial]
section
open SmoothBranching.Extensions
variable [Moment]

def job (g : Loft) (z : Batch) (q : Control) : Program where
  flat := phys 1 g
  pulse := phys 1 (z q)
  knob := Real.smoothTransition (4 * q.1 - 3)
  k := Real.smoothTransition (10 * q.1 - 6) * √maxSq

def thaw (g : Loft) (z : Batch) (q : Control) : Loft :=
  coat 1 (job g z q).out

lemma job_range (w : Window) (g z q) : Range (job g z q) where
  knob := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  scale := by
    simp only [job, mul_pow, Real.sq_sqrt w.log]
    exact mul_le_of_le_one_left w.log
      (pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _))
  either := by
    rcases le_total q.1 0.75 with h|h
    · exact .inl (Real.smoothTransition.zero_of_nonpos (by rlinear [h]))
    right
    simp only [job]
    rw [Real.smoothTransition.one_of_one_le (by rlinear [h]), one_mul, Real.sq_sqrt w.log]

lemma job_stop (g z q) (h : (q : Control).1 ≤ 0.6) : (job g z q).k = 0 := by
  simp only [job]
  rw [Real.smoothTransition.zero_of_nonpos (by rlinear [h]), zero_mul]

variable {x : X}

omit [Dial] in
lemma bed_bounds (hx : x ∈ bed) :
    τ x ∈ Set.Icc (-0.01) 0.01 ∧ ρ x ∈ Set.Icc (-8) 0.25 := by
  simp only [Set.mem_Icc, τ, ρ, ← plus_le, ← le_plus]
  rlinear (expand := [bed, rim, plus, χ]) [hx]

omit [Dial] in
lemma bed_site (hx : x ∈ bed) : x ∈ site := by
  rlinear (expand := [site]) [bed_bounds hx]

variable [PDE.Dust.API] {g : Loft} {z : Batch} {q : Control}

lemma thaw_agree (w : Window) (h : (job g z q).Runs) (hx : x ∈ bed)
    (he : q.1 = 1 ∨ rad (sp x) ≤ r0 - 7*r1) : thaw g z q x = z q x := by
  have a : (job g z q).knob = 1 ∨ ρ x ≤ -7 :=
    he.imp (fun e => Real.smoothTransition.one_of_one_le (by rlinear [e]))
      (fun e => le_plus.mp (by rlinear (expand := [χ, plus]) [e]))
  rw [thaw, coat, h.agree (site_sub (bed_site hx)) a]
  exact coat_phys one_pos (w.place (site_wide (bed_site hx))).inside

variable [Canvas.API]

lemma thaw_valid [PDE.Dust.Barrier] [PDE.FinitePropagation] [PDE.Ein.Reduction]
    (w : Window) (h : (job g z q).Runs) (hx : x ∈ bed) :
    Valid 1 ∞ (thaw g z q) x := by
  have hs := bed_site hx
  have a := neighborhood_open.eventually_mem (site_sub hs)
  refine Canvas.API.valid_coat one_pos (by decide) le_rfl (w.place (site_wide hs)).inside
    (a.mono fun _ hy => (h.solved hy).regular_G.contDiffAt) (a.mono fun _ hy => h.sliced_out hy) ?_
  rw [one_pow, mul_one]
  exact h.vacuum hs (by rlinear [bed_bounds hx]) (by rlinear [bed_bounds hx])

lemma thaw_varies (w : Window) (hv : Varies sparkSlab z)
    (h : ∀ q ∈ controlSet, (job g z q).Runs) : Varies bed (thaw g z) := by
  intro q hq x hx
  have hm : Program.Motion (𝓝[controlSet] q) q (job g z) := {
    flat y hy := ((h q hq).flat.regular hy).contDiffAt.tendsCAt
    pulse y hy := (smooth_boost (w.place hy).inside).tendsCAt.smul
      (hv q hq y (w.place hy).spark)
    knob := (Real.smoothTransition.continuous.comp
      ((continuous_const.mul continuous_fst).sub continuous_const)).continuousWithinAt
    k := ((Real.smoothTransition.continuous.comp
      ((continuous_const.mul continuous_fst).sub continuous_const)).mul
        continuous_const).continuousWithinAt
  }
  exact smooth_Ω.contDiffAt.tendsCAt.smul
    (hm.out (h q hq) (Eventually.mono self_mem_nhdsWithin h)
      (site_wide (bed_site hx)) (forward_T w.spaced _ (site_sub (bed_site hx))))

end

variable [Scene] [Sparse]

omit [Dial] in
private lemma bed_here {x : Hy X} (hx : Ev (x ∈ bed)) : Here b1 x ∧ Front x := by
  have a := (window.and hx).mono fun h => h.1.place (site_wide (bed_site h.2))
  exact ⟨⟨a.mono (fun h => h.spark), r0_unit'⟩,
    a.mono fun h => by rlinear [h.front, r0_pos]⟩

omit [Dial] [Sparse] in
lemma chart_front (x : Hy X) :
    AllJetAt b1 (w x) (fun y => u (chart x y)) 0 := by
  have a : AllJetAt b1 (w x) (fun _ : X => u x) 0 :=
    AllJetAt.const (.of_le (.of_forall (norm_nonneg _)) (.of_forall (abs_u_le_w x)))
  have b : AllJetAt b1 (w x) (fun _ : X => w x) 0 :=
    AllJetAt.const (by price [])
  have c : AllJetAt b1 1 (fun y : X => y) 0 := AllJetAt.id (by price [])
  simp only [u_chart]
  exact a.add ((b.mul (c.apply 0)).mono (by price []))

variable [Canvas.API] [PDE.Dust.API]

lemma thaw_price {g : Hy Loft} {z : Hy Batch} {q : Hy Control}
    (h : Admissible (job g z q))
    {f : Hy (X → X)} {s : Hy X} (hs : Ev (f s ∈ bed))
    (hf : AllJetAt b1 1 f s)
    (hu : Ev (q.1 ≤ 0.6) ∨ AllJetAt b1 (w (f s)) (fun v => u (f v)) s) :
    AllJetAt b1 m (fun v => thaw g z q (f v) - g (f v)) s := by
  have a := h.out (hs.mono fun hs => site_sub (bed_site hs)) hf
    (hu.imp_left fun e => e.mono (job_stop _ _ _))
  have n : Ev (‖f s‖ ≤ 1) := by
    filter_upwards [hs, window] with i hx w
    rw [← tx_sp (f s), norm_tx, Real.norm_eq_abs]
    rlinear (expand := [bed, rim]) [hx, w.small, w.gap, norm_le_rad (sp (f s))]
  obtain ⟨_, hn⟩ := exists_near_of_norm_le n
  have d := hf.comp_left (AllJetAt.of_near smooth_Ω.contDiffAt hn)
  have r := d.smul a
  simp only [one_mul] at r
  refine r.congr ?_
  filter_upwards [hs, window, (hf 0).cd] with i hx w c
  filter_upwards [c.continuousAt.eventually (wide_open.eventually_mem (site_wide (bed_site hx)))]
    with v hv
  rw [smul_sub]
  exact congrArg₂ (· - ·) rfl (coat_phys one_pos (w.place hv).inside).symm

variable [Arenas] [ArenaAPI] [EmptyAPI] [PDE.Ein.Reduction]

omit [PDE.Dust.API] in
lemma job_good {g : Hy Loft} {z : Hy Batch} {q : Hy Control}
    (hg : Exterior g) (hs : Spark g arena.fill (z q)) :
    Admissible (job g z q) := by
  have d : Ev (job g z q).Seeds := by
    filter_upwards [window, ext_vac hg, hs.valid] with i w a b
    exact ⟨a.fresh w, LocalVac.fresh w (fun x hx => b x (w.place hx).spark), w.spaced, w.tiny⟩
  refine ⟨d, window.mono (fun w => job_range w ..), ?_⟩
  intro t ht
  have e : Ev (t.p = job g z q) := .of_forall (by intro; rw [ht])
  refine ⟨_, t.input (ext_aligned hg) hs
    (e.mono fun h => by rw [h]; rfl) (e.mono fun h => by rw [h]; rfl) ?_⟩
  rw [ht]
  exact d

variable [PDE.Dust.Barrier] [PDE.FinitePropagation]

lemma melts : Melts where
  deform {g z} hg hv hs := by
    have hr : Ev (∀ q ∈ controlSet, (job g z q).Runs) :=
      ev_forall.mpr fun q => ev_imp.mpr fun hq => (job_good hg (hs q hq)).runs
    refine ⟨thaw g z, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · filter_upwards [window, hr] with i w h q hq x hx
      exact thaw_valid w (h q hq) hx
    · filter_upwards [window, hv, hr] with i w v h
      exact thaw_varies w v h
    · filter_upwards [window, hr] with i w h q hq x hx
      exact thaw_agree w (h q hq) hx
    · intro q x hx
      obtain ⟨a, b⟩ := bed_here hx.right
      refine Con.of_front a b (thaw_price (job_good hg (hs q hx.left))
        ?_ (a.chart_jet b) (.inr ?_))
      · simpa only [chart_zero] using hx.right
      · simp only [chart_zero]
        exact chart_front x
    · intro q x hx
      exact thaw_price (job_good hg (hs q hx.left)) hx.right.left
        (bed_here hx.right.left).1.id_jet (.inl hx.right.right)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Launch.Erase.melts

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase
