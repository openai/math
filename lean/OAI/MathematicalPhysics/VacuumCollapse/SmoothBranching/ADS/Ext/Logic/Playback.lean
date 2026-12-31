module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.BRawReel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Helpers
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Rendering the many-clock engine

We verify the renderer (`RenderTheory`). This proof has two sides.

1. **Finite** calculations are transportable on grammatical inputs:
   formal Einstein density in jets (including inversion, square root),
   projections and operators. Even though the engine can receive
   partially written data, this transport succeeds coefficientwise through
   a lower set of *degrees*.
2. **Infinite** Picard limit: transport not automatic. To make it
   renderable we give the renderer an input scale (one suffices,
   used also for spacetime derivatives) and rate. Associate to the
   renderer an auxiliary very cheap (large negative) tariff. The engine
   estimates for this tariff make even the partial-data version work
   with a predetermined rendering budget.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Playback

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Ultra

section
variable [Zoom] {α : Type} {ι : α → Type} {σ : Type} {D : Set (MI σ)}

/-! ## Jet arithmetic along a lower set

For relating Einstein polynomials on series, use the algebraic relation
`Reflects` (pair coefficients across the zoom, on the lower set).
The right-hand series varies over the ultrafilter.
-/

theorem half : Reads (EE.half : KC) EE.half := by
  simp only [EE.half, eq_ratCast, Rat.cast_inv, Rat.cast_ofNat]
  exact (Reads.ofNat 2).inv (by norm_num)

section
variable [Finite σ] (hd : MI.Down D)
include hd

def rel : EE.Rel (Series σ KC) (UIdx → Series σ ℂ) where
  r _ a b := Series.Reflects D a (b inferInstance)
  mono h _ := h
  add h h' := h.add h'
  neg h := h.neg
  zero := .zero
  one := .one
  mul h h' := h.mul h' hd
  half := by
    let π := Pi.evalRingHom (fun _ : UIdx => Series σ ℂ)
    have e : ∀ i, (EE.half : UIdx → Series σ ℂ) i = Series.C EE.half :=
      fun i => (EE.map_half (π i)).trans (EE.map_half (Series.C : ℂ →+* Series σ ℂ)).symm
    simp only [e]
    rw [← EE.map_half (Series.C (σ := σ) (R := KC))]
    exact .C half

-- Bare coefficient projection under definitional equality can accidentally
-- try to reduce large polynomial expressions.

def tick {R : Type} (a : Series σ R) (n : MI σ) := a n

def cell {R : Type} (a : Matrix (Fin 4) (Fin 4) (Series σ R))
    (i j : Fin 4) (n : MI σ) := a i j n

theorem coeff {a b} (h : (rel hd).r 0 a b) {n} (hn : n ∈ D) :
    Reads (tick a n) (tick (b inferInstance) n) :=
  h hn

theorem mat_coeff {a : Matrix (Fin 4) (Fin 4) (Series σ KC)} {b}
    (h : (rel hd).mat_pi 0 a b) (i j) {n} (hn : n ∈ D) :
    Reads (cell a i j n) (cell (b inferInstance) i j n) :=
  coeff hd (h i j) hn

theorem rel_C {a} {b : Hy ℂ} (h : Reads a b) :
    (rel hd).r 0 (Series.C a) (fun i => Series.C (@b i)) :=
  Series.Reflects.C h

variable {U} {f : Meter σ ι} {g : Hy (MeterR σ ι)}

theorem via_pack (h : ∀ z ∈ U, ∀ x : Hy (ClocksR ι × K4R), Reads z x →
    (rel hd).mat_pi 0 (pack f z) (fun i => packR (@g i) (@x i))) :
    f.RendersOn D g U :=
  fun _ hn _ hz _ hx i j => h _ hz _ hx i j hn

theorem rel_point {v : Series σ (Scalar ι)} {u : Hy (Series σ (ScalarR ι))}
    (h : v.RendersOn D u U) {z} {x : Hy (ClocksR ι × K4R)}
    (hz : z ∈ U) (hx : Reads z x) :
    (rel hd).r 0 (point v z) (fun i => pointR (@u i) (@x i)) :=
  fun _ hn => h hn hz hx

theorem rel_pack (h : f.RendersOn D g U)
    {z} {x : Hy (ClocksR ι × K4R)} (hz : z ∈ U) (hx : Reads z x) :
    (rel hd).mat_pi 0 (pack f z) (fun i => packR (@g i) (@x i)) :=
  fun i j _ hn => h hn hz hx i j

omit [Zoom] hd in
theorem upperR_apply (g : MeterR σ ι) (n : MI σ) (x) (i j : Fin 4) :
    upperR g n x i j = cell (Series.invMIt n.size (Series.C (g 0 x).det⁻¹) (packR g x)) i j n :=
  rfl

omit hd in
theorem upper_cell (f : Meter σ ι) (n : MI σ) (z) (i j : Fin 4) :
    upper f n z i j = cell (Series.invMIt n.size (Series.C (f 0 z).det⁻¹) (pack f z)) i j n :=
  upper_apply ..

theorem render_upper (h : f.RendersOn D g U)
    (hne : ∀ z ∈ U, (f 0 z).det ≠ 0) :
    (upper f).RendersOn D (upperR g) U := by
  intro n hn z hz x hx i j
  have hb := h (hd.mem hn (zero_le (a := n))) hz hx
  have hi := hb.det.inv (hne z hz)
  simp only [upper_cell, upperR_apply]
  have e := (rel hd).invMIt_pi n.size (rel_C hd hi)
    (rel_pack hd h hz hx)
  exact mat_coeff hd e i j hn

omit [Zoom] hd in
theorem volumeR_apply (g : MeterR σ ι) (n : MI σ) (x) :
    volumeR g n x = tick
      (Series.volMIt n.size (Series.C EE.half) (Series.C (g 0 x).det⁻¹)
        (Series.C (Render.csqrt (-(g 0 x).det))) (packR g x)) n :=
  rfl

omit hd in
theorem volume_tick (f : Meter σ ι) (n : MI σ) (z) :
    volume f n z = tick
      (Series.volMIt n.size (Series.C EE.half) (Series.C (f 0 z).det⁻¹)
        (Series.C (KC.sqrt (-(f 0 z).det))) (pack f z)) n :=
  volume_apply ..

omit hd in
theorem nonzero {a : KC} (h : a.re < 0) : a ≠ 0 :=
  fun e => h.ne (by rw [e, KC.zero_re])

theorem render_volume (h : f.RendersOn D g U)
    (hneg : ∀ z ∈ U, (f 0 z).det.re < 0) :
    (volume f).RendersOn D (volumeR g) U := by
  intro n hn z hz x hx
  have hb := (h (hd.mem hn (zero_le (a := n))) hz hx).det
  have hi := hb.inv (nonzero (hneg z hz))
  have hv := hb.neg.csqrt (by rw [KC.neg_re]; exact neg_pos.mpr (hneg z hz))
  simp only [volume_tick, volumeR_apply]
  have e := (rel hd).volMIt_pi n.size (rel_C hd half) (rel_C hd hi)
    (rel_C hd hv) (rel_pack hd h hz hx)
  exact coeff hd e hn

end

/-! ## Space-time jets -/

theorem dir (k : Fin 4) : Reads (Pi.single k 1 : K4) (Pi.single k 1) := by
  intro j
  by_cases h : j = k
  · subst j
    simp only [Pi.single_eq_same]
    exact .one
  · simp only [Pi.single_eq_of_ne h]
    exact .zero

omit [Zoom] in
theorem packR_dens [Finite σ] (g : MeterR σ ι) (s : ℝ) (t : ℂ) (x) :
    packR (densR s t g) x =
    EE.density (Series.C t) (pointR (volumeR g) x) (packR g x) (packR (upperR g) x)
      (fun k => packR (dxMeterR s k g) x)
      (fun k l => packR (dxMeterR s k (dxMeterR s l g)) x) :=
  rfl

section

variable [Finite α] [∀ a, Finite (ι a)] [RawTheory]
variable {f : Meter σ ι} {g : Hy (MeterR σ ι)} {w : ℝ}

theorem regular_dx (hu : ∀ n ∈ D, UniformZ w (f n))
    (k : Fin 4) : ∀ n ∈ D, UniformZ w (dxMeter k f n) :=
  fun n hn => uniform_matrix.mpr fun i j => (uniform_matrix.mp (hu n hn) i j).dx k

variable [TransferTheory] [FilterTheory]

theorem render_dx (h : f.Renders D g) (hu : ∀ n ∈ D, UniformZ w (f n))
    {s : Hy ℝ} (hs : RenderCost.Scale s w)
    (k : Fin 4) : (dxMeter k f).Renders D (dxMeterR s k g) := by
  intro n hn z _ x hx i j
  have hh := ((uniform_matrix.mp (hu n hn) i j).freeze z.1).hol z.2
  exact hs.reads_difZ (g := fun y => g n (x.1, y) i j)
    (fun _ _ _ hy => h hn trivial (hx.fst.pair hy) i j) hh hx.snd (dir k)

theorem render_dens [Finite σ] (hd : MI.Down D) (h : f.Renders D g)
    (hneg : ∀ z, (f 0 z).det.re < 0) (hu : ∀ n ∈ D, UniformZ w (f n))
    {Λ} {t : Hy ℂ} {s : Hy ℝ} (ht : Reads Λ t) (hs : RenderCost.Scale s w) :
    (dens Λ f).Renders D (densR s t g) := by
  apply via_pack hd
  intro z hz x hx
  simp only [pack_dens, packR_dens]
  have d := render_dx h hu hs
  exact (rel hd).density_pi
    (rel_C hd ht)
    (rel_point hd (render_volume hd h (fun y _ => hneg y)) hz hx)
    (rel_pack hd h hz hx)
    (rel_pack hd (render_upper hd h (fun y _ => nonzero (hneg y))) hz hx)
    (fun k => rel_pack hd (d k) hz hx)
    (fun k l => rel_pack hd (render_dx (d l) (regular_dx hu l) hs k) hz hx)

end

/-- Coefficientwise rendering commutes with assembling the waves. -/
theorem stitch_play [Finite α] {f : Meter σ ι} {m : Hy (MeterR σ ι)}
    {y : Threads σ ι} {t : Hy (ThreadsR σ ι)}
    (hf : f.Renders D m) (hy : ∀ a, (y a).Renders D (t a)) :
    (stitch f y).Renders D (stitchR m t) := by
  intro n hn z hz x hx
  let := Fintype.ofFinite α
  rw [stitch_apply]
  change Reads _ ((m n + ∑ a, t a n) x)
  simp only [Pi.add_apply, Finset.sum_apply]
  exact (hf hn hz hx).add (Reads.sum fun a _ => hy a hn hz hx)

section

variable [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]

def recover (f g : MeterR σ ι) : MeterR σ ι :=
  ⟨fun n => Clocks.beforeR Set.univ (f n) - g n⟩

/-- Recovering a correction from densities. -/
theorem recovery [RenderIntegrationTheory] {f g k : Meter σ ι} {f' g' : Hy (MeterR σ ι)}
    (hf : f.Renders D f') (hg : g.Renders D g')
    (hk : ∀ n ∈ D, Clocks.before Set.univ (f n) = g n + k n) :
    k.Renders D (recover f' g') := by
  intro n hn z hz x hx
  rw [← add_sub_cancel_left (g n) (k n), ← hk n hn]
  exact ((hf hn).allSnd.beforeR Set.univ hz hx).sub (hg hn hz hx)

end

/-! ## Universal cheap tariff -/

variable [Finite σ]

def cheap (D : Set (MI σ)) (w : ℝ) :=
  Tariff.linear D (-(10^10 * w)) (10000 * w)

omit [Zoom] in
theorem cheap_upper {w : ℝ} (hw : 0 < w) {n : MI σ} (hn : n ≠ 0) :
    (cheap D w).p n + (0+w) ≤ -(10^8 * w) := by
  have h : (1 : ℝ) ≤ n.size := by
    exact_mod_cast Nat.succ_le_iff.mpr (MI.size_pos.mpr hn)
  simp only [cheap, Tariff.linear]
  linarith only [mul_le_mul_of_nonneg_left h hw.le, hw]

omit [Zoom] in
theorem cheap_lower {w : ℝ} (hw : 0 < w) {n : MI σ} (p : ℝ) :
    p - ((10^10 * n.size : ℕ) : ℝ) * w ≤ (cheap D w).p n + p := by
  simp only [cheap, Tariff.linear]
  push_cast
  linarith only [hw]

section
variable [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]
variable {β : Type} {F : Frame σ β ι} {L : β → Loom ι}
  {g : β → Meter σ ι} {seed : β → Threads σ ι}
  {b : β} {l : Hy (LoomR ι)} {c : Hy RenderCost}
  {m : Hy (MeterR σ ι)} {s : Hy (ThreadsR σ ι)}
  (h : Ready F L g seed)
  (r : Renderable F D b (L b) (g b) (seed b) l c m s)

include h r

theorem funded : Funds F b (cheap D F.w) (g b) (seed b) where
  valid := Tariff.linear_valid r.down h.works.width_pos le_rfl
  sub := r.sub
  paid _ hn hn' := (r.price hn hn').mono <|
    le_trans (by gcongr; exact le_add_of_nonneg_right h.works.width_pos.le)
      (cheap_upper h.works.width_pos hn')
  weighed := h.works.weighed fun a _ hn hn' =>
    (r.seed_price hn hn' a).mono (cheap_upper h.works.width_pos hn')

variable [Theory]

/-- Coefficient errors meet the predetermined budget of `LoomR.solve`. -/
theorem accurate {n} (hn : n ∈ D) (j : ℕ) (a) :
    Price (j * F.gain - ((10^10 * n.size : ℕ) : ℝ) * F.w)
      ((L b).trial (g b) (seed b) j a n - (L b).solve (g b) (seed b) a n) := by
  by_cases hn' : n = 0
  · rw [hn', Loom.trial_head, Loom.solve_zero, sub_self]
    exact Price.zero
  have p := (h.correct.bound (funded h r)).error j a hn hn'
  rw [← neg_sub ((L b).solve _ _ _ n)]
  exact (p.mono (cheap_lower h.works.width_pos _)).neg

/-! ## Playback -/

variable [RawTheory] [TransferTheory] [FilterTheory]

omit [Theory] in
theorem stitched_density {y : β → Threads σ ι} (hy : ThreadOK F y)
    {t : Hy (ThreadsR σ ι)} (ry : ∀ a, (y b a).Renders D (t a)) :
    (dens (L b).Λ (stitch (g b) (y b))).Renders D
      (densR c.scale l.Λ (stitchR m t)) :=
  render_dens r.down (stitch_play r.meter ry)
    (fun z => by rw [hy.stitch_zero]; exact (h.ground.star b z).negative)
    (fun _ hn => h.works.uniform_stitch h.ground hy (r.sub hn) b)
    r.loom.lambda r.clean.scale

variable [RenderIntegrationTheory]

/-- Finite trial step. `ThreadOK` gives just the operator inputs that
are covered by the implementation. `turn_eq` lets us use the raw
formula also at degree zero. -/
theorem turn {y : β → Threads σ ι} (hy : ThreadOK F y)
    {t : Hy (ThreadsR σ ι)} (ry : ∀ a, (y b a).Renders D (t a)) (a) :
    ((L b).turn (g b) (seed b) (y b) a).Renders D (l.turn c m s t a) := by
  intro n hn z hz x hx
  have hf := r.sub hn
  have op := r.loom.ops a
  have hc := op.C ((hy.yok hf a).sane b) (ry a hn)
  have gram := h.works.master.ok_dens (fun b => (L b).Λ) h.works.lambda
      (h.works.fits_stitch h.ground hy) hf
  have proj := (stitched_density h r hy ry hn).allSnd.projR a
  have ht := op.T (h.works.sane_proj hf gram b a) proj
  rw [h.correct.turn_eq hy hf, Loom.rawTurn_apply]
  exact ((r.threads a hn hz hx).add (hc hz hx)).sub (ht hz hx)

theorem trial (j : ℕ) (a) :
    ((L b).trial (g b) (seed b) j a).Renders D (l.trial c m s j a) := by
  induction j generalizing a with
  | zero =>
      rw [Loom.trial_zero]
      exact Series.RendersOn.zero
  | succ j ih =>
      rw [Loom.trial_succ]
      exact turn h r (h.correct.trial_ok j) ih a

theorem solve (a) :
    ((L b).solve (g b) (seed b) a).Renders D (l.solve c m s a) :=
  fun n hn => r.clean.limit_models (budget := 10^10*n.size)
    (u := fun j => l.trial c m s j a n)
    (fun j => trial h r j a hn) (fun j z _ => accurate h r hn j a z)

theorem success : (L b).Rendered (g b) (seed b) D l c m s := by
  have hs := solve h r
  have hf : ((L b).fabric (g b) (seed b)).Renders D (l.fabric c m s) :=
    stitch_play r.meter hs
  have hd : (dens (L b).Λ ((L b).fabric (g b) (seed b))).Renders D
      (densR c.scale l.Λ (l.fabric c m s)) :=
    stitched_density h r h.correct.solve_ok hs
  have hg z := (h.ground.star b z).negative
  have hneg (z) (_ : z ∈ Set.univ) :
      ((L b).fabric (g b) (seed b) 0 z).det.re < 0 := by
    rw [Loom.fabric_zero]
    exact hg z
  refine
    { trial := trial h r
      solve := hs
      fabric := hf
      upper := render_upper r.down hf (fun z hz => nonzero (hneg z hz))
      volume := render_volume r.down hf hneg
      dens := hd
      corr := ?_ }
  exact recovery hd
    (render_dens r.down r.meter hg
      (fun _ hn => h.ground.uniform h.works (r.sub hn) b) r.loom.lambda r.clean.scale)
    (fun _ hn => h.correct.effective (r.sub hn) b)

end

end

theorem provider [RawTheory] [Theory] [TransferTheory] [FilterTheory]
    [RenderIntegrationTheory] : RenderTheory where
  upper hd := render_upper hd
  volume hd := render_volume hd
  dens hd := render_dens hd
  render h := fun r => success h r

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Logic.Playback.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Playback
