module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFlightFilm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineResetKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice

/-!
# Packet patches and symbols on a print slice

Points of interest furnish spacetime patches for the local WKB Packet
tests. Restrict the branch symbols there to symbols in our calculus,
in particular controlling their behavior along radial (non-infinitesimal)
dilations. This gives `Pane` bounds for reader, lift and velocity; likewise
for reset.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

public section
noncomputable section

open StableAttractors.Extensions
open scoped Dominance Price VDom

open Ep (K FilmKit RefTime)
open ER Packet Canon PS
open scoped Matrix Matrix.Norms.Elementwise
open scoped Accelerate

variable [Epoch]
variable {c : Tint} {p : ℋ (Canvas c)}

@[expose] section

/-- Glass for a prescription. -/
abbrev lens [Cur] (c : Tint) (v : Low) (i : ℤ) :=
  Ep.printGlass c.sender i v.lf

/-- Plot test in prescriptions. -/
structure LowArc (v : ℋ (ℝ → Low)) : Prop where
  good (t : ℋ ℝ) (ht : K.Bd 0 t) : Low.Good (v t)
  plot : Low.Plots .arc v

end

/-! ## Scope and semiclassical parameter -/

theorem radius_cases (c : Tint) : c.r = Ep.p ∨ c.r = Ep.q := by
  cases c <;> simp [Tint.r]

variable [Ladder]

theorem scope_bounds (c : Tint) : 0 < (scope c).r ∧ 0.96*(scope c).r ≤ c.x ∧
    c.x ≤ 1.04*(scope c).r ∧ 0 ≤ c.h ∧ c.h ≤ 0.005*(scope c).r := by
  dsimp only [scope]
  price only [gaps c]

theorem small (c : Tint) {h : ℋ ℝ} (hh : K.Bd 0 h) : (scope c).Small h := by
  refine hh.mono ?_
  change 0 ≤ 0.82*c.r
  price only [gaps c]

theorem small_one (c : Tint) : (scope c).Small 1 := small c (K.const_bd _)

private theorem arc_id (c : Tint) : (scope c).ArcSmall id :=
  ⟨K.plot_id _, fun _ => small c⟩

/-! ## Patch at a point of interest -/

omit [Epoch] in
theorem norm_pole : ‖pole‖ = 1 := by
  have : pole = Pi.single 0 (-1) := by
    funext i
    cases i using Fin.cases <;> simp [pole, X.cons]
  simp [this, Pi.norm_single]

variable [Ep.PrismWindow]
variable {k : ℋ (X 3)}

theorem Wide.freq_mag (hk : Wide p k) : K.Mag c.x k := by
  vdom [hk.bd, hk.ell_mag, show Ev (ell k = -k 0) from .all rfl]

theorem Wide.directed (hk : Wide p k) : Ep.AxisDirected k := by
  have h0 : Cv (Aim.dir k - pole) 0 := by
    rw [cv_zero_iff]
    dominance only [hk.dir_close]
  have h : Cv (Aim.dir k) pole := by
    simpa only [zero_add, sub_add_cancel] using h0.add (cv_const (a := pole))
  have hn := (h.norm.inv₀ (by rw [norm_pole]; exact one_ne_zero)).smul h
  change Cv (‖Aim.dir k‖⁻¹ • Aim.dir k) _ at hn
  rw [norm_pole, inv_one, one_smul] at hn
  refine hn.congr_ev ?_
  evt [hk.ell_pos] with hp
  change ‖(ell k)⁻¹ • k‖⁻¹ • ((ell k)⁻¹ • k) = _
  simp [norm_smul, abs_of_pos hp, smul_smul, hp.ne']

variable {z : ℋ Z3}

/-- Spacetime Packet patch at a slice phase point. -/
@[expose] def Region.patch (hz : Region p z) : Patch (scope c) where
  z := slice z
  ℓ := c.x
  d := c.h
  freq := hz.2.freq_mag
  pos := (scope_bounds c).1
  lower := (scope_bounds c).2.1
  upper := (scope_bounds c).2.2.1
  nonneg := (scope_bounds c).2.2.2.1
  small := (scope_bounds c).2.2.2.2

namespace Region

variable (hz : Region p z)

theorem patch_world : Here hz.patch.z.1 := (Scale.Bd.zero.cons hz.here :)

theorem patch_near {x : ℋ (X 4)} (hx : hz.patch.near x) : Here x := by
  change K.Bd (-0.02*c.r) (x - hz.patch.z.1) at hx
  vdom [hx, hz.patch_world, gaps c]

theorem patch_slope : Ep.z ≤ hz.patch.d := by
  change Ep.z ≤ c.h
  price only [height c]

theorem patch_self : hz.patch.box hz.patch.z := hz.patch.box_self

variable [Ep.FlightFilm]

theorem print (a : ℋ Bool) : Ep.PrintPatch 20 a hz.patch := by
  refine Ep.FlightFilm.print_axis ?_ hz.patch_slope hz.patch_world.tail hz.2.directed a
  price only [radius_cases c]

theorem fits {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ) :
    hz.patch.Fits (lens c v i) :=
  FilmKit.fits i (FilmKit.widen (hz.print _)) hv.lf (by norm_num)

theorem ref_fits : hz.patch.Fits (Ep.printGlass false 0 0) :=
  FilmKit.fits 0 (FilmKit.widen (hz.print false)) (c := 1) (by apply View.Band.zero) (by norm_num)

theorem arc {v : ℋ (ℝ → Low)} (hv : LowArc v) (i : ℋ ℤ) :
    hz.patch.Arc (fun t => lens c (v t) i) :=
  FilmKit.arc i (FilmKit.widen (hz.print _)) (fun t ht => (hv.good t ht).lf)
    (by norm_num) hv.plot.lf

end Region

/-! ## Slice restriction -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Region.restrict (hz : Region p z) {d : ℝ} {a : ℋ (Z4 → E)}
    (ha : hz.patch.Sym d a) :
    K.ASym c.cap d (fun y => a (slice y)) z := by
  have h : K.ASym hz.patch.cap d a (slice z) := ha _ hz.patch_self
  have ax : AxisMap (some ∘ Sum.map Fin.succ id) slice :=
    ⟨fun _ _ => (contDiffAt_const.xcons contDiffAt_fst).prodMk contDiffAt_snd,
      pd_phaseSlice 0⟩
  refine h.pullAxes _ (.all ax) ?_ (fun _ _ _ => trivial)
  rintro (i|i) j hj <;> cases hj
  · change K.g.Dom (K.val ^ c.h) (K.val ^ c.h)
    dominance only
  · change K.g.Dom (K.val ^ (-c.x)) (K.val ^ (c.h - c.x))
    dominance only [height c]

/-! ## Dilation criterion for a good slice symbol -/

omit [Epoch] in
private theorem weight_plot {w : ℝ} (hw : ∃ n : ℤ, w = 1/2 * n) (m : PlotKind) :
    K.Plot m (fun t => radial m t ^ w) := by
  cases m with
  | arc => exact Scale.Plot.const_bd (K.const_bd ((1:ℝ) ^ w))
  | laur =>
    obtain ⟨n, rfl⟩ := hw
    refine (K.plot_mono (j := n) (.inl rfl)).congr ?_
    intro t ht
    evt [ht.pos] with h
    change √t ^ n = t ^ _
    rw [Real.rpow_mul h.le, Real.rpow_intCast, Real.sqrt_eq_rpow]

/-- We need plots when frequency varies on tunes — in particular the Laurent
plot for radial dilation. Criterion for the symbols restricted from Packet,
frozen on the slice and at semiclassical parameter one. Assume patch symbol bounds,
plots in the semiclassical parameter alone, and homogeneity of half-integral
degree in (semiclassical parameter, frequency) jointly. -/
private theorem pane_of_dil (p : ℋ (Canvas c))
    (a : ℋ (ℝ → Z4 → E)) {w d : ℝ} (hw : ∃ n : ℤ, w = 1/2 * n)
    (sym : ∀ {z : ℋ Z3} (hz : Region p z) {h : ℋ ℝ}, (scope c).Small h →
      hz.patch.Sym d (a h))
    (plot : ∀ {z : ℋ Z3}, Region p z → K.Plot .arc (fun t => a t (slice z)))
    (dil : ∀ {z : ℋ Z3}, Region p z → ∀ {r h : ℋ ℝ}, (scope c).Small h →
      Ev (0 < r) → K.Mag 0 r →
      K.Negl (a (r*h) (slice (z.1, r • z.2)) - r ^ w • a h (slice z))) :
    Pane p d (fun z => a 1 (slice z)) where
  sym hz := hz.restrict (sym hz (small_one c))
  plot := by
    intro m k hk x hx
    -- Dilate both arguments back: then frequency changes only by a fine plot.
    let r := radial m
    let z : ℋ (ℝ → Z3) := fun t => (x, (r t)⁻¹ • k t)
    let z₀ : ℋ Z3 := (x, k 1)
    have hz : Region p z₀ := ⟨hx, hk.base⟩
    have hf (t : ℋ ℝ) (ht : K.PlotDom m t) : K.FineBox c.cap (z t - z₀) := by
      refine box_mk ?_ (hk.norm_fine t ht)
      change K.Fine c.h (x - x)
      simp only [sub_self]; exact Scale.Fine.zero
    have hr (t : ℋ ℝ) (ht : K.PlotDom m t) : K.Bd 0 (r t)⁻¹ := by
      simpa only [neg_zero] using (radial_mag ht).inv.1
    have main : K.Plot m (fun t => a (r t)⁻¹ (slice (z t))) := by
      refine Scale.plot_eval_box (fs := fun t y => a (r t)⁻¹ (slice y)) (b := d) ?_ ?_ ?_ hf
      · intro t ht y hy
        exact (hz.shift hy).restrict (sym _ (small c (hr t ht)))
      · intro y hy
        exact (plot (hz.shift hy)).comp (radial_inv m) hr
      · exact (Scale.Plot.const_bd hx |>.prodMk ((radial_inv m).smul hk.plot)).sub
          (.const_bd (hx.prodMk_max hk.base.bd))

    -- Scale forward, using homogeneity.
    refine ((weight_plot hw m).smul main).congr_negl ?_
    intro t ht
    have hp : Ev (0 < r t) := radial_pos ht
    refine (dil (hz.shift (hf t ht)) (small c (hr t ht)) hp (radial_mag ht)).neg.congr ?_
    evt [hp]
    rw [neg_sub, mul_inv_cancel₀ hp.ne']
    simp only [z, smul_inv_smul₀ hp.ne']
    rfl

/-! ## Lift, velocity and reader -/

variable [Ep.FlightFilm]

private theorem pane_regular (p : ℋ (Canvas c))
    {a : ℋ (Glass → ℝ → Z4 → E)} {w : ℝ} (ha : (scope c).Regular w a)
    (hw : ∃ n : ℤ, w = 1/2 * n)
    {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ) :
    Pane p (w * c.x) (fun z => a (lens c v i) 1 (slice z)) := by
  apply pane_of_dil p (a (lens c v i)) hw
  · exact fun hz _ hh => ha.sym (hz.fits hv i) hh
  · exact fun hz => ha.plot (hz.fits hv i).arc (arc_id c)
  · exact fun hz _ _ hh hp hr => (ha.dil (hz.fits hv i) hh hp hr :)

theorem lifting_pane (p : ℋ (Canvas c)) {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ) :
    Pane p 1 (lifting c v i) :=
  (pane_regular p (scope c).regular_lift ⟨-1, by norm_num⟩ hv i).mono
    (by price only [gaps c])

theorem velocity_pane (p : ℋ (Canvas c)) {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ) :
    Pane p 1 (velocity c v i) :=
  (pane_regular p (scope c).regular_vel ⟨2, by norm_num⟩ hv i).mono
    (by price only [gaps c])

theorem reader_pane (p : ℋ (Canvas c)) {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ) :
    Pane p (c.x/2) (reader c v i) :=
  (pane_regular p (scope c).regular_read ⟨1, by norm_num⟩ hv i).mono
    (by price only)

theorem reader_plot {v : ℋ (ℝ → Low)} (hv : LowArc v) (i : ℋ ℤ)
    (hz : Region p z) :
    K.Plot .arc (fun t => reader c (v t) i z) :=
  (scope c).regular_read.plot (hz.arc hv i)
    ⟨Scale.Plot.const_bd (K.const_bd 1), fun _ _ => small_one c⟩

theorem reader_sync [Ep.PrintKit]
    {v v' : ℋ Low} (hv : Low.Good v) (hv' : Low.Good v')
    {τ : RefTime} (lf : τ.Agrees Ep.lfView v.lf v'.lf)
    {i : ℋ ℤ} (hi : τ.has (Ep.mark i))
    (hz : Region p z) :
    K.Negl (reader c v i z - reader c v' (i + τ.epochs) z) := by
  let j : ℋ ℤ := i + τ.epochs
  have zero_shift : hz.patch.shift 0 = hz.patch := by simp only [Patch.shift, add_zero]
  have fit : (hz.patch.shift 0).Fits (lens c v' j) := by
    rw [zero_shift]
    exact hz.fits hv' j
  have h := (scope c).regular_read.shift (hz.fits hv i) fit (small_one c)
  rw [zero_shift] at h
  apply h
  intro x hx
  simp only [add_zero]

  -- Film sync assembles from print-base sync and invariance of (j, θ).
  intro d
  have hg := Ep.PrintKit.agrees c.sender hv.lf hv'.lf lf hi (hz.patch_near hx) d
  let axes [Cur] (k : ℤ) := ((Ep.printGlass c.sender k 0).j x, (Ep.printGlass c.sender k 0).θ x)
  have ax : K.Bd d (axes i - axes j) := by
    apply Scale.Bd.zero.congr
    evt [FilmKit.data] with hf
    dsimp only [axes]
    rw [hf.base _ i, hf.base _ j, sub_self]
  have h₂ := hg.fst.snd.prodMk hg.snd.snd
  exact ((hg.fst.fst.prodMk ax).prodMk h₂ :)

/-! ## Reset -/

variable [Ep.ResetKit]

private theorem Region.reset (hz : Region p z) : Ep.ResetEst c.r hz.patch :=
  Ep.ResetKit.est (radius_cases c) hz.patch_world hz.patch_slope hz.ref_fits

theorem page_wipe_law (p : ℋ (Canvas c)) : WipeLaw p where
  pane i _ hl := by
    apply pane_of_dil p (Ep.reset c.r i _) (w := 1) ⟨2, by norm_num⟩
    · exact fun hz _ hh => hz.reset.sym i hl hh
    · exact fun hz => hz.reset.hplot i hl (arc_id c)
    · intro z hz r h hh hp hr
      simp only [Real.rpow_one]
      exact hz.reset.dil i hl hh hp hr
  add i _ _ hl hl' _ hz := hz.reset.add i hl hl' (small_one c)
  smul i _ hl _ ht _ hz := hz.reset.smul i hl ht (small_one c)
  sync hl hl' he _ hi _ hz := hz.reset.sync hl hl' he hi (small_one c)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
