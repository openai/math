module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.PlateKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBump
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Building a conormal density and its quadrature

On a `Shot`, and for pixel forces with our cap and path control
(`Channel`), we get in particular

* `Channel.density` (conormal density good for Ret)
* `Channel.resonates` (near characteristic, value from original pixel)
* `Channel.synth` (associated Ret forcing agrees with mesh sum `blend`)

"Agreement" as usual through negligible error.

The total phase decomposition (`Seated.total`) suggests coordinates:
η the extra frequency normal to screen. Holding event fixed this
is graded by beam-A mesh coordinate ρ (`slider`), separately
for each sign. Demodulating the pixel force leads to our density
in (event, η) space; for each sign `seed` before smoothing and
`strip` after. We get joint cap by testing fine line shifts.
Only one sign contributes at resonance (η small).

The mesh oversamples even the oscillatory factor. We trade the
smooth density back for the raw pixel force only *after* quadrature.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

public section
noncomputable section

open scoped Dominance EvRW Price VDom

open Ep (K l)
open ER Packet Canon PS
open scoped Accelerate
open Set

variable {c : Tint} {ι : Type}

/-! ## Abstract force channels -/

@[expose] section
variable [Epoch]

/-- Seat and mode with arbitrary unit-budget payload. -/
structure Shot (q : ℋ (Seat c)) (k : ℋ (X 3)) (b : ℋ Glyph) : Prop where
  seated : Seated q
  wide : Wide q.page k
  unit : UnitInk c b

/-- Valid and based at this seat. -/
structure Exhibit (q : ℋ (Seat c)) (m : ℋ Pixel) : Prop where
  valid : Pixel.Valid m c
  base : Ev (m.base = q.blank)

/-- A force channel, before building its conormal density.
We can use a vector of forces since the comparison will need
several together. Estimates here on `kernel`, demodulated and rescaled. -/
structure Channel [Fintype ι] (q : ℋ (Seat c)) (d : ℝ) (f : ℋ (Forces ι)) : Prop where
  sym {m : ℋ Pixel} (hm : Exhibit q m) {x : ℋ (X 4)} (hx : Here x) :
    K.Sym c.h d (kernel f m) x
  plot {s : PlotKind} {m : ℋ (ℝ → Pixel)}
      (hm : ∀ t : ℋ ℝ, K.PlotDom s t → Exhibit q (m t))
      (hp : Pixel.Path s m)
      {x : ℋ (X 4)} (hx : Here x) :
    K.Plot s (fun t => kernel f (m t) x)
  mute {m : ℋ Pixel} (hm : Exhibit q m) {x : ℋ (X 4)} (hx : Here x)
      (no : ¬ Pixel.Hit m x) :
    K.Negl (kernel f m x)

end

/-! ## Frequency window -/

theorem window_bd (x : ℋ ℝ) : K.Bd 0 (window x) := by
  have : Ev (window x ∈ Icc (0 : ℝ) 1) := .all ⟨window.nonneg, window.le_one⟩
  vdom [this]

theorem window_support {x : ℝ} (h : window x ≠ 0) : x ∈ Icc 0.55 1.45 := by
  have : dist x 1 < 0.45 :=
    lt_of_not_ge fun hh => h (window.zero_of_le_dist hh)
  rw [Real.dist_eq] at this
  price only [this]

theorem count_mag : K.Mag 1 (count : ℋ ℝ) := by
  have h1 : Ev (1 < K.val) := by vdom []
  have h : Ev ((count : ℝ) ∈ Icc K.val (K.val + 1)) := by
    evt [h1]
    exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by price)).le⟩
  vdom [h, h1]

theorem count_pos [Cur] : 0 < count := Nat.ceil_pos.mpr K.pos

theorem mesh_card : K.Bd 1 (mesh.card : ℋ ℝ) := by
  simp only [mesh, Finset.card_range]
  exact count_mag.1

theorem mesh_zero : Ev (0 ∈ mesh) :=
  Ev.all (Finset.mem_range.mpr count_pos)

theorem rho_icc {j : ℋ ℕ} (hj : Ev (j ∈ mesh)) : Ev (rho j ∈ Icc 0.5 1.5) := by
  evt [hj]
  have : j < count := Finset.mem_range.mp hj
  unfold rho
  price only [this]

private abbrev step [Cur] : ℝ := (count : ℝ)⁻¹

private theorem step_bd : K.Bd (-1) step := count_mag.inv.1

section

variable [Epoch] {q : ℋ (Seat c)} {k : ℋ (X 3)} {b : ℋ Glyph}
variable {x : ℋ (X 4)} {p r : ℋ (X 4 × ℝ)} {σ : ℋ Bool}

/-! ## Samples -/

theorem Seated.weight_bd [Ladder] (hq : Seated q) (j : ℋ ℕ) : K.Bd 0 (q.weight j) := by
  unfold Seat.weight
  dominance +defeq only [step_bd, count_mag, hq.mag, window_bd (rho j), gaps c]

namespace Shot
variable (s : Shot q k b)
include s

omit s in
private theorem atom_left (hk : Wide q.page k) (b : ℋ Glyph) (σ : ℋ Bool) (j : ℋ ℕ) :
    Ev ((q.sample k b σ j).atom false =
      ⟨q.aim.L * rho j / K.val ^ c.x,
        fun y => ex (q.aim.L * rho j * q.imprint y) * (q.cut false y : ℂ)⟩) := by
  evt [hk.ell_pos, hk.pos] with hk hp
  have id : sign σ * (ell k * (sign σ * rho j / q.lam k)) = q.aim.L * rho j := by
    unfold Seat.lam Canvas.lam sign
    split <;> field_simp
  unfold Seat.sample
  rw [← id]
  have ext (a : FlashAtom) (p : Glyph) (h : a.p = p) : a = ⟨a.ω, p⟩ := by subst p; rfl
  refine ext _ _ ?_
  funext y
  exact q.pix_p _ _ _ _ _ _

/-- A atom independent of mode and sign. -/
theorem sample_left (σ : ℋ Bool) (j : ℋ ℕ) :
    Ev ((q.sample k b σ j).atom false = q.left j) := by
  evt [atom_left s.wide b σ j, atom_left s.seated.central 0 true j] with h h'
  exact h.trans h'.symm

private theorem sample_size (σ : ℋ Bool) {j : ℋ ℕ} (hj : Ev (j ∈ mesh)) :
    K.Mag 0 (sign σ * rho j / q.lam k) := by
  have hm : K.Mag 0 (rho j) := by vdom [rho_icc hj]
  dominance +defeq only [hm, s.wide.lam_mag, sign_mag σ]

variable [Ladder] [ShortRoutes] [Ep.Photo] [Anchor] [Ep.TiltKit] [Ep.SightKit]

theorem sample_amp (σ : ℋ Bool) {j : ℋ ℕ} (hj : Ev (j ∈ mesh))
    (i : Bool) (y : ℋ (X 3)) :
    K.Sym (c.x - c.rf) 0 (((q.sample k b σ j).atom i).amp c (q.dir i)) y :=
  s.seated.atom_cap s.wide b σ (s.sample_size σ hj) s.unit i y

variable [Ep.PrintKit]

theorem pix (σ : ℋ Bool) {ν : ℋ ℝ} (hv : K.Mag 0 ν) :
    Exhibit q (q.pix k b σ ν) :=
  ⟨s.seated.valid s.wide b σ hv s.unit (Ep.PrintKit.clean_nom _).regular, .all rfl⟩

theorem sample (σ : ℋ Bool) {j : ℋ ℕ} (hj : Ev (j ∈ mesh)) :
    Exhibit q (q.sample k b σ j) :=
  s.pix σ (s.sample_size σ hj)

end Shot

/-! ## Coordinates of the window -/

theorem Shot.inside (s : Shot q k b) (h : Ev (window (q.slider k σ p) ≠ 0)) :
    K.Mag 0 (q.nu k p) := by
  have hs := h.mono (fun h => window_support h)
  have hm : K.Mag 0 (q.slider k σ p) := by vdom [hs]
  unfold Seat.slider at hm
  dominance +defeq only [hm, s.wide.lam_mag, sign_mag σ]

private theorem shift_left {p : ℋ (X 4 × ℝ)} (hp : K.Fine c.h p) : K.Fine c.h p.1 :=
  hp.map (ContinuousLinearMap.fst ℝ _ _)

variable [Ladder] [ShortRoutes] [Ep.Photo] [Anchor] [Ep.TiltKit] [Ep.SightKit]

theorem Seated.mu_plot (hq : Seated q) {m : PlotKind} {k : ℋ (ℝ → X 3)}
    (hk : Tune q.page m k)
    {y : ℋ (ℝ → X 4)} (hx : Here x) (hy : K.Plot m y)
    (near : ∀ t : ℋ ℝ, K.PlotDom m t → K.Fine c.h (y t - x)) :
    K.Plot m (fun t => q.mu (Aim.dir (k t), y t)) := by
  refine fixed_eval q.mu (Aim.dir (k 1), x) (d := c.h) (b := 0)
    (hk.dir_plot.prodMk hy) ?_ ?_
  · intro t ht
    exact Scale.FineBox.fine (fun
      | .inl i => (hk.fine_angle t ht).box i
      | .inr i => (near t ht).box i)
  · intro z hz
    have hd : Around pole (Aim.dir (k 1)) := hk.base.dir_here
    have h := hd.pair hx.around
    apply Gauge.Sym.kcost (hq.mu_cap _) (by price only [height c])
    exact h.trans (hz.bd.mono (by price only [height c]))

namespace Shot

variable (s : Shot q k b)
include s

theorem mu_close (hx : Here x) : K.Bd (-0.7*l) (q.mu (Aim.dir k, x) - 1) :=
  s.seated.mu_close (Around.pair s.wide.dir_here hx.around)

theorem mu_icc (hx : Here x) : Ev (q.mu (Aim.dir k, x) ∈ Icc 0.99 1.01) := by
  vdom [s.mu_close hx]

private theorem nu_shift (hp : Here p.1) (hr : K.Fine c.h (r - p)) :
    K.Bd (-0.7*l) (q.nu k r - q.nu k p) := by
  have h : Here r.1 := hp.shift_fine (shift_left hr :)
  have hf : K.Fine c.h (r.2 - p.2) := hr.map (ContinuousLinearMap.snd ℝ _ _)
  unfold Seat.nu
  vdom [s.mu_close hp, s.mu_close h, hf, height c]

private theorem slider_shift (hp : Here p.1) (hr : K.Fine c.h (r - p)) :
    K.Fine 0 (q.slider k σ r - q.slider k σ p) := by
  simp only [Seat.slider, ← mul_sub]
  dominance +defeq only [sign_mag σ, s.wide.lam_mag, s.nu_shift hp hr]

/-- Resonance: only positive sign, cutoff one. -/
theorem resonance (hp : Here p.1) (tiny : K.Fine 0 p.2) :
    K.Mag 0 (q.nu k p) ∧
    Ev (window (q.slider k true p) = 1 ∧ window (q.slider k false p) = 0) := by
  have hn : Ev (q.nu k p ∈ Icc 0.98 1.02) := by
    unfold Seat.nu
    vdom [s.mu_icc hp, tiny]
  refine ⟨by vdom [hn], ?_⟩
  evt [hn, s.wide.lam_icc] with hn hl
  simp only [Seat.slider, Seat.lam, sign, Bool.false_eq_true, ↓reduceIte]
  constructor
  · apply window.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    change _ ≤ (0.30 : ℝ)
    price only [hn, hl]
  · by_contra ne
    price only [window_support ne, hn, hl]

theorem resonant [Ep.PrintKit] (hp : Here p.1) (tiny : K.Fine 0 p.2) :
    Exhibit q (q.resonant k b p) :=
  s.pix true (s.resonance hp tiny).1

end Shot

variable [Fintype ι] {f : ℋ (Forces ι)}

/-- Exact support property retained (for periodicity). -/
private theorem Shot.strip_cut (s : Shot q k b) (hp : Here p.1)
    (h : Ev (q.slider k σ p ∉ Icc 0.52 1.48)) :
    Ev (q.strip k b f σ p = 0) := by
  have loc : Ev (∀ y : X 4 × ℝ, dist y p ≤ K.val ^ (-10000 : ℝ) →
      q.seed k b f σ y = 0) := by
    rw [Ev.forall_iff]
    intro y
    rw [Ev.imp_iff]
    intro hy
    simp only [dist_eq_norm] at hy
    have hb := Scale.Bd.of_le hy
    have sh := s.slider_shift (σ := σ) hp (hb.fine (by price only [gaps c]))
    have no : Ev (q.slider k σ y ∉ Icc 0.55 1.45) := by vdom [h, sh]
    evt [no]
    rw [Seat.seed, show window (q.slider k σ y) = 0 from
      not_imp_comm.mp window_support no, zero_smul]
  evt [loc]
  unfold Seat.strip
  rw [K.recon_congr (h := 0) loc]
  have e := K.recon_add (q.seed k b f σ) 0
  rw [add_zero] at e
  rw [left_eq_add.mp e, Pi.zero_apply]

/-! ## Reconstruction -/

variable [Ep.PrintKit]

variable {d : ℝ}

namespace Channel

variable (g : Channel q d f) (s : Shot q k b)
include g s

private theorem seed_shift (σ : ℋ Bool) (hp : Here p.1) (hr : K.Fine c.h r) :
    K.Plot .arc (fun t => q.seed k b f σ (p + t • r)) := by
  let y : ℋ (ℝ → X 4 × ℝ) := fun t => p + t • r
  let ν : ℋ (ℝ → ℝ) := fun t => q.nu k (y t)
  have yf (t : ℋ ℝ) (ht : K.Bd 0 t) : K.Fine c.h (y t - p) := by
    simp only [y, add_sub_cancel_left]; exact hr.smul ht
  have mag (t : ℋ ℝ) (ht : K.Bd 0 t) : K.Mag 0 (ν t) ↔ K.Mag 0 (q.nu k p) := by
    dsimp only [ν]
    constructor <;> intro hm <;> vdom [hm, s.nu_shift hp (yf t ht)]
  by_cases h : K.Mag 0 (q.nu k p)
  swap
  · refine Scale.Plot.zero.congr ?_
    intro t ht
    have hz : Ev (window (q.slider k σ (y t)) = 0) := by
      by_contra no
      exact h ((mag t ht).mp (s.inside (Ev.not_iff.mpr no)))
    evt [hz]
    change 0 = q.seed k b f σ (y t)
    rw [Seat.seed, hz, zero_smul]
  -- Remaining case: y and A frequency along the shift are plots.
  have p2 : K.Bd 0 p.2 := by
    unfold Seat.nu at h
    vdom [h, s.mu_icc hp]
  have yp : K.Plot .arc y :=
    (Scale.Plot.const_bd (hp.prodMk_max p2 :)).add
      ((K.plot_id _).smul (.const_bd hr.bd))
  have near (t : ℋ ℝ) (ht : K.PlotDom .arc t) : K.Fine c.h ((y t).1 - p.1) :=
    (shift_left (yf t ht) :)
  have np : K.Plot .arc ν :=
    (s.seated.mu_plot s.wide.tune hp yp.fst near).sub yp.snd
  have sp : K.Plot .arc (fun t => q.slider k σ (y t)) :=
    (Scale.Plot.const_bd ((sign_mag σ).1.mul s.wide.lam_mag.1)).mul np
  have wp := fixed_eval window (q.slider k σ p) sp
    (fun t ht => s.slider_shift hp (yf t ht))
    (fun _ _ => K.sym_cutoff window.hasCompactSupport window.contDiff _)
  -- Pixels pass the path test, so plot of kernel even
  -- up to fine event shift.
  let m : ℋ (ℝ → Pixel) := fun t => q.pix k b σ (ν t)
  have nm (t : ℋ ℝ) (ht : K.PlotDom .arc t) : K.Mag 0 (ν t) := (mag t ht).mpr h
  have me (t : ℋ ℝ) (ht : K.PlotDom .arc t) : Exhibit q (m t) := s.pix σ (nm t ht)
  have ip : InkPath c .arc (fun _ => b) :=
    ⟨fun _ _ => s.unit, fun x => .const_bd (s.unit x).kval⟩
  have path := s.seated.path s.wide.tune ip σ np nm (by
    intro t ht
    dsimp only [ν]
    vdom [s.nu_shift hp (yf t ht), s.nu_shift hp (yf 1 (K.const_bd 1))])
  exact wp.smul (plot_eval (fun t => kernel f (m t)) p.1 yp.fst near
    (fun t ht _ hx => g.sym (me t ht) (hp.shift_fine hx))
    (fun _ hx => g.plot me path (hp.shift_fine hx)))

private theorem seed_bd (σ : ℋ Bool) (hp : Here p.1) :
    K.Bd d (q.seed k b f σ p) := by
  simp only [Seat.seed]
  by_cases h : Ev (window (q.slider k σ p) = 0)
  · evrw [h]
    simp only [zero_smul]; exact Scale.Bd.zero
  have hm := s.pix σ (s.inside (Ev.not_iff.mpr h))
  simpa only [zero_add] using (window_bd (q.slider k σ p)).smul (g.sym hm hp).kval

theorem reconstruct (σ : ℋ Bool) (hp : Here p.1) :
    K.Sym c.h d (q.strip k b f σ) p ∧
    K.Negl (q.strip k b f σ p - q.seed k b f σ p) :=
  Scale.recon_of_plot (by price only [gaps c])
    (fun _ hy => g.seed_bd s σ (hp.shift_fine (shift_left hy :)))
    (fun _ _ hy => g.seed_shift s σ (hp.shift_fine (shift_left hy :)))

/-- At small density frequency, just the positive pixel contributes. -/
theorem resonates (hp : Here p.1) (tiny : K.Fine 0 p.2) :
    K.Negl (q.density k b f p - kernel f (q.resonant k b p) p.1) := by
  refine ((g.reconstruct s true hp).2.add (g.reconstruct s false hp).2).congr ?_
  evt [(s.resonance hp tiny).2] with h
  simp only [Seat.seed, h.1, h.2, one_smul, zero_smul, sub_zero, Seat.density, Fintype.sum_bool,
    Seat.resonant]
  abel

theorem density_cap (hp : Here p.1) : K.Sym c.h d (q.density k b f) p := by
  unfold Seat.density
  simp only [Fintype.sum_bool]
  exact (g.reconstruct s true hp).1.add (g.reconstruct s false hp).1

private theorem support (hp : Here p.1) (hn : ¬ K.Negl (q.strip k b f σ p)) :
    K.Bd (-2*l) (p.1 - q.center) ∧ Ev (|p.2| ≤ 5) := by
  have hne : ¬ K.Negl (q.seed k b f σ p) := by
    intro h
    exact hn (by vdom [(g.reconstruct s σ hp).2, h])
  simp only [Seat.seed] at hne
  have hw : Ev (window (q.slider k σ p) ≠ 0) := by
    rw [Ev.not_iff]
    intro h
    evrw [h] at hne
    simp only [zero_smul] at hne
    exact hne Scale.Negl.zero
  have hm := s.pix σ (s.inside hw)
  constructor
  · apply s.seated.hit_near (k := k) (b := b) (σ := σ) (ν := q.nu k p) hp
    by_contra h
    apply hne
    dominance +defeq only [window_bd (q.slider k σ p), g.mute hm hp h]
  · evt [hw, s.mu_icc hp, s.wide.lam_icc] with h hm hl
    have hs := window_support h
    unfold Seat.slider Seat.nu Seat.lam sign at hs
    split at hs <;> price only [hs, hm, hl]

/-- Density estimates as needed for Ret. -/
theorem density : Ret.Density c.h d (q.front k) (q.density k b f) where
  sym _ hx _ _ := g.density_cap s hx
  support x hx η _ hn := by
    simp only [Seat.density, Fintype.sum_bool] at hn
    by_cases hp : K.Negl (q.strip k b f true (x, η))
    · exact (g.support s (p := (x, η)) hx (fun h => hn (hp.add h)) :)
    · exact (g.support s (p := (x, η)) hx hp :)

end Channel

/-- Frequency and payload plots near resonance (even radial:
there is no varying cutoff here). -/
theorem Channel.density_plot (g : Channel q d f)
    (hq : Seated q) {m : PlotKind}
    {k : ℋ (ℝ → X 3)} (hk : Tune q.page m k)
    {b : ℋ (ℝ → Glyph)} (hb : InkPath c m b)
    (hp : Here p.1) (tiny : K.Fine 0 p.2) :
    K.Plot m (fun t => q.density (k t) (b t) f p) := by
  have s (t : ℋ ℝ) (ht : K.PlotDom m t) : Shot q (k t) (b t) :=
    ⟨hq, hk.wide t ht, hb.unit t ht⟩
  let ν : ℋ (ℝ → ℝ) := fun t => q.nu (k t) p
  have np : K.Plot m ν := by
    have h := hq.mu_plot hk hp (.const_bd hp) (by
      simp only [sub_self]
      exact fun _ _ => Scale.Fine.zero)
    exact h.sub (.const_bd tiny.bd)
  have path : Pixel.Path m (fun t => q.resonant (k t) (b t) p) := by
    refine hq.path hk hb true np (fun t ht => ((s t ht).resonance hp tiny).1) ?_
    intro t ht
    dsimp only [ν, Seat.nu]
    vdom [(s t ht).mu_close hp, (s 1 .one).mu_close hp]
  have h := g.plot (fun t ht => (s t ht).resonant hp tiny) path hp
  refine h.congr_negl ?_
  intro t ht
  vdom [g.resonates (s t ht) hp tiny]

end

/-! ## Trapezoidal rule

Shift the mesh in our quadrature by a fraction of a mesh step,
i.e., consider the shifted mesh sum `average`. It will be
periodic on cost-zero shifts (support) and a plot, hence constant
in powers. Its integral over a period gives the integral we're approximating.
-/

open intervalIntegral

section
open scoped FastAdditive
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable [Cur]

private def average (g : ℝ → E) (t : ℝ) :=
  step • ∑ j ∈ mesh, g (step * t + rho j)

private theorem cont_average {g : ℝ → E} (hg : Continuous g) : Continuous (average g) := by
  unfold average
  fun_prop

private theorem average_integral {g : ℝ → E} (hg : Continuous g) :
    ∫ t in (0 : ℝ)..1, average g t = ∫ x in (0.5 : ℝ)..1.5, g x := by
  have cut (j : ℕ) : step • ∫ t in (0 : ℝ)..1, g (step*t + rho j) =
      ∫ x in rho j..rho (j+1), g x := by
    rw [smul_integral_comp_mul_add, mul_zero, zero_add, mul_one]
    rw [show step + rho j = rho (j+1) by unfold rho step; push_cast; ring]
  unfold average mesh
  rw [integral_smul, integral_finsetSum, Finset.smul_sum]
  · simp_rw [cut]
    rw [sum_integral_adjacent_intervals (fun _ _ => hg.intervalIntegrable ..)]
    norm_num [rho, count_pos.ne']
  · intros
    exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem average_period {g : ℝ → E}
    (hs : ∀ x, x ∉ Icc 0.52 1.48 → g x = 0)
    (t : ℝ) (ht : |step*t| ≤ 0.01) :
    average g (t+1) = average g t := by
  unfold average mesh
  have slide (j : ℕ) : step*(t+1) + rho j = step*t + rho (j+1) := by
    unfold rho step; push_cast; ring
  simp_rw [slide]
  have h := Finset.sum_range_succ' (fun j => g (step*t + rho j)) count
  rw [Finset.sum_range_succ] at h
  rw [hs (step*t+rho count), hs (step*t+rho 0), add_zero, add_zero] at h
  · rw [h]
  · unfold rho; price only [ht]
  · unfold rho; price only [ht, count_pos]

end

private theorem trap [CompleteSpace E] {g : ℋ (ℝ → E)} (hg : Ev (Continuous g))
    (hs : Ev (∀ x, x ∉ Icc 0.52 1.48 → g x = 0))
    (hp : ∀ j : ℋ ℕ, Ev (j ∈ mesh) → K.Plot .arc (fun t => g (step*t + rho j))) :
    K.Negl ((∫ r, g r) - ∑ j ∈ mesh, step • g (rho j)) := by
  have plot : K.Plot .arc (average g) :=
    (Scale.Plot.const_bd step_bd).smul (Scale.Plot.hsum mesh_card hp)
  have per (t : ℋ ℝ) (ht : K.Bd 0 t) : K.Negl (average g (t+1) - average g t) := by
    have tiny : Ev (|step*t| ≤ 0.01) := by vdom [step_bd.mul ht]
    refine Scale.Negl.zero.congr ?_
    evt [hs, tiny]
    rw [average_period hs t tiny, sub_self]
  -- Integrate negligible oscillation on [0,1].
  have osc : K.Negl (∫ t in (0 : ℝ)..1, average g t - average g 0) := by
    refine .intervalIntegral (K.const_bd _).modt (fun t ht => ?_)
    simp only [uIcc_of_le zero_le_one] at ht
    exact plot.period (K.const_bd 1) (by dominance only) per (by vdom [ht])
  refine osc.congr ?_
  evt [hg, hs]
  have sup : Function.support g ⊆ Ioc 0.5 1.5 := by
    intro x hx
    have : x ∈ Icc 0.52 1.48 := by_contra fun he => hx (hs x he)
    price only [this]
  rw [integral_sub ((cont_average hg).intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..), average_integral hg,
      integral_eq_integral_of_support_subset sup, ← Finset.smul_sum]
  simp [average]

/-- Transfer quadrature to the density frequency η, where the
mesh coordinate is `sign σ * a * (m - η)`. `F` are target
mesh terms including all scalings and mesh step. -/
private theorem trap_affine [CompleteSpace E] (σ : ℋ Bool) {a m : ℋ ℝ}
    (ha : Ev (a ∈ Icc 0.75 1.25)) (hm : Ev (m ∈ Icc 0.99 1.01))
    {g : ℋ (ℝ → E)} (hg : Ev (Continuous g))
    (hs : Ev (∀ η, sign σ * a * (m-η) ∉ Icc 0.52 1.48 → g η = 0))
    (hp : ∀ (η : ℋ ℝ) {v : ℋ ℝ}, K.Bd (-1) v → K.Plot .arc (fun t => g (η + t*v)))
    {F : ℋ (ℕ → E)}
    (terms : ∀ (j : ℋ ℕ) (η : ℋ ℝ), Ev (sign σ * a * (m-η) = rho j) →
      K.Negl (step • a⁻¹ • g η - F j)) :
    K.Negl ((∫ η in (-6 : ℝ)..6, g η) - ∑ j ∈ mesh, F j) := by
  let u : ℋ ℝ := -(sign σ * a)
  let z : ℋ (ℝ → E) := fun r => a⁻¹ • g (m + u⁻¹ * r)
  -- The changed integrand z. Work with whole line using support.
  have coord : Ev (∀ r, sign σ * a * (m - (m + u⁻¹*r)) = r) := by
    evt [ha]
    have := show a ≠ 0 by price
    intro r
    unfold u sign; split <;> field_simp <;> ring
  have eqn : Ev ((∫ η in (-6 : ℝ)..6, g η) = ∫ r, z r) := by
    evt [ha, hm, hs]
    have sup : Function.support g ⊆ Ioc (-6) 6 := by
      intro η h
      by_contra no
      apply h
      apply hs
      unfold sign
      split <;> price only [ha, hm, no]
    have hu : |u| = a := by
      unfold u sign
      split <;> price only [ha]
    unfold z
    rw [integral_eq_integral_of_support_subset sup, MeasureTheory.integral_smul,
      MeasureTheory.Measure.integral_comp_inv_mul_left (fun r => g (m+r)),
      MeasureTheory.integral_add_left_eq_self,
      hu, inv_smul_smul₀ (show a ≠ 0 by price)]
  -- Check shifted-mesh hypotheses for z.
  have plot (j : ℋ ℕ) : K.Plot .arc (fun t => z (step*t + rho j)) := by
    have am : K.Mag 0 a := by vdom [ha]
    have hv : K.Bd (-1) (u⁻¹ * step) := by
      unfold u
      dominance only [am, sign_mag σ, step_bd]
    refine (.const_bd am.inv.1 : K.Plot .arc _).smul ?_
    refine (hp (m+u⁻¹ * rho j) hv).congr (fun t _ => ?_)
    evt []
    congr 1
    ring
  have hc : Ev (Continuous z) := by
    evt [hg]
    unfold z; fun_prop
  have hcut : Ev (∀ r, r ∉ Icc 0.52 1.48 → z r = 0) := by
    evt [hs, coord]
    intro r hr
    unfold z
    rw [hs _ (by rwa [coord]), smul_zero]
  evrw [eqn]
  have h := trap hc hcut (fun j _ => plot j)
  have he : K.Negl (∑ j ∈ mesh, (step • z (rho j) - F j)) :=
    Scale.Negl.hsum mesh_card.modt (fun j _ => terms j _ (coord.mono (· _)))
  simp only [Finset.sum_sub_distrib] at he
  exact (h.add he).congr (.all (sub_add_sub_cancel ..))

end

/-! ## Integrating the density

One sign at a time, use `trap_affine`. Even with oscillatory
factor, the mesh shift gives a plot. At each mesh point, after
discarding smoothing errors, phases cancel; weight as in `blend`:
two factors of ℓ² divided by λ give ℓ³ times central frequency.
-/

private theorem ex_add (r t : ℝ) : ex (r+t) = ex r * ex t := by
  simp [ex, mul_add, Complex.exp_add]

theorem ex_mag (t : ℋ ℝ) : K.Mag 0 (ex t) := by
  have h : Ev (‖ex t‖ = 1) := Ev.all (by simp [ex, Complex.norm_exp])
  dominance only [h]

variable [Epoch] {q : ℋ (Seat c)} {k : ℋ (X 3)} {b : ℋ Glyph} {x : ℋ (X 4)}
variable [Fintype ι] {f : ℋ (Forces ι)} {d : ℝ}

namespace Seat

variable [Cur] (q : Seat c) (k : X 3) (b : Glyph) (f : Forces ι)
    (σ : Bool) (x : X 4)

private def freqPhase (η : ℝ) := ell k * (phi c (Aim.dir k, x) + η * q.s x)

/-- Integrand for one sign, with both phase factors. -/
private def integrand (η : ℝ) : ι → ℂ :=
  ell k ^ 2 • ex (q.freqPhase k x η) • q.strip k b f σ (x, η)

private theorem strip_cont : Continuous (q.strip k b f σ) :=
  (K.contDiff_recon _).continuous

private theorem integrand_cont : Continuous (q.integrand k b f σ x) := by
  have hc : Continuous (fun η => ex (q.freqPhase k x η)) := by
    unfold ex freqPhase
    fun_prop
  exact (continuous_const (y := ell k ^ 2)).smul (hc.smul
    ((q.strip_cont k b f σ).comp ((continuous_const (y := x)).prodMk continuous_id)))

private theorem forcing_eq :
    Ret.forcing (q.front k) (q.density k b f) x =
      ∑ σ, ∫ η in (-6 : ℝ)..6, q.integrand k b f σ x η := by
  unfold Ret.forcing Ret.osc
  rw [← integral_smul, ← integral_smul,
      ← integral_finsetSum (fun σ _ => (q.integrand_cont k b f σ x).intervalIntegrable ..)]
  apply integral_congr
  intro η _
  dsimp only [density]
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change ((ell k ^ 2 : ℝ) : ℂ) • ex (ell k * phi c (Aim.dir k, x)) •
    ex (ell k * η * q.s x) • _ = _
  rw [integrand, freqPhase, mul_add, ← mul_assoc (ell k) η, ex_add,
    mul_smul, Complex.coe_smul]

end Seat

variable [Ladder] [ShortRoutes] [Ep.Photo] [Anchor] [Ep.TiltKit] [Ep.SightKit]

namespace Channel

variable (g : Channel q d f) (s : Shot q k b)
variable (σ : ℋ Bool) (hx : Here x)

include s hx

omit [Fintype ι] in
private theorem phase_cancel (j : ℋ ℕ) (η : ℋ ℝ)
    (hc : Ev (q.slider k σ (x, η) = rho j)) :
    Ev (ex (q.freqPhase k x η) • q.seed k b f σ (x, η) =
      window (rho j) • ell k ^ 2 • f (q.sample k b σ j) x) := by
  evt [hc, s.wide.lam_icc, s.seated.total s.wide b σ (ν := q.nu k (x, η)) hx] with hc hl hp
  have hn : q.nu k (x, η) = sign σ * rho j / q.lam k := by
    have hl' : q.lam k ≠ 0 := show q.page.lam k ≠ 0 by price only [hl]
    rw [← hc, Seat.slider]
    unfold sign; split <;> field_simp
  have he : q.mu (Aim.dir k, x) - q.nu k (x, η) = η := sub_sub_cancel ..
  rw [Seat.seed, hc, kernel, smul_comm, smul_comm (ex _), Polar.strip, hp, he, hn]
  unfold Seat.freqPhase
  rw [smul_smul (ex _), ← ex_add, add_neg_cancel,
    show ex 0 = 1 by simp [ex], one_smul]
  rfl

variable [Ep.PrintKit]

include g

private theorem integrand_plot (η : ℋ ℝ) {v : ℋ ℝ} (hv : K.Bd (-1) v) :
    K.Plot .arc (fun t => q.integrand k b f σ x (η + t*v)) := by
  have hs : Here (q.s x) := (s.seated.s_sends.go hx.around).here
  have hf : K.Fine c.h ((0 : X 4), v) :=
    (Scale.Bd.zero.prodMk hv).fine (by price only [gaps c])
  have hp : K.Plot .arc (fun t => ex (q.freqPhase k x (η + t*v))) := by
    have ht : K.Fine 0 (ell k * v * q.s x) := by
      dominance only [s.wide.ell_mag, hv, hs, gaps c]
    have he := (ex_mag (q.freqPhase k x η)).1
    refine ((Scale.Plot.const_bd he).mul (Scale.plot_phase_linear ht)).congr ?_
    intro t _
    evt []
    rw [mul_comm _ Complex.I, ← ex, ← ex_add]
    congr 1
    unfold Seat.freqPhase; ring
  have pu : K.Plot .arc (fun t => q.strip k b f σ (x, η + t*v)) := by
    have hp := Scale.plot_shift (x := (x, η))
      (fun y hy => (g.reconstruct s σ (hx.shift_fine (shift_left hy :))).1) hf
    simpa [smul_eq_mul] using hp
  have he : K.Bd (2*c.x) (ell k ^ 2) := by dominance only [s.wide.ell_mag]
  exact (Scale.Plot.const_bd he).smul (hp.smul pu)

private theorem quadrature_term (j : ℋ ℕ) (η : ℋ ℝ)
    (hc : Ev (q.slider k σ (x, η) = rho j)) :
    K.Negl (step • (q.lam k)⁻¹ • q.integrand k b f σ x η -
      ell k ^ 3 • q.weight j • f (q.sample k b σ j) x) := by
  have hr := (g.reconstruct s σ (p := (x, η)) hx).2
  have h : K.Negl (step • (q.lam k)⁻¹ • ell k ^ 2 • ex (q.freqPhase k x η) •
      (q.strip k b f σ (x, η) - q.seed k b f σ (x, η))) := by
    dominance +defeq only [hr, s.wide.lam_mag, step_bd, s.wide.ell_mag,
      ex_mag (q.freqPhase k x η)]
  refine h.congr ?_
  evt [phase_cancel (f := f) s σ hx j η hc, s.wide.ell_pos] with hc hp
  rw [smul_sub, hc, smul_sub, smul_sub, smul_sub]
  refine congrArg₂ (· - ·) rfl ?_
  simp only [smul_smul]
  congr 1
  unfold Seat.lam Canvas.lam Seat.weight step
  rw [inv_div]
  generalize (count : ℝ)⁻¹ = Δ
  field_simp

private theorem quadrature :
    K.Negl ((∫ η in (-6 : ℝ)..6, q.integrand k b f σ x η) -
      ell k ^ 3 • ∑ j ∈ mesh, q.weight j • f (q.sample k b σ j) x) := by
  simp only [Finset.smul_sum]
  refine trap_affine σ s.wide.lam_icc (s.mu_icc hx)
    (.all (Seat.integrand_cont ..)) ?_
    (g.integrand_plot s σ hx) (g.quadrature_term s σ hx)
  rw [Ev.forall_iff]
  intro η
  rw [Ev.imp_iff]
  intro hr
  evt [s.strip_cut (p := (x, η)) (f := f) (σ := σ) hx hr] with h
  rw [Seat.integrand, h, smul_zero, smul_zero]

/-- Replacing the oscillatory density integral by a common mesh of
the original pixels. The same mesh works for actual and comparison
forces. -/
theorem synth :
    K.Negl (Ret.forcing (q.front k) (q.density k b f) x - q.blend k b f x) := by
  simp only [Seat.forcing_eq, Seat.blend, Fintype.sum_bool, smul_add]
  refine ((g.quadrature s true hx).add (g.quadrature s false hx)).congr ?_
  evt []
  exact sub_add_sub_comm ..

end Channel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
