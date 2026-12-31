module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Scene.RadSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad.GalImpl
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad.Q
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi

/-!
# Radiative operator on the working band

After constructing the longitudinal inverse, we set up the working
calculus: bands, spatial and spacetime projections, coefficients and
operator representations for principal evolution.

`Stage.gen` is the generator of principal radiative evolution, acting
on regular fields in `Q`. We prove the main properties:

* Preservation of frequency constraints stable under coefficient shifts.
* The nominal power bound on working-band fields.
* Near skew symmetry on spacetime slabs.
* Commutator properties: as a special case, exact commutation with time
  cutoffs. Importantly the properties lend themselves to twisting with
  weights in cases where no two-sided bound on the weight is available.
* The principal part after composing the dispersive term with a
  longitudinal derivative.

The calculations justifying symbolic manipulations on the working band
are all in the exact operator algebra, equipped with a filtration by
power prices.

Organization:
* Stage setup and spectral constraints, cage (evolution box), sizes of
  the coefficients and of spatial derivatives.
* Operator calculus working over this Stage. Resulting classes Good,
  Regular, Adj; also a test class Gentle.
* Principal operator (`gen`) and application of the calculus.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad

set_option autoImplicit false

open scoped Dominance Price

open Scale Torus Q Window

/-! ## Longitudinal and evolution cutoffs -/

section
variable {W : ℋ Window} (s : Scene W)

lemma scene_scales :
    0 < s.δ ∧ s.δ ≤ s.σ ∧ 10000 * s.σ ≤ s.m ∧ 1000000 * s.σ ≤ s.h :=
  ⟨s.pos, s.shutter_le, s.soft_le, s.waist_ge⟩

/-- Relaxed strip to work with during projected evolution. -/
def workingStrip : Strip where
  K := s.K
  m := s.m
  d := 0.005 * s.δ
  q := s.m + 0.002 * s.δ
  w := s.m + 3 * s.h + s.δ
  τ := W.τ
  hτ := s.carrier
  dpos := by price [scene_scales s]
  dle := by price [scene_scales s]
  mq := by price [scene_scales s]
  qw := by price [scene_scales s]

include s in
lemma scales_pos :
    Ev (0 < W.deck.w) ∧ Ev (0 < W.deck.ℓ) ∧ Ev (0 < W.loss) ∧ Ev (0 < |W.τ|) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    evt [s.table.scales, s.carrier.lo.ne_zero]
    price

lemma scene_fits_both : Gal.Fits s.strip W.gal (s.h - s.σ) ∧
    Gal.Fits (workingStrip s) W.gal (s.h - s.σ) := by
  obtain ⟨hw, hℓ, hL, hτ⟩ := scales_pos s
  have center : Ev (W.gal.τ = W.τ) := by evt []; rfl
  have gp : Ev (0 < W.gal.u ∧ 0 < W.gal.t ∧ 0 < W.gal.y) := by
    evt [hw, hℓ, hL, hτ] with hw' hℓ' hL' hτ'
    simp only [gal]
    refine ⟨?_, ?_, ?_⟩ <;> positivity
  have u : s.K.Mag (s.m + 3 * s.h + 2 * s.δ) W.gal.u := by
    simp only [gal]
    dominance only [s.carrier, s.shutter, s.waist]
  have t : s.K.Mag (s.m - 0.0025 * s.δ) W.gal.t := by
    simp only [gal]
    dominance only [s.carrier, s.shutter, hw]
  have y : s.K.Mag (max s.m (s.h + s.σ) + 0.1 * s.δ) W.gal.y := by
    simp only [gal]
    dominance only [s.carrier, s.loss, s.waist, s.shutter, hw, hL, hℓ]
  constructor <;>
    refine ⟨center, gp, ⟨_, ?_, u⟩, ⟨_, ?_, ?_, t⟩, ⟨_, ?_, ?_, y⟩⟩ <;>
    simp only [Scene.strip, workingStrip] <;> price only [scene_scales s]

end

/-- Evolution box, priced to match `workingStrip` (the longitudinal inverse still
uses `Window.gal`). -/
def cage (W : Window) : Gal where
  τ := W.τ
  u := |W.τ| * (W.deck.ℓ ^ 3 * W.deck.w)⁻¹
  t := |W.τ| * W.deck.w ^ (0.005 : ℝ)
  y := |W.τ| * W.deck.w ^ (-0.002 : ℝ)

/-- Spatial part of the evolution box. -/
def cageSpace (W : Window) : Set (Z 3) :=
  {k | |lat k 0 - W.τ| ≤ (cage W).t ∧
    ∀ i : Fin 2, |lat k i.succ| ≤ (cage W).y}

/-! ## Scale and coefficient context -/

/-- Fixed context for radiative evolution estimates. -/
structure Stage where
  W : ℋ Window
  scene : Scene W
  P : ℋ Principal
  model : scene.Model P
  V : ℋ Proxy
  proxy : scene.ProxyGood P V

namespace Stage

variable (s : Stage)

abbrev K := s.scene.K
@[price_unfold] abbrev m := s.scene.m
@[price_unfold] abbrev δ := s.scene.δ
@[price_unfold] abbrev h := s.scene.h
@[price_unfold] abbrev σ := s.scene.σ

lemma sc :
    0 < s.δ ∧ s.δ ≤ s.σ ∧ 10000 * s.σ ≤ s.m ∧ 1000000 * s.σ ≤ s.h :=
  scene_scales s.scene

abbrev τ : ℋ ℝ := s.W.τ
abbrev start : ℋ ℝ := s.W.start

lemma carrier : s.K.Mag s.m s.τ := s.scene.carrier

lemma δ_pos : 0 < s.δ := s.scene.pos

/-! ## Frequency constraints -/

@[price_unfold] abbrev cap := s.m + 3 * s.h
@[price_unfold] abbrev slack := 0.002 * s.δ
@[price_unfold] abbrev low := s.m - 100 * s.δ

abbrev strip := workingStrip s.scene

/-- Working frequency band. -/
abbrev Working (k : ℋ (Z 4)) := s.strip.Rect s.τ (lat k)

/-- Temporal cap on actual evolution. -/
def Capped (k : ℋ (Z 4)) : Prop :=
  s.K.Bd s.cap (lat k 0)

/-- Sharp radiative band. -/
structure Narrow (k : ℋ (Z 4)) : Prop where
  time : s.K.Bd s.cap (lat k 0)
  long : s.K.Bd (s.m - s.δ / 100) (lat k 1 - s.τ)
  space (i : Fin 3) : s.K.Bd s.m (lat k i.succ)

/-- Frequencies to use as multipliers. -/
structure Slow (k : ℋ (Z 4)) : Prop where
  space (i : Fin 3) : s.K.Bd s.low (lat k i.succ)
  time : s.K.Bd s.cap (lat k 0)
  born : Ev s.W.Born → s.K.Bd s.low (lat k 0)

abbrev Work : Q s.K → Prop := Fq s.Working
abbrev Cap : Q s.K → Prop := Fq s.Capped
abbrev Sharp : Q s.K → Prop := Fq s.Narrow
abbrev Low : Q s.K → Prop := Fq s.Slow

variable {s} {k : ℋ (Z 4)} {z w : Q s.K}

lemma Narrow.tail (h : s.Narrow k) : s.K.Bd s.m (X.tail (lat k)) :=
  Bd.pi h.space

lemma Sharp.cap (hz : s.Sharp z) : s.Cap z :=
  fun _ hk => (hz _ hk).time

lemma sharp_iff {f : ℋ (X 4 → ℂ)} (hz : Rep f z) :
    s.Sharp z ↔ s.scene.Radiative f := by
  constructor
  · intro h
    have sp (k : ℋ (Z 4)) (hk : s.K.Spec f k) := h k (hz.sp.mpr hk)
    refine ⟨⟨hz.reg, fun k hk => ?_⟩, fun k hk => (sp k hk).tail⟩
    have n := sp k hk
    exact ⟨n.time, n.long, fun i => (n.space i.succ).mono (le_max_left ..)⟩
  · intro h k hk
    have hf := hz.sp.mp hk
    have hr := h.band.rect k hf
    exact ⟨hr.u, hr.t, fun i => (h.space k hf).coord i⟩

lemma Working.mag (h : s.Working k) : s.K.Mag s.m (lat k 1) :=
  Strip.Rect.mag h

lemma Working.space (h : s.Working k) (i : Fin 3) :
    s.K.Bd (s.m + s.slack) (lat k i.succ) := by
  cases i using Fin.cases with
  | zero => exact h.mag.bd.mono (by price [s.sc])
  | succ i => exact h.y i

lemma Slow.rect (h : s.Slow k) : s.strip.Rect 0 (lat k) := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · exact h.time.mono (show s.cap ≤ s.cap + s.δ by price [s.sc])
  · have h1 : s.K.Bd s.low (lat k 1 - 0) := (h.space 0).sub Bd.zero
    exact h1.mono (show s.low ≤ s.m - 0.005 * s.δ by price [s.sc])
  · exact (h.space i.succ).mono (show s.low ≤ s.m + s.slack by price [s.sc])

lemma Low.rectangle (hz : s.Low z) : Rectangle s.strip 0 z :=
  fun _ hk => (hz _ hk).rect

lemma slow_of_all (h : ∀ i, s.K.Bd s.low (lat k i)) : s.Slow k where
  space i := h i.succ
  time := (h 0).mono (by price [s.sc])
  born _ := h 0

lemma Low.qc (c : s.K.A ℂ) : s.Low (qc c) := by
  intro k hk
  apply slow_of_all
  exact fun i => Bd.zero.congr (by evt [hk.of_qc] with h; simp [h, lat])

lemma Low.one : s.Low 1 :=
  map_one (Q.qc (K := s.K)) ▸ Low.qc 1

/-- Frequency predicate stable by multiplication. -/
def Stable (s : Stage) (p : (ℋ (Z 4)) → Prop) : Prop :=
  ∀ k l : ℋ (Z 4), s.Slow l → p (k-l) → p k

variable {p : (ℋ (Z 4)) → Prop}

lemma Stable.mul (hp : s.Stable p) (hz : s.Low z) (hw : Fq p w) : Fq p (z*w) := by
  intro k hk
  obtain ⟨l, hl, hh⟩ := hk.of_mul
  exact hp k l (hz _ hl) (hw _ hh)

lemma gain_lat {K : Scale} {l : ℋ (Z 4)} {a : ℝ} {i : Fin 4}
    (hk : K.Bd a (lat (k-l) i)) (hl : K.Bd a (lat l i)) :
    K.Bd a (lat k i) :=
  (hk.add hl).congr (by evt []; simp [lat])

lemma gain_lat_sub {K : Scale} {l : ℋ (Z 4)} {a : ℝ} {i : Fin 4} {x : ℋ ℝ}
    (hk : K.Bd a (lat (k-l) i - x)) (hl : K.Bd a (lat l i)) :
    K.Bd a (lat k i - x) :=
  (hk.add hl).congr (by evt []; simp only [lat, Pi.sub_apply, Int.cast_sub]; abel)

lemma work_stable (s : Stage) : s.Stable s.Working := by
  intro k l h w
  exact (w.add h.rect).congr (by evt []; rw [add_zero]) (by
    evt []
    funext i
    simp [lat])

lemma sharp_stable (s : Stage) : s.Stable s.Narrow := by
  intro k l h w
  exact ⟨gain_lat w.time h.time,
    gain_lat_sub w.long ((h.space 0).mono (by price [s.sc])),
    fun i => gain_lat (w.space i) ((h.space i).mono (by price [s.sc]))⟩

lemma cap_stable (s : Stage) : s.Stable s.Capped :=
  fun _ _ h w => gain_lat w h.time

lemma low_stable (s : Stage) : s.Stable s.Slow :=
  fun _ _ h w => ⟨fun i => gain_lat (w.space i) (h.space i),
    gain_lat w.time h.time, fun hb => gain_lat (w.born hb) (h.born hb)⟩

lemma Low.work (hz : s.Low z) (hw : s.Work w) : s.Work (z*w) :=
  s.work_stable.mul hz hw

lemma Low.cap (hz : s.Low z) (hw : s.Cap w) : s.Cap (z*w) :=
  s.cap_stable.mul hz hw

lemma Low.mul (hz : s.Low z) (hw : s.Low w) : s.Low (z*w) :=
  s.low_stable.mul hz hw

lemma Low.dv_low (hz : s.Low z) (i : Fin 4) : s.Low (dv i z) :=
  hz.dv i

end Stage

/-! ## Projections -/

namespace Stage

variable (s : Stage)

abbrev box : ℋ (Set (Z 4)) := (cage s.W).lattice
abbrev shell : ℋ (Set (Z 3)) := cageSpace s.W

lemma cage_pos :
    Ev (0 < (cage s.W).u ∧ 0 < (cage s.W).t ∧ 0 < (cage s.W).y) := by
  obtain ⟨hw, hℓ, -, hτ⟩ := scales_pos s.scene
  evt [hw, hℓ, hτ]
  simp only [cage]
  refine ⟨?_, ?_, ?_⟩ <;> positivity

lemma cage_u : s.K.Mag (s.cap + s.δ) (cage s.W).u := by
  simp only [K, cage]
  dominance only [s.scene.carrier, s.scene.waist, s.scene.shutter]

lemma cage_t : s.K.Mag (s.m - 0.005 * s.δ) (cage s.W).t := by
  simp only [K, cage]
  dominance only [s.scene.carrier, s.scene.shutter, (scales_pos s.scene).1]

lemma cage_y : s.K.Mag (s.m + s.slack) (cage s.W).y := by
  simp only [K, cage]
  dominance only [s.scene.carrier, s.scene.shutter, (scales_pos s.scene).1]

lemma box_valid : Galerkin.Box s.K s.box :=
  lattice_box s.cage_u.bd.modt s.cage_t.bd.modt s.carrier.bd.modt s.cage_y.bd.modt

variable {s} {k : ℋ (Z 4)} {z : Q s.K}

lemma Capped.mem_box (hu : s.Capped k) :
    Ev (k ∈ s.box) ↔ Ev (tailZ k ∈ s.shell) := by
  constructor
  · intro h
    evt [h]; exact h.2
  · intro h
    evt [h, s.cage_pos, Bd.ev_lt hu s.cage_u.lo (by price [s.sc])] with he hp hlt
    rw [Real.norm_of_nonneg hp.1.le] at hlt
    exact ⟨hlt.le, he⟩

lemma Narrow.mem_shell (h : s.Narrow k) : Ev (tailZ k ∈ s.shell) := by
  have hY : Ev (∀ i : Fin 2, ‖lat k i.succ.succ‖ < ‖(cage s.W).y‖) :=
    Filter.eventually_all.mpr (fun i => (h.space i.succ).ev_lt s.cage_y.lo (by price [s.sc]))
  evt [s.cage_pos, h.long.ev_lt s.cage_t.lo (by price [s.sc]), hY] with hp ht hy
  rw [Real.norm_of_nonneg hp.2.1.le] at ht
  rw [Real.norm_of_nonneg hp.2.2.le] at hy
  exact ⟨ht.le, fun i => (hy i).le⟩

lemma Sharp.projS_eq (hz : s.Sharp z) : projS s.shell z = z :=
  proj_eq_iff.mpr (fun _ hk => (hz _ hk).mem_shell)

lemma Cap.proj_box (hz : s.Cap z) : proj s.box z = projS s.shell z :=
  proj_eq_of_iff (fun _ hk => (hz _ hk).mem_box)

lemma working_of_box (hk : Ev (k ∈ s.box)) : s.Working k := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · apply s.cage_u.bd.mono_left
    evt [hk]; exact hk.1.trans (le_abs_self _)
  · apply s.cage_t.bd.mono_left
    evt [hk]; exact hk.2.1.trans (le_abs_self _)
  · apply s.cage_y.bd.mono_left
    evt [hk]; exact (hk.2.2 i).trans (le_abs_self _)

lemma work_of_boxed (hz : Galerkin.Boxed s.box z) : s.Work z :=
  fun _ hk => working_of_box (hz _ hk)

end Stage

/-! ## Coefficients -/

namespace Stage

variable (s : Stage)

/-- Multiplier class with a price also paying for one spatial derivative. -/
structure Soft (a : ℝ) (z : Q s.K) : Prop where
  low : s.Low z
  size : U a z
  space (i : Fin 3) : U a (dv i.succ z)

namespace Soft

variable {s} {a b : ℝ} {z w : Q s.K}

lemma mono (hz : s.Soft a z) (hab : a ≤ b) : s.Soft b z :=
  ⟨hz.low, hz.size.mono hab, fun i => (hz.space i).mono hab⟩

lemma add (hz : s.Soft a z) (hw : s.Soft a w) : s.Soft a (z+w) where
  low := hz.low.add hw.low
  size := hz.size.add hw.size
  space i := by rw [map_add]; exact (hz.space i).add (hw.space i)

end Soft

/-- The bounds of a coefficient used in the generator. -/
structure Coef (a : ℝ) (f : ℋ (X 4 → ℝ)) (z : Q s.K) : Prop where
  rep : Rep (cx f) z
  low : s.Low z
  size : U 0 z
  t : U 0 (dv 1 z)
  space (i : Fin 3) : U a (dv i.succ z)

variable {s} {a : ℝ} {f : ℋ (X 4 → ℝ)} {z : Q s.K}

lemma coef (ha : 0 ≤ a) (h : s.scene.Lead a f) :
    s.Coef a f (Q.mk s.K (cx f)) := by
  have r := rep_mk h.reg
  have t := (r.dv 1).u.mpr h.t
  refine ⟨r, ?_, r.u.mpr h.sup, t, ?_⟩
  · intro k hk
    have hk' := r.sp.mp hk
    exact ⟨fun i => (h.space k hk').coord i, h.time k hk', fun hb => h.slow k hb hk'⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact t.mono ha
    | succ i => exact (r.dv _).u.mpr (h.trans i)

lemma Coef.real (hz : s.Coef a f z) : bar z = z := hz.rep.bar_eq

lemma Coef.soft (hz : s.Coef 0 f z) : s.Soft 0 z :=
  ⟨hz.low, hz.size, hz.space⟩

variable (s)

def β (i : Fin 2) := Q.mk s.K (cx (s.P.β i))
def c (i : Fin 2) := Q.mk s.K (cx (s.P.c i))
def v := Q.mk s.K (cx s.P.v)
def b := Q.mk s.K (cx s.P.b)
def γ (i j : Fin 2) := Q.mk s.K (cx (s.P.γ i j))
def C (i : Fin 2) := Q.mk s.K (cx (s.V.c i))
def G (i j : Fin 2) := Q.mk s.K (cx (s.V.g i j))

lemma β_ok (i : Fin 2) : s.Coef 0 (s.P.β i) (s.β i) :=
  coef le_rfl (s.model.β i)

lemma c_ok (i : Fin 2) : s.Coef 0 (s.P.c i) (s.c i) :=
  coef le_rfl (s.model.c i)

lemma v_ok : s.Coef s.δ s.P.v s.v := coef s.δ_pos.le s.model.v

lemma b_ok : s.Coef 0 s.P.b s.b := coef le_rfl s.model.b

lemma γ_ok (i j : Fin 2) : s.Coef 0 (s.P.γ i j) (s.γ i j) :=
  coef le_rfl (s.model.γ i j)

lemma C_ok (i : Fin 2) : s.Coef 0 (s.V.c i) (s.C i) :=
  coef le_rfl (s.proxy.c i)

lemma G_ok (i j : Fin 2) : s.Coef 0 (s.V.g i j) (s.G i j) :=
  coef le_rfl (s.proxy.g i j)

lemma β_small (i : Fin 2) : U (-(s.h - s.σ)) (s.β i) :=
  (s.β_ok i).rep.u.mpr (s.model.small i)

lemma v_soft : s.Soft s.δ s.v :=
  ⟨s.v_ok.low, s.v_ok.size.mono s.δ_pos.le, s.v_ok.space⟩

lemma γ_symm (i j : Fin 2) : s.γ i j = s.γ j i :=
  (s.γ_ok i j).rep.real_eq (s.γ_ok j i).rep (s.model.symm i j)

/-- Horizontal transport coefficient including the drift part of `v`. -/
def e (i : Fin 2) := s.c i + s.v * s.β i

lemma e_real (i : Fin 2) : bar (s.e i) = s.e i := by
  rw [e, map_add, map_mul, s.v_ok.real, (s.β_ok i).real, (s.c_ok i).real]

lemma e_error (i : Fin 2) : U (-(s.h-s.σ)) (s.e i - s.c i) := by
  rw [e, add_sub_cancel_left]
  exact s.v_ok.size.mul_free (s.β_small i)

lemma e_soft (i : Fin 2) : s.Soft 0 (s.e i) := by
  apply (s.c_ok i).soft.add
  refine ⟨s.v_ok.low.mul (s.β_ok i).low, s.v_ok.size.mul_free (s.β_ok i).size, fun j => ?_⟩
  rw [dv_mul]
  exact (((s.v_ok.space j).mul (s.β_small i)).mono (by price [s.sc])).add
    (s.v_ok.size.mul_free ((s.β_ok i).space j))

lemma metric_rep (i j : Fin 2) :
    Rep (cx (s.P.metric i j)) (s.b * s.γ i j) :=
  s.b_ok.rep.real_mul (s.γ_ok i j).rep

lemma C_error (i : Fin 2) : U (-0.95 * s.h) (s.e i - s.C i) := by
  rw [← sub_add_sub_cancel (s.e i) (s.c i) _]
  exact ((s.e_error i).mono (by price [s.sc])).add
    (((s.c_ok i).rep.sub (s.C_ok i).rep).u.mpr (s.proxy.c_error i))

lemma G_error (i j : Fin 2) : U (-0.95 * s.h) (s.b * s.γ i j - s.G i j) :=
  ((s.metric_rep i j).sub (s.G_ok i j).rep).u.mpr (s.proxy.g_error i j)

lemma C_time (i : Fin 2) : U (0.001 * s.h) (dv 0 (s.C i)) :=
  ((s.C_ok i).rep.dv 0).u.mpr (s.proxy.c_u i)

lemma G_time (i j : Fin 2) : U (0.001 * s.h) (dv 0 (s.G i j)) :=
  ((s.G_ok i j).rep.dv 0).u.mpr (s.proxy.g_u i j)

end Stage

/-! ## Normalized derivatives -/

namespace Stage

variable (s : Stage)

def M : s.K.A ℂ := pw s.K s.m

lemma M_mag : A.Mag s.m s.M := pw_mag ..

@[simp] lemma M_ne : s.M ≠ 0 := pw_ne_zero _

lemma M_bd : A.Bd s.m s.M := s.M_mag.bd

lemma Mi_bd : A.Bd (-s.m) s.M⁻¹ := s.M_mag.lo.inv

@[simp] lemma conj_M : A.conj s.M = s.M := conj_pw _

def D (i : Fin 4) : Op s.K := s.M⁻¹ • dv i

/-- Normalized spatial derivative. -/
abbrev dx (i : Fin 3) : Op s.K := s.D i.succ

def freq (k : ℋ (Z 4)) (i : Fin 4) : s.K.A ℂ :=
  s.M⁻¹ * (ii s.K * ar s.K (lat k i))

lemma D_apply (i : Fin 4) (z : Q s.K) : s.D i z = s.M⁻¹ • dv i z := rfl

lemma M_D (i : Fin 4) (z : Q s.K) : s.M • s.D i z = dv i z := by
  rw [D_apply, smul_smul, mul_inv_cancel₀ s.M_ne, one_smul]

lemma D_diag (i : Fin 4) : Diag (s.D i) (fun k => s.freq k i) := by
  intro k z
  rw [D_apply, map_smul, cf_dv, smul_eq_mul]
  exact (mul_assoc ..).symm

lemma D_comm (i j : Fin 4) (z : Q s.K) : s.D i (s.D j z) = s.D j (s.D i z) :=
  (s.D_diag i).comm (s.D_diag j) z

lemma dv_D (i j : Fin 4) (z : Q s.K) : dv i (s.D j z) = s.D j (dv i z) :=
  (dv_diag i).comm (s.D_diag j) z

lemma D_mul (i : Fin 4) (z w : Q s.K) :
    s.D i (z*w) = s.D i z * w + z * s.D i w := by
  rw [D_apply, D_apply, D_apply, dv_mul, smul_add, smul_mul_assoc, mul_smul_comm]

lemma dx_mul (i : Fin 3) (z w : Q s.K) :
    s.dx i (z*w) = s.dx i z * w + z * s.dx i w :=
  s.D_mul _ _ _

@[simp] lemma bar_D (i : Fin 4) (z : Q s.K) :
    bar (s.D i z) = s.D i (bar z) := by
  simp only [D_apply, bar_smul, bar_dv, map_inv₀, conj_M]

@[simp] lemma bar_dx (i : Fin 3) (z : Q s.K) :
    bar (s.dx i z) = s.dx i (bar z) :=
  s.bar_D _ _

lemma flux_dx (r : Slab) (i : Fin 3) (z : Q s.K) :
    flux r (s.dx i z) = 0 := by
  rw [dx, D_apply, map_smul, flux_dv, smul_zero]

lemma dx_time {z : Q s.K} (hz : Time z) (i : Fin 3) : s.dx i z = 0 := by
  rw [dx, D_apply, hz.dv, smul_zero]

variable {s} {k : ℋ (Z 4)} {z : Q s.K} {a : ℝ}

lemma freq_bd {i : Fin 4} (h : s.K.Bd a (lat k i)) :
    A.Bd (a-s.m) (s.freq k i) :=
  (s.Mi_bd.mul ((ii_mag _).bd.mul (ar_bd h))).mono (by price)

lemma Working.freq_mag (h : s.Working k) : A.Mag 0 (s.freq k 1) := by
  have f := s.M_mag.inv.mul ((ii_mag _).mul (ar_mag h.mag))
  simpa only [zero_add, neg_add_cancel] using! f

lemma Working.freq_space (h : s.Working k) (i : Fin 3) :
    A.Bd s.slack (s.freq k i.succ) :=
  (freq_bd (s := s) (h.space i)).mono (by price)

lemma Work.dx_cost (hz : s.Work z) (h : L a z) (i : Fin 3) :
    L (a+s.slack) (s.dx i z) :=
  (s.D_diag _).cost h (fun _ hk => (hz _ hk).freq_space i)

lemma Work.dx0_cost (hz : s.Work z) (h : L a z) : L a (s.dx 0 z) :=
  ((s.D_diag _).cost h (fun _ hk => (hz _ hk).freq_mag.bd)).mono (by price)

lemma Work.dx_work (hz : s.Work z) (i : Fin 3) : s.Work (s.dx i z) :=
  hz.diag (s.D_diag _)

lemma Soft.dx_size (hz : s.Soft a z) (i : Fin 3) : U (a-s.m) (s.dx i z) :=
  ((hz.space i).smul s.Mi_bd).mono (by price)

lemma Low.dv_size (hz : s.Low z) (h : U a z) (i : Fin 3) :
    U (a+s.low) (dv i.succ z) :=
  h.dv _ (fun _ hk => (hz _ hk).space i)

lemma Low.soft (hz : s.Low z) (h : U a z) : s.Soft (a+s.low) z :=
  ⟨hz, h.mono (by price [s.sc]), fun i => hz.dv_size h i⟩

lemma dx0_v_size (s : Stage) : U (-s.m) (s.dx 0 s.v) :=
  (s.v_ok.t.smul s.Mi_bd).mono (by price)

lemma dx0_v_soft (s : Stage) : s.Soft 0 (s.dx 0 s.v) :=
  (Low.soft (s.v_ok.low.diag (s.D_diag _)) s.dx0_v_size).mono (by price [s.sc])

end Stage

/-! ## Operators with propagation and price -/

namespace Q

variable {K : Scale}

/-- Commutator. -/
def cm (W : Op K) : Op K →ₗ[K.A ℂ] Op K :=
  LinearMap.mulLeft _ W - LinearMap.mulRight _ W

lemma cm_def (W S : Op K) : cm W S = W*S - S*W := rfl

lemma cm_apply (W S : Op K) (z : Q K) : cm W S z = W (S z) - S (W z) := rfl

lemma cm_swap (W S : Op K) : cm W S = - cm S W :=
  (neg_sub ..).symm

lemma cm_mul (W S T : Op K) : cm W (S*T) = cm W S * T + S * cm W T := by
  rw [cm_def, cm_def, cm_def, mul_sub, sub_mul]
  simp only [mul_assoc]
  rw [sub_add_sub_cancel]

lemma cm_zero (W S : Op K) (h : ∀ z, W (S z) = S (W z)) : cm W S = 0 :=
  LinearMap.ext (fun z => sub_eq_zero.mpr (h z))

lemma cm_mx (z w : Q K) : cm (mx z) (mx w) = 0 :=
  cm_zero _ _ (fun _ => mul_left_comm ..)

end Q

namespace Stage

variable (s : Stage)

lemma cm_dx (i j : Fin 3) : cm (s.dx i) (s.dx j) = 0 :=
  cm_zero _ _ (s.D_comm _ _)

lemma cm_dx_mx (i : Fin 3) (z : Q s.K) :
    cm (s.dx i) (mx z) = mx (s.dx i z) := by
  apply LinearMap.ext
  intro w
  simp only [cm_apply, mx_apply, dx_mul, add_sub_cancel_right]

lemma cm_mx_dx (z : Q s.K) (i : Fin 3) :
    cm (mx z) (s.dx i) = -mx (s.dx i z) := by
  rw [cm_swap, cm_dx_mx]

/-- Preservation of any stable frequency constraint. -/
def Keeps (S : Op s.K) : Prop :=
  ∀ ⦃p⦄, s.Stable p → ∀ {z}, Fq p z → Fq p (S z)

/-- Preservation, with a price on the working band relative to R. -/
structure Bound (R : Op s.K) (a : ℝ) (S : Op s.K) : Prop where
  keeps : s.Keeps S
  rel {z : Q s.K} {p : ℝ} : s.Work z → L p (R z) → L (p+a) (S z)

/-- Preservation, with a price on the working band. -/
abbrev Good := s.Bound 1

variable {s} {S T : Op s.K} {a b : ℝ} {z : Q s.K}

namespace Keeps

lemma work (h : s.Keeps S) (hz : s.Work z) : s.Work (S z) := h s.work_stable hz

lemma sharp (h : s.Keeps S) (hz : s.Sharp z) : s.Sharp (S z) := h s.sharp_stable hz

lemma cap (h : s.Keeps S) (hz : s.Cap z) : s.Cap (S z) := h s.cap_stable hz

lemma diag {d : (ℋ (Z 4)) → s.K.A ℂ} (h : Diag S d) : s.Keeps S :=
  fun {_} _ {_} hz => hz.diag h

lemma mx (hz : s.Low z) : s.Keeps (mx z) :=
  fun {_} hp {_} hw => hp.mul hz hw

lemma zero : s.Keeps 0 :=
  fun {_} _ {_} _ => Fq.zero

lemma one : s.Keeps 1 :=
  fun {_} _ {_} hz => hz

lemma add (h : s.Keeps S) (g : s.Keeps T) : s.Keeps (S+T) :=
  fun {_} hp {_} hz => (h hp hz).add (g hp hz)

lemma neg (h : s.Keeps S) : s.Keeps (-S) :=
  fun {_} hp {_} hz => (h hp hz).neg

lemma sub (h : s.Keeps S) (g : s.Keeps T) : s.Keeps (S-T) :=
  fun {_} hp {_} hz => (h hp hz).sub (g hp hz)

lemma smul (h : s.Keeps S) (c : s.K.A ℂ) : s.Keeps (c • S) :=
  fun {_} hp {_} hz => (h hp hz).smul c

lemma mul (h : s.Keeps S) (g : s.Keeps T) : s.Keeps (S*T) :=
  fun {_} hp {_} hz => h hp (g hp hz)

lemma cm (h : s.Keeps S) (g : s.Keeps T) : s.Keeps (cm S T) :=
  (h.mul g).sub (g.mul h)

end Keeps

namespace Bound

variable {R : Op s.K}

lemma work (h : s.Bound R a S) (hz : s.Work z) : s.Work (S z) :=
  h.keeps.work hz

lemma mono (h : s.Bound R a S) (hab : a ≤ b) : s.Bound R b S :=
  ⟨h.keeps, fun hz hl => (h.rel hz hl).mono (by price)⟩

lemma zero : s.Bound R a 0 :=
  ⟨Keeps.zero, fun _ _ => L.zero⟩

lemma refl (h : s.Keeps S) : s.Bound S 0 S :=
  ⟨h, fun _ hl => hl.mono (by price)⟩

lemma add (h : s.Bound R a S) (g : s.Bound R a T) : s.Bound R a (S+T) :=
  ⟨h.keeps.add g.keeps, fun hz hl => (h.rel hz hl).add (g.rel hz hl)⟩

lemma neg (h : s.Bound R a S) : s.Bound R a (-S) :=
  ⟨h.keeps.neg, fun hz hl => (h.rel hz hl).neg⟩

lemma sub (h : s.Bound R a S) (g : s.Bound R a T) : s.Bound R a (S-T) :=
  ⟨h.keeps.sub g.keeps, fun hz hl => (h.rel hz hl).sub (g.rel hz hl)⟩

lemma smul (h : s.Bound R b S) {c : s.K.A ℂ} (hc : A.Bd a c) : s.Bound R (a+b) (c • S) :=
  ⟨h.keeps.smul c, fun hz hl => ((h.rel hz hl).smul hc).mono (by price)⟩

lemma comp {W : Op s.K} (h : s.Bound R a S) (k : s.Keeps T) (g : s.Bound W b (R*T)) :
    s.Bound W (a+b) (S*T) :=
  ⟨h.keeps.mul k, fun hz hl => (h.rel (k.work hz) (g.rel hz hl)).mono (by price)⟩

lemma mul (h : s.Good a S) (g : s.Bound R b T) : s.Bound R (a+b) (S*T) :=
  h.comp g.keeps (by rwa [one_mul])

lemma cost (h : s.Good a S) (hz : s.Work z) (hl : L b z) : L (b+a) (S z) :=
  h.rel hz hl

lemma total {ι : Type*} [Fintype ι] {f : ι → Op s.K} (h : ∀ i, s.Bound R a (f i)) :
    s.Bound R a (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

lemma mx (hz : s.Low z) (h : U a z) : s.Good a (mx z) :=
  ⟨Keeps.mx hz, fun _ hl => (h.mulL hl).mono (by price)⟩

lemma cost0 (h : s.Good 0 S) (hz : s.Work z) (hl : L a z) : L a (S z) :=
  (h.cost hz hl).mono (by price)

end Bound

lemma dx_good (s : Stage) (i : Fin 3) : s.Good s.slack (s.dx i) :=
  ⟨Keeps.diag (s.D_diag _), fun hz hl => hz.dx_cost hl i⟩

lemma dx0_good (s : Stage) : s.Good 0 (s.dx 0) :=
  ⟨(s.dx_good 0).keeps, fun hz hl => (hz.dx0_cost hl).mono (by price)⟩

end Stage

/-! ## A commutator calculus

The paper uses symbol calculations with errors that must be controlled
to arbitrarily small powers. Here we can instead do rather simple exact
algebra plus bounds in a price filtration. It is especially useful to test
commutation against a class of operators: the tests themselves include
twisting weights tailored to a desired power of leakage suppression.

We use absolute commutator bounds and relative ones. In the latter
the hypothesis is on the size of the input *after* application of
the test operator.
-/

namespace Stage

variable (s : Stage)

/-- Test operators: absolutely (R = 1) or relatively (R = W),
commutators of W with Soft multipliers and scaled spatial derivatives
cost their nominal price minus `g`. In the relative case we require a
minimum gain. -/
structure Gentle (R : Op s.K) (g : ℝ) (W : Op s.K) : Prop where
  keeps : s.Keeps W
  relative : R = 1 ∨ R = W ∧ s.slack < g
  mult {a f} : s.Soft a f → s.Bound R (a-g) (cm W (mx f))
  deriv (i : Fin 3) : s.Bound R (s.slack-g) (cm W (s.dx i))

/-- Regular operators: Good and passing these commutator tests. -/
structure Regular (a : ℝ) (S : Op s.K) : Prop extends Bound s 1 a S where
  comm {R g W} : s.Gentle R g W → s.Bound R (a-g) (cm W S)

variable {s} {a b g : ℝ} {W S R T : Op s.K} {z : Q s.K}

namespace Regular

lemma mono (h : s.Regular a S) (hab : a ≤ b) : s.Regular b S :=
  ⟨h.1.mono hab, fun hw => (h.comm hw).mono (by price)⟩

lemma zero : s.Regular a 0 :=
  ⟨Bound.zero, fun _ => by rw [map_zero]; exact .zero⟩

lemma add (h : s.Regular a S) (k : s.Regular a T) : s.Regular a (S+T) :=
  ⟨h.1.add k.1, fun w => by rw [map_add]; exact (h.comm w).add (k.comm w)⟩

lemma sub (h : s.Regular a S) (k : s.Regular a T) : s.Regular a (S-T) :=
  ⟨h.1.sub k.1, fun w => by rw [map_sub]; exact (h.comm w).sub (k.comm w)⟩

lemma smul (h : s.Regular b S) {c : s.K.A ℂ} (hc : A.Bd a c) :
    s.Regular (a+b) (c • S) :=
  ⟨h.1.smul hc, fun w => by rw [map_smul]; exact ((h.comm w).smul hc).mono (by price)⟩

/-- Relative boundedness persists after applying the test. -/
lemma twist (h : s.Regular a S) (w : s.Gentle R g W) :
    s.Bound R a (R*S) := by
  rcases w.relative with rfl | ⟨he, hg⟩
  · rw [one_mul]; exact h.1
  · subst W
    rw [← sub_add_cancel (R*S) (S*R)]
    exact ((h.comm w).mono (by price only [hg, s.sc])).add
      ((h.1.mul (.refl w.keeps)).mono (by price))

lemma mul (h : s.Regular a S) (k : s.Regular b T) : s.Regular (a+b) (S*T) := by
  refine ⟨h.1.mul k.1, fun w => ?_⟩
  rw [cm_mul]
  exact (((h.comm w).comp k.keeps (k.twist w)).mono (by price)).add
    ((h.1.mul (k.comm w)).mono (by price))

end Regular

lemma Soft.regular (hz : s.Soft a z) : s.Regular a (mx z) :=
  ⟨Bound.mx hz.low hz.size, fun hw => hw.mult hz⟩

lemma dx_regular (s : Stage) (i : Fin 3) : s.Regular s.slack (s.dx i) :=
  ⟨s.dx_good i, fun hw => hw.deriv i⟩

/-! ### Regular operators commute to lower order

Indeed the absolute Gentle tests include scaled spatial derivatives
and Soft multipliers themselves. By symmetry they therefore include
Regular operators, with g = m minus their price.
-/

lemma Soft.dx_good (hz : s.Soft a z) (i : Fin 3) :
    s.Good (a-s.m) (cm (s.dx i) (mx z)) := by
  rw [cm_dx_mx]
  exact Bound.mx (hz.low.diag (s.D_diag _)) (hz.dx_size i)

lemma Bound.swap (h : s.Bound R a (cm S T)) : s.Bound R a (cm T S) := by
  rw [cm_swap]
  exact h.neg

lemma dx_gentle (s : Stage) (i : Fin 3) : s.Gentle 1 s.m (s.dx i) where
  keeps := (s.dx_good i).keeps
  relative := .inl rfl
  mult hz := hz.dx_good i
  deriv j := by rw [cm_dx]; exact .zero

lemma Soft.gentle (hz : s.Soft a z) : s.Gentle 1 (s.m-a) (mx z) where
  keeps := hz.regular.keeps
  relative := .inl rfl
  mult _ := by rw [cm_mx]; exact .zero
  deriv i := (hz.dx_good i).swap.mono (by price [s.sc])

lemma Regular.gentle (h : s.Regular a S) : s.Gentle 1 (s.m-a) S where
  keeps := h.keeps
  relative := .inl rfl
  mult hz := (h.comm hz.gentle).swap.mono (by price)
  deriv i := (h.comm (s.dx_gentle i)).swap.mono (by price [s.sc])

lemma Regular.cm_good (h : s.Regular a S) (h' : s.Regular b R) :
    s.Good (a+b-s.m) (cm S R) :=
  (h'.comm h.gentle).mono (by price)

/-- Low time multipliers test with arbitrary gain; thus commute exactly. -/
lemma Regular.mul_time (h : s.Regular a S) {f : Q s.K}
    (hf : s.Low f) (ht : Time f) (hz : s.Work z) :
    S (f*z) = f * S z := by
  have test (g : ℝ) : s.Gentle 1 g (mx f) := by
    refine ⟨.mx hf, .inl rfl, fun _ => ?_, fun i => ?_⟩
    · rw [cm_mx]; exact .zero
    · rw [cm_mx_dx, s.dx_time ht, map_zero, neg_zero]; exact .zero
  obtain ⟨p, hp⟩ := exists_l z
  symm
  rw [← sub_eq_zero]
  exact L.eq_zero (fun q => ((h.comm (test (p+a-q))).cost hz hp).mono (by price))

end Stage

/-! ## Transpose calculus on slabs -/

namespace Stage

variable (s : Stage)

lemma pairQ_dx (r : Slab) (i : Fin 3) (z w : Q s.K) :
    pairQ r (s.dx i z) w + pairQ r z (s.dx i w) = 0 := by
  rw [pairQ, pairQ, ← map_add, bar_dx, ← dx_mul, flux_dx]

def sign (neg : Bool) : s.K.A ℂ := if neg then -1 else 1

lemma sign_mul (i j : Bool) : s.sign (i ^^ j) = s.sign i * s.sign j := by
  cases i <;> cases j <;> simp [sign]

lemma sign_bd (i : Bool) : A.Bd 0 (s.sign i) := by
  cases i
  · exact A.Mag.one.bd
  · exact A.Mag.one.bd.neg

/-- The nominal adjoint is the operator itself with a sign.
We require this statement only up to error, in pairing, with a
one-order gain in price. -/
def Flip (a : ℝ) (neg : Bool) (S : Op s.K) : Prop :=
  ∀ (r : Slab) {z w} {p q : ℝ}, s.Work z → s.Work w → L p z → L q w →
    A.Bd (p+q+a-s.m) (pairQ r (S z) w - s.sign neg * pairQ r z (S w))

/-- Regular, and formally self/skew-adjoint (up to lower order). -/
structure Adj (a : ℝ) (neg : Bool) (S : Op s.K) : Prop extends Regular s a S where
  flip : s.Flip a neg S

variable {s} {a b p q : ℝ} {i j : Bool} {S R : Op s.K} {z w : Q s.K}

lemma flip_true : s.Flip a true S ↔
    ∀ (r : Slab) {z w} {p q : ℝ}, s.Work z → s.Work w → L p z → L q w →
      A.Bd (p+q+a-s.m) (pairQ r (S z) w + pairQ r z (S w)) := by
  simp only [Flip, sign, ↓reduceIte, neg_one_mul, sub_neg_eq_add]

namespace Flip

lemma skew (h : s.Flip a true S) (r : Slab)
    (hz : s.Work z) (hw : s.Work w) (hl : L p z) (hl' : L q w) :
    A.Bd (p+q+a-s.m) (pairQ r (S z) w + pairQ r z (S w)) :=
  flip_true.mp h _ hz hw hl hl'

lemma mono (h : s.Flip a i S) (hab : a ≤ b) : s.Flip b i S := by
  intro r z w p q hz hw hl hl'
  exact (h r hz hw hl hl').mono (by price)

lemma zero : s.Flip a i 0 := by
  intro r z w p q _ _ _ _
  simp only [LinearMap.zero_apply, pairQ_zero_left, pairQ_zero_right, mul_zero, sub_self]
  exact A.Bd.zero

lemma add (h : s.Flip a i S) (h' : s.Flip a i R) : s.Flip a i (S+R) := by
  intro r z w p q hz hw hl hl'
  rw [LinearMap.add_apply, LinearMap.add_apply, pairQ_add_left, pairQ_add_right, mul_add,
    add_sub_add_comm]
  exact (h r hz hw hl hl').add (h' r hz hw hl hl')

lemma sub (h : s.Flip a i S) (h' : s.Flip a i R) : s.Flip a i (S-R) := by
  intro r z w p q hz hw hl hl'
  rw [LinearMap.sub_apply, LinearMap.sub_apply, pairQ_sub_left, pairQ_sub_right, mul_sub,
    sub_sub_sub_comm]
  exact (h r hz hw hl hl').sub (h' r hz hw hl hl')

lemma smul (h : s.Flip b i S) {c : s.K.A ℂ} (hc : A.Bd a c) (hr : A.conj c = c) :
    s.Flip (a+b) i (c • S) := by
  intro r z w p q hz hw hl hl'
  rw [LinearMap.smul_apply, LinearMap.smul_apply, pairQ_smul_left, pairQ_smul_right, hr,
    mul_left_comm (s.sign i), ← mul_sub]
  exact (hc.mul (h r hz hw hl hl')).mono (by price)

end Flip

namespace Adj

lemma mono (h : s.Adj a i S) (hab : a ≤ b) : s.Adj b i S :=
  ⟨h.toRegular.mono hab, h.flip.mono hab⟩

lemma zero : s.Adj a i 0 :=
  ⟨Regular.zero, Flip.zero⟩

lemma add (h : s.Adj a i S) (h' : s.Adj a i R) : s.Adj a i (S+R) :=
  ⟨h.toRegular.add h'.toRegular, h.flip.add h'.flip⟩

lemma sub (h : s.Adj a i S) (h' : s.Adj a i R) : s.Adj a i (S-R) :=
  ⟨h.toRegular.sub h'.toRegular, h.flip.sub h'.flip⟩

lemma total {ι : Type*} [Fintype ι] {f : ι → Op s.K} (h : ∀ k, s.Adj a i (f k)) :
    s.Adj a i (∑ k, f k) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun k _ => h k)

lemma smul (h : s.Adj b i S) {c : s.K.A ℂ} (hc : A.Bd a c) (hr : A.conj c = c) :
    s.Adj (a+b) i (c • S) :=
  ⟨h.toRegular.smul hc, h.flip.smul hc hr⟩

lemma mul (h : s.Adj a i S) (h' : s.Adj b j R) :
    s.Adj (a+b) (i ^^ j) (S*R) := by
  refine ⟨h.toRegular.mul h'.toRegular, ?_⟩
  intro r z w p q hz hw hl hl'
  rw [s.sign_mul, mul_assoc]
  have e₁ := h.flip r (h'.toBound.work hz) hw (h'.cost hz hl) hl'
  have e₂ := h'.flip r hz (h.toBound.work hw) hl (h.cost hw hl')
  have e₃ := hl.pairQ r ((h'.toRegular.cm_good h.toRegular).cost hw hl')
  rw [cm_apply, pairQ_sub_right] at e₃
  rw [← sub_add_sub_cancel (pairQ r ((S*R) z) w) (s.sign i * pairQ r (R z) (S w)) _,
    ← mul_sub]
  refine (e₁.mono (by price)).add ?_
  rw [← sub_add_sub_cancel (pairQ r (R z) (S w)) (s.sign j * pairQ r z (R (S w))) _,
    ← mul_sub]
  exact ((s.sign_bd i).mul (e₂.add (((s.sign_bd j).mul e₃).mono (by price)))).mono (by price)

end Adj

lemma Soft.adj (hz : s.Soft a z) (hr : bar z = z) : s.Adj a false (mx z) := by
  refine ⟨hz.regular, ?_⟩
  intro r x y p q _ _ _ _
  rw [mx_apply, mx_apply, pairQ_mul, hr]
  simp only [sign, Bool.false_eq_true, ↓reduceIte, one_mul, sub_self]
  exact A.Bd.zero

lemma Coef.adj {f : ℋ (X 4 → ℝ)} (hz : s.Coef 0 f z) : s.Adj 0 false (mx z) :=
  hz.soft.adj hz.real

lemma dx_adj (s : Stage) (i : Fin 3) : s.Adj s.slack true (s.dx i) := by
  refine ⟨s.dx_regular i, flip_true.mpr ?_⟩
  intro r z w p q _ _ _ _
  rw [pairQ_dx]
  exact A.Bd.zero

end Stage

/-! ## Principal operator

Work for the most part at normalized scale with generator `gen`
divided by the frequency scale M. Split it into the dispersive piece
(`quad`), transverse transport piece (`-cross e`), and vertical
transport piece (`-vert`). Group the first two together (`par`) for
better regularity than the whole.
-/

namespace Stage

variable (s : Stage)

/-- Sum of transverse transport terms. -/
def cross (f : Fin 2 → Q s.K) : Op s.K :=
  ∑ i, mx (f i) * s.dx i.succ

/-- Scaled longitudinal derivative. -/
def T : Op s.K := s.dx 0 + s.cross s.β

lemma gal : Long.Ctx (n := 1) s.strip s.W.gal (s.h - s.σ) s.P.β 0 where
  fits := (scene_fits_both s.scene).2
  drift := {
    sup := s.model.small
    mult := fun i => ((s.β_ok i).rep.rect (S := s.strip)).mp (s.β_ok i).low.rectangle }
  pot := Long.potential_zero _

/-- Scalar longitudinal inverse. -/
def prim : Op s.K :=
  show Op s.strip.K from
    LinearMap.proj 0 ∘ₗ s.gal.solution ∘ₗ LinearMap.pi (fun _ => LinearMap.id)

/-- Scaled longitudinal primitive. -/
def J : Op s.K := s.M • s.prim

def lap : Op s.K :=
  ∑ i, ∑ j, mx (s.γ i j) * (s.dx i.succ * s.dx j.succ)

def quad : Op s.K := half s.K • (mx s.b * (s.J * s.lap))

def par : Op s.K := s.quad - s.cross s.e

def vert : Op s.K := mx s.v * s.dx 0

/-- Generator of principal evolution (see comparison in `gen_rep`). -/
def gen : Op s.K := s.M • (s.par - s.vert)

lemma cross_apply (f : Fin 2 → Q s.K) (z : Q s.K) :
    s.cross f z = ∑ i, f i * s.dx i.succ z := by
  rw [cross, LinearMap.sum_apply]
  rfl

lemma lap_apply (z : Q s.K) :
    s.lap z = ∑ i, ∑ j, s.γ i j * s.dx i.succ (s.dx j.succ z) := by
  simp only [lap, LinearMap.sum_apply, Module.End.mul_apply, mx_apply]

lemma quad_apply (z : Q s.K) :
    s.quad z = half s.K • (s.b * s.J (s.lap z)) := rfl

lemma vert_apply (z : Q s.K) : s.vert z = s.v * s.dx 0 z := rfl

lemma vert_swap : s.vert = s.dx 0 * mx s.v - mx (s.dx 0 s.v) := by
  rw [← cm_dx_mx, cm_def, sub_sub_cancel, vert]

lemma M_cross (f : Fin 2 → Q s.K) (z : Q s.K) :
    s.M • s.cross f z = ∑ i, f i * dv i.succ.succ z := by
  rw [cross_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [← mul_smul_comm, dx, M_D])

lemma M_T (z : Q s.K) : s.M • s.T z = dr s.β z := by
  rw [T, LinearMap.add_apply, smul_add, M_cross, dx, M_D, dr_apply]
  rfl

lemma cross_good {a : ℝ} {f : Fin 2 → Q s.K} (hf : ∀ i, s.Low (f i))
    (h : ∀ i, U a (f i)) : s.Good (a + s.slack) (s.cross f) :=
  Bound.total (fun i => (Bound.mx (hf i) (h i)).mul (s.dx_good i.succ))

lemma drift_small : s.Good (-(s.h - s.σ) + s.slack) (s.cross s.β) :=
  s.cross_good (fun i => (s.β_ok i).low) s.β_small

lemma T_good : s.Good 0 s.T :=
  s.dx0_good.add (s.drift_small.mono (by price [s.sc]))

lemma vert_good : s.Good 0 s.vert :=
  ((Bound.mx s.v_ok.low s.v_ok.size).mul s.dx0_good).mono (by price)

lemma J_good : s.Good 0 s.J where
  keeps := by
    intro p hp z hz
    have h : ∀ y, (∀ i, Fq p (y i)) → ∀ i, Fq p (s.gal.D y i) := by
      intro y hy i
      rw [s.gal.D_scalar]
      change Fq p (dr s.β (y i))
      erw [← M_T]
      exact (s.T_good.keeps hp (hy i)).smul s.M
    exact (s.gal.spec (z := fun _ => z) h (fun _ => hz) 0).smul s.M
  rel {z a} _ h := ((s.gal.cost (z := fun _ => z) (fun _ => h) 0).smul s.M_bd).mono
    (show s.m + (a-s.m) ≤ a+0 by price)

variable {z : Q s.K}

lemma TJ (hz : s.Work z) : s.T (s.J z) = z := by
  rw [J, LinearMap.smul_apply, map_smul, M_T]
  have h := congrFun (s.gal.right_inv (z := fun _ => z) (fun _ => hz)) 0
  rw [s.gal.D_scalar] at h
  exact h

lemma JT (hz : s.Work z) : s.J (s.T z) = z := by
  rw [J, LinearMap.smul_apply, ← map_smul, M_T]
  have h := s.gal.left_inv (y := fun _ => z) (fun _ => hz)
  have he : s.gal.D (fun _ => z) = fun _ => dr s.β z := funext fun _ => s.gal.D_scalar ..
  rw [he] at h
  exact congrFun h 0

lemma gen_apply (z : Q s.K) :
    s.gen z =
      -(s.M • s.cross s.c z) - s.v * dr s.β z +
        half s.K • (s.b * s.prim (s.M • s.M • s.lap z)) := by
  have advect : s.cross s.e z + s.vert z = s.cross s.c z + s.v * s.T z := by
    simp only [T, vert_apply, LinearMap.add_apply, cross_apply, e, add_mul, mul_add,
      mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_assoc]
    exact congrArg (_ + ·) (add_comm ..)
  change s.M • (s.quad z - s.cross s.e z - s.vert z) = _
  rw [sub_sub, advect, smul_sub, smul_add, ← mul_smul_comm, M_T, sub_eq_neg_add,
    neg_add, ← sub_eq_add_neg]
  rw [quad_apply, smul_comm s.M, ← mul_smul_comm, map_smul, map_smul]
  rfl

lemma lap_rep {f : ℋ (X 4 → ℂ)} (hz : Rep f z) :
    Rep (s.P.lap f) (s.M • s.M • s.lap z) := by
  rw [lap_apply]
  simp only [Finset.smul_sum]
  refine Rep.total (fun i => Rep.total (fun j => ?_))
  rw [← mul_smul_comm, ← mul_smul_comm, dx, M_D, ← map_smul, dx, M_D]
  exact (s.γ_ok i j).rep.mul ((hz.dv _).dv _)

lemma prim_rep {f : ℋ (X 4 → ℂ)} (hz : Rep f z) :
    Rep (s.W.gal.inv s.P.β f) (s.prim z) :=
  s.gal.rep_solution (f := fun _ => f) (fun _ => hz) 0

lemma gen_rep {f : ℋ (X 4 → ℂ)} (hz : Rep f z) :
    Rep (s.P.gen s.W f) (s.gen z) := by
  rw [gen_apply, M_cross]
  unfold Principal.gen
  apply Rep.add
  · exact (Rep.total (fun i => (s.c_ok i).rep.mul (hz.dv _))).neg.sub
      (s.v_ok.rep.mul (hz.dr (fun i => (s.β_ok i).rep)))
  · exact (s.b_ok.rep.mul (s.prim_rep (s.lap_rep hz))).half

end Stage

/-! Linear version for Galerkin. -/

open Galerkin (FieldFn)

def crossOp (f : Fin 2 → X 4 → ℝ) : Module.End ℂ FieldFn :=
  ∑ i, LinearMap.mulLeft ℂ (cx (f i)) * pdOp i.succ.succ

def lapOp (P : Principal) : Module.End ℂ FieldFn :=
  ∑ i, ∑ j, LinearMap.mulLeft ℂ (cx (P.γ i j)) * (pdOp i.succ.succ * pdOp j.succ.succ)

/-- Linear extension of the generator. -/
def genOp (W : Window) (P : Principal) : Module.End ℂ FieldFn :=
  -crossOp P.c - LinearMap.mulLeft ℂ (cx P.v) * (pdOp 1 + crossOp P.β) +
  (1/2 : ℂ) • (LinearMap.mulLeft ℂ (cx P.b) * (W.gal.inv P.β * lapOp P))

lemma Stage.genOp_rep (s : Stage) {f : ℋ (X 4 → ℂ)} {z : Q s.K} (hz : Rep f z) :
    Rep (genOp s.W s.P f) (s.gen z) := by
  have h₁ : Ev (∀ i, pdOp i f = pd i f) :=
    Filter.eventually_all.mpr hz.reg.pdOp_eq
  have h₂ : Ev (∀ i j, pdOp i (pd j f) = pd i (pd j f)) :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
      (fun j => (hz.dv j).reg.pdOp_eq i))
  apply (s.gen_rep hz).congr
  evt [h₁, h₂]
  simp only [genOp, crossOp, lapOp, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.neg_apply, LinearMap.sum_apply, Module.End.mul_apply, LinearMap.smul_apply, h₁, h₂]
  rfl

/-! ## Application to the generator -/

namespace Stage

variable (s : Stage)

lemma cross_adj {f : Fin 2 → Q s.K} (hf : ∀ i, s.Adj 0 false (mx (f i))) :
    s.Adj s.slack true (s.cross f) :=
  Adj.total (fun i => ((hf i).mul (s.dx_adj i.succ)).mono (by price))

lemma T_adj : s.Adj s.slack true s.T :=
  (s.dx_adj 0).add (s.cross_adj (fun i => (s.β_ok i).adj))

lemma lap_adj : s.Adj (2*s.slack) false s.lap :=
  Adj.total (fun i => .total (fun j =>
    ((s.γ_ok i j).adj.mul ((s.dx_adj i.succ).mul (s.dx_adj j.succ))).mono (by price)))

/-- Inverse commutator identity on band. -/
lemma cm_J {W : Op s.K} {z : Q s.K} (h : s.Keeps W) (hz : s.Work z) :
    cm W s.J z = -s.J (cm W s.T (s.J z)) := by
  rw [cm_apply, cm_apply, s.TJ hz, map_sub, s.JT (h.work (s.J_good.work hz)), neg_sub]

-- From the identity and the same test for T we control the commutator
-- on z in terms of bounds on the *solution* Jz. In the relative case,
-- absorb the small commutator to first bound W(Jz) in terms of Wz.

lemma J_regular : s.Regular s.slack s.J := by
  refine ⟨s.J_good.mono (by price [s.sc]), ?_⟩
  intro R g W h
  refine ⟨h.keeps.cm s.J_good.keeps, ?_⟩
  intro z p hz hl
  have err {t} (hJ : L t (R (s.J z))) : L (t+(s.slack-g)) (cm W s.J z) := by
    rw [s.cm_J h.keeps hz]
    exact (((s.J_good.mul (s.T_adj.comm h)).mono (zero_add _).le).rel
      (s.J_good.work hz) hJ).neg
  apply err
  rcases h.relative with rfl | ⟨he, hg⟩
  · exact s.J_good.cost0 hz hl
  subst R
  apply L.absorb
  intro t ht hm
  have hw := s.J_good.cost0 (h.keeps.work hz) hl
  have hl' : L (max (t+(s.slack-g)) p) (W (s.J z)) := by
    rw [← sub_add_cancel (W (s.J z)) (s.J (W z))]
    exact ((err hm.l).mono (le_max_left ..)).add (hw.mono (le_max_right ..))
  price only [hg, ht, hm.le hl']

lemma J_adj : s.Adj s.slack true s.J := by
  refine ⟨s.J_regular, flip_true.mpr ?_⟩
  intro r z w p q hz hw hl hl'
  have h := s.T_adj.flip.skew r (s.J_good.work hz) (s.J_good.work hw)
    (s.J_good.cost0 hz hl) (s.J_good.cost0 hw hl')
  rw [s.TJ hz, s.TJ hw, add_comm (pairQ ..)] at h
  exact h

lemma quad_adj : s.Adj (3*s.slack) true s.quad :=
  ((s.b_ok.adj.mul (s.J_adj.mul s.lap_adj)).smul half_bd conj_half).mono (by price)

lemma par_adj : s.Adj (3*s.slack) true s.par :=
  s.quad_adj.sub
    ((s.cross_adj (fun i => (s.e_soft i).adj (s.e_real i))).mono (by price [s.sc]))

lemma vert_regular : s.Regular (s.δ + s.slack) s.vert :=
  s.v_soft.regular.mul (s.dx_regular 0)

/-- Vertical transport needs to use the particular divergence form,
since one spatial derivative in general can be costly. -/
lemma vert_flip : s.Flip 0 true s.vert := by
  apply flip_true.mpr
  intro r z w p q _ _ hl hl'
  have h : pairQ r (s.vert z) w + pairQ r z (s.vert w) =
      -pairQ r (s.dx 0 s.v * z) w := by
    rw [s.vert_apply w, pairQ_mul, s.v_ok.real, s.vert_swap, LinearMap.sub_apply,
      pairQ_sub_left]
    rw [sub_add_eq_add_sub, Module.End.mul_apply, mx_apply, pairQ_dx, zero_sub, mx_apply]
  rw [h]
  exact ((s.dx0_v_size.mulL hl).pairQ r hl').neg.mono (by price)

-- Thus the generator has price m + 3*slack in size and flip, but
-- m + δ + slack in commutators with Gentle tests. To improve upon
-- the latter, specific tests will use structure of vertical transport.

lemma gen_regular : s.Regular (s.m + (s.δ + s.slack)) s.gen :=
  ((s.par_adj.toRegular.mono (by price [s.sc])).sub s.vert_regular).smul s.M_bd

lemma gen_good : s.Good (s.m + 3*s.slack) s.gen :=
  (s.par_adj.toBound.sub (s.vert_good.mono (by price [s.sc]))).smul s.M_bd

lemma gen_flip : s.Flip (s.m + 3*s.slack) true s.gen :=
  (s.par_adj.flip.sub (s.vert_flip.mono (by price [s.sc]))).smul s.M_bd s.conj_M

lemma gen_skew (r : Slab) {z w : Q s.K} {p q : ℝ}
    (hz : s.Work z) (hw : s.Work w) (hl : L p z) (hl' : L q w) :
    A.Bd (p+q+3*s.slack) (pairQ r (s.gen z) w + pairQ r z (s.gen w)) :=
  (s.gen_flip.skew r hz hw hl hl').mono (by price)

lemma gen_mul_time {f z : Q s.K} (hf : s.Low f) (ht : Time f) (hz : s.Work z) :
    s.gen (f*z) = f * s.gen z :=
  s.gen_regular.mul_time hf ht hz

/-- Quadratic transverse form. -/
def form : Op s.K :=
  half s.K • (mx s.b * s.lap)

lemma form_sum : s.form =
    half s.K • (∑ i, ∑ j, mx (s.b * s.γ i j) * (s.dx i.succ * s.dx j.succ)) := by
  simp only [form, lap, Finset.mul_sum, map_mul, mul_assoc]

lemma form_apply (z : Q s.K) :
    s.form z =
      half s.K • (∑ i, ∑ j, (s.b * s.γ i j) * s.dx i.succ (s.dx j.succ z)) := by
  rw [form_sum]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply, mx_apply]

lemma form_adj : s.Adj (2*s.slack) false s.form :=
  ((s.b_ok.adj.mul s.lap_adj).smul half_bd conj_half).mono (by price)

/-- Multiplying by the longitudinal derivative reduces the dispersive term
to the transverse form, up to lower order. -/
lemma quad_T : s.Good (3*s.slack - s.m) (s.quad * s.T - s.form) := by
  refine ⟨(s.quad_adj.keeps.mul s.T_good.keeps).sub s.form_adj.keeps, ?_⟩
  intro z p hz hl
  change L p z at hl
  have hc := s.lap_adj.toRegular.cm_good s.T_adj.toRegular
  have hj := (s.J_good.mul hc).cost hz hl
  rw [Module.End.mul_apply, cm_apply, map_sub, s.JT (s.lap_adj.toBound.work hz)] at hj
  change L _ (half s.K • (s.b * s.J (s.lap (s.T z))) - half s.K • (s.b * s.lap z))
  rw [← smul_sub, ← mul_sub]
  exact ((s.b_ok.size.mulL_free hj).smul half_bd).mono (by price)

end Stage

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad
