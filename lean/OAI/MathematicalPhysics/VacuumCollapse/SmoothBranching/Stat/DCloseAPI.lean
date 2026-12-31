module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.CloseNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Moderate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Project
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatCNice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.CapAPI

/-!
# The vacuum solve: unknowns, equations and gauges

V.D9–12. At a macroscopic solution with gas, we add the statistical waves
and corrections `Y` to solve the vacuum equation. As in the macroscopic
joint system, we use a cap stress unknown and impose the divergence equation
too. `vacuum` gives the residual; `model` the operator for which we build an
approximate right inverse (with some oscillatory coefficients).

The metric unknowns in `Y` are split in two: `v` for low and moderate
frequencies, `w` for higher. The wave depends on some controlled
components of `Y` (`crop`, with `v` through a frequency cutoff).
The relevant gauges are defined here; `yG` combines Sobolev and jet
bounds with slice bounds on the dyadic pieces of `v` and their equations,
so that we can feed the inputs to the wave construction.
We also have the gauge command and launch variation as in macro rendering;
the latter doesn't enter the vacuum equation directly, but the wave
depends on it and effects the linear response expected in the macro solve.

We work through any high enough absolutely standard regularity, tuning
the gauge and cutoff accordingly, so the moderate-frequency estimates
needn't have orbital decay of unlimited order relative to a single cutoff.
See `Tune`. The algorithms for the wave already work on an entire `batch`
independent of this tuning.

We also present the requirements on the wave family, the two corrections to the
Picard updates (a projected piece, and a small remainder), and the estimates
needed of the oscillatory parametrix.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
namespace D

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Cyl Micro

open scoped Render.ModuleShortcut

/-! ## Calendar and levels -/

/-- The macro family, with cap, period, and regularity parameters. -/
structure Calendar where
  α : ℝ
  p : ℕ
  l : ℕ
  K : Set Core

open Render.Gas in
/-- Just the linear and dilation laws for the gas response from
`Render.Gas.OutputLaw`. We don't need differentiability here. -/
structure LightLaw (d : Seed) : Prop where
  dilate_output ⦃a : ℝ⦄ : 0 < a → dilate a (output 1 d) = output 1 (dilate a d)
  add ⦃e f : Seed⦄ : (srcG 1 8).mem e → (srcG 1 8).mem f →
    dOutput 1 d (e + f) = dOutput 1 d e + dOutput 1 d f
  smul ⦃e : Seed⦄ : (srcG 1 8).mem e → ∀ c : ℝ, dOutput 1 d (c • e) = c • dOutput 1 d e
  dilate_dOutput ⦃a : ℝ⦄ : 0 < a → ∀ ⦃e : Seed⦄, (srcG 1 8).mem e →
    dilate a (dOutput 1 d e) = dOutput 1 (dilate a d) (dilate a e)

namespace Calendar

open Render.Gas

abbrev c (C : Calendar) := gasMode C.α

def macroG (C : Calendar) : Gauge Core := dataC C.c (3000 + C.l)

/-- Jet and Sobolev costs for the gas response. See `Render.Gas.Bounds`
and `SmoothingAPI`, respectively. -/
def Cost (j : ℕ) (d : Seed) (a : ℝ) : Prop :=
  cdGauge j (stressSeed d) a ∧
  ∀ e r, (srcG 1 8).mem e → srcG 1 (j+3) e r →
    cdGauge j (dStressSeed d e) (a*r)

def CostH (s : ℝ) (d : Seed) (a : ℝ) : Prop :=
  ∀ e r, (srcG 1 12).mem e →
    ((hLoc (s+1)).prod (phaseGauge 1 (⌈s⌉₊+15))) e r →
    hLoc (s + 1/1000) (dStressSeed d e) (a*r)

/-- Variant for solving at a single macro datum without periodicity.
It assumes only particular properties of the gas, allowing applications
where one does *not* have renderer estimates for general launch on
that metric. Also, the gauge block need not be the canonical one. -/
structure Solo (l : ℕ) (d : Core) : Prop where
  mem : (dataC (gasMode 2) (3000+l)).mem d
  base : Base d.g
  g : ∃ S, IsCompact S ∧ S ⊆ {a | Sliced (EAlg.mat a)} ∧ ∀ x, x ≠ 0 → d.g x ∈ S
  block : ∃ S, IsCompact S ∧ S ⊆ {a | Block.Pos a} ∧ ∀ x, x ≠ 0 → d.block x ∈ S
  exactData : ExactData d
  stress : d.stress = 0
  law : LightLaw d.1
  cost (j : ℕ) : j ≤ l → ∃ a, Cost j d.1 a
  costH (s : ℝ) : 0 ≤ s → ⌈s⌉₊ ≤ l → ∃ a, CostH s d.1 a

def one (l : ℕ) (d : Core) : Calendar := ⟨2, 0, l, {d}⟩

structure Single (C : Calendar) : Prop where
  alpha : C.α = 2
  period : C.p = 0
  solo : ∃ d, C.K = {d} ∧ Solo C.l d

/-- Common hypothesis sufficient for a number of estimates
in both the classic (periodic) and solo (nonperiodic) cases. -/
structure Good (C : Hy Calendar) : Prop where
  old : Std 1 C
  huge : Huge 0 ↑C.l
  support : (Ev (Setup C.c C.p C.l C.K) ∧ Ev (∀ d ∈ C.K, stationed d.1 = d)) ∨
    Ev (Single C)

/-- Calendar for the periodic vacuum construction. -/
structure Classic (C : Hy Calendar) : Prop extends Good C where
  setup : Ev (Setup C.c C.p C.l C.K)
  stationed : Ev (∀ d ∈ C.K, stationed d.1 = d)

variable {C : Hy Calendar}

theorem classic (old : Std 1 C) (huge : Huge 0 ↑C.l)
    (setup : Ev (Setup C.c C.p C.l C.K))
    (stationed : Ev (∀ d ∈ C.K, stationed d.1 = d)) : Classic C :=
  ⟨⟨old, huge, .inl ⟨setup, stationed⟩⟩, setup, stationed⟩

theorem good_one {l : Hy ℕ} {d : Hy Core}
    (old : Std 1 (one l d)) (huge : Huge 0 ↑l)
    (h : Ev (Solo l d)) : Good (one l d) :=
  ⟨old, huge, .inr (h.mono fun h => ⟨rfl, rfl, _, rfl, h⟩)⟩

theorem Good.either (h : Good C) : Classic C ∨ Ev (Single C) :=
  h.support.imp_left fun ⟨a,b⟩ => ⟨h,a,b⟩

theorem Good.loops (h : Good C) {d : Hy Core} (hd : Ev (d ∈ C.K)) : Ev (Loops C.p d) := by
  rcases h.either with h|h
  · exact (h.setup.and hd).mono fun ⟨hs, hd⟩ => hs.loops hd
  · exact h.mono fun h => by simp [h.period, Loops]

end Calendar

/-- The low Picard level for the metric on the ball. -/
def bottomLevel := 8 + densityLevel

/-- Auxiliary strong level, but still low enough to test intrinsic solvability. -/
def auxLevel := 11 + densityLevel

theorem bottomLevel_lb : 1000000000 ≤ bottomLevel := by
  rw [bottomLevel, densityLevel_eq, baseLevel_eq]
  norm_num

theorem bottomLevel_pos : 0 < bottomLevel :=
  lt_of_lt_of_le (by norm_num) bottomLevel_lb

theorem auxLevel_eq : auxLevel = 3 + bottomLevel := by
  rw [auxLevel, bottomLevel, ← add_assoc]

theorem bottom_le_aux : bottomLevel ≤ auxLevel :=
  auxLevel_eq.symm ▸ Nat.le_add_left ..

/-- A level a little above half `i`, useful in product estimates. -/
def midLevel (i : ℕ) := 100 + i/2

theorem midLevel_mono : Monotone midLevel :=
  fun _ _ h => by unfold midLevel; omega

/-! ## The small exponents -/

/-- Dyadic input cutoff. -/
def cropFreq (N β : ℝ) := N ^ (1 + 10*β)

/-- Where the change of operator at high frequency starts. -/
def shiftFreq (N β : ℝ) := N ^ (1 + β)

structure Tune where
  ag : ℝ
  δ : ℝ
  k : ℕ

namespace Tune

structure Good (t : Tune) : Prop where
  ag : GoodAg t.ag
  delta : GoodDelta t.ag t.δ
  k : 100 + auxLevel ≤ t.k

def beta (t : Tune) : ℝ := t.δ / (100000000 * t.k)

namespace Good

variable {t : Tune} (h : Good t)
include h

theorem aux_le : auxLevel ≤ t.k :=
  (Nat.le_add_left ..).trans h.k

theorem bot_le : bottomLevel ≤ t.k := bottom_le_aux.trans h.aux_le

theorem kpos : 0 < t.k := bottomLevel_pos.trans_le h.bot_le

theorem δ_pos : 0 < t.δ := h.delta.1

theorem beta_pos : 0 < t.beta :=
  div_pos h.δ_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr h.kpos))

theorem beta_le : t.beta ≤ t.δ / 100000000 :=
  div_le_div_of_nonneg_left h.δ_pos.le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (by exact_mod_cast h.kpos))

theorem beta_k : t.beta * t.k = t.δ / 100000000 := by
  rw [beta, ← div_div, div_mul_cancel₀]
  exact_mod_cast h.kpos.ne'

variable [Freq]
local notation "N" => Freq.N

/-- Useful hints for growth tactics. -/
theorem powers : (Ev (0 < N) ∧ 1 ≺ₛ N) ∧
    (1 ≺ₛ N ^ t.ag ∧ N ^ t.ag ≺ₛ N ^ gap) ∧
    (1 ≺ₛ N ^ t.δ ∧ N ^ t.δ ≺ₛ N ^ (t.ag / 1000000000)) ∧
    (1 ≺ₛ N ^ t.beta ∧ N ^ t.beta ≲ₛ N ^ (t.δ / 100000000)) :=
  ⟨freq_hints, h.ag.powers, h.delta.powers, freq_large h.beta_pos, freq_le h.beta_le⟩

theorem crop_cut : SlotCut t.δ (cropFreq N t.beta) :=
  Freq.huge.one_lt.mono fun a =>
    ⟨le_trans (Real.rpow_one _).ge (Real.rpow_le_rpow_of_exponent_le a.le
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) h.beta_pos.le))),
     Real.rpow_le_rpow_of_exponent_le a.le (by linarith only [h.beta_le, h.δ_pos])⟩

theorem crop_large : N ≺ₛ cropFreq N t.beta := by
  dgrow [h.powers] unfolding [cropFreq]

theorem shift_large : N ≺ₛ shiftFreq N t.beta := by
  dgrow [h.powers] unfolding [shiftFreq]

end Good

end Tune

/-! ## Unknown and residual -/

/-- Low and high metric corrections, cap stress correction, command and launch variation. -/
abbrev Y := Tensor × Tensor × Tensor × VField × Launch

namespace Y

def v : Y →ₗ[ℝ] Tensor := LinearMap.fst ..

def w : Y →ₗ[ℝ] Tensor := LinearMap.fst .. ∘ₗ LinearMap.snd ..

def c : Y →ₗ[ℝ] Tensor := LinearMap.fst .. ∘ₗ LinearMap.snd .. ∘ₗ LinearMap.snd ..

def a : Y →ₗ[ℝ] VField where
  toFun y := y.2.2.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def H : Y →ₗ[ℝ] Launch where
  toFun y := y.2.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def u : Y →ₗ[ℝ] Tensor := v + w

def ctrl : Y →ₗ[ℝ] Ctrl := (u.prod H).prod (c.prod a)

def low : Tensor →ₗ[ℝ] Y := LinearMap.inl ..

theorem u_apply (y : Y) : y.u = y.v + y.w := rfl

theorem ctrl_apply (y : Y) : y.ctrl = ((y.u, y.H), y.c, y.a) := rfl

theorem low_apply (z : Tensor) : low z = (z, 0, 0, 0, 0) := rfl

theorem parts (y : Y) : (y.v, y.w, y.c, y.a, y.H) = y := rfl

theorem u_scroll (j : ℤ) (y : Y) : (scroll j y).u = scroll j y.u := by
  rw [u_apply, u_apply, map_add]
  rfl

theorem ctrl_scroll (j : ℤ) (y : Y) : (scroll j y).ctrl = scroll j y.ctrl := by
  rw [ctrl_apply, ctrl_apply, u_scroll]
  rfl

end Y

section

open Matrix Render.Gravity

/-- Metric perturbation with wave `x`. -/
def pert (x : Tensor) (y : Y) := y.u + x

def newCap (d : Core) (x : Tensor) (y : Y) := d.stress + y.c + impost d x

/-- For the divergence equation we lower by the new and raise by
the background metric. The lowered version is particularly suitable
for the algebraic analysis of the error from `impost`. -/
def shiftDiv (d : Core) (g' σ : Tensor) : VField := fun z =>
  (EAlg.mat (d.g z))⁻¹ *ᵥ EAlg.mat (g' z) *ᵥ divert g' σ z

def vacuum (d : Core) (x : Tensor) (y : Y) : Force :=
  let h := pert x y
  let g' := d.g + h
  let σ := newCap d x y
  (grav g' - σ + gaugeZ d.block (gaugeC d.block h - y.a), shiftDiv d g' σ)

/-- Oscillatory change to the joint operator. Update the principal
coefficients at metric perturbation `h`. In the first order coefficients
use just the change from the wave `x`. -/
def deltaOp (d : Core) (h x w : Tensor) : Tensor :=
  gravPrin (d.g + h) w - gravPrin d.g w - puncture (fun z =>
    ∑ i, (einB (rj1 (d.g + x) z) i - einB (rj1 d.g z) i) *ᵥ (rj1 w z).2 i)

/-- Linear model for the approximate inverse (wave `x` and metric correction `u` fixed). -/
def modelWith (op : Core → Ctrl → Force) (d : Core) (x u : Tensor) (z : Y) : Force :=
  op d z.ctrl + (deltaOp d (u+x) x z.w, 0)

attribute [irreducible] modelWith

/-- The usual model, based on the joint linearized operator. -/
abbrev model := modelWith linOp

attribute [irreducible] vacuum deltaOp

end

/-! ## Dyadic inputs and their size -/

/-- Piece of `v` at dyadic frequency `dyFreq i` if within the cutoff. -/
def clip (B : ℝ) (i : ℕ) : Tensor →ₗ[ℝ] Tensor :=
  if dyFreq i ≤ B then cLP (dyFreq i) else 0

/-- Input sent to the wave generator. -/
def crop (B : ℝ) : Y →ₗ[ℝ] Parts :=
  ((LinearMap.pi (clip B)).comp Y.v).prod Y.H

theorem crop_apply (B : ℝ) (y : Y) :
    crop B y = (fun i => clip B i y.v, y.H) := rfl

theorem crop_stop (B : ℝ) (y : Y) (i : ℕ) (hi : B < dyFreq i) :
    (crop B y).1 i = 0 := by simp [crop_apply, clip, not_le.mpr hi]

/-- Trace size: sup over all times and spots. -/
def sliceG {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Gauge (V 4 → E) :=
  Gauge.all fun j : ℤ => Gauge.all fun t : ℝ =>
    (torGauge (n := 3) 1).pull fun v x => spot j v (tx t x)

/-- Trace requirements at a frequency. -/
def slotG (d : Core) (q : ℝ) : Gauge Tensor :=
  (allow (q^(-1 - sExp)) sliceG).both ((allow (q^dExp) sliceG).pull (lhs d))

def slotsG (N : ℝ) (d : Core) : Gauge (ℕ → Tensor) :=
  Gauge.all fun i : Fin (lastBlock N + 1) => (slotG d (dyFreq i)).pull fun v => v i

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [gr : GRel R b]

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem slicePull_valid (j : ℤ) (t : ℝ) :
    ((torGauge (n := 3) 1).pull fun (v : V 4 → E) x => spot j v (tx t x)).Valid :=
  (torGauge_valid _).pull (fun _ _ => by funext x; rw [map_add]; rfl)
    (fun _ _ => by funext x; rw [map_smul]; rfl)

theorem sliceG_valid : (sliceG (E := E)).Valid :=
  Gauge.all_valid fun j => Gauge.all_valid (slicePull_valid j)

theorem sliceG_ball {v : V 4 → E} {r : ℝ} :
    sliceG v r ↔ ∀ j t, TorBall (n := 3) 1 (fun x => spot j v (tx t x)) r :=
  ⟨fun h j => (h.2 j).2, fun h => ⟨(h 0 0).nonneg, fun j => ⟨(h j 0).nonneg, h j⟩⟩⟩

include gr in
theorem gbound_sliceG {v : Hy (V 4 → E)} {r : Hy ℝ} :
    GBound R sliceG v r ↔ ∀ (j : Hy ℤ) (t : Hy ℝ),
      GBound R (torGauge (n := 3) 1) (fun x => spot j v (tx t x)) r :=
  (gbound_all_iff (.of_forall fun _ => Gauge.all_valid (slicePull_valid _))).trans
    (forall_congr' fun _ => gbound_all_iff (.of_forall fun _ => slicePull_valid _ _))

end Slice

section Slots

variable {N q : ℝ} {d : Core}

theorem slotG_valid : (slotG d q).Valid :=
  (allow_valid sliceG_valid).both ((allow_valid sliceG_valid).pull (lhs_add d) (lhs_smul d))

private theorem slotPull_valid (i : ℕ) :
    ((slotG d (dyFreq i)).pull (fun v : ℕ → Tensor => v i)).Valid :=
  slotG_valid.pull (fun _ _ => rfl) (fun _ _ => rfl)

theorem slotsG_valid : (slotsG N d).Valid :=
  Gauge.all_valid fun _ => slotPull_valid _

theorem slotG_ball {v : Tensor} {r : ℝ} (hq : 0 < q) :
    slotG d q v r ↔ sliceG v (q^(-1 - sExp)*r) ∧ sliceG (lhs d v) (q^dExp*r) :=
  and_congr (allow_ball sliceG_valid (by positivity)) (allow_ball sliceG_valid (by positivity))

theorem slotsG_ball {v : ℕ → Tensor} {r : ℝ} :
    slotsG N d v r ↔ ∀ i ∈ blocks N, slotG d (dyFreq i) (v i) r :=
  ⟨fun h i hi => h.2 ⟨i, Finset.mem_range.mp hi⟩, fun h =>
    ⟨slotG_valid.nonneg (h 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))),
     fun i => h i (Finset.mem_range.mpr i.isLt)⟩⟩

variable {N q r : Hy ℝ} {d : Hy Core}

theorem slotG_evValid : EvValid (slotG d q) := .of_forall slotG_valid
theorem slotsG_evValid : EvValid (slotsG N d) := .of_forall slotsG_valid

include gr

theorem gbound_slotG {v : Hy Tensor} (hq : Ev (0 < q)) :
    GBound R (slotG d q) v r ↔
    GBound R sliceG v (q^(-1 - sExp)*r) ∧ GBound R sliceG (lhs d v) (q^dExp*r) :=
  ((allow_evValid sliceG_valid.evValid).both_iff
    (.of_forall ((allow_valid sliceG_valid).pull (lhs_add d) (lhs_smul d)))).trans
    (and_congr (gbound_allow sliceG_valid.evValid (hq.mono fun h => by positivity))
      (gbound_allow sliceG_valid.evValid (hq.mono fun h => by positivity)))

theorem gbound_slotsG {v : Hy (ℕ → Tensor)} :
    GBound R (slotsG N d) v r ↔
    ∀ i : Hy ℕ, Ev (i ∈ blocks N) → GBound R (slotG d (dyFreq i)) (v i) r :=
  ⟨fun h i hi => h.map (hi.mono fun hi _ hv => slotsG_ball.mp hv i hi), fun h =>
    (gbound_all_iff (.of_forall fun _ => slotPull_valid _)).mpr
      fun i => h i (.of_forall (Finset.mem_range.mpr i.isLt))⟩

end Slots

/-! ## Gauges on the unknown -/

/-- Gauge on `v`: slice tests, jet bounds, and a two-level Sobolev
bound with some extra regularity and some room at the high end. -/
def vG (N β : ℝ) (d : Core) (i : ℕ) : Gauge Tensor :=
  (scC N (midLevel i)).both <|
    ((slotsG N d).pull (LinearMap.pi (clip (cropFreq N β)))).both
      (allow (N^(5*β)) (metricG N (4 + i)))

/-- Gauge on `w`: jet bounds and scaled Sobolev bounds, with extra
gain at the second-highest order. -/
def wG (N β : ℝ) (i : ℕ) : Gauge Tensor :=
  (scC N (midLevel i)).both <|
    (allow (N^(-1 - sExp - β)) (scH N i)).both
      (allow (N^(-1 - sExp)) (scH N (i+1 : ℝ)))

def yG (N : ℝ) (C : Calendar) (β : ℝ) (d : Core) (i : ℕ) : Gauge Y :=
  (vG N β d i).prod <|
    (wG N β i).prod <|
    (capG C.α (plusG N i)).prod <|
    (cdGauge C.l).prod (Gas.phaseGauge 1 C.l)

section

variable {N β r : ℝ} {d : Core} {C : Calendar} {i j : ℕ}

private theorem clipPull_valid {B : ℝ} :
    ((slotsG N d).pull (LinearMap.pi (clip B))).Valid :=
  slotsG_valid.pull (map_add _) (map_smul _)

theorem vG_valid : (vG N β d i).Valid :=
  scC_valid.both (clipPull_valid.both (allow_valid twoG_valid))

theorem wG_valid : (wG N β i).Valid :=
  scC_valid.both ((allow_valid twoG_valid).both (allow_valid twoG_valid))

theorem yG_valid : (yG N C β d i).Valid :=
  vG_valid.prod <| wG_valid.prod <| (capG_valid twoG_valid).prod <|
    (cdGauge_valid _).prod Gas.phaseGauge_valid

theorem vG_ball {v : Tensor} (hN : 0 < N) :
    vG N β d i v r ↔
    scC N (midLevel i) v r ∧
    slotsG N d (fun j => clip (cropFreq N β) j v) r ∧
    metricG N (4 + i) v (N^(5*β)*r) :=
  and_congr_right' <| and_congr_right' (allow_ball twoG_valid (by positivity))

theorem wG_ball {w : Tensor} (hN : 0 < N) :
    wG N β i w r ↔
    scC N (midLevel i) w r ∧
    scH N i w (N^(-1 - sExp - β)*r) ∧
    scH N (i+1 : ℝ) w (N^(-1 - sExp)*r) :=
  and_congr_right' <|
    and_congr (allow_ball twoG_valid (by positivity)) (allow_ball twoG_valid (by positivity))

theorem yG_ball {y : Y} :
    yG N C β d i y r ↔
    vG N β d i y.v r ∧ wG N β i y.w r ∧
    (Cap C.α y.c ∧ plusG N i y.c r) ∧
    cdGauge C.l y.a r ∧ Gas.phaseGauge 1 C.l y.H r := .rfl

theorem vG_mono (hN : 0 < N) (h : j ≤ i) {v : Tensor} (hv : vG N β d i v r) :
    vG N β d j v r := by
  rw [vG_ball hN] at hv ⊢
  exact ⟨scC_mono (midLevel_mono h) hv.1, hv.2.1,
    twoG_mono hN (add_le_add_left (sExp_le (by omega)) _)
      (add_le_add_left (Nat.cast_le.mpr (Nat.add_le_add_left h _)) _) hv.2.2⟩

theorem wG_mono (hN : 0 < N) (h : j ≤ i) {w : Tensor} (hw : wG N β i w r) :
    wG N β j w r := by
  rw [wG_ball hN] at hw ⊢
  exact ⟨scC_mono (midLevel_mono h) hw.1,
    twoG_mono hN (by positivity) (Nat.cast_le.mpr h) hw.2.1,
    twoG_mono hN (by positivity) (add_le_add_left (Nat.cast_le.mpr h) _) hw.2.2⟩

theorem yG_mono (hN : 0 < N) (hj : 1 ≤ j) (h : j ≤ i) {y : Y} (hy : yG N C β d i y r) :
    yG N C β d j y r :=
  ⟨vG_mono hN h hy.1, wG_mono hN h hy.2.1,
   ⟨hy.2.2.1.1, twoG_mono hN (sExp_le hj) (Nat.cast_le.mpr h) hy.2.2.1.2⟩, hy.2.2.2⟩

theorem yG_low {v : Tensor} :
    yG N C β d i (Y.low v) r ↔ vG N β d i v r :=
  ⟨fun h => h.1, fun h => ⟨h, (wG_valid.prod ((capG_valid twoG_valid).prod
    ((cdGauge_valid _).prod Gas.phaseGauge_valid))).zero_of_nonneg (vG_valid.nonneg h)⟩⟩

variable {N β r : Hy ℝ} {d : Hy Core} {C : Hy Calendar} {i : Hy ℕ}

theorem vG_evValid : EvValid (vG N β d i) := .of_forall vG_valid
theorem wG_evValid : EvValid (wG N β i) := .of_forall wG_valid
theorem yG_evValid : EvValid (yG N C β d i) := .of_forall yG_valid

include gr

theorem gbound_vG {v : Hy Tensor} (hN : Ev (0 < N)) :
    GBound R (vG N β d i) v r ↔
    GBound R (scC N (midLevel i)) v r ∧
    GBound R (slotsG N d) (fun j => clip (cropFreq N β) j v) r ∧
    GBound R (metricG N (4 + i)) v (N^(5*β)*r) :=
  (scC_evValid.both_iff (both_evValid (.of_forall clipPull_valid) (allow_evValid twoG_evValid))).trans
    (and_congr_right' ((EvValid.both_iff (.of_forall clipPull_valid) (allow_evValid twoG_evValid)).trans
      (and_congr_right' (gbound_allow twoG_evValid (hN.mono fun h => by positivity)))))

theorem gbound_wG {w : Hy Tensor} (hN : Ev (0 < N)) :
    GBound R (wG N β i) w r ↔
    GBound R (scC N (midLevel i)) w r ∧
    GBound R (scH N i) w (N^(-1 - sExp - β)*r) ∧
    GBound R (scH N (i+1 : ℝ)) w (N^(-1 - sExp)*r) := by
  unfold wG
  rw [scC_evValid.both_iff (both_evValid (allow_evValid twoG_evValid) (allow_evValid twoG_evValid)),
    (allow_evValid twoG_evValid).both_iff (allow_evValid twoG_evValid),
    gbound_allow twoG_evValid (hN.mono fun h => by positivity),
    gbound_allow twoG_evValid (hN.mono fun h => by positivity)]

theorem gbound_yG {y : Hy Y} :
    GBound R (yG N C β d i) y r ↔
    GBound R (vG N β d i) y.v r ∧ GBound R (wG N β i) y.w r ∧ Ev (Cap C.α y.c) ∧
    GBound R (plusG N i) y.c r ∧
    GBound R (cdGauge C.l) y.a r ∧ GBound R (Gas.phaseGauge 1 C.l) y.H r := by
  have ha := prod_evValid (cd_evValid (n := 4) (E := V 4) (i := C.l))
    (show EvValid (Gas.phaseGauge (n := 3) 1 C.l) from .of_forall Gas.phaseGauge_valid)
  unfold yG
  rw [vG_evValid.prod_iff (prod_evValid wG_evValid (prod_evValid (capG_evValid twoG_evValid) ha)),
    wG_evValid.prod_iff (prod_evValid (capG_evValid twoG_evValid) ha),
    (capG_evValid twoG_evValid).prod_iff ha, cd_evValid.prod_iff (.of_forall Gas.phaseGauge_valid),
    gbound_capG, and_assoc]
  rfl

omit gr in
theorem gbound_yG_low {v : Hy Tensor} :
    GBound R (yG N C β d i) (Y.low v) r ↔ GBound R (vG N β d i) v r :=
  ⟨fun h => h.map (.of_forall fun _ => yG_low.mp),
    fun h => h.map (.of_forall fun _ => yG_low.mpr)⟩

end

/-! ## The entire batch for the wave estimates -/

/-- A batch of inputs chosen before sampling and before choosing final
regularity. The logarithm is to allow arbitrary standard amplifications
of the nominal ball when taking secants in the solve. -/
def batch (N : ℝ) (l : ℕ) (δ : ℝ) (d : Core) : Set Parts :=
  let r := Real.log N * radius N δ
  {p | slotsG N d p.1 r ∧ Gas.phaseGauge 1 l p.2 r ∧
       ∃ B ≤ topFreq N δ, ∃ v, scC N 100 v r ∧ p.1 = fun i => clip B i v}

theorem crop_in_batch {N β δ : ℝ} {C : Calendar} {d : Core} {i : ℕ} {y : Y}
    (h : cropFreq N β ≤ topFreq N δ)
    (hy : yG N C β d i y (Real.log N * radius N δ)) :
    crop (cropFreq N β) y ∈ batch N C.l δ d :=
  ⟨hy.1.2.1, hy.2.2.2.2, _, h, y.v, scC_mono (Nat.le_add_right ..) hy.1.1, rfl⟩

theorem zero_in_batch {N δ : ℝ} {l : ℕ} {d : Core} (hN : 1 ≤ N) :
    0 ∈ batch N l δ d := by
  have hr : 0 ≤ Real.log N * radius N δ :=
    mul_nonneg (Real.log_nonneg hN) (Real.rpow_nonneg (by positivity) _)
  exact ⟨slotsG_valid.zero_of_nonneg hr, Gas.phaseGauge_valid.zero_of_nonneg hr,
    _, le_rfl, 0, scC_valid.zero_of_nonneg hr, funext fun _ => (map_zero _).symm⟩

theorem batch_stop {N δ : ℝ} {l : ℕ} {d : Core} {p : Parts}
    (hp : p ∈ batch N l δ d) (i : ℕ) (hi : topFreq N δ < dyFreq i) :
    p.1 i = 0 := by
  obtain ⟨_, _, B, hB, v, _, e⟩ := hp
  simp [e, clip, not_le.mpr (hB.trans_lt hi)]

section

variable [Freq]
local notation "N" => Freq.N

theorem Tune.Good.in_batch {t : Tune} (h : t.Good)
    {C : Hy Calendar} {d : Hy Core} {i : Hy ℕ} {y : Hy Y}
    (hy : y ≲g[yG N C t.beta d i] radius N t.δ) :
    Ev (crop (cropFreq N t.beta) y ∈ batch N C.l t.δ d) := by
  obtain ⟨A, _, hA⟩ := yG_evValid.bound_iff.mp hy
  filter_upwards [h.crop_cut, hA, Freq.huge.log A (.const _), radius_pos t.δ]
    with _ h hA hlog hr
  rw [abs_of_pos hr] at hA
  exact crop_in_batch h.2 (yG_valid.mono hA (mul_le_mul_of_nonneg_right hlog.le hr.le))

end

/-! ## Equivariance for the batch -/

theorem clip_scroll (B : ℝ) (i : ℕ) (v : Tensor) (j : ℤ) :
    clip B i (scroll j v) = scroll j (clip B i v) := by
  unfold clip
  split
  · exact cLP_recenter ..
  · exact (map_zero _).symm

theorem crop_scroll (B : ℝ) (y : Y) (j : ℤ) :
    crop B (scroll j y) = scroll j (crop B y) :=
  Prod.ext (funext fun i => clip_scroll B i y.v j) rfl

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {N r : ℝ}

theorem sliceG_scroll {v : V 4 → E} (h : sliceG v r) (j : ℤ) :
    sliceG (scroll j v) r :=
  sliceG_ball.mpr fun i t => by
    rw [scroll_field, spot_recenter]
    exact sliceG_ball.mp h _ _

theorem scC_scroll {n k : ℕ} {v : V n → E} (h : scC N k v r) (j : ℤ) :
    scC N k (scroll j v) r :=
  ⟨h.1, fun i => ⟨(h.2 i).1, CdBall.recenter (h.2 i).2 _⟩⟩

variable {d : Core}

theorem slotG_scroll {q : ℝ} {v : Tensor} (h : slotG d q v r) (j : ℤ) :
    slotG (scroll j d) q (scroll j v) r :=
  ⟨⟨h.1.1, sliceG_scroll h.1.2 j⟩, h.2.1, lhs_scroll d v j ▸ sliceG_scroll h.2.2 j⟩

theorem slotsG_scroll {v : ℕ → Tensor} (h : slotsG N d v r) (j : ℤ) :
    slotsG N (scroll j d) (scroll j v) r :=
  ⟨h.1, fun i => slotG_scroll (h.2 i) j⟩

theorem batch_scroll {l : ℕ} {δ : ℝ} {p : Parts} (hp : p ∈ batch N l δ d) (j : ℤ) :
    scroll j p ∈ batch N l δ (scroll j d) := by
  obtain ⟨hs, hH, B, hb, v, hv, e⟩ := hp
  exact ⟨slotsG_scroll hs j, Gas.PhaseBall.scroll hH j, _, hb, _, scC_scroll hv j, by
    rw [scroll_fst, e]
    exact funext fun i => (clip_scroll B i v j).symm⟩

end

end D
end

/-! ## Interfaces for the closing solve -/

namespace D

open Ultra Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

/-- The levels where we run the updates. -/
def RunLevel (t : Tune) (i : ℕ) : Prop :=
  bottomLevel ≤ i ∧ i ≤ t.k

open Cyl
open scoped Render.ModuleShortcut

section
variable [Freq]

/-- Agreement in the high norm to better than any power. -/
def Nearby (C : Hy Calendar) (d d' : Hy Core) : Prop :=
  d - d' ≺₀g[poly, C.macroG] 1

/-- Inputs in the Picard budget, allowing also multiplication of the
radius by ordinary standard constants. -/
abbrev BudgetY (C : Hy Calendar) (t : Tune) (d : Hy Core) (i : ℕ) (y : Hy Y) :=
  y ≲g[yG N C t.beta d i] radius N t.δ

/-- Leading statistical wave plus a smaller remainder. -/
def MainWave (d : Hy Core) (x : Hy Tensor) : Prop :=
  ∃ a : Hy Tensor,
    CPacket N a ∧ CNice subpow N N⁻¹ a ∧ CNice subpow N 1 (lhs d a) ∧
    CNice subpow N (N ^ (-1.6 : ℝ)) (x - a)

/-- Budget for the after-splitting moderate error. -/
def splitRate (t : Tune) : Hy ℝ :=
  radius N t.δ * N ^ (-t.δ / 4)

/-- A satisfactory splitting of the moderate error via a metric correction. -/
structure PaidSplit (t : Tune) (d : Hy Core) (y : Hy Y) (x v : Hy Tensor) : Prop where
  cost : v ≲g[subpow, vG N t.beta d t.k] splitRate t
  err : residue N t.ag d (crop (cropFreq N t.beta) y) x - lhs d v
    ≲g[subpow, plusG N t.k] splitRate t

/-- A wave family suitable for the Picard updates, and its splitting prescription. -/
structure Ready (C : Hy Calendar) (t : Tune) (d : Hy Core)
    (X V : Hy (Y → Tensor)) : Prop where
  polynomial : ∃ n : ℕ, Ev (LinePoly n X ∧ LinePoly n V)
  wave ⦃y : Hy Y⦄ : BudgetY C t d bottomLevel y → MainWave d (X y)
  fade ⦃y : Hy Y⦄ : BudgetY C t d bottomLevel y → LineFade (X y)
  paid ⦃y : Hy Y⦄ : BudgetY C t d bottomLevel y → PaidSplit t d y (X y) (V y)

/-- Preservation of periodicity in the wave hypothesis, on inputs of
the Picard iteration (we only require this for the central solve). -/
def ReadyLoops (C : Hy Calendar) (t : Tune) (d : Hy Core) (P : Hy ℕ)
    (X V : Hy (Y → Tensor)) : Prop :=
  ∀ y : Hy Y, BudgetY C t d bottomLevel y → Ev (Loops P y) →
    Ev (Loops P (X y) ∧ Loops P (V y))

/-- Regularity of the non-wave part of the metric perturbation (`A = 1`),
also used on its variations. The smoother piece `l` can be taken from the
dyadic inputs `Parts`. -/
def Cushioned (t : Tune) (i : ℕ) (u : Hy Tensor) (A : Hy ℝ) : Prop :=
  let r : Hy ℝ := N ^ (-1 - t.δ/2) * A
  ∃ l : Hy Tensor,
    l ≲g[subpow, scC N (30 + i)] r ∧
    u-l ≲g[subpow, scC N (midLevel i)] r ∧
    u-l ≲g[subpow, scH N (i+1 : ℝ)] (N ^ (-1 - sExp) * r)

structure Ansatz (t : Tune) (i : ℕ) (x u : Hy Tensor) : Prop where
  hard : CNice subpow N N⁻¹ x
  fade : LineFade x
  soft : Cushioned t i u 1

end

/-! ## Projection -/

/-- A prescription for choosing the splitting piece, internally in
the data and wave. This way it can be used over the entire interpolation mesh. -/
abbrev Splitter := Core → (Y → Tensor) → Y → Tensor

structure GoodSplitter [Freq] (C : Hy Calendar) (t : Tune) (L : Hy Splitter) : Prop where
  polynomial (n : ℕ) (d : Hy Core) (X : Hy (Y → Tensor)) :
    Ev (d ∈ C.K) → Ev (LinePoly n X) → Ev (LinePoly (3*(n+1)) (L d X))
  split {d : Hy Core} {X : Hy (Y → Tensor)} {y : Hy Y} {a a₀ : Hy Tensor} :
    Ev (d ∈ C.K) → BudgetY C t d bottomLevel y →
    Yield d t.ag t.δ (cropFreq N t.beta) (crop (cropFreq N t.beta) y) (X y) a a₀ →
    PaidSplit t d y (X y) (L d X y)
  loops {d : Hy Core} {X : Hy (Y → Tensor)} {y : Hy Y} {P : Hy ℕ} :
    Ev (d ∈ C.K) → BudgetY C t d bottomLevel y →
    Ev (C.p ∣ P) → Ev (Loops P y) → Ev (Loops P (X y)) → Ev (Loops P (L d X y))
  -- Representation by an interaction of bounded spatial range.
  localize (d : Hy Core) : Ev (d ∈ C.K) → ∃ P : Hy (Tensor →ₗ[ℝ] Tensor),
    Ev ((∃ Q : ℤ → Tensor →ₗ[ℝ] Tensor, ∀ f, P f = putSpots fun j => Q j (spot j f)) ∧
      (∃ A : ℝ, ∀ f r, cdGauge (t.k+4) f r → cdGauge 0 (P f) (A*r))) ∧
    ∀ (X : Hy (Y → Tensor)) (y : Hy Y), BudgetY C t d bottomLevel y →
      Ev (L d X y = P (residue N t.ag d (crop (cropFreq N t.beta) y) (X y)))

class ProjectionAPI : Prop where
  plan [Freq] [Later] {C : Hy Calendar} {t : Tune} :
    Calendar.Good C → t.Good → ∃ L : Hy Splitter, GoodSplitter C t L
  -- Compatibility with between-node interpolation.
  move [Freq] [Later] {C : Hy Calendar} {t : Tune} {d d' : Hy Core}
      {y : Hy Y} {x x' v : Hy Tensor} :
    Calendar.Good C → t.Good → Ev (d ∈ C.K) → Ev (d' ∈ C.K) → Nearby C d d' →
    BudgetY C t d bottomLevel y → MainWave d x → PaidSplit t d y x v →
    CNice subpow N N⁻¹ x' → x ≋ x' → MainWave d' x' ∧ PaidSplit t d' y x' v

/-! ## Y estimates -/

/-- Tail estimates: what is left out of the wave input or gas variation. -/
structure Groomed [Freq] (t : Tune) (i : ℕ) (y : Hy Y) (p : Hy Parts) : Prop where
  smooth : Parts.v N p ≲g[subpow, scC N (30+i)] N^(-1 - 0.9*t.δ)
  tail : (y.v - Parts.v N p) ≲g[subpow, scH N (i+2 : ℝ)]
    (N^(-1 - sExp - t.beta) * radius N t.δ)
  gas : (y.u - Parts.lo N t.ag p) ≲g[subpow, twoG N (sExp+1-1/1000) (i+1-1/1000)]
    (radius N t.δ * N^(-t.δ))

class YSpaceAPI : Prop where
  batch_allowed [Freq] [Later] {C : Hy Calendar} {ag δ : ℝ} {d : Hy Core} {p : Hy Parts} :
    Calendar.Good C → GoodAg ag → GoodDelta ag δ → Ev (d ∈ C.K) →
    Ev (p ∈ batch N C.l δ d) → Allowed d δ (topFreq N δ) p
  groomed [Freq] [Later] {C : Hy Calendar} {t : Tune} {d : Hy Core} {i : ℕ} {y : Hy Y} :
    Calendar.Good C → t.Good → Ev (d ∈ C.K) → RunLevel t i →
    BudgetY C t d i y → Groomed t i y (crop (cropFreq N t.beta) y)
  -- Only slot tests for `v` depend on macro data.
  move [Freq] [Later] {C : Hy Calendar} {t : Tune} {d d' : Hy Core} {i : ℕ} :
    Calendar.Good C → t.Good → Ev (d ∈ C.K) → Ev (d' ∈ C.K) → Nearby C d d' → RunLevel t i →
    Ev (∀ v r, vG N t.beta d i v r → vG N t.beta d' i v (2*r))
  -- Finite-level coarse bound for slot tests, useful for completeness.
  control [Freq] [Later] {C : Hy Calendar} {t : Tune} {d : Hy Core} :
    Calendar.Good C → t.Good → Ev (d ∈ C.K) →
    Ev (∃ A : ℝ, ∀ v : Tensor, ∀ r, cdGauge 100 v r →
      slotsG N d (fun j => clip (cropFreq N t.beta) j v) (A*r))

/-- Metric corrections with well controlled equation. -/
structure Clean [Freq] (d : Hy Core) (i : ℕ) (v : Hy Tensor) (A : Hy ℝ) : Prop where
  metric : v ≲g[subpow, metricG N i] A
  eqn : lhs d v ≲g[subpow, plusG N i] A

open Matrix in
def harmonic (d : Core) (v : Tensor) : VField :=
  puncture fun x => ∑ i, EAlg.lorenz (d.g x) (Pi.single i 1) *ᵥ rpd i v x

class TraceAPI : Prop where
  upgrade [Freq] [Later] {C : Hy Calendar} {d : Hy Core} {i : ℕ} {v : Hy Tensor} {A : Hy ℝ} :
    Calendar.Good C → Ev (d ∈ C.K) → 100 ≤ i → Clean d i v A →
    (v ≲g[subpow, scC N (i-5)] A) ∧
    ∀ B : Hy ℝ, ((fun j => clip B j v) ≲g[subpow, slotsG N d] A)
  commutator [Freq] [Later] {C : Hy Calendar} {d : Hy Core} {v : Hy Tensor}
      {i : Hy ℕ} {A : Hy ℝ} :
    Calendar.Good C → Ev (d ∈ C.K) → Ev ((cdGauge 12).mem v) →
    (v ≲g[subpow, hLoc (sExp+1)] A) →
    lhs d (cLP (dyFreq i) v) - cLP (dyFreq i) (lhs d v) ≲g[subpow, sliceG] A
  harmonic_est [Freq] [Later] {C : Hy Calendar} {d : Hy Core} {v : Hy Tensor} :
    Calendar.Good C → Ev (d ∈ C.K) →
    CPacket N v → CNice subpow N N⁻¹ v → CNice subpow N 1 (lhs d v) →
    ∀ s : ℝ, harmonic d v ≲g[subpow, hLoc s] N^(s-1)

/-! ## The oscillatory proposal -/

/-- Arguments: data, wave, non-wave metric perturbation, request. -/
abbrev Proposal := Core → Tensor → Tensor → Force →ₗ[ℝ] Y

def errorWith (op : Core → Ctrl → Force) (p : Proposal)
    (d : Core) (x u : Tensor) (f : Force) : Force :=
  modelWith op d x u (p d x u f) - f

/-- The requirements on a proposal for the calendar and tuning.
`pipe` keeps track of the particular shape of the cap output; see
`Render.CapAPI`. `lip` is a scale estimate with one lost derivative.
The macro data may be allowed to vary if the difference is much
smaller than the scale; the error part is only required at fixed data. -/
structure GoodProposalWith [Freq] (op : Hy (Core → Ctrl → Force))
    (C : Hy Calendar) (t : Tune) (p : Hy Proposal)
    (pipe : Hy (VField →ₗ[ℝ] Tensor)) : Prop where
  old : Std 2 pipe
  shape : Ev (Render.Cap.Pipe C.α pipe)
  bound {d : Hy Core} {i : ℕ} {x u : Hy Tensor} {f : Hy Force} {r : Hy ℝ} :
    Ev (d ∈ C.K) → RunLevel t i → Ansatz t i x u → Ev (forceG N C.α i f r) →
    ((p d x u f) ≲g[subpow, yG N C t.beta d i] r) ∧
    Ev (forceG N C.α i (errorWith op p d x u f) (r/8)) ∧
    (((p d x u f).c - pipe f.2) ≲g[subpow, cdGauge 10] r)
  loops {d : Hy Core} {P : Hy ℕ} {i : ℕ} {x u : Hy Tensor} {f : Hy Force} :
    Ev (d ∈ C.K) → Ev (C.p ∣ P) → RunLevel t i → Ansatz t i x u →
    Ev ((forceG N C.α i).mem f) →
    Ev (Loops P x) → Ev (Loops P u) → Ev (Loops P f) → Ev (Loops P (p d x u f))
  lip {d d' : Hy Core} {i : ℕ} {x x' u u' : Hy Tensor} {f : Hy Force} {r τ : Hy ℝ} :
    Ev (d ∈ C.K) → Ev (d' ∈ C.K) → RunLevel t i → i < t.k →
    Ansatz t (i+1) x u → Ansatz t (i+1) x' u' → Ev (0 < τ) → τ ≲ 1 →
    (d - d' ≺₀g[poly, C.macroG] τ) →
    CNice subpow N (N⁻¹ * τ) (x - x') → Cushioned t i (u-u') τ →
    Ev (forceG N C.α (i+1) f r) →
    (p d x u f - p d' x' u' f ≲g[subpow, yG N C t.beta d i] τ*r) ∧
    (Ev (d = d') →
      errorWith op p d x u f - errorWith op p d' x' u' f ≲g[subpow, forceG N C.α i] τ*r)

abbrev GoodProposal [Freq] :=
  GoodProposalWith (op := linOp)

class ProposalAPI : Prop where
  make [Freq] [Later] {C : Hy Calendar} {t : Tune} :
    Calendar.Classic C → t.Good →
    ∃ p : Hy Proposal, ∃ pipe : Hy (VField →ₗ[ℝ] Tensor), GoodProposal C t p pipe

/-! ## The nonlinear residual -/

def defect (d : Core) (X V : Y → Tensor) (y : Y) : Force :=
  vacuum d (X y) y - model d (X y) y.u (y + Y.low (V y))

def defectRate [Freq] (t : Tune) : Hy ℝ :=
  radius N t.δ * N ^ (-t.beta / 4)

class DefectAPI : Prop where
  small [Freq] [Later] {C : Hy Calendar} {d : Hy Core} {t : Tune}
      {X V : Hy (Y → Tensor)} {y : Hy Y} {i : ℕ} :
    Calendar.Good C → t.Good → Ev (d ∈ C.K) → Ready C t d X V → RunLevel t i →
    BudgetY C t d i y →
    defect d X V y ≲g[subpow, forceG N C.α i] defectRate t
  lip [Freq] [Later] {C : Hy Calendar} {d : Hy Core} {t : Tune}
      {X V : Hy (Y → Tensor)} {y z : Hy Y} {τ : Hy ℝ} {i : ℕ} :
    Calendar.Good C → t.Good → Ev (d ∈ C.K) → Ready C t d X V → RunLevel t i →
    BudgetY C t d i y → BudgetY C t d i z → Ev (0 < τ) → τ ≲ 1 →
    defect d X V (y + τ • z) - defect d X V y
      ≲g[subpow, forceG N C.α i] τ * defectRate t

/-- Sup improvement on the new stress once the equation holds,
using the specific shape of the cap output. -/
class CapSupAPI : Prop where
  bound [Freq] [Later] {C : Hy Calendar} {d : Hy Core} {t : Tune}
      {x : Hy Tensor} {y : Hy Y} {f : Hy Force} {pipe : Hy (VField →ₗ[ℝ] Tensor)} :
    Calendar.Good C → t.Good → Ev (d ∈ C.K) →
    BudgetY C t d bottomLevel y → CNice subpow N N⁻¹ x →
    Ev (divert (d.g + pert x y) (newCap d x y) = 0) →
    Std 2 pipe → Ev (Render.Cap.Pipe C.α pipe) →
    (y.c - pipe f.2 ≲g[subpow, cdGauge 10] radius N t.δ) →
    (f ≲g[subpow, forceG N C.α bottomLevel] radius N t.δ) →
    newCap d x y - d.stress ≲g[subpow, cdGauge 0] N ^ (-0.1 : ℝ)

/-! ## Scaled jets and niceness -/

section

variable {b : Budget} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V n → E)} {p A : Hy ℝ} {k : Hy ℕ}

theorem cd_jet :
    f ≲g[b, cdGauge k] A ↔ Ev (IsCd k f) ∧ ∀ (x : Hy (V n)), Ev (x ≠ 0) →
      JetAt b k A (fun y => f (rad x • y)) (dir x) := by
  constructor
  · rintro ⟨B, hB, h⟩
    exact ⟨hB.mono (fun hf => hf.1), fun x hx => JetAt.of_bound h
      ((hB.and hx).mono fun ⟨hf,hx⟩ => ⟨hf.1.unit hx, hf.3 hx⟩)⟩
  · rintro ⟨hc, h⟩
    obtain ⟨C, hc', hp, hC⟩ := b.uniform (· ≠ 0) (cnorm k f) (fun _ => A)
      fun x hx => (h x hx).bound
    refine ⟨_, ?_, show C * |A| ≲[b] A from by fgrow [b.bound_one.mpr hc']⟩
    filter_upwards [hc, hp, hC] with _ hc hp hC using
      ⟨hc, by positivity, fun hx => (le_abs_self _).trans (hC _ hx)⟩

private theorem iter_scaled (q : ℝ) (hq : 0 < q) (i : ℕ) (x : V n) (g : V n → E) :
    ‖iteratedFDeriv ℝ i (fun y => g (x + (rad x / q) • y)) 0‖ =
      (q^i)⁻¹ * ‖iteratedFDeriv ℝ i (fun y => g (rad x • y)) (dir x)‖ := by
  simpa [smul_add, smul_smul, div_eq_mul_inv, norm_smul, abs_of_pos hq] using
    congrArg norm (iter_rescale i (fun y => g (rad x • y)) (dir x) (inv_ne_zero hq.ne'))

theorem scC_at (hp : Ev (0 < p)) (h : f ≲g[b, scC p k] A)
    {j : Hy ℕ} (hj : Ev (j ≤ k)) : f ≲g[b, cdGauge j] (p^j * A) :=
  (gbound_allow cd_evValid (hp.mono fun h => pow_pos h _)).mp
    (h.map (hj.mono fun hj _ h => h.2 ⟨j, Nat.lt_succ_of_le hj⟩))

theorem scC_jet (hp : Ev (1 ≤ p)) :
    f ≲g[b, scC p k] A ↔ Ev (IsCd k f) ∧ ∀ (x : Hy (V n)), Ev (x ≠ 0) →
      JetAt b k A (fun y => f (x + (rad x / p) • y)) 0 := by
  have hp' : Ev (0 < p) := hp.mono fun h => by positivity
  constructor
  · intro h
    have hf := (cd_jet.mp (scC_at hp' h (.of_forall le_rfl))).1
    refine ⟨hf, fun x hx => .of_iter ?_ fun j hj => ?_⟩
    · filter_upwards [hf, hx] with _ hf hx
      exact (hf.contDiffAt (by simpa using hx)).comp 0
        (contDiffAt_const.add (contDiffAt_id.const_smul (rad x / p)))
    · refine .trans (.of_ev_eq (hp'.mono fun hp => iter_scaled p hp j x f)) ?_
      have hb := (cd_jet.mp (scC_at hp' h hj)).2 x hx
      refine .trans (.mul .rfl (hb.iter (.of_forall le_rfl))) ?_
      exact .of_ev_eq (hp'.mono fun hp => inv_mul_cancel_left₀ (pow_pos hp j).ne' _)
  · rintro ⟨hc, h⟩
    refine (gbound_scC_fin hp').mpr fun i => ?_
    have hi : Ev (IsCd (i.val : ℕ) f) :=
      hc.mono fun hc => hc.of_le (Nat.cast_le.mpr i.is_le)
    refine cd_jet.mpr ⟨hi, fun x hx => .of_iter
      ((hi.and hx).mono fun a => a.1.unit a.2) fun j hj => ?_⟩
    have hjk : Ev (j ≤ k) := hj.mono fun hj => hj.trans i.is_le
    have hpw : p^j ≲[b] p^i.val := .of_le
      (hp.mono fun h => pow_nonneg (zero_le_one.trans h) _)
      ((hp.and hj).mono fun a => pow_le_pow_right₀ a.1 a.2)
    refine .trans (.of_ev_eq ?_) (hpw.mul ((h x hx).iter hjk))
    exact hp'.mono fun hp => by rw [iter_scaled p hp, mul_inv_cancel_left₀ (pow_pos hp j).ne']

variable {g : Hy (V 4 → E)}

protected theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.CNice.scC (h : CNice b p A g) (hp : Ev (1 ≤ p)) (i : ℕ) :
    g ≲g[b, scC p i] A :=
  (scC_jet hp).mpr ⟨h.cd (hp.mono fun h => by positivity) _, fun _ hx => h.at_pt hx _⟩

theorem cnice_of_scC (hp : Ev (1 ≤ p)) (h : ∀ i : ℕ, g ≲g[b, scC p i] A) :
    CNice b p A g where
  zero := ((scC_jet hp).mp (h 0)).1.mono fun h => h.1
  at_pt {x} hx k := ((scC_jet hp).mp (h k)).2 x hx

theorem stable_cnice :
    Stable b (CNice b p A (E := E)) where
  zero := .null
  congr := CNice.congr
  add := CNice.add
  smul ha hx := by simpa only [one_mul] using hx.const_smul ha

end

/-! ## Levels and the iteration budget -/

variable {C : Hy Calendar} {t : Tune} {d : Hy Core} {i j : ℕ}

theorem Tune.Good.bot_run (h : t.Good) : RunLevel t bottomLevel := ⟨le_rfl, h.bot_le⟩
theorem Tune.Good.top_run (h : t.Good) : RunLevel t t.k := ⟨h.bot_le, le_rfl⟩
theorem Tune.Good.aux_run (h : t.Good) : RunLevel t auxLevel := ⟨bottom_le_aux, h.aux_le⟩

theorem RunLevel.big (hi : RunLevel t i) : 1000000000 ≤ i := bottomLevel_lb.trans hi.1

theorem RunLevel.pos (hi : RunLevel t i) : 0 < i := bottomLevel_pos.trans_le hi.1

variable [Freq] {y z : Hy Y} {τ : Hy ℝ}

namespace BudgetY

theorem of_ev (h : Ev (yG N C t.beta d i y (radius N t.δ))) :
    BudgetY C t d i y := GBound.of_ball h

theorem weaken (hy : BudgetY C t d i y) (hj : 1 ≤ j) (h : j ≤ i) : BudgetY C t d j y :=
  hy.map (Freq.huge.pos.mono fun hp _ => yG_mono hp hj h)

theorem bot (hy : BudgetY C t d i y) (hi : RunLevel t i) :
    BudgetY C t d bottomLevel y :=
  hy.weaken bottomLevel_pos hi.1

theorem soft (hy : BudgetY C t d i y) :
    y ≲g[subpow, yG N C t.beta d i] radius N t.δ :=
  hy.mono (Budget.base_le _)

theorem step (hy : BudgetY C t d i y) (hz : BudgetY C t d i z) (hτ : τ ≲ 1) :
    BudgetY C t d i (y + τ • z) :=
  yG_evValid.add hy (by simpa only [one_mul] using yG_evValid.smul (Budget.base.of_bound hτ) hz)

theorem line (hy : BudgetY C t d i y) (hz : BudgetY C t d i z) (r : ℝ) :
    BudgetY C t d i (y + r • z) :=
  hy.step hz (.const r)

end BudgetY

theorem peak_of_y {b : Budget} {r : Hy ℝ}
    (hy : y ≲g[b, yG N C t.beta d i] r) :
    y.u ≲g[b, scC N (midLevel i)] r :=
  scC_evValid.add (hy.map (.of_forall fun _ h => h.1.1))
    (hy.map (.of_forall fun _ h => h.2.1.1))

theorem sob_of_y {r : Hy ℝ} (hg : t.Good)
    (hy : y ≲g[subpow, yG N C t.beta d i] r) (hi : 1 ≤ i) :
    y.u ≲g[subpow, metricG N i] (N^(5*t.beta) * r) := by
  obtain ⟨hv, hw, -⟩ := gbound_yG.mp hy
  have hs : Ev (sExp + 1 ≤ i + (1 : ℝ)) := .of_forall (add_le_add_left (sExp_le hi) _)
  refine twoG_evValid.add ?_ ?_
  · refine ((gbound_vG Freq.huge.pos).mp hv).2.2.map ?_
    filter_upwards [Freq.huge.pos, hs] with _ hp hs _ using twoG_mono hp hs (by gcongr; omega)
  · refine (gbound_twoG_raise Freq.huge.pos ((gbound_wG Freq.huge.pos).mp hw).2.2
      (.of_forall (by norm_num [sExp])) hs).trans ?_
    dgrow [hg.powers]

theorem Groomed.cushioned {p : Hy Parts} (h : Groomed t i y p)
    (hg : t.Good) (hi : RunLevel t i) (hy : BudgetY C t d i y) :
    Cushioned t i y.u 1 := by
  have hlo : Parts.v N p ≲g[subpow, scC N (30+i)] (N^(-1-t.δ/2) * 1) :=
    h.smooth.trans (by dgrow [hg.powers])
  refine ⟨_, hlo, scC_evValid.sub ((peak_of_y hy.soft).trans (by dgrow [hg.powers]))
    (hlo.map (.of_forall fun _ => scC_mono ?_)), ?_⟩
  · have := hi.big
    unfold midLevel
    omega
  · have hw := ((gbound_wG Freq.huge.pos).mp (gbound_yG.mp hy.soft).2.1).2.2
    simp only [Y.u_apply, add_sub_right_comm]
    refine twoG_evValid.add ?_ (hw.trans (by dgrow [hg.powers]))
    refine (h.tail.map ?_).trans (by dgrow [hg.powers])
    exact Freq.huge.pos.mono fun hp _ => twoG_mono hp (by positivity) (by gcongr; norm_num)

variable {X V : Hy (Y → Tensor)}

theorem MainWave.nice {x : Hy Tensor} (h : MainWave d x) : CNice subpow N N⁻¹ x := by
  obtain ⟨_, _, ha, _, hr⟩ := h
  simpa only [sub_add_cancel] using
    (hr.mono (show _ ≲ₛ N⁻¹ by dgrow [freq_hints])).add ha

namespace Ready

variable (h : Ready C t d X V)
include h

theorem nice_diff (hy : BudgetY C t d bottomLevel y) (hz : BudgetY C t d bottomLevel z)
    (hτ : τ ≲ 1) :
    CNice subpow N (N⁻¹ * τ) (X (y + τ • z) - X y) := by
  obtain ⟨_, hp⟩ := h.polynomial
  obtain ⟨v, hv, he⟩ := stable_cnice.step (hp.mono fun hp => hp.1.line y z)
    (fun r => (h.wave (hy.line hz r)).nice) (subpow.of_bound hτ)
  exact ((hv.const_smul (.refl τ)).mono (.of_ev_eq (.of_forall (mul_comm ..)))).congr
    (he.mono fun he => by rw [he, zero_smul, add_zero, add_sub_cancel_left])

theorem paid_diff (hy : BudgetY C t d bottomLevel y) (hz : BudgetY C t d bottomLevel z)
    (hτ : τ ≲ 1) :
    V (y + τ • z) - V y ≲g[subpow, vG N t.beta d t.k] τ * splitRate t := by
  obtain ⟨_, hp⟩ := h.polynomial
  obtain ⟨v, hv, he⟩ := (stable_gbound vG_evValid _).step (hp.mono fun hp => hp.2.line y z)
    (fun r => (h.paid (hy.line hz r)).cost) (subpow.of_bound hτ)
  exact (vG_evValid.smul (.refl τ) hv).congr
    (he.mono fun he => by rw [he, zero_smul, add_zero, add_sub_cancel_left])

end Ready

end D

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
