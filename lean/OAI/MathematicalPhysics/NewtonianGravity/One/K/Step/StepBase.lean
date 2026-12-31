module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Symmetry
public import OAI.MathematicalPhysics.NewtonianGravity.One.Many.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.One.TrainNC
public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
public import OAI.MathematicalPhysics.NewtonianGravity.Est
public import OAI.MathematicalPhysics.NewtonianGravity.Triple
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.NC

/-!
# Apocenter step model (interface)

For iteration in a long flight we use *encounter units*, **including** for
positions and time. The step goes one binary apocenter to the next (as in
Paper I §K "Apocenter step"). We store more data than strictly necessary,
so the free step is a linear shear. `R` stores site positions and clock.
`D` stores masses, binary, site velocities and the `R` increment velocity
times period (also for clock, with velocity 1). All periods are signed.

Isolated means only the three particles involved at this end of the flight
are gravitating; free means only binary self-interaction. The isolated model
is used to define scattering data, for comparison with the full step.

`Package` states properties of these models. The model isn't specified completely:
away from the physical locus (binary apocenter and correctly stored increment),
we just require analytic bounds as in `Many.StepBounds`. (In particular,
the "free step" on the extended space is defined using the stored increment
rather than the actual velocity and period.)
-/

@[expose] public section
noncomputable section

open ContinuousLinearMap
open Filter Set
open scoped Topology RealInnerProductSpace
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastCoord

namespace OAI.MathematicalPhysics.NewtonianGravity.One.K.Step

/-! ### Data of the step -/

abbrev Sites (κ : Type) (d : ℕ) := Config (Option (Option κ)) d
abbrev R (κ : Type) (d : ℕ) := Sites κ d × ℝ
abbrev D (ι κ : Type) (d : ℕ) :=
  (Mass ι × Bin d) × (Sites κ d × R κ d)
abbrev State (ι κ : Type) (d : ℕ) := R κ d × D ι κ d

variable {ι κ : Type} {d : ℕ}

/-- Exterior pair of sites. -/
abbrev Other (i : Option κ) :=
  {p : Option (Option κ) × Option (Option κ) // Exterior i p.1 p.2}

def active (i : Option κ) : R κ d →L[ℝ] V d :=
  (Y.offset i).comp (fst ℝ _ _)

def gap {i : Option κ} (p : Other i) : R κ d →L[ℝ] V d :=
  (Y.delta p.val.1 p.val.2).comp (fst ℝ _ _)

def W : D ι κ d →L[ℝ] R κ d :=
  (snd ℝ _ _).comp (snd ℝ _ _)

abbrev D.m (u : D ι κ d) := u.1.1
abbrev D.b (u : D ι κ d) := u.1.2
abbrev D.v (u : D ι κ d) := u.2.1

variable (T : Train ι κ) (i : Option κ) (s : Side)

def record (m : Mass ι) (b : Bin d) (v : Sites κ d) : D ι κ d :=
  let t := per (T.k m) s b
  ((m, b), v, t • v, t)

def phase (z : State ι κ d) : Phase ι d :=
  (T.lay z.2.m z.2.b.1 z.1.1, T.lay z.2.m z.2.b.2 z.2.v)

/-- Consistency equations (the uniform estimates are made near a compact
set of *regular* consistent data). -/
structure Consistent (u : D ι κ d) : Prop where
  stop : ⟪u.b.1, u.b.2⟫ = 0
  correct :
    W u = (per (T.k u.m) s u.b • u.v, per (T.k u.m) s u.b)

structure Regular (u : D ι κ d) : Prop extends Consistent T s u where
  mass : u.m.Pos
  ne : u.b.1 ≠ 0
  ang : u.b.G ≠ 0
  apo : ‖u.b.1‖ * ‖u.b.2‖ ^ 2 < T.k u.m

/-! ### Models -/

structure Maps (ι κ : Type) (d : ℕ) where
  iso : State ι κ d → State ι κ d
  full : State ι κ d → State ι κ d

variable [Fintype κ] [Fintype ι]

def model (f : Maps ι κ d) : Many.Model (R κ d) (D ι κ d) d (Other i) :=
  ⟨W, active i, gap, f.iso, f.full⟩

/-! ### Physical specification -/

/-- Physical state restricted to the three bodies, without centering. -/
def part : Phase ι d →L[ℝ] Phase (Fin 3) d :=
  prodMap (T.dock i).sub (T.dock i).sub

/-- Binary observable of isolated triple. -/
def obs (m : Mass ι) : Phase (Fin 3) d → Bin d :=
  Triple.binary d ∘ (Train.split i).read ((T.dock i).triple m)

structure IsoStep (k : ℝ) (z z' : State ι κ d) : Prop where
  mass : z'.2.m = z.2.m
  consistent : Consistent T s z'.2
  duration : s.time (z'.1.2 - z.1.2) ∈ Icc k⁻¹ k
  inert (j : Option κ) (h : j ≠ i) :
    z'.2.v (Y.station j) = z.2.v (Y.station j)
  time :
    z'.1.2 - z.1.2 ∈ (((T.dock i).triple z.2.m).vf d).times (part T i (phase T z))
  advance :
    K.advance ((T.dock i).triple z.2.m) (T.k z.2.m) (obs T i z.2.m) s
      (part T i (phase T z), z.1.2) =
      (part T i (phase T z'), z'.1.2)
  transverse :
    let M := (T.dock i).triple z.2.m
    let x := part T i (phase T z)
    let a := obs T i z.2.m ((M.vf d).vec x)
    ⟪z.2.b.2, z.2.b.2⟫ + ⟪z.2.b.1, a.2⟫ < 0

/-- Safety along an apocenter step `z`, in coordinates `w` at an intermediate time. -/
structure Safe (k : ℝ) (z : State ι κ d) (w : Phase ι d) : Prop where
  disp : ‖w.1 - T.spread z.1.1‖ ≤ k
  sep : k⁻¹ ≤ minSep w.1
  speed : ‖w.2‖ ≤ k
  binary : ‖(T.binary z.2.m w).1‖ ∈ Icc k⁻¹ k
  angular : k⁻¹ ≤ ‖(T.binary z.2.m w).G‖
  bound : (T.binary z.2.m w).H (T.k z.2.m) ≤ - k⁻¹

structure FullStep (k : ℝ) (z z' : State ι κ d) : Prop where
  mass : z'.2.m = z.2.m
  consistent : Consistent T s z'.2
  duration : s.time (z'.1.2 - z.1.2) ∈ Icc k⁻¹ k
  time : z'.1.2 - z.1.2 ∈ (z.2.m.vf d).times (phase T z)
  advance :
    K.advance z.2.m (T.k z.2.m) (T.binary z.2.m) s (phase T z, z.1.2) =
      (phase T z', z'.1.2)
  safe (t : ℝ) (ht : t ∈ uIcc 0 (z'.1.2 - z.1.2)) :
    Safe T k z ((z.2.m.vf d).flow t (phase T z))
  spacing (t : ℝ) (ht : t ∈ Ioc 0 k⁻¹) :
    T.rad ((z.2.m.vf d).flow (s.time t) (phase T z)) ≠ 0
  good (h : z.2.m.com (phase T z) = 0) :
    T.Good z.2.m (phase T z)

/-! ### Package -/

variable (P : Set (D ι κ d))

def Near (k : ℝ) (u : D ι κ d) : Prop :=
  ∃ u₀ ∈ P, dist u u₀ ≤ 2 / k

def IsoZone (k : ℝ) : Set (State ι κ d) :=
  {z | Near P k z.2 ∧ k ≤ ‖active i z.1‖}

def FullZone (k : ℝ) : Set (State ι κ d) :=
  {z | z ∈ IsoZone i P k ∧ ∀ p : Other i, k ≤ ‖gap p z.1‖}

structure Package (f : Maps ι κ d) (k : ℝ) : Prop where
  bounds : Many.StepBounds (model i f) P k
  nc_iso : NC.NCOn f.iso (IsoZone i P k)
  nc_full : NC.NCOn f.full (FullZone i P k)
  radius (u : D ι κ d) (hu : Near P k u) :
    ‖u.b.1‖ ∈ Icc k⁻¹ k
  energy (u : D ι κ d) (hu : Near P k u) :
    u.b.H (T.k u.m) ∈ Icc (-k) (-k⁻¹)
  isolated (z : State ι κ d) (hz : z ∈ IsoZone i P k) (hc : Consistent T s z.2) :
    IsoStep T i s k z (f.iso z)
  full (z : State ι κ d) (hz : z ∈ FullZone i P k) (hc : Consistent T s z.2) :
    FullStep T s k z (f.full z)

/-- Step specification. -/
def Spec : Prop :=
  ∀ {ι κ : Type} [Fintype κ] [Fintype ι] {d : ℕ},
    d = 2 ∨ d = 3 →
    ∀ (T : Train ι κ) (i : Option κ) (s : Side) (P : Set (D ι κ d)),
      IsCompact P → (∀ u ∈ P, Regular T s u) →
      ∃ f : Maps ι κ d, ∀ᶠ k in atTop, Package T i s P f k

end OAI.MathematicalPhysics.NewtonianGravity.One.K.Step

/-!
## Basic lemmas for the step state

`obs_part` identifies the two binary readings (isolated triple / full
system). Also records the outer gap in the triple chart.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.K.Step
open NC

variable {ι κ : Type} {d : ℕ} (T : Train ι κ) (i : Option κ) (s : Side)

lemma W_apply (u : D ι κ d) : W u = u.2.2 := rfl

lemma active_apply (r : R κ d) :
    active i r = r.1 Y.traveler - r.1 (Y.station i) := rfl

lemma gap_apply {i : Option κ} (p : Other i) (r : R κ d) :
    gap p r = r.1 p.val.1 - r.1 p.val.2 := rfl

lemma consistent_record (m : Mass ι) {b : Bin d} (hb : ⟪b.1, b.2⟫ = 0)
    (v : Sites κ d) :
    Consistent T s (record T s m b v) := ⟨hb, rfl⟩

lemma Consistent.record {T : Train ι κ} {s : Side} {u : D ι κ d}
    (h : Consistent T s u) :
    record T s u.m u.b u.v = u :=
  Prod.ext rfl (Prod.ext rfl h.correct.symm)

lemma Regular.energy {T : Train ι κ} {s : Side} {u : D ι κ d} (h : Regular T s u) :
    u.b.H (T.k u.m) < 0 := by
  rw [Bin.H]
  est [h.apo, norm_pos_iff.mpr h.ne]

lemma phase_fst (z : State ι κ d) :
    (phase T z).1 = T.lay z.2.m z.2.b.1 z.1.1 := rfl

lemma phase_snd (z : State ι κ d) :
    (phase T z).2 = T.lay z.2.m z.2.b.2 z.2.v := rfl

lemma binary_phase (z : State ι κ d) (hp : z.2.m.Pos) :
    T.binary z.2.m (phase T z) = z.2.b :=
  Prod.ext (T.relBin_lay hp ..) (T.relBin_lay hp ..)

lemma sites_phase_fst (z : State ι κ d) (hp : z.2.m.Pos) :
    T.sites z.2.m (phase T z).1 = z.1.1 := T.sites_lay hp ..

lemma sites_phase_snd (z : State ι κ d) (hp : z.2.m.Pos) :
    T.sites z.2.m (phase T z).2 = z.2.v := T.sites_lay hp ..

/-! ### Triple readings -/

lemma sub_dock (x : Config ι d) (a) :
    (T.dock i).sub x a = x ((T.dock i).body a) := rfl

lemma sub_read_binary {m : Mass ι} (hp : m.Pos) (x : Config ι d) :
    ((Train.split i).readQ ((T.dock i).triple m) ((T.dock i).sub x)).2 =
      T.relBin m x := by
  rw [Triple.Split.readQ_snd _ (T.triple_pos hp i), T.yMode_red, sub_dock,
    sub_dock, T.body_b, T.body_a, T.relBin_apply]

lemma obs_part [Fintype ι] {m : Mass ι} (hp : m.Pos) (x : Phase ι d) :
    obs T i m (part T i x) = T.binary m x :=
  Prod.ext (sub_read_binary T i hp x.1) (sub_read_binary T i hp x.2)

lemma sub_read_outer {m : Mass ι} (hp : m.Pos) (x : Config ι d) :
    T.rel m i • ((Train.split i).readQ ((T.dock i).triple m) ((T.dock i).sub x)).1 =
      Y.offset i (T.sites m x) := by
  have hs := Real.sqrt_pos_of_pos (Y.red_pos (T.sep_pos hp) i)
  have h : T.rel m i * ((Train.split i).sign * Real.sqrt (Y.red (T.sep m) i)) = -1 := by
    rw [Train.rel, Train.sign]; est [hs, (Train.split i).sign_sq]
  rw [Triple.Split.readQ_fst _ (T.triple_pos hp i), T.xMode_red, sub_dock,
    sub_dock, sub_dock, T.triple_a, T.triple_b, T.body_c, T.body_a, T.body_b,
    smul_smul, h, neg_one_smul, neg_sub, Y.offset_apply, T.sites_station,
    T.sites_traveler]
  rfl

/-! ### Model linear operators and NC -/

variable [Fintype κ]

lemma norm_W [Fintype ι] : ‖W (ι := ι) (κ := κ) (d := d)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => ?_)
  rw [one_mul, W_apply]
  exact (norm_snd_le _).trans (norm_snd_le _)

lemma norm_active : ‖active (d := d) i‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two (fun r => ?_)
  rw [two_mul, active_apply]
  apply (norm_sub_le ..).trans
  exact add_le_add ((norm_le_pi_norm r.1 _).trans (norm_fst_le r))
    ((norm_le_pi_norm r.1 _).trans (norm_fst_le r))

lemma norm_gap {i : Option κ} (p : Other i) : ‖gap (d := d) p‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two (fun r => ?_)
  rw [two_mul, gap_apply]
  apply (norm_sub_le ..).trans
  exact add_le_add ((norm_le_pi_norm r.1 _).trans (norm_fst_le r))
    ((norm_le_pi_norm r.1 _).trans (norm_fst_le r))

@[nc] lemma ncConst_W [Fintype ι] : NCConst (W (ι := ι) (κ := κ) (d := d)) := by
  unfold W
  nc

@[nc] lemma ncConst_active : NCConst (active (d := d) i) := by
  apply NCConst.clm
  intro x hx
  rw [active_apply]
  nc

@[nc] lemma ncConst_gap {i : Option κ} (p : Other i) : NCConst (gap (d := d) p) := by
  apply NCConst.clm
  intro x hx
  rw [gap_apply]
  nc

variable [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  {x : E} {u : E → D ι κ d}

@[nc] lemma ncAt_m (h : NCAt u x) : NCAt (fun a => (u a).m) x := h.fst.fst

@[nc] lemma ncAt_b (h : NCAt u x) : NCAt (fun a => (u a).b) x := h.fst.snd

@[nc] lemma ncAt_v (h : NCAt u x) : NCAt (fun a => (u a).v) x := h.snd.fst

@[nc] lemma ncAt_phase {z : E → State ι κ d} (hz : NCAt z x)
    (hp : (z x).2.m.Pos) : NCAt (fun a => phase T (z a)) x := by
  unfold phase
  nc

@[nc] lemma ncAt_per {k : E → ℝ} {b : E → Bin d} (hk : NCAt k x) (hb : NCAt b x)
    (hp : 0 < k x) (hne : (b x).1 ≠ 0) (he : (b x).H (k x) < 0) :
    NCAt (fun a => per (k a) s (b a)) x := by
  have h := Kepler.ncAt_period hk (Bin.ncAt_H hk hb hne) hp.ne' he
  cases s
  · exact h
  · exact h.neg

@[nc] lemma ncAt_record {m : E → Mass ι} {b : E → Bin d} {v : E → Sites κ d}
    (hm : NCAt m x) (hb : NCAt b x) (hv : NCAt v x)
    (hp : (m x).Pos) (hne : (b x).1 ≠ 0) (he : (b x).H (T.k (m x)) < 0) :
    NCAt (fun a => record T s (m a) (b a) (v a)) x := by
  have ht := ncAt_per s (T.ncAt_k hm hp) hb (T.k_pos hp) hne he
  exact (hm.pair hb).pair (hv.pair ((ht.smul hv).pair ht))

end OAI.MathematicalPhysics.NewtonianGravity.One.K.Step
