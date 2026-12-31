module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Capture.Part
import OAI.Analysis.AsymptoticField.Chain

/-!
# Differential bookkeeping for the guard motion
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Capture

open Analysis.AsymptoticField MovingLoop Meridian Set Filter
open scoped Topology FastNormed FastCol FastAv

variable [Scale]

/-- A program-time and meridian state. -/
abbrev Event := 𝓡 × Pt

/-! ## Velocity Jacobians -/

open Function

/-- Meridional Jacobian, applied to one direction. -/
def matrix (f : Profile) (y : Pt) (v : Pt) : Pt :=
  dirDerivWithin univ v (wind f) y

def areaForm (m v : Pt) := m.1 * v.2 - m.2 * v.1

section
variable {y : Pt} {f g : Profile}

lemma flux_at (hf : RegularAt f y) : RegularAt (flux f) y := .mul (.fst .id) hf

lemma wind_at (hf : RegularAt f y) : RegularAt (wind f) y :=
  .prod ((flux_at hf).cd _).neg ((flux_at hf).cd _)

lemma matrix_eq (hf : RegularAt f y) (v) :
    matrix f y v = (-D (dz (flux f)) y v, D (da (flux f)) y v) :=
  ((((flux_at hf).cd _).cdat v).neg.prod (((flux_at hf).cd _).cdat v)).eqn

lemma matrix_add (hf : RegularAt f y) (hg : RegularAt g y) (v) :
    matrix (fun x => f x + g x) y v = matrix f y v + matrix g y v := by
  have e : wind (fun x => f x + g x) =ᶠ[𝓝 y] fun x => wind f x + wind g x :=
    (hf.eventually.and hg.eventually).mono fun _ h => wind_add h.1 h.2
  exact (cds_congr_nhds e [v]).trans (((wind_at hf).cdat v).add ((wind_at hg).cdat v)).eqn

/-- Area preservation; used in evolving the β variation (`Captured`). -/
lemma matrix_skew (hf : RegularAt f y) (v w) :
    areaForm (matrix f y v) w + areaForm v (matrix f y w) = 0 := by
  simp only [matrix_eq hf, areaForm, dd _ _ v, dd _ _ w]
  rw [show da (dz (flux f)) y = dz (da (flux f)) y from (flux_at hf).dirDerivWithin_comm ..]
  ring

lemma matrix_linear (f : Profile) (y : Pt) {v : Pt} {a b : Pt} {c : 𝓡} (h : v = c • a + b) :
    matrix f y v = c • matrix f y a + matrix f y b := by
  rw [matrix, h, dirDerivWithin_add_dir, dirDerivWithin_smul_dir]
  rfl

lemma drift_add (hf : RegularAt f y) (hg : RegularAt g y) :
    drift (fun x => f x + g x) y = drift f y + drift g y := by
  unfold drift dz
  rw [((hf.cdat _).add (hg.cdat _)).eqn]
  ring

lemma wind_radial (hf : RegularAt f y) :
    (wind f y).1 = y.1 * (2 * drift f y) := by rw [wind_eq hf, drift]; ring

lemma Gust.drift_cost {k} (hy : 0 ≤ y.1) (hf : Gust (rad y) y f k) :
    drift f y ≼ₐ k / rad y := by
  unfold drift
  ctrop [(hf.second (rad_pos hy).ne').val]

lemma Gust.matrix_cost {k r : 𝓡} (hy : 0 ≤ y.1) (hf : Gust (rad y) y f k)
    {v : Pt} (hv : v.1 ≼ₐ r * rad y ^ 2 ∧ v.2 ≼ₐ r * rad y) :
    (matrix f y v).1 ≼ₐ k * r * rad y ∧ (matrix f y v).2 ≼ₐ k * r := by
  have nz := (rad_pos hy).ne'
  simp only [matrix_eq hf.reg]
  exact ⟨by ctrop [((hf.flux_cost hy).second nz).dir nz hv],
    by ctrop [((hf.flux_cost hy).first nz).dir nz hv]⟩

end

private lemma dirDerivWithin_spacetime {f : 𝓡 → Profile} {t : 𝓡} {y : Pt}
    (hf : RegularAt (uncurry f) (t, y)) (q : 𝓡) (v : Pt) {z}
    (dt : dirDerivWithin univ 1 (fun t => f t y) t = z) :
    HasRegularDerivAlongAt (t, y) (q, v) (uncurry f) (q * z + D (f t) y v) := by
  refine (hf.cdat _).of_eq ((hf.dirDerivWithin_pair ..).trans (congrArg (· + _) ?_))
  rw [← dt, ← smul_eq_mul, ← dirDerivWithin_smul_dir, smul_eq_mul, mul_one]
  rfl

/-! ## Factoring out the fast strain -/

def rad2 (y : Pt) := 1 + 2 * y.1 + y.2 ^ 2

lemma rad2_regular : Regular rad2 := by unfold rad2; fun_prop

lemma rad2_cd (y v) : HasRegularDerivAlongAt y v rad2 (2 * (v.1 + y.2 * v.2)) := by
  unfold rad2; jets; norm_num; ring

section
variable {d : 𝓡} {y : Pt}

lemma strain_valid (hd : 0 ≤ d) (hy : 0 ≤ y.1) : 0 ≤ (strain d y).1 := mul_nonneg hd hy

lemma rad_strain (hd : 1 / 2 ≤ d ∧ d ≤ 2) (hy : 0 ≤ y.1) :
    rad (strain d y) ≼ₐ rad y ∧ rad y ≼ₐ rad (strain d y) := by
  have hd0 := le_trans (by norm_num : (0:𝓡) ≤ 1 / 2) hd.1
  have h := rad_sq (strain_valid hd0 hy)
  change rad (strain d y) ^ 2 = 1 + 2 * (d * y.1) + (d⁻¹ * y.2) ^ 2 at h
  constructor <;> ctrop [hd, hy, rad_sq hy, h]

end

variable [Score]

/-- Frozen parameters entering the cheap growth estimate. -/
abbrev Gauge := 𝓡 × 𝓡 × (Part.Idx → 𝓡)

namespace Gauge

variable (g : Gauge)

abbrev d := g.1
abbrev beta := g.2.1
abbrev c := g.2.2
/-- `Part.air` for a frozen time: command minus the fast strain. -/
def air : Profile := fun y => high g.beta y + Part.slope g.c y

structure Sound : Prop where
  range : 1 / 2 ≤ g.d ∧ g.d ≤ 2
  beta_ok : 0 < g.beta ∧ g.beta ≼ₐ 1 ∧ 1 ≼ₐ g.beta
  low (i) : g.c i ≼ₐ 1

def soft (y : Pt) := strain g.d y

variable {g} {y : Pt}

namespace Sound
variable (s : g.Sound)
include s

lemma pos : 0 < g.d := (by norm_num : (0 : 𝓡) < 1 / 2).trans_le s.range.1

lemma quiet_cost (hy : 0 ≤ y.1) :
    Gust (rad y) y (Part.slope g.c) (unit y / rad y) := by
  simpa using Part.slope_cost hy s.low

lemma air_cost (hy : 0 ≤ y.1) : Gust (rad y) y g.air (unit y) :=
  (high_cost s.beta_ok.2.1 hy).add ((s.quiet_cost hy).raise (by ctrop [rad_one hy]))

lemma valid (h : 0 ≤ y.1) : 0 ≤ (g.soft y).1 := strain_valid s.pos.le h

lemma size (h : 0 ≤ y.1) :
    rad (g.soft y) ≼ₐ rad y ∧ rad y ≼ₐ rad (g.soft y) :=
  rad_strain s.range h

lemma cost (h : 0 ≤ y.1) :
    unit (g.soft y) ≼ₐ unit y ∧ unit y ≼ₐ unit (g.soft y) :=
  ⟨Arch.pow (s.size h).1 _, Arch.pow (s.size h).2 _⟩

lemma softZ (h : 0 ≤ y.1) : (g.soft y).2 ≼ₐ rad y := by
  ctrop [(rad_shell (s.valid h)).2, s.size h]

end Sound
end Gauge

variable [Session]

namespace Part

variable (p : Part)

def gauge (t : 𝓡) : Gauge := (p.d t, Session.beta, fun i => p.soft i t)
lemma sound (t) : (p.gauge t).Sound :=
  ⟨p.d_range _, beta_ok, fun i => p.soft_bound i t⟩

lemma quiet_cost (t) {y} (hy : 0 ≤ y.1) :
    Gust (rad y) y (p.quiet t) (unit y / rad y) :=
  (p.sound t).quiet_cost hy

/-- Strained coordinates. Their time dependence cancels the fast strain
for both trajectory and variation (`soft_cancel`). -/
def softY (e : Event) := strain (p.d e.1) e.2

lemma soft_regular : Regular p.softY :=
  have h := p.d_regular.comp (S := (univ : Set Event)) RegularOn.id.fst fun _ _ => trivial
  (h.mul RegularOn.id.snd.fst).prod ((h.inv (fun _ _ => (p.d_pos _).ne')).mul RegularOn.id.snd.snd)

lemma soft_valid {e : Event} (h : 0 ≤ e.2.1) : 0 ≤ (p.softY e).1 :=
  strain_valid (p.d_pos _).le h

lemma softZ {e : Event} (h : 0 ≤ e.2.1) : (p.softY e).2 ≼ₐ rad e.2 :=
  (p.sound e.1).softZ h

lemma soft_rad {e : Event} (h : 0 ≤ e.2.1) :
    rad (p.softY e) ≼ₐ rad e.2 ∧ rad e.2 ≼ₐ rad (p.softY e) :=
  rad_strain (p.d_range _) h

lemma soft_cost {e : Event} (h : 0 ≤ e.2.1) :
    unit (p.softY e) ≼ₐ unit e.2 ∧ unit e.2 ≼ₐ unit (p.softY e) :=
  (p.sound e.1).cost h

lemma d_cd (t q) : HasRegularDerivAlongAt t q p.d (q * p.fast t * p.d t) := by
  refine ((p.d_regular.regAt univ_mem).cdat _).of_eq ?_
  conv => lhs; rw [show q = q • (1:𝓡) by simp, dirDerivWithin_smul_dir, smul_eq_mul]
  rw [fast, mul_assoc, div_mul_cancel₀ _ (p.d_pos t).ne']

lemma soft_cd (t q y v) : HasRegularDerivAlongAt (t, y) (q, v) p.softY
    (strain (p.d t) (v.1 + q * p.fast t * y.1, v.2 - q * p.fast t * y.2)) := by
  unfold softY strain
  have h : HasRegularDerivAlongAt (t, y) (q, v) (fun e => p.d e.1) _ := (p.d_cd t q).comp (.fst .id)
  refine ((h.mul (.fst (.snd .id))).prod
    ((h.inv (p.d_pos t).ne').mul (.snd (.snd .id)))).of_eq ?_
  dsimp
  congr 1
  · ring
  · have := (p.d_pos t).ne'
    field_simp; ring

lemma soft_cancel (t q y v) (w err : Pt)
    (h : v = q • (w + (-p.fast t * y.1, p.fast t * y.2)) + err) :
    HasRegularDerivAlongAt (t, y) (q, v) p.softY (q • strain (p.d t) w + strain (p.d t) err) := by
  refine (p.soft_cd t q y v).of_eq ?_
  rw [h, ← strain_smul, ← strain_add]
  congr 1
  ext <;> simp <;> ring

lemma air_cost (t) {y : Pt} (hy : 0 ≤ y.1) :
    Gust (rad y) y (p.air t) (unit y) :=
  (p.sound t).air_cost hy

end Part

/-! ## Differential of stream and velocity -/

variable [Params] [Sea]

/-- Working region (through the valuation radius of `wall`). -/
structure Aboard (e : Event) : Prop extends Zone e.2 where
  clock : ‖e.1‖ ≤ 1

omit [Score] [Session] [Sea] in
lemma deck_open : IsOpen deck := isOpen_univ.prod room_open

omit [Session] in
lemma Aboard.nhds {e : Event} (h : Aboard e) : deck ∈ 𝓝 e :=
  deck_open.mem_nhds ⟨trivial, h.mem⟩

namespace Part

variable (p : Part)

/-- Velocity per unit of signed play time. -/
def vel (e : Event) := wind (p.F e.1) e.2
/-- Play-time derivative at fixed position. -/
def dotVel (e : Event) := wind (p.F1 e.1) e.2

/-- Stream function: meridional velocity = `(-dz stream, da stream)`. -/
def stream (e : Event) := flux (p.F e.1) e.2

lemma stream_reg : RegularOn p.stream deck := RegularOn.id.snd.fst.mul p.F_reg

lemma stream_join (q : Part) (y) : p.stream (0, y) = q.stream (0, y) := by
  unfold stream
  rw [p.F_join q]

lemma vel_reg : RegularOn p.vel deck := by
  have one (v : Pt) : RegularOn (fun e : Event => D (flux (p.F e.1)) e.2 v) deck :=
    (p.stream_reg.cds_univ deck_open [(0, v)]).congr fun _ he =>
      (p.stream_reg.regAt (deck_open.mem_nhds he)).dirDerivWithin_right v
  exact (one _).neg.prod (one _)

def dt (e : Event) := flux (p.F1 e.1) e.2
def dtt (e : Event) := flux (p.lo2 e.1) e.2

lemma dt_reg : RegularOn p.dt deck := .mul (.fst (.snd .id)) p.F1_reg

lemma stream_dt (t y) : HasRegularDerivAlongAt t 1 (fun t => flux (p.F t) y) (p.dt (t, y)) :=
  ((HasRegularDerivAlongAt.const y.1).mul (p.F_dt t y)).of_eq (by simp [dt, flux])

variable {e : Event}

lemma stream_cd (he : Aboard e) (q v) :
    HasRegularDerivAlongAt e (q, v) p.stream (q * p.dt e + D (flux (p.F e.1)) e.2 v) :=
  dirDerivWithin_spacetime (f := fun t => flux (p.F t))
    (p.stream_reg.regAt he.nhds) q v (p.stream_dt e.1 e.2).eqn

lemma dt_cd (he : Aboard e) (q v) :
    HasRegularDerivAlongAt e (q, v) p.dt (q * p.dtt e + areaForm v (p.dotVel e)) := by
  have h : HasRegularDerivAlongAt e.1 1 (fun t => flux (p.F1 t) e.2) (p.dtt e) :=
    ((HasRegularDerivAlongAt.const e.2.1).mul (p.F1_dt e.1 e.2)).of_eq (by simp [dtt, flux])
  refine (dirDerivWithin_spacetime (f := fun t => flux (p.F1 t))
    (p.dt_reg.regAt he.nhds) q v h.eqn).of_eq ?_
  rw [dd, areaForm, dotVel, wind]
  ring

lemma vel_cd (he : Aboard e) (q v) :
    HasRegularDerivAlongAt e (q, v) p.vel (q • p.dotVel e + matrix (p.F e.1) e.2 v) := by
  have s : RegularAt (p.F e.1) e.2 :=
    (p.F_reg.regAt he.nhds).comp (f := fun y => (e.1, y)) ((RegularAt.const e.1).prod RegularAt.id)
  rw [matrix_eq s]
  -- Interchange spatial derivative `b` and play-time derivative.
  have h := p.stream_reg.regAt he.nhds
  have one (b : Pt) := dirDerivWithin_spacetime (f := fun t y => D (flux (p.F t)) y b)
    (h.reg_cds_right [b]) q v ((h.dirDerivWithin_swap 1 b).trans
      (congrArg (fun f => D f e.2 b) (funext fun y => (p.stream_dt e.1 y).eqn)))
  refine ((one (0, 1)).neg.prod (one (1, 0))).of_eq ?_
  rw [neg_add, ← mul_neg]
  rfl

omit [Params] [Sea] [Score] [Session] in
lemma axial_wind (c : 𝓡) (y : Pt) :
    wind (fun x => c * x.2) y = (-c * y.1, c * y.2) := by
  unfold wind dz da flux
  congr 1
  · rw [neg_mul, neg_inj]
    chain_cd
    ring
  · chain_cd
    ring

lemma base_at (he : Aboard e) : RegularAt (p.base e.1) e.2 :=
  (p.air_cost e.1 he.valid).reg.add (stroke_cost he.toZone he.clock).reg

lemma vel_eq (he : Aboard e) :
    p.vel e = wind (p.base e.1) e.2 + (-p.fast e.1 * e.2.1, p.fast e.1 * e.2.2) := by
  unfold vel
  rw [funext (p.F_base e.1), wind_add (p.base_at he)
    (.mul (.const _) (.snd .id)), axial_wind]

lemma matrix_base (he : Aboard e) (v) :
    matrix (p.F e.1) e.2 v =
    matrix (p.base e.1) e.2 v + (-p.fast e.1 * v.1, p.fast e.1 * v.2) := by
  rw [funext (p.F_base e.1), matrix_add (p.base_at he)
    (.mul (.const _) (.snd .id))]
  unfold matrix
  rw [funext (axial_wind _)]
  congr 1
  chain_cd
  simp

lemma drift_base (he : Aboard e) :
    2 * drift (p.F e.1) e.2 = 2 * drift (p.base e.1) e.2 - p.fast e.1 := by
  rw [funext (p.F_base e.1), drift_add (p.base_at he)
    (.mul (.const _) (.snd .id))]
  have h : dz (fun y => p.fast e.1 * y.2) e.2 = p.fast e.1 := by chain_cd; ring
  nth_rw 2 [drift]
  rw [h]
  ring

lemma wind_base (he : Aboard e) :
    wind (p.base e.1) e.2 = wind (p.air e.1) e.2 + wind (stroke e.1) e.2 :=
  wind_add (p.air_cost e.1 he.valid).reg (stroke_cost he.toZone he.clock).reg

lemma F_cost (he : Aboard e) :
    Gust (rad e.2) e.2 (p.F e.1) (ζ⁻¹ * unit e.2) :=
  (((solo_cost he.valid).raise (by ctrop [costs])).add
    ((p.lo_cost _ he.valid).raise (by ctrop [rad_one he.valid]))).add
      ((stroke_cost he.toZone he.clock).raise (by ctrop [he.within, ζ_pos]))

lemma stream_cost (he : Aboard e) : p.stream e ≼ₐ ζ⁻¹ * bill e.2 := by
  have h : p.stream e ≼ₐ (rad e.2) ^ 2 * (ζ⁻¹ * unit e.2) :=
    ((p.F_cost he).flux_cost he.valid).val
  ctrop [h]

/-! ## Costs including disturbances -/

def miss (e d : Event) : Pt := d.2 - d.1 • p.vel e

lemma actual (e d : Event) : d.2 = d.1 • p.vel e + p.miss e d := by simp [miss]

lemma actual_a (e d : Event) :
    d.2.1 = d.1 * (p.vel e).1 + (p.miss e d).1 := congrArg Prod.fst (p.actual e d)

lemma actual_z (e d : Event) :
    d.2.2 = d.1 * (p.vel e).2 + (p.miss e d).2 := congrArg Prod.snd (p.actual e d)

/-- An allowed differential in event space. -/
structure Ride (e d : Event) : Prop extends Aboard e where
  forward : 0 ≤ d.1
  err : (p.miss e d).1 ≼ₐ fee⁻¹ ^ 800 ∧ (p.miss e d).2 ≼ₐ fee⁻¹ ^ 800

def softMiss (e d : Event) : Pt := strain (p.d e.1) (p.miss e d)
def softWind (e : Event) := strain (p.d e.1) (wind (p.base e.1) e.2)

variable {p} {d : Event}

lemma Ride.soft_cd (h : p.Ride e d) :
    HasRegularDerivAlongAt e d p.softY (d.1 • p.softWind e + p.softMiss e d) := by
  refine p.soft_cancel e.1 d.1 e.2 d.2 _ _ ?_
  rw [p.actual e d, p.vel_eq h.toAboard]

lemma Ride.soft_err (h : p.Ride e d) :
    (p.softMiss e d).1 ≼ₐ fee⁻¹ ^ 800 ∧ (p.softMiss e d).2 ≼ₐ fee⁻¹ ^ 800 := by
  dsimp [softMiss, strain]; constructor <;> ctrop [h.err, p.d_range e.1]

/-- Transport only sees the explicit time dependence of the stream, up to tiny errors. -/
lemma Ride.stream_err (h : p.Ride e d) :
    dirDerivWithin univ d p.stream e - d.1 * p.dt e ≼ₐ fee⁻¹ ^ 790 := by
  have he : D (flux (p.F e.1)) e.2 (p.vel e) = 0 := by
    rw [dd, vel, wind]
    ring
  rw [(p.stream_cd h.toAboard d.1 d.2).eqn, add_sub_cancel_left,
    p.actual e d, D, dirDerivWithin_add_dir,
    dirDerivWithin_smul_dir, ← D, he, smul_zero, zero_add, ← D]
  refine Arch.trans (((p.F_cost h.toAboard).flux_cost h.valid).dir
    (B := fee⁻¹ ^ 800) h.positive.ne' ?_) ?_
  · constructor <;> ctrop [h.err, rad_one h.valid]
  · ctrop [costs, h.within]

end Part

/-- Meridional projection of a spatial variation. Keep a suppressed squared norm
(`fee⁻¹^100 * area`; area includes the 1/2) of
the transverse variation to account for possible large swirl. -/
abbrev Frame := Event × Pt × 𝓡

namespace Frame

abbrev mer (b : Frame) := b.2.1
abbrev sw (b : Frame) := b.2.2
abbrev atT (b : Frame) := b.1.1
abbrev loc (b : Frame) := b.1.2

/-- Common baseline energy for costing suppressed errors. -/
def crude (b : Frame) := b.mer.1 ^ 2 + b.mer.2 ^ 2 + b.sw

omit [Score] [Session] [Params] [Sea] in
lemma powers {b : Frame} (h : 0 ≤ b.sw) :
    0 ≤ b.crude ∧ b.mer.1 ^ 2 ≼ₐ b.crude ∧ b.mer.2 ^ 2 ≼ₐ b.crude ∧ b.sw ≼ₐ b.crude := by
  unfold Frame.crude
  refine ⟨by positivity, ?_, ?_, ?_⟩ <;> ctrop [h]

end Frame

namespace Part
variable (p : Part)

def merErr (b v : Frame) :=
  v.mer - v.atT • matrix (p.F b.atT) b.loc b.mer

/-- `sw` ideally transported like `a` (`loc.1`). Fast rotation is harmless
if spatially constant, and errors caused by its rate varying in space
are under control thanks to suppression (see `Spatial`). -/
def swErr (b v : Frame) :=
  v.sw - v.atT * (2 * drift (p.F b.atT) b.loc) * b.sw

lemma actual_mer (b v : Frame) :
    v.mer = v.atT • matrix (p.F b.atT) b.loc b.mer + p.merErr b v := by simp [merErr]

lemma actual_sw (b v : Frame) :
    v.sw = v.atT * (2 * drift (p.F b.atT) b.loc) * b.sw + p.swErr b v := by simp [swErr]

/-- Beat plus a tiny floor. -/
def pulse (v : Frame) := v.atT + fee⁻¹ ^ 50

/-- Differential bounds in frame space. -/
structure Brake (b v : Frame) : Prop extends Ride p b.1 v.1 where
  nn : 0 ≤ b.sw
  mer :
    (p.merErr b v).1 ≼ₐ fee⁻¹ ^ 600 * csqrt b.crude ∧
    (p.merErr b v).2 ≼ₐ fee⁻¹ ^ 600 * csqrt b.crude
  swirl : p.swErr b v ≼ₐ pulse v * fee⁻¹ ^ 35 * b.crude

variable {p} {b v : Frame}

lemma Brake.pulse (h : p.Brake b v) :
    0 < pulse v ∧ pulse v = v.atT + fee⁻¹ ^ 50 ∧ 0 ≤ v.atT :=
  ⟨add_pos_of_nonneg_of_pos h.forward (pow_pos (inv_pos.mpr fee_pos) _), rfl, h.forward⟩

end Part

section
omit [Session]

def brink := wall / clogN

lemma brink_pos : 0 < brink := div_pos wall_pos clogN_pos
lemma brink_small : brink ≺ₐ wall := by unfold brink; ctrop [wall_pos]
lemma brink_norm : ‖brink‖ = ‖wall‖ := by rw [brink, norm_div, norm_clogN, div_one]

/-- The region before capture (radius ≤ wall/log). -/
structure Near (e : Event) : Prop extends Aboard e where
  low : rad e.2 ≤ brink

lemma Near.small {e : Event} (h : Near e) : ratio e.2 ≺ₐ 1 :=
  h.ratio_small (by ctrop [h.low, h.positive, brink_small])

end

/-- One energy estimate. `reserve` pays both signs; we allow a
further slope of 3ζ in slot time due to tracking errors. -/
structure Funded (M : ℝ) (fuel reserve : Frame → 𝓡) (b v : Frame) : Prop where
  fuel_reg : RegularAt fuel b
  reserve_reg : RegularAt reserve b
  nn : 0 ≤ fuel b
  coercive : b.crude ≼ₐ fee ^ 2 * fuel b ∧ fuel b ≼ₐ fee ^ 20 * b.crude
  rate : |dirDerivWithin univ v fuel b| ≤ (dirDerivWithin univ v reserve b + 3 * ζ) * fuel b
  bounded : |b.atT| ≤ fixed (1e102:ℝ) * clogN → |reserve b| ≤ fixed M * clogN

/-- One payment scheme for variation over a whole region. -/
def Paid (p : Part) (R : Event → Prop) (M : ℝ) : Prop :=
  ∃ fuel reserve, NearlyInternalOn fuel {b : Frame | R b.1} ∧
    NearlyInternalOn reserve {b : Frame | R b.1} ∧
    ∀ b v : Frame, R b.1 → p.Brake b v → Funded M fuel reserve b v

end HarmonicTransfer.Capture

end

end OAI.MathematicalPhysics.NavierStokes
