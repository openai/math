module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.PersistentFrames
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track.Rooms
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.DeployLaunch
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Normalization
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Track.Layers
import OAI.Analysis.VectorCalculus.Adjugate
import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Forms

/-!
# Theorem 8.3, with the physical estimates

Gather the persistent histories from deployment; see
`../PersistentFrames.lean` for their specifications.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open PhysicalCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

namespace Construction

open Analysis.AsymptoticField ReturningProfiles Locking StableCascade.Calendar Set Filter ReturningProfiles
open scoped Analysis.VectorCalculus.FastVector Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob

private theorem orientation (a : Frame) : O3.det a.o = 1 := by
  change a.R.det = _
  rw [mat_det_eq, ← a.rot.cross, dot_eq_inner, a.rot.inner, ← dot_eq_inner, triple_unitVec]

section

variable [Scale] [p : Params] [Calendar]

@[expose] public def meter (i : ℕ) : ReturningProfiles.Meter where
  K := K i
  edge := Calendar.epoch i
  start := epoch_zero i
  stop := epoch_terminal i
  order _ _ := epoch_mono i (Nat.le_succ _)

variable [Almanac] [Markers] [Cinema]
variable {i : ℕ} {ν : ℝ}

namespace Track

variable (x : Track i)

@[expose] public def persist (x : Track i) (ν : ℝ) (f : Sobolev 3 R3) : Persistence ν where
  f := f
  T := x.T
  z := x.z
  τ := x.τ
  ℓ := x.ℓ
  U e := (x.F e).o
  O e := (x.F e).c
  date := x.date
  center := x.center
  radius := cabin i
  boost := x.impulse

section
variable (ν) (f : Sobolev 3 R3)

private theorem child_eq (b t) : (x.persist ν f).child b t = (x.insert b t).c :=
  (x.offset b t).symm

private theorem μ_eq (e) : (x.persist ν f).μ e = (x.out e).l := by
  change x.ℓ _ / x.ℓ _ = _
  rw [x.len_step, mul_div_cancel_right₀ _ (x.pos _).ne']

private theorem duration_eq (e) : (x.persist ν f).duration e = x.span e := by
  change (x.τ _ - x.τ _) / x.ℓ _ ^ 2 = _
  rw [x.time_step, add_sub_cancel_left, mul_div_cancel_right₀ _ (pow_ne_zero _ (x.pos _).ne')]

private theorem R_eq (e) :
    O3.op ((x.persist ν f).R e) = (x.out e).R :=
  x.rot_insert e 0

private theorem step_eq (e) :
    (x.persist ν f).step e = (x.out e).c := by
  change (x.F e).l⁻¹ • transp (x.F e).R ((x.F _).c - (x.F _).c) = _
  rw [x.nextF, Frame.c_still, Frame.c_comp, Frame.space, add_sub_cancel_left,
    map_smul, (x.F e).rot.transpose_apply, inv_smul_smul₀ (x.F e).ne]

end

variable {f : Sobolev 3 R3}

/-- Strong trajectory correspondence. -/
private structure Corresponds (ν : ℝ) (f : Sobolev 3 R3) : Prop where
  sol : Solenoidal f
  life : x.life = SobolevSolution.lifespan ν 1 f
  vel : x.v = fun t => (SobolevSolution.solution ν 1 f t : R3 → R3)

private theorem vel_eq (h : x.Corresponds ν f) :
    (x.persist ν f).vel = x.v := h.vel.symm

private theorem read_eq (h : x.Corresponds ν f) :
    (x.persist ν f).read = x.read := by
  funext b t y
  rw [Persistence.read, x.vel_eq h]
  rfl

private theorem raw_eq (h : x.Corresponds ν f) (e y) :
    (x.persist ν f).raw e y = x.U e 0 y := by
  rw [Plume.raw, x.vel_eq h, x.U_lab, lab, zero_mul, add_zero]
  rfl

variable [Separated p] [Funded i] [Snapshots i]

variable [Stamped i] [Shown i]

private theorem quality (h : x.Corresponds ν f) (pos : 0 < ν) :
    (x.persist ν f).Good (meter i) (ratio i) (big 910 i) where
  sol := h.sol
  life := h.life.symm.trans x.life_eq
  time := x.starts
  next e := x.strict (Nat.lt_succ_self e)
  pos := x.pos
  remaining := x.remaining
  ratio e := by rw [x.μ_eq]; exact x.good.out_len _
  origin e := (x.origin e).trans (show _ ≤ big 910 i * x.ℓ e by bank [])
  orientation e := orientation (x.F e)
  speed := by rw [x.vel_eq h]; exact fun _ ht => x.speed ht
  lip e := by
    rw [x.vel_eq h]
    exact x.lip ⟨le_rfl, (x.strict (Nat.lt_succ_self e)).le⟩
  length := x.unit
  start := x.τ_zero
  duration e := by rw [x.duration_eq]; exact x.good.span e
  limit := x.time_lim
  site z := by rw [x.vel_eq h]; exact x.unique_site z
  kinetic t ht := LerayHopf.kinetic_bound pos h.sol ht.1 <| by
    rw [← h.life, x.life_eq]
    exact EReal.coe_lt_coe_iff.mpr ht.2
  grad e t ht := by rw [x.vel_eq h]; exact x.grad ht
  decay := by
    rw [x.vel_eq h]
    exact ⟨_, scalePower_pos .., fun _ ht _ hy => x.higher ht hy⟩
  zero := x.zero
  endpt := x.endpt
  order e _ := x.date_le e
  live e _ hj := (x.date_lt_iff e hj).trans (and_iff_right hj).symm
  init := x.init
  continuous := x.continuous
  cheap _ _ _ hb hj := (x.cheap hb hj.1.le).trans (by bank [])
  march b e j hb hj t ht := by
    have m := x.march hb hj.1 ht
    rw [x.cadence_eq, smul_smul, ← div_eq_mul_inv] at m
    exact m
  width := show cabin i ∈ Icc _ _ from ⟨by bank [], by bank []⟩
  near _ hb _ ht _ hy := x.near ht (hy.resolve_left (Nat.ne_zero_of_lt hb))
  nest _ _ ht := by rw [x.child_eq]; exact x.nest ht
  layer _ _ hb _ ht _ hy := by rw [x.vel_eq h]; exact x.layer hb ht hy
  birth _ hb _ hy := by
    rw [x.vel_eq h]; exact x.birth (hy.resolve_left (Nat.ne_zero_of_lt hb))
  lateral _ _ _ ht _ hy := by rw [x.vel_eq h]; exact x.lateral ht hy
  peak b _ := by
    rw [x.vel_eq h]
    obtain ⟨t, ht, y, hy, peak⟩ := x.peak b
    exact ⟨t, ht, y, Or.inr hy, peak⟩

omit [Shown i] in
private theorem comparison {x x' : Track i} {f' : Sobolev 3 R3} {σ}
    (q : Pair x x' σ) (h : x.Corresponds ν f) (h' : x'.Corresponds ν f') :
    (x.persist ν f).LocksWith (x'.persist ν f') (meter i) σ where
  ratio := q.decay.mono (Eventually.of_forall fun e => by
    rw [x.μ_eq, x'.μ_eq, Real.dist_eq]
    exact (q.matchesAt e).out.len.trans (by pay [x.shrink_out e, (x.out e).pos]))
  rot := q.decay.mono (Eventually.of_forall fun e => by
    rw [O3.dist_eq, x.R_eq, x'.R_eq]
    exact (q.matchesAt e).out.rot)
  step := q.decay.mono (Eventually.of_forall fun e => by
    rw [x.step_eq, x'.step_eq, dist_eq_norm]
    exact (q.matchesAt e).out.center.trans (by pay [x.shrink_out e, (x.out e).pos]))
  duration := q.decay.mono (Eventually.of_forall fun e => by
    rw [x.duration_eq, x'.duration_eq, Real.dist_eq]
    exact (q.matchesAt e).time _ le_rfl)
  velocity := ⟨_, q.decay, Eventually.of_forall fun e y => by
    rw [x.raw_eq h, x'.raw_eq h', dist_eq_norm]
    exact (q.matchesAt e).start y⟩
  clock := ⟨_, q.decay.const_mul (show 0 ≤ (32:ℝ) by norm_num), fun b _ => q.clock b⟩
  offset := ⟨_, q.decay, fun b _ _ hb _ hj _ hu => by
    rw [x.child_eq, x'.child_eq]
    exact (q.offset_lock hb hj.1 hu).trans (by pay [x.shrink_out b, (x.out b).pos])⟩
  impulse := ⟨_, q.decay, fun _ _ _ hb _ hj =>
    q.impulse_lock hb hj.1.le⟩
  layer := by
    obtain ⟨δ, hd, hδ⟩ := q.layers
    refine ⟨δ, hd, fun b hb e he j hj u hu y hy => ?_⟩
    have inside : dist ((x.slot b (x.when e j u)).space y) (x.center b (x.when e j u)) ≤
        cabin i * x.ℓ b := hy.1.resolve_left (Nat.ne_zero_of_lt hb)
    rw [x.spoke, mul_comm] at inside
    rw [x.read_eq h, x'.read_eq h']
    exact hδ b e he j hj.1 u hu y ((mul_le_mul_iff_left₀ (x.pos b)).mp inside) hy.2

end Track

open StableCascade.Mesh
variable [Width] [Engine]

@[expose] public section

/-- A real-scale deployment with certificates. -/
structure Day (i : ℕ) where
  g : GeoBudget
  machine : Machine i g
  works : machine.Works
  stamped : Stamped i
  locked : Locked i

namespace Day

variable (d : Day i)

def track (x : d.machine.Input) : Track i :=
  ⟨x.execution.toHistory, d.g, (d.works.plays x).2.good⟩

/-- The persistence data including laboratory solution,
at ν = d.g.ν. -/
def observe (ν : ℝ) (x : d.machine.Input) : Persistence ν :=
  (d.track x).persist ν x.datum

def roster (ν : ℝ) : Set (Plume ν) :=
  Persistence.toPlume '' range (d.observe ν)

/-- The physical estimates and locking for this observation. -/
def HasAnnals (n P ν : ℝ) : Prop :=
  ∃ a : Annals (d.roster ν) n P,
    a.histories = range (d.observe ν) ∧ a.grid = meter i

private theorem corresponds (x : d.machine.Input) :
    (d.track x).Corresponds d.g.ν x.datum :=
  ⟨x.solenoidal, rfl, rfl⟩

theorem hasAnnals : d.HasAnnals (ratio i) (big 910 i) d.g.ν := by
  have := d.works.sep
  have := d.works.funded
  have := d.works.snapshots
  have := d.works.shown
  have := d.stamped
  have := d.locked
  exact ⟨{
    histories := range (d.observe d.g.ν)
    grid := meter i
    projects := rfl
    starter := by
      refine ⟨_, d.g.k_lb.trans (Nat.le_add_right ..), _, d.machine.sol, d.machine.smooth, _,
        d.machine.pos, fun f hf near all => ?_⟩
      let x : d.machine.Input := ⟨f, hf, near, all⟩
      exact ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, x.coe_datum⟩
    good := by
      rintro _ ⟨x, rfl⟩
      exact (d.track x).quality (d.corresponds x) d.g.ν_pos
    locks := by
      rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ σ -
      obtain ⟨q⟩ : Nonempty (Track.Pair (d.track x) (d.track x') σ) :=
        Track.hasPair (Locked.sync (d.works.plays x).2 (d.works.plays x').2 σ)
      exact Track.comparison q (d.corresponds x) (d.corresponds x')
  }, rfl, rfl⟩

end Day

end
end

end Construction
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
