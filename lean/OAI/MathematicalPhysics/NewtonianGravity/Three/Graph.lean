module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Phase
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Motion
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.Three.Arr
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.Three.Fields
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Midpoint isotopy

Pointwise clock/yaw lift rule. Starting from an analytic regular lift,
we open an isotopy by scaling the displacement about its midpoint.
We solve for the start in terms of the final offset, and have a second
solution in terms of initial offset. This file: assuming consistent
analytic solutions in germs, produce a generating function for the
**velocity** (Hamiltonian of the isotopy), with its yaw and clock
readouts. The proof uses symmetry of second derivatives of an extended
clock, differentiating in path time and in offset/parameter directions.

Notation:

* `D`, `Y`, `T` – displacement, yaw and propagation clock as functions
  of normalized parameters and start.
* `j`, `act` – spin ratio and unit of action.
* `q` – triple (slow time, parameters, final offset `z`).
* `seed q` – reconstructed (parameters, start); with `u` the start,
  `v = u + D`, we have
  `z = u + ((1+t)/2)•D`, where `t` is time (slow time multiplied by `gain`).
* `flip q` – opposite slow time, offset changed from `z` to `n=z−t•D`,
  same seed on our germs. The isotopy sends `n` to `z`.

Our total definitions use a near-root convention for reconstruction;
we'll guarantee by analytic estimates that there's a unique near root.

We use this instead of formal interpolation of iterates in §CF.
-/

/-!
## Hamiltonian field of a similarity-lifted generator

Given a Hamiltonian differential in units of action `act`, lift it through
the square-root chart to the full phase. We obtain the same normalized
offset velocity together with yaw and exterior advancement (clock).
This pointwise calculation is for the comparison isotopy; see also
`CF.Run` for the analogous yaw/clock calculation on commands.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.NBScale

open Symp ContinuousLinearMap

local notation "Ω" => Pairs.bracket

section

open scoped FastNormed FastBox FastBoxCLM

variable {E : Type} [FastBox E]
variable {p : E} {d : ℕ} {z W : Pairs d ℝ} {P : E → Bivec E} {B : E}

/-- Compute in canonical offsets, with base covector `ℓ`. The half-bracket
term pays exactly for differentiating the square root in the offsets. -/
private theorem chart {S : E → ℝ} (ha : AnalyticAt ℝ S p) (hp : 0 < S p)
    {H : E × Pairs d ℝ → ℝ} {ℓ : E →L[ℝ] ℝ}
    (hd : ∀ u v, fderiv ℝ H (p, z) (u, v) =
      ℓ u + Ω W z / 2 * fderiv ℝ S p u + S p * Ω W v)
    (hb : P p ℓ = B) (hB : fderiv ℝ S p B = 0) :
    Sharp.ham (phaseTensor P d (fun x => √(S x))) H (p, z) = (B, W) := by
  have hr := (ha.contDiffAt.sqrt hp.ne').analyticAt
  have hn := (Real.sqrt_pos.mpr hp).ne'
  rw [Sharp.ham, UnitsChart.apply_tensor' (y := (p, z)) P hr hn _ ℓ (√(S p) • W)]
  · simp only [hb, (ha.differentiableAt.hasFDerivAt.sqrt hp.ne').fderiv,
      smul_apply, hB, smul_zero, zero_smul, sub_zero, inv_smul_smul₀ hn]
  · intro u
    simp only [hd, (ha.differentiableAt.hasFDerivAt.sqrt hp.ne').fderiv,
      smul_apply, map_smul, map_neg, smul_eq_mul]
    field_simp
    rw [Real.sq_sqrt hp.le]
    ring
  · intro v
    simp only [hd, map_zero, map_smul,
      mul_zero, add_zero, zero_add, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    rw [Real.sq_sqrt hp.le]

/-- Full calculation, abstracting the base space with its yaw field, propagation
field, similarity coefficient, and projection to normalized parameters. -/
private theorem lift {yaw prop : E} {lam ell j Y T : ℝ} {sc : E → ℝ}
    (a : E →L[ℝ] Alpha)
    (hs : AnalyticAt ℝ sc p) (sp : 0 < sc p) (e : ell ≠ 0)
    (sk : Sharp.IsSkew (P p))
    (ps : P p (fderiv ℝ sc p) = -(lam • prop))
    (pa : ∀ g : Alpha → ℝ, DifferentiableAt ℝ g (a p) →
      sc p • P p (fderiv ℝ (g ∘ a) p) =
        fderiv ℝ g (a p) (ell⁻¹, 0) • (yaw + (j * lam) • prop))
    (sy : fderiv ℝ sc p yaw = 0)
    (ay : a yaw = 0) (ap : a prop = 0)
    {f : Alpha × Pairs d ℝ → ℝ} {act : Alpha → ℝ}
    (hf : AnalyticAt ℝ f (a p, z))
    (ha : AnalyticAt ℝ act (a p)) (hp : 0 < act (a p))
    (hd : ∀ u v, u.2 = 0 →
      fderiv ℝ f (a p, z) (u, v) = Y * (ell * u.1) +
        act (a p) * Ω W v + Ω W z / 2 * fderiv ℝ act (a p) u)
    (ht : T = j * Y - f (a p, z) + act (a p) * (Ω W z / 2)) :
    Sharp.ham (phaseTensor P d (fun x => √(sc x * act (a x))))
      (fun x => sc x.1 * f (a x.1, x.2)) (p, z) =
      (Y • yaw + (lam * T) • prop, W) := by
  -- Base covector in canonical coordinates has particularly simple
  -- components on normalized parameters (L) and similarity scale (c).
  let L := (fderiv ℝ f (a p, z)).comp (inl ℝ _ _) -
    (Ω W z / 2) • fderiv ℝ act (a p)
  let c := f (a p, z) - act (a p) * (Ω W z / 2)
  refine chart (S := fun x => sc x * act (a x)) (hs.mul (ha.comp (a.analyticAt p))) (mul_pos sp hp)
    (ℓ := sc p • L.comp a + c • fderiv ℝ sc p) ?_ ?_ ?_
  · -- Chain rule and the offset-part differential.
    intro u v
    fd [hs, ha, hf]
    simp only [L, c, add_apply, sub_apply, smul_apply, comp_apply, inl_apply]
    vector [hd 0 v rfl]
  · -- Normalized-parameter part contributes yaw plus propagation.
    have ly : L (ell⁻¹, 0) = Y := by
      simp only [L, sub_apply, comp_apply, inl_apply, smul_apply, smul_eq_mul,
        hd (ell⁻¹, 0) 0 rfl, map_zero, mul_zero, add_zero, add_sub_cancel_right,
        mul_inv_cancel₀ e, mul_one]
    have pl := pa L L.differentiableAt
    rw [(L.hasFDerivAt.comp p a.hasFDerivAt).fderiv, L.hasFDerivAt.fderiv, ly] at pl
    unfold c
    vector [ps, pl, ht]
  · -- This base field preserves action scale by the base identities.
    have e := sk (fderiv ℝ sc p) (fderiv ℝ sc p)
    rw [ps] at e
    fd [hs, ha]
    have ha' : a (Y • yaw + (lam * T) • prop) = 0 := by vector [ay, ap]
    rw [ha']
    vector [sy, e]

end

open scoped FastCore

variable {D : Dim} {s : NBScale D} {p : D.NB} {T Y : ℝ}

/-- Field of a similarity-lifted generator. The differential identity for
`f` is needed only on the slice of fixed masses. -/
public theorem Good.cmp_field (h : s.Good p) (hs : s.Pos)
    {z W : D.Z} {f : Alpha × D.Z → ℝ} {act : Alpha → ℝ}
    (hf : AnalyticAt ℝ f (p.alpha, z))
    (ha : AnalyticAt ℝ act p.alpha) (hp : 0 < act p.alpha)
    (hd : ∀ u v, u.2 = 0 →
      fderiv ℝ f (p.alpha, z) (u, v) = Y * (s.ell * u.1) +
        act p.alpha * Ω W v + Ω W z / 2 * fderiv ℝ act p.alpha u)
    (ht : T = s.j p * Y - f (p.alpha, z) + act p.alpha * (Ω W z / 2)) :
    Sharp.ham (phaseTensor s.tensor D.d (fun x => √(s.sc x * act x.alpha)))
      (fun x => s.sc x.1 * f (x.1.alpha, x.2)) (p, z) =
      (Y • p.yawField + (s.lam p * T) • s.propField p, W) := by
  let a : D.NB →L[ℝ] Alpha := (fst ℝ _ _).comp ((snd ℝ _ _).comp (fst ℝ _ _))
  exact lift a h.analytic_sc h.sc_pos hs.ell.ne' h.tensor_skew (h.tensor_sc hs)
    (j := s.j p) (fun _ => h.tensor_alpha hs)
    (h.yaw_sc hs) rfl (h.alpha_prop hs) hf ha hp hd ht

end OAI.MathematicalPhysics.NewtonianGravity.Three.NBScale

end

/-! ## Midpoint construction -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Mid
open scoped FastCore
open Filter Topology ContinuousLinearMap

abbrev R (d : ℕ) := Alpha × Pairs d ℝ
abbrev Q (d : ℕ) := ℝ × R d

structure Tape (d : ℕ) where
  gain : ℝ
  ell : ℝ
  center : ℝ
  act : Alpha → ℝ
  D : R d → Pairs d ℝ
  Y : R d → ℝ
  T : R d → ℝ

variable {d : ℕ}

/-- Euler derivative, including zeroth-order term, in slow time. -/
def euler {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Q d → E) (q : Q d) : E :=
  f q + fderiv ℝ f q (q.1, 0)

def omega : Pairs d ℝ →L[ℝ] Pairs d ℝ →L[ℝ] ℝ := Pairs.bracket.toContinuousBilinearMap

namespace Tape
variable (c : Tape d)
def j (a : Alpha) := c.center + c.ell * a.1
def t (q : Q d) := c.gain * q.1

def step (q : Q d) (w : Pairs d ℝ) :=
  (-((1 + c.t q) / 2)) • c.D (q.2.1, q.2.2 + w)

def correction (q : Q d) := rootNear (fun w => w - c.step q w) 0

def seed (q : Q d) : R d := (q.2.1, q.2.2 + c.correction q)

def n (q : Q d) := q.2.2 - c.t q • c.D (c.seed q)

def flip (q : Q d) : Q d := (-q.1, q.2.1, c.n q)

/-- Similarity Hamiltonian, on **output** offsets. -/
def energy (q : Q d) :=
  c.j q.2.1 * c.Y (c.seed q) - c.T (c.seed q) +
    c.act q.2.1 * (omega (c.D (c.seed q)) q.2.2 / 2)

-- Instantaneous velocities. Along the path holding n and parameters fixed,
-- differentiate t times the relevant data, using that the seed can also be
-- evaluated at the flipped point.
def speed (q : Q d) := euler (c.D ∘ c.seed) (c.flip q)
def yaw (q : Q d) := euler (c.Y ∘ c.seed) (c.flip q)
def clock (q : Q d) := euler (c.T ∘ c.seed) (c.flip q)

/-- Original-lift differential rule, written for clock rather than
primitive defect. -/
structure Lifted (r : R d) : Prop where
  act : AnalyticAt ℝ c.act r.1
  pos : 0 < c.act r.1
  D : AnalyticAt ℝ c.D r
  Y : AnalyticAt ℝ c.Y r
  T : AnalyticAt ℝ c.T r
  law (v : R d) : v.1.2 = 0 →
    fderiv ℝ c.T r v = c.j r.1 * fderiv ℝ c.Y r v +
      c.act r.1 * (omega (v.2 + fderiv ℝ c.D r v) (r.2 + c.D r) - omega v.2 r.2) / 2

structure Solved (q : Q d) : Prop where
  lift : c.Lifted (c.seed q)
  seed : AnalyticAt ℝ c.seed q
  solves : c.correction q = c.step q (c.correction q)
  pair : c.seed (c.flip q) = c.seed q

def Good (q : Q d) : Prop :=
  (∀ᶠ p in 𝓝 q, c.Solved p) ∧ ∀ᶠ p in 𝓝 (c.flip q), c.Solved p

variable {c} {q : Q d}

theorem Solved.flip_flip (h : c.Solved q) :
    c.flip (c.flip q) = q := by
  have ht : c.t (c.flip q) = -c.t q := mul_neg _ _
  refine Prod.ext (neg_neg _) (Prod.ext rfl ?_)
  change c.n (c.flip q) = _
  rw [n, h.pair, ht]
  simp [flip, n]

theorem Good.solved (h : c.Good q) : c.Solved q := h.1.self_of_nhds

theorem Good.flip (h : c.Good q) : c.Good (c.flip q) :=
  ⟨h.2, h.solved.flip_flip.symm ▸ h.1⟩

private theorem skew (x y : Pairs d ℝ) : omega x y = -omega y x :=
  (Pairs.bracket_swap y x).symm

theorem Solved.delta (h : c.Solved q) :
    AnalyticAt ℝ (c.D ∘ c.seed) q := h.lift.D.comp h.seed

theorem Solved.y (h : c.Solved q) :
    AnalyticAt ℝ (c.Y ∘ c.seed) q := h.lift.Y.comp h.seed

theorem Solved.time (h : c.Solved q) :
    AnalyticAt ℝ (c.T ∘ c.seed) q := h.lift.T.comp h.seed

private theorem Solved.reg (h : c.Solved q) :
    AnalyticAt ℝ c.act q.2.1 := h.lift.act

theorem Solved.analytic (h : c.Solved q) :
    AnalyticAt ℝ c.energy q := by
  unfold energy j
  cd [h.reg, h.y, h.time, h.delta]

theorem Solved.analytic_n (h : c.Solved q) :
    AnalyticAt ℝ c.n q := by unfold n t; cd [h.delta]

theorem Solved.analytic_flip (h : c.Solved q) :
    AnalyticAt ℝ c.flip q := by unfold flip; cd [h.analytic_n]

private def stretch {E : Type} [SMul ℝ E] (c : Tape d) (f : R d → E) (q : Q d) :=
  c.t q • f (c.seed q)

private theorem analytic_stretch {f : R d → ℝ}
    (hf : AnalyticAt ℝ (f ∘ c.seed) q) :
    AnalyticAt ℝ (c.stretch f) q := by unfold stretch t; cd [hf]

/-! ### Extended clock differential -/

private theorem phase (D z dD dz : Pairs d ℝ) (t dt : ℝ) :
    let u := z + (-((1 + t) / 2)) • D
    let du := dz + ((-(dt / 2)) • D + (-((1 + t) / 2)) • dD)
    let dn := dz - (dt • D + t • dD)
    omega dz z - omega dn (z - t • D) =
      t * (omega (du + dD) (u + D) - omega du u) + dt * omega D z := by
  dsimp only
  vector [@skew d]

-- Pulling back the graph rule between n and z with clock t*T and yaw t*Y;
-- the extra term on dt exposes exactly the would-be Hamiltonian.
private theorem graph (hs : ∀ᶠ p in 𝓝 q, c.Solved p) (v : Q d) (hv : v.2.1.2 = 0) :
    fderiv ℝ (c.stretch c.T) q v =
      c.j q.2.1 * fderiv ℝ (c.stretch c.Y) q v +
        c.act q.2.1 * (omega v.2.2 q.2.2 - omega (fderiv ℝ c.n q v) (c.n q)) / 2 -
          (c.gain * v.1) * c.energy q := by
  have h := hs.self_of_nhds
  have hu : c.seed =ᶠ[𝓝 q] fun p => (p.2.1,
      p.2.2 + (-((1 + c.gain * p.1) / 2)) • c.D (c.seed p)) :=
    hs.mono fun p hp => Prod.ext rfl (congrArg (p.2.2 + ·) hp.solves)
  have hdu := AutoDiff.diffEq ℝ hu v
  fd rhs [h.lift.D, h.seed] at hdu
  have hk := h.lift.law (fderiv ℝ c.seed q v) (by rw [hdu]; exact hv)
  unfold stretch n t energy
  fd [h.lift.D, h.lift.Y, h.lift.T, h.seed]
  have hu0 := congrArg Prod.snd hu.self_of_nhds
  have hdu0 := congrArg Prod.snd hdu
  dsimp only at hu0 hdu0
  rw [hk, show (c.seed q).1 = q.2.1 from rfl, phase, ← hu0, ← hdu0]
  simp only [smul_eq_mul]
  ring

private theorem dgraph (hs : ∀ᶠ p in 𝓝 q, c.Solved p)
    (v : Q d) (hv : v.2.1.2 = 0) (w : Q d) :
    fderiv ℝ (fderiv ℝ (c.stretch c.T)) q w v =
      (c.ell * w.2.1.1) * fderiv ℝ (c.stretch c.Y) q v +
      c.j q.2.1 * fderiv ℝ (fderiv ℝ (c.stretch c.Y)) q w v +
      (fderiv ℝ c.act q.2.1 w.2.1 *
          (omega v.2.2 q.2.2 - omega (fderiv ℝ c.n q v) (c.n q)) +
        c.act q.2.1 * (omega v.2.2 w.2.2 -
          (omega (fderiv ℝ (fderiv ℝ c.n) q w v) (c.n q) +
            omega (fderiv ℝ c.n q v) (fderiv ℝ c.n q w)))) / 2 -
      (c.gain * v.1) * fderiv ℝ c.energy q w := by
  have h := hs.self_of_nhds
  have hg := AutoDiff.diffEq ℝ
    (hs.eventually_nhds.mono fun _ hp => graph hp v hv) w
  unfold j at hg
  fd [analytic_stretch h.time, analytic_stretch h.y, h.reg, h.analytic_n, h.analytic] at hg
  exact hg

/-! ### Velocity -/

variable {τ : ℝ}

private theorem d_stretch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hτ : c.gain * τ = 1)
    {f : R d → E} (hf : AnalyticAt ℝ (f ∘ c.seed) q) :
    fderiv ℝ (c.stretch f) q (-τ, 0) = -euler (f ∘ c.seed) q := by
  unfold stretch t euler
  fd lhs [hf]
  vector [hτ]

theorem Solved.d_flip (h : c.Solved q) (hτ : c.gain * τ = 1) :
    fderiv ℝ c.flip q (-τ, 0) = (τ, 0, c.speed (c.flip q)) := by
  change fderiv ℝ (fun x => (-x.1, x.2.1, x.2.2 - c.stretch c.D x)) q _ = _
  have ha : AnalyticAt ℝ (c.stretch c.D) q := by unfold stretch t; cd [h.delta]
  fd [ha]
  rw [d_stretch hτ h.delta, speed, h.flip_flip]
  vector

private theorem Good.d_n (h : c.Good q) (hτ : c.gain * τ = 1) :
    fderiv ℝ c.n q (τ, 0, c.speed q) = 0 := by
  have he : (fun x => c.n (c.flip x)) =ᶠ[𝓝 (c.flip q)] fun x => x.2.2 :=
    h.2.mono fun _ hx => congrArg (fun p => p.2.2) hx.flip_flip
  have hd := AutoDiff.diffEq ℝ he (-τ, 0)
  fd [h.solved.analytic_n, h.flip.solved.analytic_flip] at hd
  · rw [h.flip.solved.d_flip hτ, h.solved.flip_flip] at hd
    exact hd
  · exact h.solved.flip_flip

private theorem Good.velocity (h : c.Good q) (hτ : c.gain * τ = 1)
    {f : R d → ℝ} (hf : ∀ x, c.Solved x → AnalyticAt ℝ (f ∘ c.seed) x) :
    fderiv ℝ (c.stretch f) q (τ, 0, c.speed q) = euler (f ∘ c.seed) (c.flip q) := by
  have he : (fun x => c.stretch f (c.flip x)) =ᶠ[𝓝 (c.flip q)]
      fun x => -c.stretch f x :=
    h.2.mono fun x hx => by
      dsimp only [stretch]
      rw [hx.pair, show c.t (c.flip x) = -c.t x from mul_neg _ _, neg_smul]
  have hd := AutoDiff.diffEq ℝ he (-τ, 0)
  -- derivative of both sides, needing `stretch f` at two points
  fd lhs [analytic_stretch (hf _ h.solved), h.flip.solved.analytic_flip] at hd
  · fd rhs [analytic_stretch (hf _ h.flip.solved)] at hd
    rw [h.flip.solved.d_flip hτ, h.solved.flip_flip,
      d_stretch hτ (hf _ h.flip.solved), neg_neg] at hd
    exact hd
  · exact h.solved.flip_flip

theorem Good.clock_eq (h : c.Good q) (hτ : c.gain * τ = 1) :
    c.clock q = c.j q.2.1 * c.yaw q - c.energy q +
      c.act q.2.1 * (omega (c.speed q) q.2.2 / 2) := by
  have g := graph h.1 (τ, 0, c.speed q) rfl
  rw [h.velocity hτ (fun _ => Solved.time), h.velocity hτ (fun _ => Solved.y),
    h.d_n hτ] at g
  unfold clock yaw
  rw [g]
  vector [hτ]

/-- Generator identity for the claimed velocities: differentiate graph rule
and use equality of mixed derivatives with one direction chosen as the
time-velocity direction (holding initial offset fixed). -/
theorem Good.d_energy (h : c.Good q) (hτ : c.gain * τ = 1)
    (u : Alpha) (v : Pairs d ℝ) (hu : u.2 = 0) :
    fderiv ℝ c.energy q (0, u, v) =
      c.yaw q * (c.ell * u.1) + c.act q.2.1 * omega (c.speed q) v +
        omega (c.speed q) q.2.2 / 2 * fderiv ℝ c.act q.2.1 u := by
  have yn := (analytic_stretch h.solved.y).contDiffAt.isSymmSndFDerivAt le_top
  have nn := h.solved.analytic_n.contDiffAt.isSymmSndFDerivAt le_top
  have e := (analytic_stretch h.solved.time).contDiffAt.isSymmSndFDerivAt le_top
    (0, u, v) (τ, 0, c.speed q)
  simp only [dgraph h.1 (τ, 0, c.speed q) rfl, dgraph h.1 (0, u, v) hu,
    yn (0, u, v), nn (0, u, v), h.d_n hτ, h.velocity hτ (fun _ => Solved.y),
    Prod.fst_zero, map_zero, zero_apply, zero_mul, mul_zero, sub_zero,
    add_zero, zero_add, hτ, one_mul, skew v (c.speed q)] at e
  unfold yaw
  linear_combination -e

/-! ### The path from a fixed initial offset -/

/-- Given initial normalized parameters and offset `r`, trace the slow time,
parameters and final offset at time `s`. -/
def path (c : Tape d) (τ : ℝ) (r : R d) (s : ℝ) :=
  c.flip (-τ * s, r)

def pathYaw (c : Tape d) (τ : ℝ) (r : R d) (s : ℝ) :=
  s * c.Y (c.seed (-τ * s, r))

def pathClock (c : Tape d) (τ : ℝ) (r : R d) (s : ℝ) :=
  s * c.T (c.seed (-τ * s, r))

theorem path_zero (c : Tape d) (τ : ℝ) (r : R d) :
    c.path τ r 0 = (0, r) := by
  simp [path, flip, n, t]

variable {r : R d} {s : ℝ}

theorem Solved.seed_one (h : c.Solved (-τ * 1, r)) (hτ : c.gain * τ = 1) :
    c.seed (-τ * 1, r) = r := by
  refine Prod.ext rfl ?_
  rw [Tape.seed, h.solves, step, t]
  simp [hτ]

theorem Solved.path_one (h : c.Solved (-τ * 1, r)) (hτ : c.gain * τ = 1) :
    (c.path τ r 1).2.2 = r.2 + c.D r ∧
    c.pathYaw τ r 1 = c.Y r ∧ c.pathClock τ r 1 = c.T r := by
  simp only [path, pathYaw, pathClock, flip, n, t, h.seed_one hτ, one_mul]
  simp [hτ]

theorem Solved.path_deriv (h : c.Solved (-τ * s, r)) (hτ : c.gain * τ = 1) :
    HasDerivAt (c.path τ r) (τ, 0, c.speed (c.path τ r s)) s := by
  unfold path
  cd [h.analytic_flip]
  rw [mul_one, h.d_flip hτ]

private theorem Solved.path_velocity (h : c.Solved (-τ * s, r))
    {f : R d → ℝ} (hf : AnalyticAt ℝ (f ∘ c.seed) (-τ * s, r)) :
    HasDerivAt (fun u => u * f (c.seed (-τ * u, r)))
      (euler (f ∘ c.seed) (c.flip (c.path τ r s))) s := by
  rw [path, h.flip_flip, euler]
  cd [hf]
  vector

theorem Solved.pathYaw_deriv (h : c.Solved (-τ * s, r)) :
    HasDerivAt (c.pathYaw τ r) (c.yaw (c.path τ r s)) s :=
  h.path_velocity h.y

theorem Solved.pathClock_deriv (h : c.Solved (-τ * s, r)) :
    HasDerivAt (c.pathClock τ r) (c.clock (c.path τ r s)) s :=
  h.path_velocity h.time

end Tape

/-! ### At normalized parameters -/

open Two Final Symp

namespace Tape
-- Avoid shadowing `Tape.D`
variable {X : Dim}

def toLoc (b : NBScale X) (r : R X.d) : Loc X.d := (b.raw r.1, pairsPC _ r.2)

def arrow (b : NBScale X) (g : Prim X.d) (gain : ℝ) (A : Arr X.d) : Tape X.d where
  gain := gain
  ell := b.ell
  center := b.center.1
  act a := g.scale (b.raw a)
  D r := (pairsPC _).symm (A.f (toLoc b r)) - r.2
  Y r := A.yaw g (toLoc b r)
  T r := A.clock g (toLoc b r)

private theorem arrow_law {g : Prim d} (hw : g.wt = fun _ => 1 / 2)
    {a : Param} {A : Arr d} {u : Pairs d ℝ} (h : A.Reg g g (a, pairsPC _ u))
    (dj : ℝ) (v : Pairs d ℝ) :
    let x := (a, pairsPC d u)
    let w := (((dj, 0), pairsPC d v) : Loc d)
    fderiv ℝ (A.clock g) x w = a.1 * fderiv ℝ (A.yaw g) x w +
      g.scale a * (omega ((pairsPC d).symm (fderiv ℝ A.f x w))
        ((pairsPC d).symm (A.f x)) - omega v u) / 2 := by
  have e (r s : Pairs d ℝ) :
      g.beta (a, pairsPC d r) (pairsPC d s) = g.scale a * (omega s r / 2) := by
    rw [Prim.beta, smul_apply, hw, bil_half_pairsPC]; rfl
  dsimp only
  unfold Arr.clock
  fd lhs [h.analytic_yaw, h.analytic_K]
  rw [h.differential, e]
  have e' (s : PC d) :
      g.beta (A.eval (a, pairsPC d u)) s = g.scale a * (omega
        ((pairsPC d).symm s) ((pairsPC d).symm (A.f (a, pairsPC d u))) / 2) := by
    rw [← e, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [e']
  ring

variable {b : NBScale X} {g : Prim X.d} {A : Arr X.d} {r : R X.d}

private theorem analytic_loc (b : NBScale X) (r : R X.d) :
    AnalyticAt ℝ (toLoc b) r := by
  unfold toLoc NBScale.raw
  cd [(pairsPC X.d).analyticAt r.2]

theorem lifted_arrow (gain : ℝ) (hw : g.wt = fun _ => 1 / 2)
    (h : A.Reg g g (toLoc b r)) : (arrow b g gain A).Lifted r := by
  have hx := analytic_loc b r
  constructor
  · refine h.source.2.comp_of_eq (f := b.raw) ?_ rfl
    unfold NBScale.raw; cd
  · exact h.source.1
  · exact (((pairsPC _).symm.analyticAt _).comp (h.analytic_f.comp hx)).sub analyticAt_snd
  · exact h.analytic_yaw.comp hx
  · exact h.analytic_clock.comp hx
  · intro v hv
    have dl : fderiv ℝ (toLoc b) r v = ((b.ell * v.1.1, 0), pairsPC _ v.2) := by
      unfold toLoc NBScale.raw
      fd [(pairsPC X.d).hasFDerivAt (x := r.2)]
      rw [hv, smul_zero]
      rfl
    dsimp only [arrow]
    fd [hx, h.analytic_f, h.analytic_yaw, h.analytic_clock,
      (pairsPC X.d).symm.hasFDerivAt (x := A.f (toLoc b r))]
    rw [dl, add_sub_cancel, add_sub_cancel]
    exact arrow_law (a := b.raw r.1) hw h _ _

/-- Projection from full phase to the arguments used here. -/
def π (z : X.NPhase) : R X.d := (z.1.alpha, z.2)

def ambient (c : Tape X.d) (b : NBScale X) (x : ℝ × X.NPhase) :=
  b.sc x.2.1 * c.energy (x.1, π x.2)

def field (c : Tape X.d) (b : NBScale X) (x : ℝ × X.NPhase) :=
  Sharp.ham (phaseTensor b.tensor X.d (fun p => √(b.sc p * c.act p.alpha)))
    (fun z => c.ambient b (x.1, z)) x.2

variable {c : Tape X.d} {z : X.NPhase} {τ a s : ℝ}

structure Matches (c : Tape X.d) (b : NBScale X) : Prop where
  ell : c.ell = b.ell
  center : c.center = b.center.1

/-- Field of the similarity Hamiltonian at fixed time on the full phase
space. -/
theorem field_eq (h : c.Good (a, π z)) (hb : b.Good z.1) (hs : b.Pos)
    (hm : c.Matches b) (hτ : c.gain * τ = 1) :
    c.field b (a, z) =
      (c.yaw (a, π z) • z.1.yawField +
        (b.lam z.1 * c.clock (a, π z)) • b.propField z.1, c.speed (a, π z)) := by
  have ha : AnalyticAt ℝ (fun r => c.energy (a, r)) (π z) :=
    h.solved.analytic.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  refine (hb.cmp_field (Y := c.yaw (a, π z)) (T := c.clock (a, π z))
    (W := c.speed (a, π z)) (z := z.2)
    hs ha h.solved.reg h.solved.lift.pos ?_ ?_ :)
  · intro u v hv
    fd lhs [h.solved.analytic]
    · rw [← hm.ell]
      exact h.d_energy hτ u v hv
    · rfl
  · have e := h.clock_eq hτ
    rw [j, hm.center, hm.ell] at e
    exact e

def basePath (c : Tape X.d) (b : NBScale X) (τ : ℝ) (z : X.NPhase) (s : ℝ) :=
  b.advance z.1 (c.pathClock τ (π z) s) (c.pathYaw τ (π z) s)

/-- Lifted trajectory in the extended system (time included). Started
at slow time zero, it realizes at time one the full lift of the original arrow,
assuming consistency and validity of advancements. -/
def liftedPath (c : Tape X.d) (b : NBScale X) (τ : ℝ) (z : X.NPhase) (s : ℝ) : ℝ × X.NPhase :=
  let q := c.path τ (π z) s
  (q.1, c.basePath b τ z s, q.2.2)

theorem path_hasDerivAt (hn : b.AdvanceOK z.1 (c.pathClock τ (π z) s))
    (h : c.Good (-τ * s, π z)) (hm : c.Matches b) (hτ : c.gain * τ = 1) :
    HasDerivAt (c.liftedPath b τ z) (τ, c.field b (c.liftedPath b τ z s)) s := by
  let q := c.path τ (π z) s
  let p := c.basePath b τ z s
  have ep : p.alpha = q.2.1 := hn.alpha_advance _
  have e : (q.1, π (p, q.2.2)) = q := Prod.ext rfl (Prod.ext ep rfl)
  have hp : b.Good p := hn.good_advance _
  have eq : c.Good q := h.flip
  have he := field_eq (z := (p, q.2.2)) (e.symm ▸ eq) hp hn.pos hm hτ
  rw [e] at he
  have hb := hn.hasDerivAt h.solved.pathClock_deriv h.solved.pathYaw_deriv
  have dz := h.solved.path_deriv hτ
  change HasDerivAt _ (τ, c.field b (q.1, p, q.2.2)) s
  rw [he]
  exact (dz.fst.prodMk (hb.prodMk dz.snd.snd) :)

theorem lifted_zero (hb : b.Good z.1) (hs : b.Pos) :
    c.liftedPath b τ z 0 = (0, z) := by
  simp only [liftedPath, path_zero, basePath, pathYaw, pathClock, zero_mul, hb.advance_zero hs]
  rfl

theorem lifted_one {gain : ℝ} (hc : c = arrow b g gain A)
    (hn : b.AdvanceOK z.1 (c.pathClock τ (π z) 1))
    (hr : A.Reg g g (toLoc b (π z)))
    (h : c.Solved (-τ * 1, π z)) (hτ : c.gain * τ = 1) :
    LiftOK b.idx A g g (args b z) ∧
    args b (c.liftedPath b τ z 1).2 = push b.idx A g (args b z) := by
  have loc : (args b z).loc b.idx = toLoc b (π z) :=
    Prod.ext hn.good.alpha_raw rfl
  obtain ⟨hx, hy, ht⟩ := h.path_one hτ
  have dx : (π z).2 + c.D (π z) = (pairsPC _).symm (A.f (toLoc b (π z))) := by
    simp only [hc, arrow, add_sub_cancel]
  have ey : A.yaw g ((args b z).loc b.idx) = c.pathYaw τ (π z) 1 := by
    rw [loc, hy, hc]; rfl
  have et : A.clock g ((args b z).loc b.idx) = c.pathClock τ (π z) 1 := by
    rw [loc, ht, hc]; rfl
  refine ⟨⟨loc.symm ▸ hr, ?_⟩, ?_⟩
  · rw [et]; exact hn.valid
  rw [push, fullLift, ey, et, loc]
  exact Prod.ext (hn.inputs_advance _) (Prod.ext (hn.base_advance _) (hx.trans dx))

end Tape
end OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Mid
