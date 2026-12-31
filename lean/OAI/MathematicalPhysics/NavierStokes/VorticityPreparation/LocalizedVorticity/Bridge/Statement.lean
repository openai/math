module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Solver
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Bridge.ReadingAfterChangeOfCellSize
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Shadow


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric

namespace VorticityPreparation.LocalizedVorticity.Bridge

open scoped FastNormed FastVector
open SDK
variable {I J : Type}

section
open Book

theorem unshift (z : R3) (x : I → R3) : (fun i => z + (x i - z)) = x :=
  funext fun _ => add_sub_cancel ..

abbrev entry (N : ℝ) := N ^ (0.35 : ℝ)
abbrev awardRadius (c : Caps) := c.N ^ (0.15 : ℝ)

/-- Placement parameters for the voucher.

`p`: reference point of recipient. `W`: half-width (recipient pads),
`T`: donor-recipient distance, `τ`: spent visibility for activation.
Resolutions `Ei` (ingress, donation) then `Em` (on return). Ratio `n`. -/
structure Slip (I J : Type) where
  Em : ℝ
  Ei : ℝ
  n : ℝ
  τ : ℝ
  T : ℝ
  W : ℝ
  p : R3
  cargo : I → R3
  spent : J → R3
  dest : I → R3

namespace Slip
variable (s : Slip I J) (c : Caps)

def donor := s.p - s.T • unitVec 0
def q := s.p + (s.T / 8) • unitVec 1
def corner := s.p + WithLp.toLp 2 (fun _ => -2 * s.W)

/-- Every site in the assignment cube, at pitch of the Ei cell. -/
structure Pad where
  val : Site
  fits (i) : |(val i : ℝ)| ≤ s.W / (c.cell s.Ei).pitch

theorem val_injective : Function.Injective (Pad.val (s := s) (c := c)) := by
  rintro ⟨x, _⟩ ⟨y, _⟩ h
  obtain rfl : x = y := h
  rfl

instance : Fintype (s.Pad c) := by
  let b := ⌊s.W / (c.cell s.Ei).pitch⌋
  let f (z : s.Pad c) (i : Axis) : Icc (-b) b :=
    ⟨z.val i, abs_le.mp (Int.le_floor.mpr (by exact_mod_cast z.fits i))⟩
  classical
  exact Fintype.ofInjective f fun _ _ h =>
    s.val_injective c (funext fun i => congrArg Subtype.val (congrFun h i))

def mid (z : s.Pad c) := s.p + base (c.cell s.Ei) z.val

def spentRate := (s.n ^ 2)⁻¹ * (c.cell s.Em).unit

abbrev capSpent := s.Ei ^ (1e-12 : ℝ)

variable {s c}

theorem mid_sep {v w : s.Pad c} (hne : v ≠ w) :
    (c.cell s.Ei).pitch ≤ dist (s.mid c v) (s.mid c w) := by
  obtain ⟨i, hi⟩ : ∃ i, v.val i ≠ w.val i :=
    Function.ne_iff.mp ((s.val_injective c).ne hne)
  rw [mid, mid, dist_add_left, dist_eq_norm]
  refine le_trans ?_ (PiLp.norm_apply_le _ i)
  simp only [WithLp.ofLp_sub, Pi.sub_apply, base_apply, Real.norm_eq_abs, ← mul_sub, abs_mul]
  have h : 1 ≤ |(v.val i : ℝ) - w.val i| := by
    exact_mod_cast (show 1 ≤ |v.val i - w.val i| from abs_pos.mpr (sub_ne_zero.mpr hi))
  exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h)

theorem mid_dist (hp : 0 < (c.cell s.Ei).pitch) (z : s.Pad c) :
    dist (s.mid c z) s.p ≤ 2 * s.W := by
  rw [mid, dist_eq_norm, add_sub_cancel_left]
  have h (i) : ‖(base (c.cell s.Ei) z.val) i‖ ≤ s.W := by
    rw [base_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
    exact (le_div_iff₀' hp).mp (z.fits i)
  have hw : 0 ≤ s.W := (norm_nonneg _).trans (h 0)
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
  gcongr
  norm_num

end Slip

/-!
## Licenses for bridges

Placement conditions sufficient for solver availability at given seats.
-/

variable [Fintype I] [Fintype J]

def Centered (c : Caps) (l : Reel) (E : ℝ) (x : I → R3) (A : Set R3) (z : R3) (R : ℝ) : Prop :=
  l.Fits c z R ∧ closedBall z (l.seat R) ⊆ A ∧
    Bank (c.cell E) R (fun i => x i - z)

/-- Enough room for one gridded bank, locally around its own origin. -/
def Station (c : Caps) (l : Reel) (E : ℝ) (x : I → R3) (A : Set R3) : Prop :=
  ∃ z R, Centered c l E x A z R

structure CanJump (c : Caps) (l : Reel) (Em Eo Nm n : ℝ)
    (x : I → R3) (A : Set R3) : Prop where
  old : c.Allows Em
  new : c.Allows Eo
  scale : Eo = Em * n ^ 2
  Nm_low : 1 ≤ Nm
  n_low : 1 ≤ n
  N_high : c.N ≤ n ^ (0.000001 : ℝ)
  Nm_high : Nm ≤ n ^ (0.000001 : ℝ)
  n_high : n ≤ Eo ^ (0.000001 : ℝ)
  station : Station c l Eo x A

structure CanGrow (c : Caps) (l : Reel) (Eo Et : ℝ)
    (x : I → R3) (A : Set R3) : Prop where
  old : c.Allows Eo
  new : c.Allows Et
  scale : ∃ d : ℕ, Et = Eo * 2 ^ d
  station : Station c l Et x A

structure CanAward (c : Caps) (l : Reel) (s : Slip I J) (A B : Set R3) : Prop where
  old : c.Allows s.Ei
  new : c.Allows s.Em
  scale : s.Ei = s.Em * s.n
  dyadic : ∃ d : ℕ, s.n = 2 ^ d
  small : s.n ≤ s.Em ^ (1e-20 : ℝ)
  token : c.high⁻¹ ≤ s.τ ∧ s.τ ≤ 1
  refine_i : ∃ k, (c.cell s.Ei).Refinement k
  refine_m : ∃ k, (c.cell s.Em).Refinement k
  pitch : ∃ k : ℕ, (c.cell s.Ei).pitch = (c.cell s.Ei).h * c.N * 2 ^ k
  width : 10 ^ 6 ≤ s.W
  length : s.W * l.m ^ 1000 ≤ s.T
  aspect : s.T ≤ s.W * c.N ^ (0.01 : ℝ)
  room : ‖s.p‖ + s.T * l.m ^ 100 < c.outer
  seatA : closedBall s.p (s.T * l.m ^ 100) ⊆ A
  seatB : closedBall s.p (s.W * l.m ^ 100) ⊆ B
  width_grid : ∃ k : ℕ, s.W = (c.cell s.Em).pitch * 2 ^ k
  cargo_inj : Function.Injective s.cargo
  cargo_dist (i) : dist (s.cargo i) s.donor ≤ 0.001 * s.W
  cargo_grid (i) : ∃ b, s.cargo i = s.donor + base (c.cell s.Ei) b
  dest (i) : s.cargo i - s.donor = s.dest i - s.p
  regions : ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ c.M ^ (1e-12 : ℝ) ∧
    ∃ b : I → Site, (∀ i, s.dest i = s.corner + base (c.cell s.Em) (b i)) ∧
      Regions n (range fun i => ⟨0, b i⟩)
  spent : ∃ z R, 1 ≤ R ∧ l.seat R ≤ s.W ∧ dist z s.donor ≤ s.W ∧
    Bank (c.cell s.Ei) R (fun j => s.spent j - z) ∧
    (∀ i, l.seat R + 100 ≤ dist (s.cargo i) z)

end

/-!
## Solvers for the change of resolution

A dark bridge accepts raw packets, reading a scalar on each wire.
Fees the respective cut fees. Usual shadow guarantee.
* `Grows` bridges from one size to another; on a canonical input,
  each survey is near 1.
* `Passes` makes a longer jump, aiming at a dipole readout on each
  input (in the old cell length).
-/

abbrev Survey (I : Type) := I → VF → ℂ

structure Linear (r : ℝ) {I : Type} (w : Survey I) : Prop where
  smul (i) (z : ℂ) {f} : IsPacket r f → w i (z • f) = z * w i f
  add (i) {f g} : IsPacket r f → IsPacket r g → w i (f + g) = w i f + w i g

structure Tested (r : ℝ) (m : Mode) {I : Type} (w : ℂ → Survey I) : Prop where
  test {f A} : TestVF m f →
    (∀ z ∈ disk, IsPacket r (f z)) → (∀ z ∈ disk, SupLe (f z) A) →
    ∀ i, Test m (fun z => w z i (f z))

structure Solver (I : Type) extends Book.Tip I where
  survey : Env → Survey I

instance : Inhabited (Solver I) := ⟨⟨⟨⟨0, 0, 0⟩, 0⟩, 0⟩⟩

abbrev price (c : Caps) := c.u 1800
abbrev cost (c : Caps) := c.u 70000
abbrev cap (c : Caps) := c.u 150

/-- From E₁ to E₂, ambient charged at E (the larger).
    Shadow price p, gain g. The tip itself gets its pricing at E₂. -/
structure Solves (c : Caps) (E₁ E₂ E r p g : ℝ) (x : I → R3)
    (D : Solver I) : Prop extends Book.Polished c E₂ D.toTip where
  linear {e} : c.Mild E D.score.I e → Linear r (D.survey e)
  test_survey {m e} : TestEnv m D.score.I e →
    (∀ z ∈ disk, c.Mild E D.score.I (e z)) →
    Tested r m (fun z => D.survey (e z))
  shadow {e f} : c.Mild E D.score.I e → (∀ i, IsPacket r (f i)) →
    (∀ i, SupLe (f i) (cap c)) →
    Shadow c D.score ((c.cell E₁).board x (c.fee E₁) r) (c.cut E₂ x) e
      f (Book.encode (D.profile e) (fun i => D.survey e i (f i)))
      0 p g

/-- Bridge ordinary→spectator. -/
structure Grows (c : Caps) (Eo Et : ℝ) (x : I → R3) (D : Solver I)
    : Prop extends Solves c Eo Et Et (c.cell Eo).regRad (price c) (cost c) x D where
  near {e f} : c.Mild Et D.score.I e → c.Canon Eo f →
    ∀ i, ‖D.survey e i f - 1‖ ≤ c.N⁻¹

/-- Jump minus→ordinary. -/
structure Passes (c : Caps) (Em Eo Nm n : ℝ) (x : I → R3) (D : Solver I)
    : Prop extends Solves c Em Eo Eo (entry Nm) (price c) (cost c) x D where
  bound {e f A} : c.Mild Eo D.score.I e → IsPacket (entry Nm) f → SupLe f A →
    ∀ i, ‖D.survey e i f‖ ≤ n ^ (0.001 : ℝ) * A
  near {e f A} : c.Mild Eo D.score.I e → IsPacket (entry Nm) f → SupLe f A →
    ∀ i, ‖D.survey e i f - response (dipole f)‖ ≤ c.N⁻¹ * (A + ‖dipole f‖)

  /-- Profile depends only on recent weather (last reset). -/
  recent {e e'} : Env.Agrees (Ico 0.13425 0.135) e e' → D.profile e = D.profile e'

/-!
## Donation claim

Through the first voucher score (including donation), the exact
run at inlet cargo has the recovery property to an assignment
packet anchor. Also the ink protection: passenger probes small on
a ball initially remain small on a protected ball, and moderately
small on a larger ball off the eclipses (small balls around
assignment slots, including vacant ones).
-/

namespace Slip
variable (s : Slip I J) (c : Caps)

def spentBoard := (c.cell s.Ei).board s.spent (s.τ * s.spentRate c) (entry c.N)
def cargoBoard := (c.cell s.Ei).board s.cargo ((s.n ^ 2)⁻¹ * c.fee s.Em) (entry c.N)
def start := (s.spentBoard c).sum (s.cargoBoard c)
def award := (c.cell s.Ei).board (s.mid c) (c.fee s.Ei) (awardRadius c)
def finish := c.cut s.Em s.dest

def Stocked (g : J → VF) :=
  ∀ j, IsPacket (entry c.N) (g j) ∧ SupLe (g j) s.capSpent

def eclipse := (c.cell s.Ei).h * c.N ^ (0.10 : ℝ)

end Slip

def Clear (c : Caps) (A : Board I) := A.OK c ∧ A.Apart

structure Afield (c : Caps) (s : Slip I J) : Prop where
  spent : Clear c (s.spentBoard c)
  cargo : Clear c (s.cargoBoard c)
  award : Clear c (s.award c)

structure Claim (c : Caps) (s : Slip I J) (S : MotionSchedule) (e : Env)
    (x : J ⊕ I → VF) (y : s.Pad c → VF) (w : ℝ → VF) : Prop
    extends Recovered c S (s.award c) e ((s.start c).weight c x) y w
      (c.u 100000) (c.Q ^ (-0.88 : ℝ)) where
  protect {f : VF} {σ} :
    WellField c.L f → SupLe f 1 → (c.j 5000)⁻¹ ≤ σ →
    (∀ z ∈ closedBall s.p (0.48 * s.T), ‖f z‖ ≤ σ) →
    let out := probe c.toRoom S e ((s.start c).weight c x) f S.b
    (∀ z ∈ closedBall s.q (0.010 * s.T), ‖out z‖ ≤ 2 * σ) ∧
    (∀ z ∈ closedBall s.p (0.19 * s.T),
      (∀ i, s.eclipse c ≤ dist z (s.mid c i)) → ‖out z‖ ≤ c.u 80000 * σ)

/-!
## Bridges and voucher

* `Voucher`: first passage of minus memory. Spent packets are
  glowing: mark them with knob β. Cargo stays dark, yielding a
  scalar read on each of its lanes. `Awards`: analytic,
  activation properties and layout clearance. Activation requires
  the proxy marked at τ (zero on the rear part is *not*
  needed). This yields a recovery certificate for the front part,
  even if solver weather was clipped. For the rear part we get the
  usual shadow.
* `Routes`: growth and jump resolution change.
* `Licensed`: availability of solvers at given placements.
-/

/-- Program: A covers everything through assignment (where the claim is made),
B from there to the returned cut on `dest`. -/
structure Voucher (I J : Type) where
  scoreA : MotionSchedule
  scoreB : MotionSchedule
  profile : Env → I → VF
  survey : Env → (ℝ → VF) → Survey I
  emission : Env → (J → VF) → ℂ → (ℝ → VF)

instance : Inhabited (Voucher I J) :=
  ⟨⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0, 0⟩⟩

def Voucher.score (D : Voucher I J) := D.scoreA.seq D.scoreB

structure Awards (c : Caps) (s : Slip I J) (D : Voucher I J) : Prop where
  afield : Afield c s
  polished : Book.Polished c s.Em ⟨D.score, D.profile⟩
  linear {e q} : c.Mild s.Ei D.score.I e → c.Proxy D.score.I q →
    Linear (entry c.N) (D.survey e q)
  test_survey {m e q} : TestEnv m D.score.I e → TestTape m D.score.I q →
    (∀ z ∈ disk, c.Mild s.Ei D.score.I (e z)) →
    (∀ z ∈ disk, c.Proxy D.score.I (q z)) →
    Tested (entry c.N) m (fun z => D.survey (e z) (q z))
  bound {e q f A} : c.Mild s.Ei D.score.I e → c.Proxy D.score.I q →
    IsPacket (entry c.N) f → SupLe f A →
    ∀ i, ‖D.survey e q i f‖ ≤ c.N ^ (0.001 : ℝ) * A
  near {e q f} : c.Mild s.Ei D.score.I e → c.Proxy D.score.I q →
    IsPacket (entry c.N) f →
    ∀ i, ‖D.survey e q i f - readChi f‖ ≤ c.N ^ (-0.1 : ℝ) * bcNorm 2 f
  emission {e g} {β : ℂ} : c.Mild s.Ei D.score.I e → s.Stocked c g → ‖β‖ ≤ 1 →
    Radiant c s.Ei D.score e (D.emission e g β) ∧
    Radiant c s.Ei D.scoreA e (D.emission e g β) ∧
    D.emission e g β D.scoreA.a =
      (s.spentBoard c).load c (fun _ => β / s.τ) g ∧
    EqOn (D.emission e g β) 0 D.scoreB.I ∧
    (β = 0 → D.emission e g β = 0)
  pace {e g} {β : ℂ} {k B} : c.Mild s.Ei D.score.I e → s.Stocked c g → ‖β‖ ≤ 1 →
    k ≤ c.depth → B ∈ Icc 1 c.high → Pace D.score.I k B e.w → (∀ j, Jets k B (g j)) →
    Pace D.score.I k ((c.tax k) ^ 100 * B) (D.emission e g β)
  test_emission {m e} {g : ℂ → J → VF} {β : ℂ → ℂ} :
    TestEnv m D.score.I e → (∀ j, TestVF m (fun z => g z j)) → Test m β →
    (∀ z ∈ disk, c.Mild s.Ei D.score.I (e z)) →
    (∀ z ∈ disk, s.Stocked c (g z)) →
    (∀ z ∈ disk, ‖β z‖ ≤ 1) →
    TestTape m univ (fun z => D.emission (e z) (g z) (β z))
  activate {e g q f} : c.Mild s.Ei D.score.I e → s.Stocked c g → c.Proxy D.score.I q →
    EqOn q (c.proxyOf (D.emission e g s.τ)) D.scoreA.J →
    (∀ i, IsPacket (entry c.N) (f i)) → (∀ i, SupLe (f i) (c.u 100)) →
    let x := Sum.elim g f
    ∃ y, (s.award c).Has y ∧
      (∀ {e'}, c.Calm D.scoreA.I e' → e.Agrees D.scoreA.J e' →
        Claim c s D.scoreA e' x y (D.emission e g s.τ)) ∧
      Shadow c D.scoreB ((s.award c).grow 4) (s.finish c) e y
        (Book.encode (D.profile e) (fun i => D.survey e q i (f i)))
        0 (price c) (cost c)

structure Routes (c : Caps) (l : Reel) : Prop where
  grow {I : Type} [Fintype I] {Eo Et} {x : I → R3} {A} :
    CanGrow c l Eo Et x A →
    ∃ D, Grows c Eo Et x D ∧ Book.Paid c A 0.159 0.162 D.score
  jump {I : Type} [Fintype I] {Em Eo Nm n} {x : I → R3} {A} :
    CanJump c l Em Eo Nm n x A →
    ∃ D, Passes c Em Eo Nm n x D ∧ Book.Paid c A 0.130 0.135 D.score

structure Licensed (c : Caps) (l : Reel) : Prop extends Routes c l where
  voucher {I J : Type} [Fintype I] [Fintype J] {s : Slip I J} {A B} :
    CanAward c l s A B →
    ∃ D, Awards c s D ∧
      Book.Paid c A 0.020 0.027 D.scoreA ∧
      Book.Paid c B 0.027 0.030 D.scoreB

class API : Prop where
  licensed : ForReels Licensed

end VorticityPreparation.LocalizedVorticity.Bridge

end

end OAI.MathematicalPhysics.NavierStokes
