module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Echo solver operators

See ADS qecho. Our solver is for filling the whole solid cylinder;
we work on the compactified spacetime. Lab components, FG conventions
as in `WBase`. We prescribe the boundary momentum and solve also for the
driving signal (the boundary metric perturbation), both measured in
the angular trace-free slot. We work in inversion-even symmetry, and
the signals are projectively odd.

The solver will be deterministic and carry a family of inputs to a
family of outputs, with estimates including palette preservation.
The admissible classes (palettes) can involve many parameters. An
important feature of our construction is **how few** of these
parameters are used in computing the solution. They amount to a strip
(for the various gauge choices; also used directly for a cutoff in a
collar, below).

To have a well-behaved Newton-type process, we realize specific wall
jets using `snap`. We can then work with the Einstein defects as
regular fields up to the wall (taking enough factors of the defining
function out).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab

/-- Scale of price loss budgeted for the solver, in terms of the cost
parameter k of the configuration. Also used for specifying input
smallness. -/
abbrev toll (k : ℝ) : ℝ := 10^20 * k

variable [Request] [Design] [Block]

namespace Strip

/-- In the collar: depth strictly less in valuation-size than d^(1.2)
times the null-coordinate width. Used for gauge conditions. -/
def Collar (s : Strip) (x : KV 4) : Prop :=
  High 1.2 (kZ x / s.L (x 0 - K.pi / 2))

/-- Smooth cutoff to depths up to d^(1.2) times the null-coordinate width.
It equals one in the whole collar (the strict inequality in `Collar`
ensures this) and cuts both sides, interior and through. -/
def fringe (s : Strip) (x : KV 4) : K :=
  K.smoothTransition (1 - (kZ x / s.L (x 0 - K.pi / 2) / mon 1.2)^2)

variable {k : ℝ} {s s' : Strip} {x : KV 4}

theorem Collar.fringe_eq_one (h : s.Collar x) : s.fringe x = 1 := by
  apply K.smoothTransition.one_of_small
  rw [sub_sub_cancel]
  unfold Collar at h
  simpa only [sub_self, mul_zero] using
    (h.div (ExactPrice.mon 1.2).low).pow (by decide : 0 < 2)

theorem of_fringe_ne_zero (h : s.fringe x ≠ 0) :
    Price 1.2 (kZ x / s.L (x 0 - K.pi / 2)) := by
  apply Price.of_mon
  by_contra! hh
  apply h
  apply K.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, div_pow]
  exact (one_le_div (pow_pos (mon_pos _) 2)).mpr
    (sq_le_sq.mpr ((abs_of_pos (mon_pos _)).trans_le hh.le))

theorem collar_of_kZ_zero (s : Strip) (h : kZ x = 0) : s.Collar x := by
  rw [Collar, h, zero_div]; exact High.zero

theorem OK.collar_of_high (hs : s.OK k) (hx : High (k + 1.2) (kZ x)) : s.Collar x := by
  rw [Collar, div_eq_mul_inv]
  exact (hx.mul_price (hs.floor _)).mono (by linarith only)

theorem Collar.mono (h : s.Collar x) (hs : s.OK k)
    (hl : ∀ t, Price 0 (s.L t / s'.L t)) : s'.Collar x := by
  unfold Collar at *
  simpa only [add_zero, div_mul_div_cancel₀ (hs.pos _).ne'] using
    h.mul_price (hl (x 0 - K.pi / 2))

theorem OK.fringe_depth (hs : s.OK k) (h : s.fringe x ≠ 0) :
    Price (1.2 + 3 * Jj) (kZ x) := by
  have hb (t) : Price (3 * Jj) (s.L t) :=
    (Price.mon _).of_le (hs.pos t).le (hs.bound t)
  simpa only [div_mul_cancel₀ _ (hs.pos _).ne'] using
    (of_fringe_ne_zero h).mul (hb (x 0 - K.pi / 2))

end Strip

/-- Wall point above a disk point (use near the wall). -/
def brim (x : KV 4) : KCyl := (x 0, KSph.toSph (space x))

variable [Loom]

/-- Lay down a tangential FG coefficient with cutoff near the wall. -/
def lay (s : Strip) (n : ℕ) (w : WallTen) : LabTen := fun θ x =>
  let y := Collar.yOf (space x)
  (s.fringe x * y ^ n) • FG.lay y (brim x).2.1 (w θ (brim x))

/-! ## Jet correction with a given speed

Evaluate FG operators at a stamp centered at the wall point.
In particular this detunes the time derivatives in the Schouten
term. -/

def fix2 (ν : Phase) (g : LabTen) : WallTen := fun θ x =>
  FG.fix2 (stamp ν g (θ - x.1 • ν)) x.1 x.2.1

def fix3 (ν : Phase) (g : LabTen) : WallTen := fun θ x =>
  FG.fix3 (stamp ν g (θ - x.1 • ν)) x.1 x.2.1

def dFix2 (ν : Phase) (g h : LabTen) : WallTen := fun θ x =>
  let η := θ - x.1 • ν
  FG.dFix2 (stamp ν g η) (stamp ν h η) x.1 x.2.1

def dFix3 (ν : Phase) (g h : LabTen) : WallTen := fun θ x =>
  let η := θ - x.1 • ν
  FG.dFix3 (stamp ν g η) (stamp ν h η) x.1 x.2.1

/-- Adjust the wall jets: leave orders zero and one, set order two
to the negative Schouten tensor, take out the trace of order three. -/
def snap (s : Strip) (σ : Speed) (g : LabTen) : LabTen :=
  g + lay s 2 (fix2 σ.ν g) + lay s 3 (fix3 σ.ν g)

/-- Linearization with respect to g. -/
def dsnap (s : Strip) (σ : Speed) (g h : LabTen) : LabTen :=
  h + lay s 2 (dFix2 σ.ν g h) + lay s 3 (dFix3 σ.ν g h)

/-! ## Solvers -/

/-- Solver operator data (properties specified separately). -/
class SolverOps where
  /-- Nonlinear fill with speed σ and momentum p. -/
  solve (s : Strip) (σ : Speed) (p : WallTen) : LabTen
  /-- Forced Jacobi solution at g, with linearized residual F (which
  should satisfy the compatibility condition at g) and momentum p. -/
  jac (s : Strip) (σ : Speed) (g F : LabTen) (p : WallTen) : LabTen
  /-- Linearized wall drive-to-response map at empty space with zero
  detuning. Returns momentum of **increment** (full period) in an
  affine-in-time driven solution. -/
  deltaW (s : Strip) (Λ : WallTen) : WallTen

export SolverOps (solve jac deltaW)

/-! ## Elementary properties of the jet correction -/

section

variable {s : Strip} {x : KV 4}

theorem lay_out (hx : s.fringe x = 0) (n w θ) : lay s n w θ x = 0 := by
  rw [lay, hx, zero_mul, zero_smul]

theorem snap_out (hx : s.fringe x = 0) (σ g θ) : snap s σ g θ x = g θ x := by
  simp only [snap, Pi.add_apply, lay_out hx, add_zero]

theorem dsnap_out (hx : s.fringe x = 0) (σ g h θ) : dsnap s σ g h θ x = h θ x := by
  simp only [dsnap, Pi.add_apply, lay_out hx, add_zero]

theorem lay_zero (s n) : lay s n 0 = 0 := by
  have hz : Collar.block (0 : K) 0 0 0 = 0 := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Collar.block_zero, Collar.block_succ, Collar.put_zero, Collar.put_succ] <;> rfl
  funext θ x
  rw [lay, Pi.zero_apply, Pi.zero_apply, FG.lay, hz]
  simp only [FG.unpack, Matrix.mul_zero, Matrix.zero_mul, smul_zero, Pi.zero_apply]

theorem snap_clean (s) (σ : Speed) {g : LabTen}
    (hg : Clean σ.ν g) : snap s σ g = g := by
  have h2 : fix2 σ.ν g = 0 := by
    funext θ x
    exact sub_eq_zero.mpr (hg (θ - x.1 • σ.ν) x.1 x.2).two.symm
  have h3 : fix3 σ.ν g = 0 := by
    funext θ x
    have h := (hg (θ - x.1 • σ.ν) x.1 x.2).tf
    unfold FG.CubicTF at h
    simp only [fix3, FG.fix3, h, neg_zero, zero_div, zero_smul, Pi.zero_apply]
  rw [snap, h2, h3, lay_zero, lay_zero, add_zero, add_zero]

theorem dsnap_clean (s) (σ : Speed) {g h : LabTen}
    (hg : Clean σ.ν g)
    (hh : CleanVar σ.ν g h) :
    dsnap s σ g h = h := by
  have h2 : dFix2 σ.ν g h = 0 := by
    funext θ x
    exact sub_eq_zero.mpr (hh (θ - x.1 • σ.ν) x.1 x.2).two.symm
  have h3 : dFix3 σ.ν g h = 0 := by
    funext θ x
    have hx := (hg (θ - x.1 • σ.ν) x.1 x.2).tf
    unfold FG.CubicTF at hx
    simp only [dFix3, FG.dFix3, (hh (θ - x.1 • σ.ν) x.1 x.2).tf, hx, neg_zero, zero_div,
      zero_smul, add_zero, Pi.zero_apply]
  rw [dsnap, h2, h3, lay_zero, lay_zero, add_zero, add_zero]

end

/-! ## On the closed cylinder -/

variable {A : Type}

/-- Equality on the closed cylinder. -/
def SameT (f g : TField A) : Prop := ∀ θ x, x ∈ kTube → f θ x = g θ x

/-- Price bound on the closed cylinder. -/
def PriceT [Prices A] (w : ℝ) (f : TField A) : Prop :=
  ∀ θ x, x ∈ kTube → Price w (f θ x)

namespace SameT

variable {f g h k : TField A}

theorem eqOn (H : SameT f g) (θ) : Set.EqOn (f θ) (g θ) kTube :=
  fun x hx => H θ x hx

theorem refl (f : TField A) : SameT f f := fun _ _ _ => rfl

theorem of_eq (H : f = g) : SameT f g := H ▸ refl _

theorem symm (H : SameT f g) : SameT g f := fun θ x hx => (H θ x hx).symm

theorem trans (H : SameT f g) (J : SameT g h) : SameT f h :=
  fun θ x hx => (H θ x hx).trans (J θ x hx)

theorem add [Add A] (H : SameT f g) (J : SameT h k) : SameT (f + h) (g + k) :=
  fun θ x hx => congrArg₂ (· + ·) (H θ x hx) (J θ x hx)

theorem neg [Neg A] (H : SameT f g) : SameT (-f) (-g) :=
  fun θ x hx => congrArg Neg.neg (H θ x hx)

theorem sub [Sub A] (H : SameT f g) (J : SameT h k) : SameT (f - h) (g - k) :=
  fun θ x hx => congrArg₂ (· - ·) (H θ x hx) (J θ x hx)

theorem smul [SMul K A] (H : SameT f g) (a : K) : SameT (a • f) (a • g) :=
  fun θ x hx => congrArg (a • ·) (H θ x hx)

end SameT

namespace PriceT

variable [Prices A] {w w' : ℝ} {f g h : TField A}

theorem mono (H : PriceT w f) (hw : w' ≤ w) : PriceT w' f :=
  fun θ x hx => (H θ x hx).mono hw

theorem congr (H : PriceT w f) (e : SameT f g) : PriceT w g :=
  fun θ x hx => e θ x hx ▸ H θ x hx

theorem smul [SMul K A] [PriceSMul K A] {a : K}
    (H : PriceT w' f) (ha : Price w a) : PriceT (w + w') (a • f) :=
  fun θ x hx => ha.smul (H θ x hx)

variable [AddCommGroup A] [PriceGroup A]

theorem zero : PriceT w (0 : TField A) := fun _ _ _ => Price.zero

theorem add (H : PriceT w f) (J : PriceT w g) : PriceT w (f + g) :=
  fun θ x hx => (H θ x hx).add (J θ x hx)

theorem neg (H : PriceT w f) : PriceT w (-f) := fun θ x hx => (H θ x hx).neg

theorem sub (H : PriceT w f) (J : PriceT w g) : PriceT w (f - g) :=
  fun θ x hx => (H θ x hx).sub (J θ x hx)

theorem sub_symm (H : PriceT w (f - g)) : PriceT w (g - f) := by
  simpa only [neg_sub] using H.neg

theorem sub_trans (H : PriceT w (f - g)) (J : PriceT w (g - h)) : PriceT w (f - h) := by
  simpa only [sub_add_sub_cancel] using H.add J

theorem same_zero (H : ∀ w, PriceT w f) : SameT f 0 :=
  fun θ x hx => zero_of_price (fun w => H w θ x hx)

theorem same (H : ∀ w, PriceT w (f - g)) : SameT f g :=
  fun θ x hx => sub_eq_zero.mp (same_zero H θ x hx)

end PriceT

/-! ## Solver setting

First the conditions on fields at a given strip (or even independently
of the strip as for sources, Einstein equation, FG cleaning, etc.).
Here `ReadyG` and `ReadyH` do **not** include the higher FG jet conditions.
Then we add price and palette hypotheses.
-/

/-- Fit and gauge conditions on an input/output metric. -/
structure ReadyG (s : Strip) (σ : Speed) (g : LabTen) : Prop extends FitG σ 0 g where
  radialCollar (θ x) (hx : x ∈ kTube) (hc : s.Collar x) : FG.Radial (g θ) x

/-- Linearized fit and gauge conditions. -/
structure ReadyH (s : Strip) (σ : Speed) (h : LabTen) : Prop extends FitH σ 0 h where
  radialCollar (θ x) (hx : x ∈ kTube) (hc : s.Collar x) : FG.RadialVar (h θ) x

/-- Source symmetry conditions. Compatibility for sources will be a separate condition
(`divB` vanishing where appropriate). -/
structure ReadyF (f : LabTen) : Prop where
  symm (θ x) : x ∈ kTube → (f θ x).IsSymm
  deck : DeckT f kTube
  invt : InvtT f kTube

/-- Detuned equation (for a ready metric). -/
structure Vac (σ : Speed) (g : LabTen) : Prop where
  clean : Clean σ.ν g
  res : SameT (Lab.res σ.ν g) 0

/-- Jacobi field condition (given also the ready-variation condition). -/
structure Jacobi (σ : Speed) (g h : LabTen) : Prop where
  clean : CleanVar σ.ν g h
  linRes : SameT (Lab.linRes σ.ν g h) 0

/-- A convenient working threshold for the main solver. -/
abbrev reserve (k : ℝ) : ℝ := 100 * toll k

/-! ### Single plan -/

namespace Plan

section

variable (P : Plan) (k : ℝ)

/-- Settings for a run of the solver, including the speed. -/
structure Run (σ : Speed) : Prop where
  valid : P.Valid k
  speed : Price (reserve k) σ

/-- Metric hypothesis. Note the palette and price for the **difference**
from background. -/
structure Metric (σ : Speed) (w : ℝ) (g : LabTen) : Prop where
  ready : ReadyG P.s σ g
  bulk : P.Bulk k (g - bgT σ)
  price : PriceT w (g - bgT σ)

/-- Variation hypothesis. -/
structure Variation (σ : Speed) (w : ℝ) (h : LabTen) : Prop where
  ready : ReadyH P.s σ h
  bulk : P.Bulk k h
  price : PriceT w h

/-- Source hypothesis. -/
structure Source (w : ℝ) (f : LabTen) : Prop where
  ready : ReadyF f
  bulk : P.Bulk k f
  price : PriceT w f

/-- Drive or momentum hypothesis. -/
structure Signal (w : ℝ) (p : WallTen) : Prop where
  signal : SignalW p
  face : P.Face k p
  price (θ x) : Price w (p θ x)

end

variable {P : Plan} {k : ℝ} {σ : Speed} {w w' : ℝ}

theorem Metric.mono {g : LabTen} (h : P.Metric k σ w g) (hw : w' ≤ w) :
    P.Metric k σ w' g :=
  { h with price := h.price.mono hw }

theorem Variation.mono {g : LabTen} (h : P.Variation k σ w g) (hw : w' ≤ w) :
    P.Variation k σ w' g :=
  { h with price := h.price.mono hw }

theorem Source.mono {f : LabTen} (h : P.Source k w f) (hw : w' ≤ w) :
    P.Source k w' f :=
  { h with price := h.price.mono hw }

theorem Signal.mono {p : WallTen} (h : P.Signal k w p) (hw : w' ≤ w) :
    P.Signal k w' p :=
  { h with price := fun θ x => (h.price θ x).mono hw }

end Plan

/-! ### Families -/

namespace Family

section

variable {X : Type}

/-- Background family. -/
def bg (σ : X → Speed) : X → LabTen := fun x => bgT (σ x)

variable (F : Family X)

/-- Strip family. -/
def strip (x : X) : Strip := (F.plan x).s

/-- Jet adjustment for families. -/
def snap (σ : X → Speed) (g : X → LabTen) : X → LabTen :=
  fun x => Echo.snap (F.strip x) (σ x) (g x)

/-- Linearized jet adjustment for families. -/
def dsnap (σ : X → Speed) (g h : X → LabTen) : X → LabTen :=
  fun x => Echo.dsnap (F.strip x) (σ x) (g x) (h x)

variable [SolverOps]

/-- Metric fill for families. -/
def solve (σ : X → Speed) (p : X → WallTen) : X → LabTen :=
  fun x => SolverOps.solve (F.strip x) (σ x) (p x)

/-- Forced Jacobi fill for families. -/
def jac (σ : X → Speed) (g f : X → LabTen) (p : X → WallTen) : X → LabTen :=
  fun x => SolverOps.jac (F.strip x) (σ x) (g x) (f x) (p x)

/-- Linear drive-to-response map for families. -/
def deltaW (Λ : X → WallTen) : X → WallTen :=
  fun x => SolverOps.deltaW (F.strip x) (Λ x)

end

section

variable {X R : Type} [Reps X R] (F : Family X)

structure Run (σ : X → Speed) : Prop where
  valid : F.Valid
  speed : F.Item (reserve F.k) σ

structure Metric (σ : X → Speed) (w : ℝ) (g : X → LabTen) : Prop where
  ready (x) : x ∈ F.dom → ReadyG (F.strip x) (σ x) (g x)
  bulk : F.Bulk w (g - bg σ)

structure Variation (σ : X → Speed) (w : ℝ) (h : X → LabTen) : Prop where
  ready (x) : x ∈ F.dom → ReadyH (F.strip x) (σ x) (h x)
  bulk : F.Bulk w h

structure Source (w : ℝ) (f : X → LabTen) : Prop where
  ready (x) : x ∈ F.dom → ReadyF (f x)
  bulk : F.Bulk w f

structure Signal (w : ℝ) (p : X → WallTen) : Prop where
  signal (x) : x ∈ F.dom → SignalW (p x)
  face : F.Face w p

end

section

variable {X R : Type} [Reps X R] {F : Family X} {σ : X → Speed} {w w' : ℝ}
variable {g f : X → LabTen} {p : X → WallTen}

theorem Metric.mono (h : F.Metric σ w g) (hw : w' ≤ w) : F.Metric σ w' g :=
  ⟨h.ready, h.bulk.mono hw⟩

theorem Variation.mono (h : F.Variation σ w g) (hw : w' ≤ w) : F.Variation σ w' g :=
  ⟨h.ready, h.bulk.mono hw⟩

theorem Source.mono (h : F.Source w f) (hw : w' ≤ w) : F.Source w' f :=
  ⟨h.ready, h.bulk.mono hw⟩

theorem Signal.mono (h : F.Signal w p) (hw : w' ≤ w) : F.Signal w' p :=
  ⟨h.signal, h.face.mono hw⟩

theorem Run.eval (h : F.Run σ) (x) (hx : x ∈ F.dom) : (F.plan x).Run F.k (σ x) :=
  ⟨h.valid.plan x hx, h.speed.price x hx⟩

theorem Metric.eval (h : F.Metric σ w g) (x) (hx : x ∈ F.dom) :
    (F.plan x).Metric F.k (σ x) w (g x) :=
  ⟨h.ready x hx, h.bulk.bulk x hx, h.bulk.price x hx⟩

theorem Variation.eval (h : F.Variation σ w g) (x) (hx : x ∈ F.dom) :
    (F.plan x).Variation F.k (σ x) w (g x) :=
  ⟨h.ready x hx, h.bulk.bulk x hx, h.bulk.price x hx⟩

theorem Source.eval (h : F.Source w f) (x) (hx : x ∈ F.dom) :
    (F.plan x).Source F.k w (f x) :=
  ⟨h.ready x hx, h.bulk.bulk x hx, h.bulk.price x hx⟩

theorem Signal.eval (h : F.Signal w p) (x) (hx : x ∈ F.dom) :
    (F.plan x).Signal F.k w (p x) :=
  ⟨h.signal x hx, h.face.face x hx, h.face.price x hx⟩

end

end Family

namespace Plan

variable {P : Plan} {k w : ℝ} {σ : Speed} {g f : LabTen} {p : WallTen}

theorem Run.single (h : P.Run k σ) : (Family.singleton P k).Run (fun _ => σ) :=
  ⟨Family.valid_singleton.mpr h.valid, Family.item_singleton.mpr h.speed⟩

theorem Metric.single (h : P.Metric k σ w g) :
    (Family.singleton P k).Metric (fun _ => σ) w (fun _ => g) :=
  ⟨fun _ _ => h.ready, (Family.bulk_singleton (f := g - bgT σ)).mpr ⟨h.bulk, h.price⟩⟩

theorem Variation.single (h : P.Variation k σ w g) :
    (Family.singleton P k).Variation (fun _ => σ) w (fun _ => g) :=
  ⟨fun _ _ => h.ready, Family.bulk_singleton.mpr ⟨h.bulk, h.price⟩⟩

theorem Source.single (h : P.Source k w f) :
    (Family.singleton P k).Source w (fun _ => f) :=
  ⟨fun _ _ => h.ready, Family.bulk_singleton.mpr ⟨h.bulk, h.price⟩⟩

theorem Signal.single (h : P.Signal k w p) :
    (Family.singleton P k).Signal w (fun _ => p) :=
  ⟨fun _ _ => h.signal, Family.face_singleton.mpr ⟨h.face, h.price⟩⟩

end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
