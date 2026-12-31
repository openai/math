module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.DonationStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Wake.Rule
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Large
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Realize
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Wheel
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Traversal
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.LimitingProfile
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Winches
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cord

/-!
# Setting up a donation and moving its cargo

Realizing the leg contracts for one leg of motion or wash. Also
providing the scales / resources for a whole donation.

## Renting a bay

The geometry and chamber scales used in the donation. Except for the
deck and SDK placement itself, we work in centered coordinates here
(recipient at 0).

* T is the distance from donor to recipient.
* W (considerably smaller) holds the packed cargo and is also the
  length scale for confining possible survivor cores in the wake.
* d bits from the wash lattice pitch to the coarse cargo pitch.
* l is the reel, with r the rig rented at the recipient at radius T.
  Thus every activation (long crossing, marking or wash) can be
  played to that same pay schedule.
-/

open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity.Donation
open scoped FastNormed FastVector

open Lens

structure DonationParameters where
  c : Caps
  E : ℝ
  z : R3
  T : ℝ
  W : ℝ
  d : ℕ
  l : Reel

namespace DonationParameters

variable (b : DonationParameters)

abbrev N := b.c.N
abbrev p := b.c.cell b.E
abbrev h := b.p.h
abbrev r := b.l.rig b.c b.z b.T

/-- Wash mesh (physical). -/
abbrev mesh := b.h * b.N

abbrev L := b.T / b.h
abbrev B := b.W / b.h

abbrev stage : Stage :=
  ⟨b.E, b.z, closedBall b.z (b.l.seat b.T)⟩

open scoped Finance

abbrev cost (N : ℝ) := N ^ (1e20 : ℝ)

/-- Queries to the tiny-play geometry (scope disk, not full rig aperture).
We need only the tiny map itself on a third-period ball; on the
moving paths the realized yaw is exact there. -/
def Plays (p : Cell) (r : Rig) : Prop :=
  ∀ {pitch R n f}, pitch ∈ Icc (p.h / cost p.N) (p.h * cost p.N) →
    R ≤ r.scope → n ≤ 10 ^ 6 → Tiny p.h pitch R (cost p.N) n f 0 →
    ∀ {u v}, (cost p.N)⁻¹ ≤ v - u →
      ∃ G, r.Play p .shear (closedBall 0 r.scope) u v G ∧
        EqOn (G v) f (closedBall 0 (p.L / 3))

open Analysis.AsymptoticField in
theorem plays : ForPockets (fun p r _ => Plays p r) := by
  refine ⟨1e21, by norm_num, ?_⟩
  intro _ p r R a g s b h hg
  filter_upwards [RigScale.realize h.toRigScale, h.base, h.toRigScale.numbers]
    with i play bound num
  intro pitch X n f hw hX hn hf u v hd
  have cle : cost (p i).N ≤ scalePower g i := by
    have le := scalePower_mono hg i
    rw [mul_comm, scalePower, Real.rpow_mul (Scale.pos i).le, ← scalePower] at le
    pay [bound, num.facts, le]
  obtain ⟨G, pg, _, _, eq⟩ := play pitch
    ⟨by pay [hw.1, cle, num.facts], by pay [hw.2, cle, num.facts]⟩
    n hn f 0 (hf.mono hX (by pay [num.facts]) cle) _ subset_rfl u v
    (by pay [cle, num.facts, hd])
  refine ⟨G, pg, fun x hx =>
    (eq rfl x (ball_subset_perBox _ (closedBall_subset_ball ?_ hx))).self_of_nhds⟩
  pay [num.size.L_pos]

abbrev torque (N : ℝ) := N ^ (0.0001 : ℝ)

/-- Stock of compact half-turns, preserving the shear phase coordinate
even in their taper. -/
def Pivot (N : ℝ) : Prop :=
  ∀ r ∈ Icc 1 N, Tiny.Pivot r (cost N) (torque N)

theorem pivots : ForReels (fun c _ => Pivot c.N) := by
  obtain ⟨C, pos, apply⟩ := Tiny.pivots
  refine ⟨1, le_rfl, ?_⟩
  intro _ c _ _ _ _ _ h _
  filter_upwards [h.funds, h.huge_M C zero_lt_one] with i f hc r hr
  exact apply hr.1 (by pay [pos, hc, hr.1, hr.2]) (by pay [hc])

/-- All supplies on hand. -/
class Funds : Prop extends b.c.Funds where
  energy : b.c.Allows b.E
  margin : 2 ^ 100 ≤ b.l.m ∧ b.l.m ≤ b.N
  width : 10 ^ 6 ≤ b.W ∧ b.W * b.l.m ^ 1000 ≤ b.T
  length : b.T ≤ b.W * b.N ^ (0.01 : ℝ) ∧ b.T ≤ b.N
  fits : b.l.Fits b.c b.z b.T
  pitch : b.p.pitch = b.mesh * 2 ^ b.d
  pivot : Pivot b.N
  reel : b.l.Good b.c
  wash : Wake.Supply b.p b.r b.L b.B
  plays : Plays b.p b.r
  twin : Carry.Twins b.p b.r b.T
  moving : Moving.License b.p b.T
  melting : b.c.Smelter
  kiln : b.c.Kiln
  profile : b.c.reg.Good b.N

namespace Rent

open Trop

scoped instance [h : b.Funds] : PocketCash b.p := h.moving.cut.cash

attribute [scoped trop_rule] Cell.pitch.eq_def Cell.shearRad.eq_def

variable [h : b.Funds]

@[scoped trop_rule] theorem energy : Trigger b.E (b.c.Allows b.E) := h.energy

@[scoped trop_rule] theorem margin : Trigger b.l.m (2 ^ 100 ≤ b.l.m ∧ b.l.m ≤ b.N) :=
  h.margin

@[scoped trop_rule] theorem width : Trigger b.W (10 ^ 6 ≤ b.W ∧ b.W * b.l.m ^ 1000 ≤ b.T) :=
  h.width

@[scoped trop_rule] theorem length :
    Trigger b.T (b.T ≤ b.W * b.N ^ (0.01 : ℝ) ∧ b.T ≤ b.N) := h.length

end Rent

open scoped Rent

variable [b.Funds]

theorem seat : ‖b.z‖ + b.l.seat b.T ≤ b.c.L / 8 :=
  (Funds.fits (b := b)).2.le.trans (by pay)

theorem length_unit : b.h * b.L = b.T := mul_div_cancel₀ _ (by pay)
theorem width_unit : b.h * b.B = b.W := mul_div_cancel₀ _ (by pay)

theorem depth_floor : 2 ≤ b.d := by
  have : (2 : ℝ) ^ 2 ≤ 2 ^ b.d := by
    pay [Funds.pitch (b := b), one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := b.d)]
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this

/-- Number of elementary legs. -/
abbrev legs := 2 * (1 + 3 * b.d)

theorem few : (b.legs : ℝ) ≤ b.c.M ^ (1e-11 : ℝ) := by
  unfold legs
  push_cast
  pay [Book.bit_bound (c := b.c) (d := b.d) (by pay [Funds.pitch (b := b)])]

theorem few_price : b.c.u 900 ^ b.legs ≤ b.c.u 3000 := by
  rw [← Real.rpow_natCast]
  exact b.c.pow_u_bump 900 2100 (by pay [b.few])

theorem few_gain : b.c.u 35000 ^ b.legs ≤ b.c.u 90000 := by
  rw [← Real.rpow_natCast]
  exact b.c.pow_u_bump 35000 55000 (by pay [b.few])

end DonationParameters

open Bridge

variable {ι J : Type}

abbrev bayOf (c : Caps) (l : Reel) (s : Slip ι J) (d : ℕ) : DonationParameters :=
  ⟨c, s.Ei, s.p, s.T, s.W, d, l⟩

open scoped Finance
open Analysis.AsymptoticField

open scoped DonationParameters.Rent

/-- Reduce solver availability to the case where we are given a funded bay
and `Land` (for the cargo). -/
theorem staffed [Wake.WakeAPI]
    [Passive.Theory] [Dark.Theory] [PocketCutAPI] [Wash.API]
    [BackendTheory]
    (main : ∀ {c l} {ι J : Type} [Fintype ι] [Fintype J] {s : Slip ι J} {d A B},
      Land c l s A B → (bayOf c l s d).Funds →
      ∃ D, Works c s D ∧ Book.Paid c A 0.023 0.027 D.score) :
    API := by
  have moving : ForPockets (fun p _ R => Moving.License p R) := by
    refine ⟨1, le_rfl, ?_⟩
    intro _ p r R a g s b h hg
    exact Moving.license h
  have funds : ForReels (fun c l => Caps.Funds c ∧ 2 ^ 100 ≤ l.m) := by
    refine ⟨1, le_rfl, ?_⟩
    intro _ c l a g s b h _
    exact (forCaps_funds h.toCapsScale).and (h.margin_ge _)
  constructor
  refine (((funds.and DonationParameters.pivots).and (ForReels.good.and Book.washRent)).and
    ((ForReels.of_caps (@BackendTheory.library _)).and
      ((ForReels.of_pockets moving).and
        ((ForReels.of_pockets DonationParameters.plays).and
          ((ForReels.of_pockets Carry.twins).and
           (ForReels.of_pockets Wake.WakeAPI.supply)))))).mono ?_
  rintro c l ⟨⟨⟨⟨f, margin⟩, pivot⟩, reel, kit⟩, lib, move, play, twin, wash⟩
  intro ι J _ _ s A B h
  have land : Land c l s A B :=
    ⟨h, by pay [margin], lib, kit.toGood⟩
  have fits : l.Fits c s.p s.T :=
    land.fits (by pay [land.size]) (by rw [dist_self]; pay [land.size])
  have le : s.T ≤ c.N := by
    have hs : l.seat s.T ≤ c.outer := (le_add_of_nonneg_left (norm_nonneg s.p)).trans fits.2.le
    pay [margin, fits.1, hs, reel.outer]
  have hf := fits.clears h.old
  obtain ⟨d, pitch⟩ := h.pitch
  refine ⟨land, main (d := d) land {
    toFunds := f, energy := h.old, margin := ⟨margin, reel.margin.2⟩
    width := ⟨h.width, h.length⟩, length := ⟨h.aspect, le⟩, fits := fits, pitch := pitch
    reel := reel, plays := play hf, pivot := pivot, twin := twin hf, moving := move hf
    melting := lib.toSmelter, kiln := lib.toKiln
    profile := land.reg
    wash := wash hf ?_ ?_ ?_ ?_ (mul_div_cancel₀ _ ?_).le }⟩ <;>
    pay [h.old, h.width, h.length, h.aspect, margin]

/-! ### The cargo -/

namespace DonationParameters
open Book

variable (b : DonationParameters)

open Wash (Grid)

/-- Band pitch (2 meshes) and bit stride (2^k meshes). -/
abbrev band := 2 * b.mesh
abbrev stride (k : ℕ) := b.mesh * 2 ^ k
abbrev berth := Wake.seat b.p b.B

theorem berth_eq [b.Funds] : b.berth = b.W / 100 :=
  congrArg (· / 100) b.width_unit

/-- Local position at donor. -/
def source (x : R3) := x - b.T • unitVec 0

/-- A packed position relative to donor or recipient. -/
structure Slot (x : R3) : Prop where
  small : ‖x‖ ≤ 0.001 * b.W
  grid : LatticePoint b.p.pitch x

variable {b} [b.Funds]

theorem Slot.near {x} (h : b.Slot x) : ‖b.source x‖ ≤ 2 * b.T := by
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by pay : 0 ≤ b.T)]
  rw [show ‖(unitVec 0 : R3)‖ = 1 by simp, mul_one, two_mul]
  exact add_le_add (by pay [h.small]) le_rfl

variable [Fintype ι]

structure Packed (b : DonationParameters) (x : ι → R3) : Prop where
  slot (i) : b.Slot (x i)
  seated : Seated b.p b.berth x

theorem Packed.dst {x : ι → R3} (h : b.Packed x) : Seated b.p b.T x :=
  { h.seated with inside := fun i => by pay [(h.slot i).small] }

theorem Packed.src {x : ι → R3} (h : b.Packed x) : Seated b.p b.T (b.source ∘ x) where
  inside i := (h.slot i).near
  sep i j ne := by simpa [source] using h.seated.sep i j ne
  sparse z := by
    simpa [source] using h.seated.sparse (z + b.T • unitVec 0)
  card := h.seated.card
  mass := h.seated.mass

omit [b.Funds] in
section

theorem lower {k m x} (le : k ≤ m) (h : Grid (b.stride m) x) : Grid (b.stride k) x := by
  induction le with
  | refl => exact h
  | @step n _ ih =>
    refine ih (Grid.of_double ?_)
    rwa [show 2 * b.stride n = b.stride (n + 1) by unfold stride; ring]

theorem mesh_of {k x} (h : Grid (b.stride k) x) : Grid b.mesh x := by
  simpa [stride] using lower (Nat.zero_le k) h

end

theorem Slot.low {x} (hx : b.Slot x) {k} (hk : k ≤ b.d) (i) :
    Grid (b.stride k) (x i) := lower hk (by rw [stride, ← Funds.pitch]; exact hx.grid.grid i)

theorem Slot.band {x} (hx : b.Slot x) (i) : Grid b.band (x i) := by
  rw [show b.band = b.stride 1 by unfold DonationParameters.band stride; ring]
  exact hx.low (le_trans (by decide) b.depth_floor) i

theorem Slot.sink {x} (hx : b.Slot x) : WashSink b.N (b.h⁻¹ • x) := by
  have both (j) : Grid (4 * b.N) ((b.h⁻¹ • x) j) := by
    obtain ⟨k, hk⟩ := hx.low b.depth_floor j
    refine ⟨k, ?_⟩
    change b.h⁻¹ * x j = _
    rw [hk, stride, mesh, ← mul_assoc, ← mul_assoc, inv_mul_cancel_left₀ (by pay : b.h ≠ 0)]
    ring
  exact ⟨⟨fun i => (both i).half.of_double⟩, fun i _ => both i⟩

end DonationParameters
end VorticityPreparation.LocalizedVorticity.Donation

/-!
## Routes for the cargo

Profiles are priced coarse-grained here: maintain shape to high
precision up to a scalar, which in turn changes little per stage.
Track it by **addition**; resets arrest any accumulation in the
shape. We don't need the same register at every leg. Any good
register has its profile calibrated to read as 1 by the same
standard read, and that read controls the scalar in any reset.
-/

namespace VorticityPreparation.LocalizedVorticity.Donation
open scoped FastNormed FastVector

namespace DonationParameters

open scoped Finance Rent

open scoped Book.Fees

variable {b : DonationParameters}

abbrev fine (b : DonationParameters) := b.N ^ (-9 : ℝ)
abbrev coarse (b : DonationParameters) := b.N ^ (-7 : ℝ)
abbrev drift (b : DonationParameters) := b.N ^ (-5 : ℝ)

/-- Shape class at a checkpoint after n legs. -/
def Shape (b : DonationParameters) (n : ℕ) (δ : ℝ) (f : VF) : Prop :=
  ∃ (r : Register) (u : ℂ), r.Good b.N ∧ ‖u - 1‖ ≤ n * b.drift ∧ SupLe (f - u • r.profile) δ

variable [k : b.Funds] {n : ℕ} {f : VF}

theorem Shape.first (hf : b.c.Canon b.E f) : b.Shape 0 b.fine f := by
  refine ⟨_, 1, k.profile, by simp, ?_⟩
  rw [one_smul]
  exact hf.near.mono (by pay)

theorem tiny_step {u : ℂ} (hn : n ≤ b.legs) (hu : ‖u - 1‖ ≤ n * b.drift) :
    ‖u‖ ≤ 1.5 := by
  refine norm_via (1 : ℂ) ?_
  rw [norm_one]
  have q : ‖u - 1‖ ≤ 1 / 2 := by pay [hu, Nat.cast_le (α := ℝ) |>.mpr hn, b.few]
  linarith only [q]

theorem Shape.sup {δ} (hf : b.Shape n δ f) (hn : n ≤ b.legs) (hδ : δ ≤ 1) :
    SupLe f 20 := by
  obtain ⟨r, u, hr, hu, h⟩ := hf
  rw [← sub_add_cancel f (u • r.profile)]
  exact (h.add (hr.bd.smul u)).mono (by linarith only [hδ, tiny_step hn hu])

omit [b.Funds] in
theorem Shape.eval {δ} (hf : b.Shape n δ f) (c : Continuous f) :
    ‖readChi f - 1‖ ≤ readCost * δ + n * b.drift := by
  obtain ⟨r, u, hr, hu, h⟩ := hf
  have q := norm_readChi_le _ (fun x _ => h x)
  rw [readChi_sub c (hr.cont.const_smul u), readChi_smul, hr.fixed, mul_one] at q
  exact err_via u (add_le_add (q.trans (mul_le_mul_of_nonneg_right chi_fee h.nonneg)) hu)

open Bridge in
theorem Shape.reads (hf : b.Shape b.legs b.fine f) (hp : IsPacket b.p.regRad f) :
    Reads b.c f := by
  exact ⟨hp.mono (by pay), hf.sup le_rfl (by pay),
    (hf.eval hp.cont).trans (by pay [b.c.read_fee, b.few])⟩

/-! ### Wash reset -/

variable {w : WashKit}

theorem Shape.reset (hf : b.Shape n b.coarse f) (cont : Continuous f) (hn : n + 1 ≤ b.legs)
    (hw : w.Good b.N) {g : VF}
    (hg : SupLe (g - w.scalar .center f • w.profile) (b.E ^ (-1 : ℝ))) :
    b.Shape (n + 1) b.fine g := by
  refine ⟨w.toRegister, _, hw.toGood, ?_, hg.mono (by pay)⟩
  have q : ‖w.scalar .center f - readChi f‖ ≤ _ :=
    hw.close .center cont (hf.sup (Nat.le_of_succ_le hn) (by pay))
  refine err_via (readChi f) ((add_le_add q (hf.eval cont)).trans ?_)
  push_cast
  rw [← add_assoc, add_mul, one_mul, add_comm (_ * b.drift)]
  exact add_le_add (by pay [b.c.read_fee]) le_rfl

/-! ### Deck placement -/

variable {ι : Type}

abbrev wide (b : DonationParameters) := b.N ^ (0.4 : ℝ)

abbrev board (b : DonationParameters) (x : ι → R3) (r : ℝ) :=
  b.p.board x (b.c.fee b.E) r

def tight (b : DonationParameters) (x : ι → R3) (n : ℕ) : Deck ι :=
  ⟨b.board x b.p.regRad, b.Shape n b.fine⟩

def loose (b : DonationParameters) (x : ι → R3) (n : ℕ) : Deck ι :=
  ⟨b.board x b.wide, b.Shape n b.coarse⟩

variable [Fintype ι] {x y : ι → R3}

theorem binding (hx : Seated b.p b.T x) {r} (hr : r ∈ Icc 1 (b.N ^ (0.9 : ℝ)))
    (shape : VF → Prop) : Binding b.c b.stage ⟨b.board x r, shape⟩ := by
  have seat i := (hx.inside i).trans (by pay : 2 * b.T ≤ b.l.seat b.T)
  have center i : ‖b.z + x i‖ ≤ b.c.L / 8 :=
    (norm_add_le ..).trans ((add_le_add le_rfl (seat i)).trans b.seat)
  have survey := Book.board Funds.energy hx (z := 0)
    (fun i => by rw [zero_add]; pay [seat i, b.seat])
    (f := b.c.fee b.E) ⟨by finance, by finance⟩ hr
  simp only [zero_add] at survey
  exact ⟨survey.1, survey.2, center, fun _ => rfl⟩

theorem tight_binding (hx : Seated b.p b.T x) : Binding b.c b.stage (b.tight x n) :=
  binding hx ⟨by pay, by pay⟩ _

theorem loose_binding (hx : Seated b.p b.T x) : Binding b.c b.stage (b.loose x n) :=
  binding hx ⟨by pay, by pay⟩ _

variable {M : Cable ι ι} {e : Env} {v : Wire ι} {a d : ℝ}

/-! ### Wash cable delivery -/

theorem wash_answer (hn : n + 1 ≤ b.legs) (hw : w.Good b.N)
    (m : Wake.Rinse b.p b.r b.L b.B w x a d M)
    (he : Env.Allowed b.p M.score.I e) (req : Request b.c (b.loose x n) v)
    (hv : Wash.Valid b.p v) :
    Answer b.c (Wake.Rule b.p b.L b.B) (b.loose x n) (b.tight x (n + 1)) M e v := by
  obtain ⟨out, reach⟩ := m.output he hv
  refine ⟨fun i => (out.packet i).mono ?_, funext (out.ink true), ?_,
    fun _ hf => reach hf⟩
  · change _ ≤ 1 / 2 * b.p.regRad
    pay
  intro i g close
  have hg : SupLe (g - w.scalar .center (v.f i) • w.profile) (b.E ^ (-1 : ℝ)) :=
    (close.trans (out.near i)).mono (by finance)
  refine ⟨?_, fun hx => ?_⟩
  · rw [← sub_add_cancel g (w.scalar .center (v.f i) • w.profile)]
    have hp : SupLe w.profile 10 := hw.bd
    exact (hg.add (hp.smul _)).mono (by pay [hw.bound .center (req.sup i), b.c.read_fee])
  · have sh := Shape.reset hx (req.has i).cont hn hw hg
    exact ⟨(sh.sup hn (by pay)).mono (by pay), sh⟩

/-! ### Moving cable delivery -/

variable {q : Moving.Word}

theorem moving_answer (hn : n + 1 ≤ b.legs)
    (m : Moving.Spec b.p b.r q x y a d M)
    (he : Env.Allowed b.p M.score.I e) (req : Request b.c (b.tight x n) v)
    (hv : LargeSlide.Valid b.p v) :
    Answer b.c (q.Reach b.p) (b.tight x n) (b.loose y (n + 1)) M e v := by
  have out := m.delivery he hv
  refine ⟨fun i => (out.packet i).mono ?_, by rw [out.ink], ?_, ?_⟩
  · change _ ≤ 1 / 2 * b.wide
    pay
  · intro i g close
    constructor
    · have h := out.accuracy i (.zero _) (fun _ => JetBoundAt.zero.weaken (by pay)) (by pay)
        (show SupLe _ b.N by rw [sub_zero]; exact req.sup i)
      have m := close.trans h
      rw [sub_zero] at m
      exact m.mono (by finance)
    · rintro ⟨r, u, hr, hu, near⟩
      have h := out.accuracy i ((hr.toIsPacket.smul u).mono (by pay))
        (fun z => ((hr.jets z trivial).const_smul u).weaken
          (by pay [tiny_step (Nat.le_of_succ_le hn) hu]))
        (by pay) near
      have sh : b.Shape (n + 1) b.coarse g :=
        ⟨r, u, hr, hu.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (by pay)),
          (close.trans h).mono (by finance)⟩
      exact ⟨(sh.sup hn (by pay)).mono (by pay), sh⟩
  · exact fun _ hf => out.reach hf

/-! ### Routes -/

variable [KernelTheory] [Chamber.ViscousTheory]

theorem route {A B : Deck ι} {D R} (src : Binding b.c b.stage A) (dst : Binding b.c b.stage B)
    (hl : Book.Length b.c (d - a)) (ha : M.score.a = a) (hd : M.score.b = d)
    (hw : M.Works b.p b.r.pay b.r.work b.p.groupBudget A.board.port B.board.port D)
    (valid : ∀ {v}, Request b.c A v → D v)
    (answer : ∀ {e v}, Env.Allowed b.p M.score.I e →
      Request b.c A v → D v → Answer b.c R A B M e v) :
    Leg b.c b.stage a d A B 1 R := by
  have paid := k.reel.shift Funds.fits hw.performs
  have ticket : Passage b.c b.stage R A B M D :=
    ⟨Funds.energy, src, dst, paid.grade (by
      change b.c.Length (M.score.b - M.score.a)
      rw [hd, ha]
      exact ⟨le_trans (by pay) hl.1, hl.2⟩), ⟨_, _, hw⟩, valid, answer⟩
  exact ticket.leg k.melting k.kiln ⟨ha, hd, paid⟩

theorem wash (hx : b.Packed x) (hn : n + 1 ≤ b.legs) (hl : Book.Length b.c (d - a)) :
    Leg b.c b.stage a d (b.loose x n) (b.tight x (n + 1)) 1 (Wake.Rule b.p b.L b.B) := by
  obtain ⟨_, hw, w⟩ := k.wash
  obtain ⟨M, m⟩ := w hx.seated (fun i => (hx.slot i).sink)
    ⟨le_trans (by pay) hl.1, hl.2⟩
  refine route (loose_binding hx.dst) (tight_binding hx.dst)
    hl m.left m.right m.works (fun h => ?_) (wash_answer hn hw m)
  exact h.valid Funds.energy (fun _ => by change b.wide ≤ _; pay) (by pay)

theorem move (hx : Seated b.p b.T x) (hy : Seated b.p b.T y)
    (hn : n + 1 ≤ b.legs) (hl : Book.Length b.c (d - a))
    (hq : Moving.Speaks b.p b.r q a d) (len : q.len ≤ 32)
    (guide : ∀ i, q.Guide b.p (x i) (y i)) :
    Leg b.c b.stage a d (b.tight x n) (b.loose y (n + 1)) 1 (q.Reach b.p) := by
  obtain ⟨_, rfl, rfl, paid, plays⟩ := hq
  obtain ⟨M, m⟩ := k.moving.build plays paid len ⟨le_trans (by pay) hl.1, hl.2⟩ hx hy guide
  exact route (tight_binding hx) (loose_binding hy) hl m.left m.right m.works
    (fun h => ⟨h.valid Funds.energy (fun _ => le_rfl) (by pay), h.coeff false⟩)
    (moving_answer hn m)

end DonationParameters

/-! ### Final guarantee in the bay's coordinates -/

namespace DonationParameters

open scoped Finance Rent Book.Fees
open Bridge

abbrev q (b : DonationParameters) := Wake.harbor b.T

def Clean (b : DonationParameters) : Rel :=
  fun f g => ∀ σ : ℝ, SupLe f (b.c.u 100000) → (b.c.j 5500)⁻¹ ≤ σ →
    (∀ x, ‖x‖ ≤ 0.40 * b.T → ‖f x‖ ≤ σ) →
    (∀ x, ‖x - b.q‖ ≤ 0.010 * b.T → ‖g x‖ ≤ 1.1 * σ) ∧
    (∀ x, ‖x‖ ≤ 0.19 * b.T →
      (∀ v, LatticePoint b.p.pitch v → ‖v‖ ≤ b.W → b.h * b.p.regRad ≤ ‖x - v‖) →
      ‖g x‖ ≤ b.c.u 75000 * σ)

def DonationRun (b : DonationParameters) : Prop :=
  ∀ {ι : Type} [Fintype ι] {x : ι → R3}, b.Packed x →
    Leg b.c b.stage 0.023 0.027 (b.tight (b.source ∘ x) 0)
      (b.tight x b.legs) b.legs b.Clean

variable {b : DonationParameters} [k : b.Funds] {ι : Type} {x : ι → R3}

theorem holds {f} (hf : b.c.Profiles b.E f) :
    (b.tight x 0).Holds b.c f :=
  ⟨fun i => (hf i).packet,
   fun i => ((hf i).sup Funds.energy k.profile).mono (by pay),
   fun i => Shape.first (hf i)⟩

end DonationParameters

open Bridge
open scoped Finance Book.Fees

variable {c : Caps} {l : Reel} {d : ℕ} {ι J : Type} {s : Slip ι J}

theorem protected_of_clean [c.Funds] [Fintype J] {A B} (land : Land c l s A B) {f g : VF}
    (hClean : (bayOf c l s d).Clean.about s.p f g) :
    Protected c s f g := by
  intro σ hf hσ h
  obtain ⟨hq, clean⟩ := hClean σ (fun x => hf _) hσ (fun x hx => h _ (by simpa using hx))
  constructor
  · intro z hz
    simpa [shift] using hq (z - s.p) (by
      simpa [Slip.q, mem_closedBall, dist_eq_norm, ← sub_sub, DonationParameters.q, Wake.harbor] using hz)
  · intro z hz far
    have hx : ‖z - s.p‖ ≤ 0.19 * s.T := by simpa [mem_closedBall, dist_eq_norm] using hz
    rw [show g z = shift (-s.p) g (z - s.p) by simp [shift]]
    refine clean (z - s.p) hx ?_
    intro v grid small
    obtain ⟨i, hi⟩ := land.contains grid small
    rw [Cell.regRad, show (0.1 : ℝ) = 0.10 by norm_num]
    simpa only [hi, dist_eq_norm, ← sub_sub] using! far i

theorem solution [Fintype ι] [Fintype J] {A B}
    (h : Land c l s A B)
    (F : (bayOf c l s d).Funds)
    (r : (bayOf c l s d).DonationRun) :
    ∃ D, Works c s D ∧ Book.Paid c A 0.023 0.027 D.score := by
  let b := bayOf c l s d
  have : b.Funds := F
  have : c.Funds := F.toFunds
  let x := s.load
  have pack : b.Packed x := by
    refine ⟨fun i => ⟨h.load_bound i, h.center i⟩, ?_⟩
    rw [b.berth_eq]
    exact h.cargo.2.2.seated
  obtain ⟨D, t⟩ := r pack
  have seat : b.stage.seat ⊆ A :=
    (closedBall_subset_closedBall (show s.T * l.m ^ 10 ≤ s.T * l.m ^ 100 from
      by pay [h.length, h.width, F.margin])).trans h.seatA
  refine ⟨D, ⟨?_, ?_, ?_⟩, t.paid.seat seat⟩
  · intro e f he hf i
    have out := t.output he (DonationParameters.holds hf)
    exact DonationParameters.Shape.reads (out.shape i) (out.has i)
  · exact fun te tf he hf => t.test te tf he (fun _ hz => DonationParameters.holds (hf _ hz))
  · intro e f v he hf hv
    have g := (t.shadow he (DonationParameters.holds hf) hv).mono b.few_price b.few_gain
    change Shadow c D.score
      (c.cut s.Ei (fun i => s.p + b.source (x i))) (c.cut s.Ei (fun i => s.p + x i))
      _ _ _ _ _ _ _ at g
    have xout : (fun i => s.p + x i) = s.dest := funext h.land
    have xin : (fun i => s.p + b.source (x i)) = s.cargo := funext fun i => by
      change s.p + (s.cargo i - (s.p - s.T • unitVec 0) - s.T • unitVec 0) = s.cargo i
      abel
    rw [xin, xout] at g
    rw [← mul_one (c.u 3000)]
    refine g.post_tagged (Cord.enlarge _ _ rfl rfl ?_) ?_
    · intro i
      change (c.cell s.Ei).regRad ≤ awardRadius c
      pay
    · exact fun ht w hw => protected_of_clean h (ht w hw)

end VorticityPreparation.LocalizedVorticity.Donation

end

end OAI.MathematicalPhysics.NavierStokes
