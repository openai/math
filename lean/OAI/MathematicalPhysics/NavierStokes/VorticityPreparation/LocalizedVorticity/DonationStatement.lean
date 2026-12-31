module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Bridge.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tariff
public import OAI.Analysis.NormEstimates.Triangle
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.TilePassenger
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDKStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PaletteAlgebra
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Winches
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.StampAndShadowAlgebra
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.TileShiftProof

/-!
# Paying for the donation

First we formulate the API as needed by clients on the Bridge
side. Then we build towards it with the elementary leg API, on the
SDK side (melt single-group cables, compose legs).

## Donating from a packed scalar cut

Solver contract. Beginning at a canonical scalar cut, the donor
profiles are passed to profiles at the corresponding award positions.
The fee does not change and scalar multipliers pass through exactly in
the auxiliary model. No emission.

We include *ink protection* on all shadow tracks in the contract.
This allows a client (`Bridge.Leased.awards`) to use `claim` below.
Attach to a prefix operating
inside a tenth-length ball at the donor end. Recover through the
donation cut as usual, here extending this with the ink protection
(`Claim`). This is how we will secure both a fortified point for
anchoring and a local purity propagation off the award eclipses —
for the uncut, active velocity itself.
-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity

open scoped FastNormed FastVector

namespace Bridge
open scoped Finance Book.Fees
open Book SDK

section
variable {c : Caps} {l : Reel} {I J : Type} [Fintype J] {s : Slip I J} {A B : Set R3}

/-! ### Layout

Take three station seats (+ a fourth at the corner): spent, cargo at donor,
pads at recipient. Use `Book.bank` and `Book.board` to clear their boards, and also
to make stations from grids on integer pitch (choose Book lane zero).
-/

/-- Assumptions on land and materials. -/
structure Land (c : Caps) (l : Reel) (s : Slip I J) (A B : Set R3) : Prop extends
    CanAward c l s A B where
  two : 2 ≤ l.m
  lib : c.Library
  reg : c.reg.Good c.N

/-- Seat before donating. -/
abbrev Slip.pre (s : Slip I J) := closedBall s.donor (s.T / 10)

/-- Centered coordinates at donor (also the centered destinations at recipient). -/
abbrev Slip.load (s : Slip I J) (i : I) := s.cargo i - s.donor

namespace Land
variable (h : Land c l s A B)
include h

theorem size : 2 ≤ l.m ∧ 10 ^ 6 ≤ s.W ∧ s.W * l.m ^ 1000 ≤ s.T :=
  ⟨h.two, h.width, h.length⟩

theorem donor : dist s.donor s.p = s.T := by
  simp [Slip.donor, norm_smul, abs_of_pos (by pay [h.size] : 0 < s.T)]

/-- Fit a local reel in the allowance ball at p. -/
theorem fits {z R} (hR : 1 ≤ R)
    (hd : dist z s.p + l.seat R ≤ s.T * l.m ^ 100) : l.Fits c z R := by
  refine ⟨hR, lt_of_le_of_lt ?_ h.room⟩
  have h0 := dist_triangle z s.p 0
  rw [dist_zero_right, dist_zero_right] at h0
  linarith only [hd, h0]

theorem pre : s.pre ⊆ A :=
  (closedBall_subset_closedBall' (by rw [h.donor]; pay [h.size])).trans h.seatA

theorem corner : dist s.corner s.p ≤ 3 * (2 * s.W) := by
  rw [Slip.corner, dist_eq_norm, add_sub_cancel_left]
  refine norm_le_three_mul _ (fun _ => ?_)
  simp [abs_of_pos (by pay [h.size] : 0 < s.W)]

theorem corner_fit : l.Fits c s.corner (s.W * l.m ^ 40) :=
  h.fits (by pay [h.size]) (by pay [h.corner, h.size])

theorem corner_seat : closedBall s.corner (l.seat (s.W * l.m ^ 40)) ⊆ B :=
  (closedBall_subset_closedBall' (by pay [h.corner, h.size])).trans h.seatB

theorem cash : c.Allows s.Em ∧ c.Allows s.Ei ∧
    1 ≤ s.n ∧ s.n ≤ s.Em ^ (1e-20 : ℝ) ∧ s.Ei = s.Em * s.n ∧
    c.high⁻¹ ≤ s.τ ∧ s.τ ≤ 1 := by
  obtain ⟨k, hk⟩ := h.dyadic
  exact ⟨h.new, h.old, hk ▸ one_le_pow₀ (by norm_num), h.small, h.scale, h.token⟩

theorem land (i) : s.p + s.load i = s.dest i := by rw [Slip.load, h.dest, add_sub_cancel]

theorem load_bound (i) : ‖s.load i‖ ≤ 0.001 * s.W := h.cargo_dist i

theorem center (i) : LatticePoint (c.cell s.Ei).pitch (s.load i) := by
  obtain ⟨b, e⟩ := h.cargo_grid i
  rw [Slip.load, e, add_sub_cancel_left]
  exact ⟨fun j => ⟨_, base_apply ..⟩⟩

end Land

theorem seat_inside [c.Funds] {z R} (hf : l.Fits c z R) :
    closedBall z (l.seat R) ⊆ closedBall 0 (c.L / 8) :=
  closedBall_subset_closedBall' (by rw [dist_zero_right, add_comm]; exact hf.2.le.trans (by pay))

namespace Land
variable [c.Funds] (h : Land c l s A B)
include h
variable {K : Type} [Fintype K] {E : ℝ} {x : K → R3} {S : Set R3}

theorem clear (ha : c.Allows E) (g : Station c l E x S)
    {f r} (hf : f ∈ Icc (c.Q ^ (-2 : ℝ)) c.V) (hr : r ∈ Icc 1 (c.N ^ (0.9 : ℝ))) :
    Clear c ((c.cell E).board x f r) := by
  obtain ⟨z, R, fits, _, bank⟩ := g
  rw [← unshift z x]
  refine Book.board ha bank.seated ?_ hf hr
  intro i
  rw [← dist_zero_right]
  apply seat_inside fits
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  exact (bank.inside i).trans (by pay [fits.1, h.two])

theorem grid {z R} (hf : l.Fits c z R) (hs : closedBall z (l.seat R) ⊆ S)
    (ha : c.Allows E)
    (hq : ∃ k, (c.cell E).Refinement k)
    (hb : ∀ i, ∃ b, x i = z + base (c.cell E) b)
    (hi : Function.Injective x) (hd : ∀ i, dist (x i) z ≤ R) :
    Centered c l E x S z R := by
  obtain ⟨k, hk⟩ := hq
  choose b hb using hb
  let f : K → Place := fun i => ⟨0, b i⟩
  have loc i : x i = z + point (c.cell E) (f i) := by simp [point, f, hb i]
  refine ⟨hf, hs, ?_⟩
  rw [show (fun i => x i - z) = point (c.cell E) ∘ f from
    funext fun i => by rw [loc, add_sub_cancel_left]; rfl]
  have room := (le_add_of_nonneg_left (norm_nonneg z)).trans hf.2.le
  refine Book.bank ha (by pay [hf.1, h.two, room]) hk ?_ ?_ ?_
  · intro i j e; apply hi; rw [loc i, loc j, e]
  · intro i; change ((0 : ℕ) : ℝ) ≤ _; rw [Nat.cast_zero]; pay
  · intro i; simpa [loc i] using hd i

theorem cargo [Fintype I] : Centered c l s.Ei s.cargo s.pre s.donor (s.W / 100) :=
  h.grid (h.fits (by pay [h.size]) (by rw [h.donor]; pay [h.size]))
    (closedBall_subset_closedBall (by pay [h.size]))
    h.old h.refine_i h.cargo_grid h.cargo_inj (fun i => by pay [h.cargo_dist i, h.size])

theorem pitch_pos : 0 < (c.cell s.Ei).pitch := by
  unfold Cell.pitch
  pay [h.old]

theorem mid_inj : Function.Injective (s.mid c) := by
  intro i j e
  by_contra ne
  have := Slip.mid_sep ne
  rw [e, dist_self] at this
  exact h.pitch_pos.not_ge this

theorem pad : Station c l s.Ei (s.mid c) B :=
  ⟨_, _, h.grid (h.fits (by pay [h.size]) (by rw [dist_self]; pay [h.size]))
    ((closedBall_subset_closedBall (by pay [h.size])).trans h.seatB)
    h.old h.refine_i (fun _ => ⟨_, rfl⟩) h.mid_inj
    (s.mid_dist h.pitch_pos)⟩

omit [c.Funds] in
theorem dest_inj : Function.Injective s.dest := by
  intro i j e; apply h.cargo_inj
  exact sub_left_inj.mp ((h.dest i).trans (e ▸ (h.dest j).symm))

theorem contains {v} (g : LatticePoint (c.cell s.Ei).pitch v) (hv : ‖v‖ ≤ s.W) :
    ∃ y, s.mid c y = s.p + v := by
  choose m eq using g.grid
  have veq : base (c.cell s.Ei) m = v := by ext i; exact (eq i).symm
  refine ⟨⟨m, fun i => ?_⟩, congrArg (s.p + ·) veq⟩
  rw [le_div_iff₀' h.pitch_pos, ← abs_of_pos h.pitch_pos, ← abs_mul, ← eq]
  exact (PiLp.norm_apply_le v i).trans hv

/-- Cargo injects into pads at the assigned destinations. -/
theorem assignment : ∃ a, Function.Injective a ∧ s.mid c ∘ a = s.dest := by
  have fit i : ∃ y, s.mid c y = s.dest i := by
    rw [← h.land i]
    apply h.contains (h.center i)
    pay [h.load_bound i, h.size]
  choose a ea using fit
  exact ⟨a, fun {i j} e => h.dest_inj (by rw [← ea, ← ea, e]), funext ea⟩

/-- Seat spent inside the pre-seat but clear of cargo. -/
theorem spent_lot :
    ∃ S, Station c l s.Ei s.spent S ∧ S ⊆ closedBall 0 (c.L / 8) ∧ S ⊆ s.pre ∧
      ∀ i x, x ∈ S → 4 ≤ dist (s.cargo i) x := by
  obtain ⟨z, R, hR, e, g, bank, clr⟩ := h.spent
  have fits : l.Fits c z R := by
    apply h.fits hR
    refine (add_le_add (dist_triangle _ s.donor _) e).trans ?_
    rw [h.donor]
    pay [h.size, g]
  refine ⟨_, ⟨_, _, fits, subset_rfl, bank⟩, seat_inside fits,
    closedBall_subset_closedBall' ?_, ?_⟩
  · pay [hR, e, g, h.size]
  · intro i x hx; rw [mem_closedBall] at hx
    linarith only [dist_triangle (s.cargo i) x z, hx, clr i]

end Land
end
end Bridge

namespace Donation

/-! ### Ink and solver contract -/

/-- An ink is a passenger vorticity solution. -/
abbrev Written (c : Caps) (S : MotionSchedule) (e : Env) (K : Track) (w : ℝ → VF) :=
  Advects c.L e.ν (c.toRoom.velocity S e K) w S.I

abbrev Rel := VF → VF → Prop

/-- On this Track, every ink satisfies the endpoint relation. -/
def Rel.tag (R : Rel) (c : Caps) (S : MotionSchedule) {ι : Type} : Tag ι :=
  fun e K _ => ∀ w, Written c S e K w → R (w S.a) (w S.b)

section
namespace Written

variable {w : ℝ → VF}
variable {c : Caps} {S T : MotionSchedule} {e : Env} {K K' : Track}
variable (h : Written c (S.seq T) e (splice S.b K K') w)
include h

theorem left (he : S.b = T.a) (ht : T.a ≤ T.b) : Written c S e K w :=
  (h.mono (MotionSchedule.left_subset he ht)).replace (fun _ hu => (velocity_seq_before hu.2).symm)

theorem right (he : S.b = T.a) (hs : S.a ≤ S.b) : Written c T e K' w :=
  (h.mono (MotionSchedule.right_subset he hs)).replace
    (fun _ hu => (velocity_seq_after (he.le.trans hu.1)).symm)

end Written

variable {ι κ σ : Type} {c : Caps} {S T : MotionSchedule} {A : Board ι} {B : Board κ} {C : Board σ}
  {x : ι → VF} {y : κ → VF} {z : σ → VF} {R R' R'' : Rel} {u v g g' : ℝ} {e : Env}

theorem seq [c.Funds]
    (h : Shadow c S A B e x y 0 u g (R.tag c S))
    (k : Shadow c T B C e y z 0 v g' (R'.tag c T))
    (he : S.b = T.a)
    (join : ∀ {f i j}, R f i → R' i j → R'' f j) :
    Shadow c (S.seq T) A C e x z 0 (u * v) (g * g') (R''.tag c (S.seq T)) := by
  refine (h.seq_tagged k he ?_).congr (fun _ _ => by simp [splice])
  intro _ _ _ _ _ _ _ _ l r w hw
  have h₁ := l.tagged w (hw.left he k.le)
  rw [he] at h₁
  exact join h₁ (r.tagged w (hw.right he h.le))

end

section

open Bridge SDK

structure Solver (I : Type) where
  score : MotionSchedule
  out : Env → (I → VF) → I → VF

variable {I J : Type}

structure Reads (c : Caps) (f : VF) : Prop where
  packet : IsPacket (awardRadius c) f
  sup : SupLe f 20
  near : ‖readChi f - 1‖ ≤ c.N ^ (-2 : ℝ)

/-- The protection guarantee on the donation segment. -/
def Protected (c : Caps) (s : Slip I J) : Rel :=
  fun f g => ∀ σ : ℝ, SupLe f (c.u 100000) → (c.j 5500)⁻¹ ≤ σ →
    (∀ z ∈ closedBall s.p (0.40 * s.T), ‖f z‖ ≤ σ) →
    (∀ z ∈ closedBall s.q (0.010 * s.T), ‖g z‖ ≤ 1.1 * σ) ∧
    (∀ z ∈ closedBall s.p (0.19 * s.T),
      (∀ i, s.eclipse c ≤ dist z (s.mid c i)) → ‖g z‖ ≤ c.u 75000 * σ)

abbrev dock (c : Caps) (s : Slip I J) :=
  (c.cell s.Ei).board s.dest (c.fee s.Ei) (awardRadius c)

/-- At profiles in service (before multiplying by any payload), the donated
profile continues to read correctly. Moreover a shadow can pass them with
scalar payloads carried along. On every shadow track it retains the ink
protection guarantee above. -/
structure Works (c : Caps) (s : Slip I J) (D : Solver I) : Prop where
  reads {e f} :
    c.Mild s.Ei D.score.I e → c.Profiles s.Ei f →
    ∀ i, Reads c (D.out e f i)
  test {m e} {f : ℂ → I → VF} :
    TestEnv m D.score.I e → (∀ i, TestVF m (fun z => f z i)) →
    (∀ z ∈ disk, c.Mild s.Ei D.score.I (e z)) →
    (∀ z ∈ disk, c.Profiles s.Ei (f z)) →
    ∀ i, TestVF m (fun z => D.out (e z) (f z) i)
  shadow {e f v} :
    c.Mild s.Ei D.score.I e → c.Profiles s.Ei f → (∀ i, ‖v i‖ ≤ c.u 200) →
    Shadow c D.score (c.cut s.Ei s.cargo) (dock c s) e
      (Book.encode f v) (Book.encode (D.out e f) v) 0
      (c.u 3000) (c.u 90000) ((Protected c s).tag c D.score)

/-- Availability. Also provides some layout and resources shared
with the bridge. -/
def Provides (c : Caps) (l : Reel) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {s : Slip I J} {A B}, CanAward c l s A B →
    Land c l s A B ∧ ∃ D, Works c s D ∧ Book.Paid c A 0.023 0.027 D.score

class API : Prop where
  provides : ForReels Provides

end

/-!
### Protection in the uncut chamber

Retain the protection tag when prepending a donor-side calculation.
Use interior protection for that calculation, then the tag for the
donation, with an easy passage across cut removal using the trail.
-/

open scoped Finance
open Bridge SDK Chamber

variable {c : Caps} {l : Reel} {A B : Set R3}

variable {I J : Type} {s : Slip I J} {S T : MotionSchedule}

open Shield

/-- Exterior estimate at the end of the prefix. -/
theorem preprotect [fund : c.Funds]
    [Fintype J] (h : Land c l s A B)
    (p : Book.Paid c s.pre 0.020 0.023 S)
    {e F} (hc : Solo c (S.seq T) e F) (he : S.b = T.a) (le : T.a ≤ T.b)
    {f σ} (hf : WellField c.L f) (hb : SupLe f 1)
    (hs : (c.j 5000)⁻¹ ≤ σ)
    (small : ∀ z ∈ closedBall s.p (0.48 * s.T), ‖f z‖ ≤ σ) :
    ∀ z ∈ closedBall s.p (0.40 * s.T),
      ‖probe c.toRoom (S.seq T) e F f S.b z‖ ≤ 1.2 * σ := by
  have sep := (dist_comm ..).trans h.donor
  have long : 100 ≤ s.T := by pay [h.size]
  have room : ‖s.p‖ + 2 * s.T ≤ c.L / 8 :=
    (add_le_add le_rfl (show 2 * s.T ≤ s.T * l.m ^ 100 by pay [h.size])).trans
      (h.room.le.trans (by pay))
  have stage : Stage c S (closedBall s.donor (s.T / 10)) := by
    refine ⟨p.2.2, ?_, by rw [p.2.1, p.1]; norm_num⟩
    apply closedBall_subset_closedBall'
    linarith only [sep, room, long, dist_triangle 0 s.p s.donor, dist_zero_left s.p,
      dist_comm s.donor 0]
  have law := h.lib.interior stage (hc.left he le) hf hb
  have collar : Shield.collar c ≤ 1 := by unfold Shield.collar; pay
  intro z hz
  rw [MotionSchedule.probe_left _ _ _ _ _ _ (right_mem_Icc.mpr stage.performs.1)]
  rw [mem_closedBall] at hz
  refine (law.protect (m := σ) ?_ ?_ ?_).trans ?_
  · apply ball_subset_perBox
    rw [mem_ball]
    linarith only [hz, dist_triangle z s.p 0, dist_zero_right s.p, room, long, fund.space.1]
  · intro y hy
    linarith only [dist_triangle s.p z s.donor, dist_comm s.p z, dist_triangle z y s.donor,
      hz, mem_closedBall.mp hy, long, sep, collar]
  · intro y hy
    exact small _ ((dist_triangle y z s.p).trans
      (by linarith only [hz, mem_closedBall.mp hy, long, collar]))
  · have e : tiny c ≤ 0.01 * σ := by finance [tiny_le c, hs]
    linarith only [e, show 0 ≤ σ by pay [hs]]

variable [c.Funds]

/-- On the whole program, ask protection from the join onwards. -/
def tail (c : Caps) (s : Slip I J) (S T : MotionSchedule) : Tag (s.Pad c) :=
  fun e K _ => ∀ w, Written c (S.seq T) e K w →
    Protected c s (w S.b) (w (S.seq T).b)

variable [KernelTheory]

/-- Recovery with protection. -/
theorem claim
    [Fintype J] (h : Land c l s A B)
    (p : Book.Paid c s.pre 0.020 0.023 S)
    (he : S.b = T.a) (le : T.a ≤ T.b) (gr : Grade c (S.seq T))
    {e x y w}
    (m : c.Mild s.Ei (S.seq T).I e) (hx : (s.start c).Has x) (ok : Clear c (s.award c))
    (r : Radiant c s.Ei (S.seq T) e w)
    (sh : Shadow c (S.seq T) (s.start c) (s.award c) e x y w
      (c.u 4000) (c.u 100000) (tail c s S T))
    {e'} (ag : e.Agrees (S.seq T).J e') :
    Claim c s (S.seq T) e' x y w := by
  have calm := m.calm h.old
  have k := h.lib.recover sh gr ok.1 ok.2 le_rfl r.left calm hx (t := c.Q⁻¹)
    (fun i => by rw [sub_self]; exact SupLe.zero.mono (by pay))
    (calm.toRegular.self (by pay)) le_rfl (by finance)
  constructor
  · have kr := k.toRecovered.transfer sh.le ag
    have gap : 2 * c.u 4000 * c.Q⁻¹ ≤ c.Q ^ (-0.88 : ℝ) := by finance
    exact { kr with
      emits := fun t ht => (kr.emits t ht).mono gap
      near := fun i => (kr.near i).mono gap }
  · intro f σ hf hb hs loc
    -- Prelude ink protection for the uncut run.
    have solo := k.toRecovered.solo le_rfl (by finance)
      ((m.spring (B := ∅) h.old).breeze h.old) r h.old.1
    have small := preprotect h p solo he le hf hb hs loc
    -- Keep a trail and test it to use protection through the donation.
    obtain ⟨K, z, stamp, tagged, near⟩ := k.trail
    obtain ⟨u, ink, init, err⟩ := near hf hb
    have mid : S.b ∈ (S.seq T).I := ⟨p.2.2.1, he.le.trans le⟩
    have b := stamp.gain.bound_at ink (by rwa [init]) mid
    simp only [mul_one] at err b
    have ep := ag.probe c.toRoom ((s.start c).weight c x) f (right_mem_Icc.mpr sh.le)
    rw [← ep]
    have sp : 0 < σ := by pay [hs]
    have tol : (c.j 7700)⁻¹ ≤ 0.01 * σ := by finance [hs]
    -- The trail ink `u` is close to the actual probe. Thus still small
    -- at the join, and we bring back its final bounds.
    obtain ⟨quiet, clean⟩ := tagged u ink (1.3 * σ) b (by finance [hs]) (by
      intro z hz
      exact norm_via _ ((add_le_add ((err _ mid).symm z) (small z hz)).trans
        (by linarith only [tol, sp])))
    have endErr := err _ (right_mem_Icc.mpr sh.le)
    constructor
    · intro z hz
      exact norm_via _ ((add_le_add (endErr z) (quiet z hz)).trans (by linarith only [tol, sp]))
    · intro z hz far
      exact norm_via _ ((add_le_add (endErr z) (clean z hz far)).trans (by finance [hs]))

end Donation
end VorticityPreparation.LocalizedVorticity

/-!
## Legs of the donation

Hoare triples: the profile types propagate across each leg,
the passive relation comes along on every shadow track. We use
them with a progressive guarantee of purity on that passive
evolution — including details of the remaining possible positions
of the contaminants at the current checkpoint.

Each elementary leg is from one tile. The cable is in recipient
coordinates and supplies an extra guarantee on *all probes*.
We make sure the SDK shadow for this tile carries that same
guarantee as a tag: each firing is on that very velocity (up to
translation). Thus when composing legs we retain a simultaneous
ink guarantee for the chamber, with whatever markings and
perturbations were needed.
-/

namespace VorticityPreparation.LocalizedVorticity.Donation
open scoped FastNormed FastVector

open scoped Finance
open SDK

/-- Pull back to recipient coordinates for the relation. -/
def Rel.about (R : Rel) (z : R3) : Rel :=
  fun f g => R (shift (-z) f) (shift (-z) g)

structure Stage where
  E : ℝ
  z : R3
  seat : Set R3

structure Deck (ι : Type) where
  board : Board ι
  shape : VF → Prop

variable {ι : Type}

/-- The deck has suitable passenger data. -/
structure Deck.Holds (A : Deck ι) (c : Caps) (x : ι → VF) : Prop where
  has : A.board.Has x
  sup (i) : SupLe (x i) c.N
  shape (i) : A.shape (x i)

/-- The contract for one or many legs. Profiles shaped as on deck `A` produce
profiles shaped as on deck `B`; payload scalars pass unchanged. Passenger
evolutions on all the tracks have endpoint relation `R` in recipient coordinates.
Shadow prices for `n` elementary legs. -/
structure Carries (c : Caps) (s : Stage) (a b : ℝ) (A B : Deck ι) (n : ℕ) (R : Rel)
    (D : Solver ι) : Prop where
  paid : Book.Paid c s.seat a b D.score
  output {e x} : c.Mild s.E D.score.I e → A.Holds c x → B.Holds c (D.out e x)
  test {m e} {x : ℂ → ι → VF} :
    TestEnv m D.score.I e → (∀ i, TestVF m (fun z => x z i)) →
    (∀ z ∈ disk, c.Mild s.E D.score.I (e z)) →
    (∀ z ∈ disk, A.Holds c (x z)) →
    ∀ i, TestVF m (fun z => D.out (e z) (x z) i)
  shadow {e x v} :
    c.Mild s.E D.score.I e → A.Holds c x → (∀ i, ‖v i‖ ≤ c.u 200) →
    Shadow c D.score (A.board.shifted s.z) (B.board.shifted s.z) e
      (Book.encode x v) (Book.encode (D.out e x) v) 0
      (c.u 900 ^ n) (c.u 35000 ^ n) ((R.about s.z).tag c D.score)

def Leg (c : Caps) (s : Stage) (a b : ℝ) (A B : Deck ι) (n : ℕ) (R : Rel) : Prop :=
  ∃ D, Carries c s a b A B n R D

variable {c : Caps} {s : Stage} {A B C : Deck ι} {a b d : ℝ} {n n' : ℕ}
  {R R' R'' : Rel}

namespace Leg

theorem weaken (h : Leg c s a b A B n R) (hR : ∀ {f g}, R f g → R' f g) :
    Leg c s a b A B n R' := by
  obtain ⟨D, h⟩ := h
  exact ⟨D, { h with shadow := fun he hx hv =>
    (h.shadow he hx hv).retag (fun ht w hw => hR (ht w hw)) }⟩

theorem seq [c.Funds]
    (h : Leg c s a b A B n R) (k : Leg c s b d B C n' R')
    (join : ∀ {f g j}, R f g → R' g j → R'' f j) :
    Leg c s a d A C (n + n') R'' := by
  obtain ⟨D, h⟩ := h
  obtain ⟨F, k⟩ := k
  have heq := h.paid.match_time k.paid
  have left := MotionSchedule.left_subset heq k.paid.le
  have right := MotionSchedule.right_subset heq h.paid.le
  refine ⟨⟨D.score.seq F.score, fun e x => F.out e (D.out e x)⟩,
    h.paid.seq k.paid, ?_, ?_, ?_⟩
  · exact fun he hx => k.output (he.mono right) (h.output (he.mono left) hx)
  · intro m e x te tx he hx
    exact k.test (te.mono right)
      (h.test (te.mono left) tx (fun _ hz => (he _ hz).mono left) hx)
      (fun _ hz => (he _ hz).mono right)
      (fun _ hz => h.output ((he _ hz).mono left) (hx _ hz))
  · intro e x v he hx hv
    rw [pow_add, pow_add]
    exact Donation.seq (h.shadow (he.mono left) hx hv)
      (k.shadow (he.mono right) (h.output (he.mono left) hx) hv)
      heq (fun hm hp => join hm hp)

end Leg

/-! ### Tile to shadow with tag -/

abbrev Checks (c : Caps) (R : Rel) (S : MotionSchedule) (e : Env) (F : VF) : Prop :=
  ∀ ⦃f⦄, WellField c.L f → R f (probe c.toRoom S e F f S.b)

theorem Checks.tag [KernelTheory] [Chamber.ViscousTheory] [c.Funds]
    {T : Tile ι ι ι} {e : Env} {x : ι → VF} {α : ι → ℂ}
    (h : Checks c R T.score e (T.inp c x α)) (s : T.Safe c e x α)
    (r : T.Ready c) (y : ι → VF) :
    R.tag c T.score e (T.emit c e x α) y := by
  intro w hw
  have p := (s.scene r).prefix
  have eq : w T.score.b =
      probe c.toRoom T.score e (T.inp c x α) (w T.score.a) T.score.b :=
    (Transport.Ride.eq_move ⟨hw, p.course, rfl⟩) p.time
  rw [eq]
  exact h (hw.slice (left_mem_Icc.mpr p.time.1))

theorem Checks.shifted
    {T : Tile ι ι ι} {e : Env} {z x α E}
    (h : Checks c R T.score (e.shifted (-z)) (T.inp c x α))
    (m : T.Moved c e z x α E) :
    Checks c (R.about z) (T.shifted z).score e ((T.shifted z).inp c x α) := by
  intro f hw
  have k := h (hw.shift (-z))
  have eq := m.probe_eq (shift (-z) f)
  rw [show shift z (shift (-z) f) = f from funext fun _ => by simp [shift]] at eq
  rw [show (T.shifted z).score.b = T.score.b from rfl, eq]
  simpa only [Rel.about, show ∀ g, shift (-z) (shift z g) = g from
    fun g => funext fun _ => by simp [shift]] using k

/-! ### Cable criterion for a leg -/

abbrev tile (A B : Deck ι) (S : MotionSchedule) : Tile ι ι ι :=
  ⟨A.board, B.board, id, id, S⟩

/-- From the cable approximation to conclusions on an actual
outlet lane (which is a packet). -/
structure Delivered (c : Caps) (B : Deck ι) (shape : Prop) (f : VF) : Prop where
  bound : SupLe f c.high
  onShape : shape → SupLe f c.N ∧ B.shape f

structure Binding (c : Caps) (s : Stage) (A : Deck ι) : Prop where
  ok : A.board.OK c
  apart : A.board.Apart
  center i : ‖s.z + (A.board.port i).center‖ ≤ c.L / 8
  fee i : A.board.fee i = c.fee s.E

/-- The cable must serve these tests; includes the queries
for activation and price, and not just profiles of the given shape. -/
structure Request (c : Caps) (A : Deck ι) (v : Wire ι) : Prop where
  has : A.board.Has v.f
  sup (i) : SupLe (v.f i) c.N
  coeff b i : ‖v.ink b i‖ ≤ c.V ^ (-1e9 : ℝ)

variable [Fintype ι]

structure Answer (c : Caps) (R : Rel) (A B : Deck ι) (M : Cable ι ι) (e : Env)
    (v : Wire ι) : Prop where
  packet : (B.board.grow (1 / 2)).Has (M.out e v).f
  ink : (M.out e v).ink true = v.ink true
  delivery (i) {f} : SupLe (f - (M.out e v).f i) (c.j 8400)⁻¹ →
    Delivered c B (A.shape (v.f i)) f
  checks : Checks c R M.score e (v.mass c.toRoom A.board.port false)

variable [c.Funds]
open scoped Book.Fees

omit [Fintype ι] in
theorem Request.valid {v} (h : Request c A v)
    {E r L} (hE : c.Allows E) (hr : ∀ i, A.board.rad i ≤ r) (hL : c.N ≤ L) :
    v.Valid (c.cell E) r L :=
  ⟨fun i => (h.has i).mono (hr i), fun i => (h.sup i).mono hL,
    fun b i => (h.coeff b i).trans (by pay [hE, hL])⟩

theorem canister {E} : (c.cell E).groupBudget ≤ c.canister := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [Cell.groupBudget, Caps.canister]
  · finance
  · finance
  · finance
  · rw [Cell.expTail, Caps.j, ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff]
    push_cast
    pay

/-- Criterion on a cable for it to pay as an elementary leg.
`works` on all the required wires and the `answer` is as above. -/
structure Passage (c : Caps) (s : Stage) (R : Rel) (A B : Deck ι) (M : Cable ι ι)
    (D : Wire ι → Prop) : Prop where
  allows : c.Allows s.E
  src : Binding c s A
  dst : Binding c s B
  grade : Grade c (M.score.shifted s.z)
  works : ∃ P R', M.Works (c.cell s.E) P R' (c.cell s.E).groupBudget A.board.port B.board.port D
  valid {v} : Request c A v → D v
  answer {e v} : Env.Allowed (c.cell s.E) M.score.I e →
    Request c A v → D v → Answer c R A B M e v

namespace Passage

variable {M : Cable ι ι} {D : Wire ι → Prop} (h : Passage c s R A B M D)
include h

local notation "T" => tile A B M.score
local notation "U" => Tile.shifted T s.z

theorem ready : (T).Ready c :=
  ⟨h.grade.of_shifted, h.src.ok, h.dst.ok, h.dst.apart,
    h.src.ok.card.trans (by pay)⟩

theorem burn [KernelTheory] [Chamber.ExistCore] (k : c.Smelter) {e x α}
    (he : c.Spring ∅ s.E M.score.I e) (hx : A.board.Has x)
    (hs : ∀ i, SupLe (x i) c.N) (hα : ∀ i, ‖α i‖ ≤ c.Q / c.high) :
    (U).Safe c e x α ∧ Checks c (R.about s.z) (U).score e ((U).inp c x α) ∧
    ∀ i, Delivered c B (A.shape (x i)) ((U).out c e x α i) := by
  -- Run the cable in recipient coordinates; melt this tile there.
  let w χ := (T).inquiry x α χ
  let e₀ := e.shifted (-s.z)
  have he₀ : c.Spring ∅ s.E M.score.I e₀ := he.shifted (fun _ hz => hz.elim)
  have request (χ : ι → ℂ) (small : ∀ i, ‖χ i‖ ≤ 1) : Request c A (w χ) := by
    refine ⟨hx, hs, ?_⟩
    intro b i
    change ‖(if b then χ else α) i * (A.board.fee i : ℂ)‖ ≤ _
    rw [h.src.fee, norm_mul, Complex.norm_of_nonneg (by finance [h.allows])]
    split <;> finance [h.allows, hα i, small i]
  have valid χ small := h.valid (request χ small)
  have answer χ small := h.answer (he₀.allowed h.allows) (request χ small) (valid χ small)
  obtain ⟨_, _, hw⟩ := h.works
  have hm : (T).Melted c e₀ x α s.E M := by
    refine k.simple h.allows h.ready he₀ hx (fun i => (hs i).mono (by finance))
      rfl hw canister ?_
    intro χ small
    refine ⟨valid χ small, (answer χ small).packet, fun i => ?_⟩
    change (M.out e₀ (w χ)).ink true i = χ i * B.board.fee i
    rw [(answer χ small).ink, h.dst.fee, ← h.src.fee i]
    rfl
  -- Move the firing back; read the answers and transfer the tag.
  have calm := he.calm h.allows
  have mv := hm.fires.move h.ready.grade calm
  have post i : Delivered c B (A.shape (x i)) ((U).out c e x α i) := by
    rw [mv.out_eq]
    change Delivered _ _ _ ((T).out c e₀ x α i)
    have small j : ‖Tile.spot ((T).dst i) j‖ ≤ 1 := by unfold Tile.spot Tile.select; split <;> simp
    exact (answer _ small).delivery i (hm.close i)
  refine ⟨?_, ?_, post⟩
  · exact (mv.fires.light h.allows).safe h.allows he hx
      (fun i => (hs i).mono (by finance)) (fun i => (hα i).trans (by finance))
  · refine Checks.shifted ?_ mv
    rw [Tile.inp, Board.load_eq]
    exact (answer 0 (by simp)).checks

theorem leg [KernelTheory] [Chamber.ViscousTheory] (k : c.Smelter) (l : c.Kiln)
    (paid : Book.Paid c s.seat a b (M.score.shifted s.z)) :
    Leg c s a b A B 1 R := by
  have ready : (U).Ready c := h.ready.shifted h.src.center h.dst.center
  have fire {e x} (he : c.Mild s.E (U).score.I e) (hx : A.Holds c x) :=
    h.burn (α := 0) k (he.spring h.allows) hx.has hx.sup
      (fun i => by rw [Pi.zero_apply, norm_zero]; pay)
  refine ⟨⟨(U).score, fun e x => (U).out c e x 0⟩, paid, ?_, ?_, ?_⟩ <;> dsimp only
  · intro e x he hx
    obtain ⟨hf, _, post⟩ := fire he hx
    exact ⟨(l.receipt ready hf).has,
      fun i => ((post i).onShape (hx.shape i)).1, fun i => ((post i).onShape (hx.shape i)).2⟩
  · intro m e x te tx he hx
    exact (l.tests (α := fun _ => 0) (x := x) ready te tx (fun _ => Test.zero)
      (fun _ hz => (fire (he _ hz) (hx _ hz)).1)).2
  · -- All buses dark; carry the tag through shadowing.
    intro e x v he hx hv
    rw [pow_one, pow_one]
    have sf := (fire he hx).1
    have pass := sf.fired.dark ready sf.calm
    have eq : Book.encode ((U).out c e x 0) v = (U).dark c e (Book.encode x v) := by
      rw [Tile.out_dark]
      refine funext fun j => (pass.bus_smul hx.has _ (fun i hij => ?_)).symm
      rw [show i = j from hij]; rfl
    rw [eq]
    refine ready.dark_shadow l he.toRegular (fun i => (hx.has i).smul _)
      (fun i => ((hx.sup i).smul _).mono (by finance [hv i])) ?_
    intro _ _ _ hw hy hs hz
    obtain ⟨safe, checks, post⟩ := h.burn k (he.spring_nudge h.allows hw le_rfl)
      hy (fun i => (hs i).mono (by pay)) (fun _ => hz)
    exact ⟨⟨safe, fun i => (post i).bound⟩, Checks.tag checks safe ready⟩

end Passage
end VorticityPreparation.LocalizedVorticity.Donation

end

end OAI.MathematicalPhysics.NavierStokes
