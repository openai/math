module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.ValveRaw
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Bill
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ribbon.Energy

/-!
# Instantaneous ledger

Through a positive slice in a trial, price with a common velocity
at every instant. Compare to a single knot-frozen velocity to issue
the bill:

* each charged piece has a flicker bound, hence so does the sum;
* thus the scene velocity varies little (including Biot–Savart);
* raw probes on this slice are tested with one velocity, frozen
  at the knot, even for the pose-resolved passive tests.

No temporal comparison to the actual chamber drifts needed first.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow
open Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Ledger entries -/

namespace StableCascade.PhysicalCascade.Slice

open Analysis.AsymptoticField Set Calendar Mesh Ribbon
open PoseLine (bundle)
open FrameRegistration.Raw (Air)
open scoped FastVector ContDiff

-- Shared scale and station hypotheses grouped by task (not individually minimal).

variable [Scale] [p : Params] [Calendar] {i : ℕ}

/-- Closed slice (for motion and reported data). -/
abbrev span (i a j : ℕ) := Icc (time i a j) (time i a (j + 1))

/-- Precision in instantaneous comparisons. -/
abbrev error := chilly 0.0091

-- Small facts independent of the station feeds.
section
variable [Separated p] [Tropical.Funded i]

omit [Calendar] [Tropical.Funded i] in
private theorem far_zero {q} (hq : Stored i q) {x} (hx : pigment i < ‖x‖) : q x = 0 :=
  not_not.mp fun hn => hx.not_ge ((show ‖x‖ ≤ acr 1067 i from hq.support hn).trans (by bank []))

omit [Calendar] in
private theorem fade [Helm.Pinpoint] : FrameRegistration.Raw.bar i ≤ chilly 0.05 i :=
  (min_le_left _ _).trans (by bank [])

end

variable [SlotSession] [PoseLine] [Command]

/-- Raw velocity before adding Biot–Savart. -/
def base (s : Session i) (t : ℝ) : Flow := Air i (bundle s) t + gust s t

omit [Command] in
private theorem Air_slice (s : Session i) {t : ℝ} {a j} (ht : t ∈ slice i a j) :
    Air i (bundle s) t = regular i (FrameRegistration.Raw.regular (bundle s) t) +
      arriving i a (FrameRegistration.Raw.arm i (bundle s) t)
        (FrameRegistration.Raw.portJ (bundle s) t) := by
  rw [Air, FrameRegistration.Raw.singular, arriving]
  rcases a.eq_zero_or_pos with rfl | ha
  · have ht' : t < 1 := ht.2.trans_le (epoch_le_one ..)
    rw [ite_eq_left ht', ite_eq_left rfl]
    rfl
  · rw [ite_eq_right ((one_le_time ha _ _).trans ht.1).not_gt, ite_eq_right ha.ne']
    rfl

variable [MainFeed] [MinusFeed] [TripFeed]

/-- Through-slice velocity. Depends on the act through endpoints. -/
def flow (s : Session i) (r : Act) (t : ℝ) :=
  base s t + biotSavart 0 (r.scene s t)

structure Earns (s : Session i) (a j : ℕ) (r : Act) (b : Piece) : Prop where
  good : b.Good (time i a j) (time i a (j + 1)) (pigment i)
  spot : ∀ t ∈ slice i a j, ∀ x,
    b.Fits (error i) (viscosity i) (speed s t) t (flow s r t) x (x ∈ fit i a j)

/-- Additive accounting; `n` bounds number of pieces. -/
inductive Account (s : Session i) (a j : ℕ) (r : Act) : (ℝ → Flow) → ℝ → Prop where
  | zero : Account s a j r 0 0
  | piece {b : Piece} : Earns s a j r b → Account s a j r b.q 1
  | add {q q' n n'} : Account s a j r q n → Account s a j r q' n' →
      Account s a j r (q + q') (n + n')
  | mono {q n n'} : Account s a j r q n → n ≤ n' → Account s a j r q n'
  | congr {q q' n} : Account s a j r q n → EqOn q q' (span i a j) → Account s a j r q' n

def Warm (z : Reservoir) (t μ : ℝ) : Prop :=
  ∀ {g : Flow} {y}, ContDiffAt ℝ 2 g y →
    μ • (z.pose t).diffuse g y = z.κ t • coordLaplacian g y

/-- Reservoir billed instantaneously. -/
structure Services (s : Session i) (j : ℕ) (r : Act) (z : Reservoir)
    (stamp : R3 → ℝ) : Prop where
  moves : Ride.Moves z.pose (span i 0 j)
  vel : ∀ t ∈ slice i 0 j,
    ‖(z.pose t).A'‖ ≤ pigment i ∧ ‖(z.pose t).c'‖ ≤ pigment i
  warm : ∀ t ∈ slice i 0 j, Warm z t (speed s t * viscosity i)
  hush : ∀ t ∈ slice i 0 j, ∀ x, 0.4 ≤ stamp x →
    JetBoundAt 1 1 1 (z.v t - (z.pose t).plan (speed s t • flow s r t))
      ((z.pose t).home x) (error i)

/-- Passive comparison available on the whole episode
before the velocity is frozen. -/
structure Ready (s : Session i) (r : Act) (z : Reservoir) (stamp : ℝ → R3 → ℝ)
    (guards : Flow → Flow → Prop := fun _ _ => True) : Prop where
  well : Well.Filled i r.start (r.stop i) z.κ z.v guards
  pose : ∀ t ∈ Icc r.start (r.stop i), (z.pose t).Bounds 10
  service : ∀ j, Act.During i 0 j r →
    Services s j r z (stamp (time i 0 j))

/-- Instantaneous receipt on one session. -/
structure Ledger [Almanac] [Markers] (s : Session i) : Prop where
  covers {a j r} : Act.During i a j r → Account s a j r (r.scene s) (pigment i)
  reservoir (c : Ink) : ∃ z : Reservoir, (c ≠ .main → z.pose = fun _ => .refl) ∧
    Ready s c.act z (c.chamber.stamp i) (c.guards i)

variable {s : Session i} {a j : ℕ} {r : Act} {t : ℝ}

theorem Account.sum {ι : Type*} {A : Finset ι} {q : ι → ℝ → Flow} {n : ι → ℝ}
    (h : ∀ k ∈ A, Account s a j r (q k) (n k)) :
    Account s a j r (∑ k ∈ A, q k) (∑ k ∈ A, n k) := by
  classical
  induction A using Finset.induction_on
  · simp only [Finset.sum_empty]; exact .zero
  · next hi ih =>
      simp only [Finset.forall_mem_insert] at h
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact h.1.add (ih h.2)

private theorem Account.bound {q n} (h : Account s a j r q n) (ht : t ∈ span i a j)
    (x : R3) (d : ℝ) (u : Flow) {fee : ℝ} (hf : 0 ≤ fee)
    (price : ∀ b, Earns s a j r b →
      ‖Cubature.defect (viscosity i) d u (b.q (time i a j)) (b.q t) x‖ ≤ fee) :
    ContDiffAt ℝ 2 (q (time i a j)) x ∧
    ‖Cubature.defect (viscosity i) d u (q (time i a j)) (q t) x‖ ≤ n * fee := by
  have hl : time i a j ∈ span i a j := left_mem_Icc.mpr (ht.1.trans ht.2)
  induction h with
  | zero =>
    exact ⟨contDiffAt_const, by simp [Cubature.defect_zero]⟩
  | piece h =>
    rw [one_mul]
    exact ⟨(h.good.qbound hl x trivial).smooth.of_le (by decide), price _ h⟩
  | add _ _ ih ih' =>
    rw [Pi.add_apply, Pi.add_apply, Cubature.defect_add _ _ _ ih.1 ih'.1, add_mul]
    exact ⟨ih.1.add ih'.1, norm_add_le_of_le ih.2 ih'.2⟩
  | mono _ hn ih => exact ⟨ih.1, ih.2.trans (mul_le_mul_of_nonneg_right hn hf)⟩
  | congr _ eq ih =>
    rw [← eq ht, ← eq hl]
    exact ih

variable [Separated p] [Tropical.Funded i]

/-! ## Using frozen comparisons -/

section

variable [Camera] [Almanac]

private abbrev wash := chilly 0.009

/-- Velocity comparison through first derivatives, on the nominal
fit aperture. Prepared from the instantaneous ledger below. -/
private structure Frozen (s : Session i) (a j : ℕ) (r : Act) : Prop where
  duration {t : ℝ} : t ∈ slice i a j →
    |speed s t - (movie s a j).duration / delta i a j| ≤ wash i
  fits {t : ℝ} : t ∈ slice i a j → ∀ {x}, x ∈ fit i a j →
    JetBoundAt 1 1 1 (flow s r t - (movie s).tint i a j) x (error i)
  buffer (t : ℝ) : error i + Well.tank i ^ 2 * (|speed s t| * error i) ≤ wash i

section

variable {u : Flow} {x : R3}
variable (h : PulseTest i a j (movie s) u x)
include h

omit [MainFeed] [MinusFeed] [TripFeed] [Separated p] [Tropical.Funded i] in
private theorem positive : 0 < (movie s a j).duration := h.rate.duration_pos.mpr h.pos

omit [MainFeed] [MinusFeed] [TripFeed] in
private theorem effective : (movie s a j).duration ∈ Icc (delta i a j / 2) (2 * delta i a j) :=
  duration_cost h.rate.duration_price (by bank [])

omit [MainFeed] [MinusFeed] [TripFeed] in
private theorem small : (movie s a j).duration ≤ chilly 1 i := by
  bank [(effective h).2, delta_le i a j]

/-- Fee **per piece**; on active ages accurate to wash (plus integration errors);
on later ages charge at coarse precision P. -/
private theorem price (hf : Frozen s a j r) {P : ℝ} (hl : pigment i ≤ P) (hh : P ≤ Well.tank i)
    {b : Piece} (hg : b.Good (time i a j) (time i a (j + 1)) P)
    (spot : ∀ t ∈ slice i a j,
      b.Fits (error i) (viscosity i) (speed s t) t (flow s r t) x (x ∈ fit i a j)) :
    ‖Cubature.defect (viscosity i) (movie s a j).duration u
      (b.q (time i a j)) (b.q (time i a (j + 1))) x‖ ≤
      P ^ 2000 * ((if a ≤ active then wash i else P) + √(movie s a j).duration) *
        (movie s a j).duration :=
  Test.charge {
    large := by bank [hl]
    pos := time_step.mpr h.pos
    effective := effective h
    visc := ⟨by bank [], by bank [hl]⟩
    loc := h.point.trans hl
    jet := h.jet.weaken hl
    sol := h.sol
    good := hg
    ok := by split <;> bank [hl]
    fits t ht := by
      split
      · next ha =>
          have pose := (hg.pose t (Ico_subset_Icc_self ht)).mono hh
          refine ⟨_, hf.duration ht, ((spot t ht).shift pose (by bank []) ?_).mono
            (hf.buffer t) (fun _ => trivial)⟩
          intro hx
          exact (hf.fits ht hx).congr (Filter.EventuallyEq.refl _ _ |>.sub (h.image ha hx))
      · exact ⟨_, by rw [sub_self, abs_zero]; bank [hl], Or.inl (hg.tail ht _)⟩
  }

private theorem charge (hf : Frozen s a j r) {q} (hq : Account s a j r q (pigment i)) :
    ‖Cubature.defect (viscosity i) (movie s a j).duration u
      (q (time i a j)) (q (time i a (j + 1))) x‖ ≤
      (movie s a j).duration * Score.tier i a := by
  unfold Score.tier
  have ht : time i a (j + 1) ∈ span i a j := right_mem_Icc.mpr (time_mono _ _ j.le_succ)
  refine (hq.bound ht x _ _ ?_ (fun _ earn =>
    price h hf le_rfl (by bank []) earn.good (fun t ht => earn.spot t ht x))).2.trans ?_
  · split <;> bank [positive h]
  · split <;> bank [positive h, small h]

end

/-! ## Passive charge -/

private theorem Ready.full {z stamp guards} (hz : Ready s r z stamp guards)
    (hf : ∀ {j}, r.During i 0 j → Frozen s 0 j r)
    (hy : r.Year 0) :
    z.Full i (movie s) (r.first i) (r.last i) stamp guards where
  well := by rw [(hy.matches i).1, (hy.matches i).2]; exact hz.well
  pose := by rw [(hy.matches i).1, (hy.matches i).2]; exact hz.pose
  charged {d σ g j u x start} hstart hg h hj hx hfit := by
    have hd : r.During i 0 j := ⟨⟨hy, hj.1, hj.2.le⟩, hy, hj.1.trans j.le_succ, hj.2⟩
    rw [(hy.matches i).2] at hg
    have k := hz.service j hd
    have sub : span i 0 j ⊆ Icc start (r.stop i) :=
      Icc_subset_Icc hstart hd.stop.time_mem.2.1
    have whole : span i 0 j ⊆ Icc r.start (r.stop i) :=
      Icc_subset_Icc hd.start.time_mem.1 hd.stop.time_mem.2.1

    -- Pose the whole passive solution as one piece.
    let b : Piece := ⟨z.pose, 1, g,
      fun t y => z.κ t • coordLaplacian (g t) y - lieTwo (z.v t) (g t) y⟩
    have link (l : ℕ) : b.q (time i 0 l) = z.response i g l := one_smul ℝ _
    let good : b.Good (time i 0 j) (time i 0 (j + 1)) (Well.tank i) := {
      moves := k.moves
      pose t ht := (hz.pose t (whole ht)).mono (by bank [])
      vel t ht := ⟨(k.vel t ht).1.trans (by bank []), (k.vel t ht).2.trans (by bank [])⟩
      scale := by change ‖(1 : ℝ)‖ ≤ _; bank []
      evolves := by
        have eq := hg.pde
        simp only [VorticityEquation, TransportEquation, Pi.zero_apply, add_zero] at eq
        exact eq.mono sub
      jet _ ht := hg.jet _ (sub ht)
      dot _ ht := hg.dot _ ⟨hstart.trans ht.1, (hd.subset ht).2⟩
    }

    -- On the seal the drift agrees; apply the same charge as in the scene.
    rw [← link, ← link]
    refine (price h (hf hd) (by bank []) le_rfl good ?_).trans ?_
    · intro t ht
      right
      refine ⟨hfit, z.v t, ?_, k.hush t ht _ hx⟩
      let y := (z.pose t).home x
      change _ = _ • (z.pose t).diffuse (g t) y - _
      have hg' := hg.jet t (sub (Ico_subset_Icc_self ht)) y trivial
      rw [k.warm t ht ((hg'.order (by decide : 2 ≤ 4)).smooth)]
    · rw [ite_eq_left (Nat.zero_le _)]
      bank [positive h, small h]

end

/-! ## Flicker -/

variable [Swept] [Camera] [Covered i]

omit [Command] [Separated p] [Tropical.Funded i] in
private theorem stored (hs : Trial s) (h : r.During i a j) (ht : t ∈ span i a j) :
    Stored i (r.scene s t) :=
  Covered.stored hs (h.closed ht)

private theorem scene_flicker (hs : Trial s) (h : r.During i a j)
    (hf : Account s a j r (r.scene s) (pigment i))
    (ht : t ∈ span i a j) (x) :
    ‖r.scene s t x - r.scene s (time i a j) x‖ ≤ chilly 0.05 i := by
  rcases le_or_gt ‖x‖ (pigment i) with hx | hx
  · have bound : t - time i a j ≤ chilly 4 i :=
      (sub_le_sub_right ht.2 _).trans (delta_le ..)
    have hn := sub_nonneg.mpr ht.1
    have h := (hf.bound ht x 0 0 (fee := pigment i ^ 50 * (t - time i a j))
      (by bank [hn]) (fun _ he => by
        rw [Cubature.defect_short]
        exact he.good.flicker (by bank []) ht (by bank [hx]))).2
    rw [Cubature.defect_short] at h
    exact h.trans (by bank [bound, hn])
  · have h0 : time i a j ∈ span i a j := left_mem_Icc.mpr (ht.1.trans ht.2)
    rw [far_zero (stored hs h ht) hx, far_zero (stored hs h h0) hx, sub_zero, norm_zero]
    exact (Real.exp_pos _).le

/-! ## Freezing -/

variable [Almanac] [Cabled]

omit [Separated p] [Tropical.Funded i] [Almanac] [Cabled] in
private theorem read (hs : Trial s) (h : r.At i a j) :
    (movie s a j).q = r.scene s (time i a j) := Covered.read hs h

omit [Separated p] [Tropical.Funded i] in
private theorem residual (hs : Trial s) (h : r.During i a j) (ha : a ≤ maxAge)
    (ht : t ∈ slice i a j) :
    flow s r t - (movie s).tint i a j =
      Air i (bundle s) t - ((movie s a j).reg i + (movie s a j).sing i a) +
      (biotSavart 0 (r.scene s t) - biotSavart 0 (r.scene s (time i a j))) := by
  rw [flow, base, Cabled.apply s ha ht, Film.tint, show (movie s).raw = ctrl s from rfl, Spot.fused,
    Spot.inner, Spot.body, read hs h.start]
  abel

variable [Cinema] [Programs] [Profile i]
variable [Width] [Intake] [FrameRegistration.Score] [Helm.Pinpoint]
variable (P : PoseLine.Given i)
include P

/-- Throughout a slice compare to the snapshot velocity of the
*actual* film, hence also suitable if a measurement matches. -/
private theorem Ledger.frozen [Markers] (hs : Trial s) (L : Ledger s)
    (ha : a ≤ maxAge) (h : r.During i a j) : Frozen s a j r where
  duration {t} ht := by
    have hj := slice_positive ht
    change |speed s t - delta i a j * speed s (time i a j) / _| ≤ _
    rw [mul_div_cancel_left₀ _ (delta_pos_iff.mpr hj).ne']
    exact (P.osc s ha ht (slice_left hj)).rate.trans (fade.trans (by bank []))
  fits {t} ht {x} hx := by
    rw [residual hs h ha ht, Air_slice s ht]
    have hj := slice_positive ht
    have h0 := Ico_subset_Icc_self (slice_left (a := a) hj)
    have ht' := Ico_subset_Icc_self ht
    have hb := Profile.change (x := x) (stored hs h h0) (stored hs h ht')
      (scene_flicker hs h (L.covers h) ht')
    have hr : Roll i a (movie s) := ⟨Programs.paid.mpr ⟨s, hs, rfl⟩, ha⟩
    have seen : Seen i a j (PortObservation.snap s a j) := hr.seen hj.lt.le
    have g := P.osc s ha ht (slice_left hj)
    refine (((Profile.focus seen hj).air ?_ ?_ ?_ hx).add hb).weaken (by bank [])
    · rw [PortObservation.snap_regular s a hj]
      exact g.regular.trans fade
    · intro _
      rw [PortObservation.snap_portJ s a hj]
      exact g.port.trans fade
    · -- Only spatial alignment needed.
      intro hp
      exact (g.track.toAligned.mono fade).same rfl (PortObservation.snap_still s (.inl hp))
  buffer t := by bank [speed_le P s t]

/-! ## Invoice -/

variable [Markers]

theorem invoice (hl : ∀ s : Session i, Trial s → Ledger s) : PaidUp i where
  billed {a j _ _ _} hr test := by
    obtain ⟨s, hs, rfl⟩ := Programs.paid.mp hr.paid
    have L := hl s hs
    have h := Act.during_right (a := a) test.pos
    rw [read hs h.start, read hs h.stop]
    exact charge test (L.frozen P hs hr.age h) (L.covers h)
  reservoir hr c := by
    obtain ⟨s, hs, rfl⟩ := Programs.paid.mp hr.paid
    have h := hl s hs
    obtain ⟨z, hp, hz⟩ := h.reservoir c
    exact ⟨z, hp, hz.full (h.frozen P hs hr.age) c.year⟩

end StableCascade.PhysicalCascade.Slice

end

end OAI.MathematicalPhysics.NavierStokes
