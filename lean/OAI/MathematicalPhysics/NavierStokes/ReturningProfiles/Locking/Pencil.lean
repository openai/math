module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.HorizonStage
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Relay.Output
public import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantNonlinear
import OAI.Analysis.Calculus.JetBounds.JetBoundOn.Chord
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CriterionForStableStages
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Crate

/-!
# The probes

Extend a fork of inputs by straight chords, as long as its
price allows. Obtain graded output bills by testing on these chords.
In each secant direction divide out its small price **at the
input**. No lower bounds on prices.

Here, through fourth order in the chord parameter (for the
interpolant estimate at a guarded seam); through any order in space.
Use holomorphic extension in the parameter. Thus no regularity
of the solver is needed on open sets in spaces like the packet spaces.
-/

open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Metric Set
open scoped Analysis.VectorCalculus.FastVector Analysis.NormEstimates.FastNormed

variable {P : Sec}
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace Grade

/-- Starting point for a pencil. -/
def center : Grade → Fork
  | .defect => .tip .fst
  | .base | .diff _ => .base

/-- Direction of the pencil. Zero at the base grade (there we'll
test to higher order in space, so don't want to vary). -/
def dir (g : Grade) (P : Sec) (x : Fork → E) : E :=
  g.pick 0 (g.read P x) (g.read P x)

theorem dir_eq {g : Grade} (hg : g ≠ .base) (P : Sec) (x : Fork → E) :
    g.dir P x = g.read P x :=
  pick_of_ne_base hg

/-- Probe along the pencil. -/
def path (g : Grade) (P : Sec) (x : Fork → E) (s : ℝ) : E :=
  x g.center + s • g.dir P x

theorem path_zero (g : Grade) (P : Sec) (x : Fork → E) : g.path P x 0 = x g.center := by
  rw [path, zero_smul, add_zero]

theorem path_tip (l : Prong) (P : Sec) (x : Fork → E) :
    (diff l).path P x (P.cost l) = x (.tip l) := by
  rw [path, dir_eq (by nofun), read_diff, center, chg, add_sub_cancel]

/-- The last pencil intersects the second pencil. -/
theorem path_meet (P : Sec) (x : Fork → E) :
    defect.path P x (-P.d) = (diff .snd).path P x (P.t * P.cost .snd) := by
  rw [path, path, dir_eq (by nofun), dir_eq (by nofun),
    neg_smul, mul_smul, read_defect, read_diff, center, center, P.bend_eq, neg_sub, add_sub_cancel]
  rfl

variable {G : Type*} [AddCommGroup G] [Module ℝ G]

theorem dir_map (g : Grade) (P : Sec) (L : E →ₗ[ℝ] G) (x : Fork → E) :
    g.dir P (fun b => L (x b)) = L (g.dir P x) := by
  by_cases e : g = .base
  · subst g; exact (map_zero L).symm
  rw [dir_eq e, dir_eq e, read_map]

@[simp] theorem dir_pair (g : Grade) (P : Sec) (x : Fork → E) (y : Fork → G) :
    g.dir P (fun b => (x b, y b)) = (g.dir P x, g.dir P y) := by
  cases g <;> rfl

theorem dir_apply {ι : Type*} (g : Grade) (P : Sec) (x : Fork → ι → E) (i : ι) :
    g.dir P x i = g.dir P (fun b => x b i) := by
  cases g <;> rfl

end Grade

namespace Pencil

section

variable {A : ℝ} {f : ℝ → R3}

/-- Smoothness needed along a probe. -/
abbrev Arc (A : ℝ) (f : ℝ → R3) :=
  JetBoundOn 2 1 1 f (closedBall 0 (1/4)) A

private theorem lip (h : Arc A f) {s : ℝ} (hs : ‖s‖ ≤ 1/4) :
    ‖f s - f 0‖ ≤ ‖s‖ * A := by
  rw [mul_comm]
  simpa only [sub_zero] using h.norm_sub_le_unit (by decide) (convex_closedBall ..)
    (mem_closedBall_zero_iff.mpr hs) (mem_closedBall_self (by norm_num))

end

/-! ## Bills -/

open Grade

variable {A : ℝ} {f : E → R3} {x : Fork → E}

private theorem change_le (sm : P.Small (1/4)) {l : Prong}
    (h : Arc A (fun s => f ((diff l).path P x s))) :
    ‖chg l (fun b => f (x b))‖ ≤ P.cost l * A := by
  have hs : ‖P.cost l‖ ≤ 1/4 := by
    rw [Real.norm_of_nonneg (P.cost_pos _).le]
    exact sm.cost _
  simpa only [path_tip, path_zero, Real.norm_of_nonneg (P.cost_pos _).le] using! lip h hs

theorem bill (sm : P.Small (1/4)) (x : Fork → E) (f : E → R3)
    (h : ∀ g : Grade, Arc A (fun s => f (g.path P x s))) :
    P.Bill (3 * A) (fun b => f (x b)) := by
  rw [show 3 * A = A + 2 * A by ring]
  refine P.of_chord _ (f (defect.path P x (-P.d))) (fun _ => change_le sm (h _)) ?_ ?_
  · have e : ‖-P.d‖ = P.d := by rw [norm_neg, Real.norm_of_nonneg P.d_pos.le]
    simpa only [path_zero, e] using! lip (h .defect) (e.trans_le sm.d)
  · rw [path_meet]
    have s := (Real.norm_of_nonneg (P.cost_pos _).le).trans_le (sm.cost .snd)
    rw [show P.t * P.cost .snd ^ 2 * (2 * A) = 2 * A * P.t * P.cost .snd ^ 2 by ring]
    simpa only [sub_zero, Real.norm_of_nonneg (P.cost_pos _).le, smul_eq_mul, zero_add,
      path_tip, path_zero] using! (h (.diff .snd)).chord_error (convex_closedBall ..)
        ⟨P.t_pos.le, P.t_le⟩ (mem_closedBall_self (by norm_num))
        (mem_closedBall_zero_iff.mpr s)

private theorem column (sm : P.Small (1/4)) (g : Grade)
    (h : ∀ r ≤ g, Arc A (fun s => f (r.path P x s))) :
    ‖g.read P (fun b => f (x b))‖ ≤ 3*A := by
  have h0 := h g le_rfl 0 (mem_closedBall_self (by norm_num))
  have a := le_mul_of_one_le_left h0.nonneg (show (1 : ℝ) ≤ 3 by norm_num)
  cases g with
  | base => simpa only [path_zero] using! h0.norm_le.trans a
  | diff l =>
    refine le_trans ?_ a
    exact (norm_inv_smul_le_iff (P.cost_pos l) ..).mpr (change_le sm (h _ le_rfl))
  | defect => exact (bill sm x f (fun r => h _ r.le_defect)).read (by nofun)

/-! ## Tests -/

abbrev disk := ball (0 : ℂ) 1

/-- Disk test for the one-dimensional-path condition. -/
def Disk (A : ℝ) (f : ℝ → R3) : Prop :=
  ∃ u : ℂ → V 3 ℂ, DifferentiableOn ℂ u disk ∧ (∀ z ∈ disk, ‖u z‖ ≤ A) ∧
    ∀ r : ℝ, ↑r ∈ disk → reVec ℂ (u r) = f r

namespace Disk

variable {w : ℝ → R3}

open Filter

private theorem four (h : Disk A w) : JetBoundOn 4 1 1 w (closedBall 0 (1/2)) (800000 * A) := by
  obtain ⟨u, hu, hb, he⟩ := h
  have a := (norm_nonneg _).trans (hb 0 (mem_ball_self one_pos))
  intro r hr
  let L := Complex.ofRealCLM
  let R : C3 →L[ℝ] R3 := reVec ℂ
  have Rle : ‖R‖ ≤ 1 :=
    R.opNorm_le_bound zero_le_one fun v => (norm_reVec_le v).trans_eq (one_mul _).symm
  have r0 : 0 < (1/2 : ℝ) := by norm_num
  have sub : ball (L r) (1/2) ⊆ disk := by
    refine ball_subset_ball' ?_
    rw [dist_zero_right]
    have : ‖L r‖ ≤ 1/2 := by simpa [L] using hr
    linarith
  have d := (Holo.contDiffOn isOpen_ball hu).contDiffAt
    (isOpen_ball.mem_nhds (sub (mem_ball_self r0)))
  refine ((jetAt_unit (A := 20^4 * A) (f := R ∘ u ∘ L) ?_ ?_).weaken ?_).congr ?_
  · exact (R.contDiff.contDiffAt.comp r
      ((d.restrict_scalars ℝ).comp r L.contDiff.contDiffAt)).of_le (by decide)
  · intro j hj
    refine (Holo.real_cauchy Complex.ofRealCLM_norm.le Rle r0 (hu.mono sub)
      (fun z hz => hb z (sub hz)) j).trans ?_
    apply mul_le_mul_of_nonneg_right _ a
    interval_cases j <;> norm_num
  · norm_num
    exact le_of_eq (by ring)
  · filter_upwards [L.continuous.continuousAt.eventually (ball_mem_nhds _ r0)]
      with r hr using (he _ (sub hr)).symm

theorem arc (h : Disk A w) : Arc (800000 * A) w :=
  (h.four.order (by decide)).subset (closedBall_subset_closedBall (by norm_num))

theorem arc_interp {B : ℝ} (h : Disk A w) (low : ∀ r, |r| < 1 → ‖w r‖ ≤ B) :
    Arc (4^2 * (interpCost 1 ^ 4 * √(B * (800000 * A)))) w := by
  intro r hr
  have sub : closedBall r (1/4) ⊆ closedBall 0 (1/2) := by
    apply closedBall_subset_closedBall'
    linarith [mem_closedBall.mp hr]
  have jets := (h.four.subset sub).shrink (show (1/4 : ℝ) ≤ 1 by norm_num)
  nth_rw 2 [show (1 : ℝ) = 4 * (1/4) by norm_num]
  refine (jets.interp_half (k := 2) (by norm_num) (ε := B) ?_).scale (by norm_num)
  intro t ht
  exact low t ((mem_closedBall_zero_iff.mp (sub ht)).trans_lt (by norm_num))

end Disk

/-! ## Recovering spatial jet bills by the same estimates -/

/-- Disk test holding for whole fields, through order `k`. -/
def Field (k : ℕ) (A : ℝ) (f : ℝ → R3 → R3) : Prop :=
  ∃ u : ℂ → R3 → V 3 ℂ, (∀ y, DifferentiableOn ℂ (fun z => u z y) disk) ∧
    (∀ z ∈ disk, JetBoundOn k 1 1 (u z) univ A) ∧
    ∀ r : ℝ, ↑r ∈ disk → ∀ y, reVec ℂ (u r y) = f r y

variable {kb kd k : ℕ}

namespace Field

variable {w : ℝ → R3 → R3}

theorem nonneg (h : Field k A w) : 0 ≤ A := by
  obtain ⟨_, _, hb, _⟩ := h
  exact (hb 0 (mem_ball_self one_pos)).nonneg univ_nonempty

private theorem smooth (h : Field k A w) {s : ℝ} (hs : |s| < 1) : ContDiff ℝ k (w s) := by
  obtain ⟨u, _, hb, he⟩ := h
  have sm : (s : ℂ) ∈ disk := by simpa [disk] using hs
  rw [← funext (he _ sm)]
  exact (reVec ℂ).contDiff.comp (hb _ sm).contDiff

private theorem probe (h : Field k A w) {j : ℕ} (hj : j ≤ k) (y : R3) (v : Fin j → R3) :
    Disk (A * j.factorial * ∏ i, ‖v i‖) (fun r => iteratedFDeriv ℝ j (w r) y v) := by
  obtain ⟨u, hu, hb, he⟩ := h
  have bd z (hz : z ∈ disk) l (hl : l ≤ k) x : ‖iteratedFDeriv ℝ l (u z) x‖ ≤ A * l.factorial := by
    simpa using (hb z hz x trivial).iter_le one_pos hl
  refine ⟨_, Holo.iterated_fiber isOpen_ball (fun z hz => (hb z hz).contDiff) bd hu hj y v,
    fun z hz => ((iteratedFDeriv ℝ j (u z) y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (bd z hz _ hj y) (by positivity)),
    fun r hr => ?_⟩
  have e : w r = reVec ℂ ∘ u r := (funext (he r hr)).symm
  dsimp only
  rw [e, (reVec ℂ).iteratedFDeriv_comp_left (hb _ hr y trivial).smooth (Nat.cast_le.mpr hj)]
  rfl

end Field

private theorem through {u : Fork → R3 → R3} (P : Sec) (g : Grade)
    (b : ContDiff ℝ k (u .base))
    (d : g ≠ .base → ∀ l, ContDiff ℝ k (u (.tip l)))
    (y : R3) (v : Fin k → R3) :
    ContDiff ℝ k (g.read P u) ∧
      iteratedFDeriv ℝ k (g.read P u) y v =
        g.read P (fun a => iteratedFDeriv ℝ k (u a) y v) := by
  by_cases hn : g = .base
  · subst g; exact ⟨b, rfl⟩
  refine g.read_on P (ContDiff ℝ k) (fun f => iteratedFDeriv ℝ k f y v) ?_ ?_ ?_
  · intro _ _ hf hh
    exact ⟨hf.sub hh, by rw [iteratedFDeriv_sub_apply hf.contDiffAt hh.contDiffAt]; rfl⟩
  · intro r _ hf
    exact ⟨hf.const_smul r, by rw [iteratedFDeriv_const_smul_apply hf.contDiffAt]; rfl⟩
  · exact fun
      | .base => b
      | .tip l => d hn l

abbrev charge (kb : ℕ) (A : ℝ) := (kb+1 : ℝ) * (3 * (800000 * A))

/-- Graded jet bills from holomorphic extension along each probe.
No need to pay spatial derivatives of the holomorphic family
beyond those billed, not even for the defect. -/
theorem jets (sm : P.Small (1/4)) (x : Fork → E) (w : E → R3 → R3)
    (hb : kd ≤ kb) (hd : k ≤ kd)
    (h : ∀ g : Grade, Field (g.pick kb kd k) A (fun s => w (g.path P x s))) :
    P.Jets kb kd k (charge kb A) (charge kb A) (fun a => w (x a)) univ := by
  refine .of_read fun g y _ => ?_
  let l := g.pick kb kd k
  rw [pick_self]
  let B := 3 * (800000 * A)
  have B0 : 0 ≤ B := by have := (h g).nonneg; unfold B; positivity
  have lb : l ≤ kb := pick_antitone hb hd g.base_le
  -- Grade read commutes with iterated differentiation at its assigned order.
  have comm (j) (hj : j ≤ l) :=
    through (u := fun a => w (x a)) (k := j) P g
      (by
        apply ContDiff.of_le (n := kb) _ (Nat.cast_le.mpr (hj.trans lb))
        simpa only [path_zero] using! (h .base).smooth (s := 0) (by simp))
      (by
        intro hn r
        have ld : l ≤ kd := by unfold l; cases g <;> first | contradiction | exact le_rfl | exact hd
        have hs : |P.cost r| < 1 :=
          ((abs_of_pos (P.cost_pos _)).trans_le (sm.cost r)).trans_lt (by norm_num)
        simpa only [path_tip] using! ((h (.diff r)).smooth hs).of_le (Nat.cast_le.mpr (hj.trans ld)))
      y
  refine (jetAt_of_terms (comm l le_rfl 0).1.contDiffAt (fun _ => B) ?_).weaken ?_
  · intro j hj
    refine (mul_le_mul_of_nonneg_left (c := B * j.factorial) ?_ (jetWeight_nonneg ..)).trans_eq ?_
    · refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      rw [(comm j hj v).2]
      refine (column (f := fun a => iteratedFDeriv ℝ j (w a) y v) sm g (fun r hr =>
        ((h r).probe (hj.trans (pick_antitone hb hd hr)) y v).arc)).trans_eq ?_
      unfold B; ring
    · simp [jetWeight]
      field_simp
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [charge]
    exact mul_le_mul_of_nonneg_right (by gcongr) B0

end Pencil
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

/-!
## Prices entering the chambers

Inside each chamber analysis, we enlarge secant units. Changes
(and defect) are cheap enough that their directions qualify
for pencil licenses. We can thus work **equally** on all columns
of the secant estimates. At the end we restore the units
(different in the two chambers).

Here also: grading on weather, and pricing the chamber score.
-/

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Analysis.AsymptoticField StableCascade.PhysicalCascade StableCascade.Mesh Set
open scoped Analysis.VectorCalculus.FastVector Analysis.NormEstimates.FastNormed

namespace Sec

variable {P : Sec} {A₀ A : ℝ}

theorem Bill.dir {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Fork → E} (h : P.Bill A x) (g : Grade) : ‖g.dir P x‖ ≤ A := by
  by_cases e : g = .base
  · subst g; exact (norm_zero.trans_le h.nonneg)
  rw [Grade.dir_eq e]
  exact h.read e

variable {kb kd k : ℕ} {f : Fork → R3 → R3}

theorem Jets.dir (h : P.Jets kb kd k A₀ A f univ) (g : Grade) :
    JetBoundOn (g.pick kb kd k) 1 1 (g.dir P f) univ A := by
  by_cases e : g = .base
  · subst g; exact fun _ _ => JetBoundAt.zero.weaken (h.nonneg univ_nonempty).2
  rw [Grade.dir_eq e]
  exact h.variation e

theorem Jets.center (h : P.Jets kb kd k A₀ A f univ) (hb : kd ≤ kb) (hd : k ≤ kd)
    (sm : P.Small (1/4)) (g : Grade) :
    JetBoundOn (g.pick kb kd k) 1 1 (f g.center) univ (A₀ + A) := by
  have a := (h.nonneg univ_nonempty).2
  have b := h.base.weaken (le_add_of_nonneg_right a)
  cases g with
  | base => exact b
  | diff _ => exact b.order hb
  | defect => exact ((h.tip hb _).order hd).weaken <| add_le_add le_rfl <|
      mul_le_of_le_one_left a ((sm.cost _).trans (by norm_num))

theorem small_of_quarter (sm : P.Small (1/4)) : P.Small 1 :=
  ⟨fun _ => (sm.cost _).trans (by norm_num), sm.d.trans (by norm_num)⟩

end Sec

open StableCascade.MemoryGeometry

variable [Scale] [p : Params] {i : ℕ}

/-- Collect through-grade estimates at player norms. -/
private theorem bell_bill {P : Sec} {A : ℝ} {x : Fork → RawBell i}
    (h : ∀ t, P.Jets (m+2) (m+1) m 1 A (fun r => x r t) univ) :
    P.Bill A x :=
  ⟨fun l => SmTime.norm_le_iff.mpr fun t =>
      SolX.norm_le_iff.mpr (((h t).diff l).order (by decide)),
    SmTime.norm_le_iff.mpr fun t => SolX.norm_le_iff.mpr (h t).defect⟩

variable [Separated p]

open VorticityPreparation.LocalizedVorticity in
theorem score [Rental] [Tropical.Funded i] {r} {S : MotionSchedule} {T : Set R3}
    (funds : (Rental.caps r i).Funds) (d : m+2 ≤ (Rental.caps r i).depth)
    (g : S.Performs ((Rental.caps r i).seated T)) {t} (ht : t ∈ S.I) :
    JetBoundOn (m+2) 1 1 (S.H t) univ (high 880 i) :=
  (g.regular.jets _ d t ht).weaken (by
    bank [tax_bound (Rental.caps r i) (by bank []) (k := m+2) (by decide)])

variable [Width] [Calendar] [Almanac] [Markers]
  [SlotSession] [Swept] [Intake] [Command]

-- Uniform setup needed by `bank`.
variable [Tropical.Funded i]

namespace Challenge

variable (c : Challenge i)

abbrev flint := c.P.scale (high 943 i) (scalePower_pos ..)
abbrev torch := c.P'.scale (high 929.9 i) (scalePower_pos ..)

theorem small_flint : c.flint.Small (1/4) := by
  constructor
  · intro l; unfold flint; simp only [Sec.scale]
    bank [c.small.cost l, c.P.cost_pos l]
  · unfold flint; simp only [Sec.scale]
    bank [c.small.d, c.P.d_pos]

theorem small_torch : c.torch.Small (1/4) := by
  constructor
  · intro l; unfold torch P' Sec.late; simp only [Sec.scale]
    bank [c.small.cost l, c.P.cost_pos l]
  · unfold torch P' Sec.late; simp only [Sec.scale]
    bank [c.small.d, c.P.d_pos]

end Challenge

variable {c : Challenge i}

namespace Horizon.Front

variable [ClimateLine] [Valve] [AmbientField.Climate]

omit [Tropical.Funded i] in
theorem flint (h : Front c) :
    c.flint.Bill (high 941 i)⁻¹ (fun b => (ClimateLine.fog (c.s b)).1) :=
  (bell_bill h.fog).relax (.into (by bank []) (by bank []))

omit [Tropical.Funded i] in
theorem flint_jets (h : Front c) (t) :
    c.flint.Jets (m+2) (m+1) m 1 (high 941 i)⁻¹
      (fun b => (ClimateLine.fog (c.s b)).1 t) univ :=
  (h.fog t).relax le_rfl (.into (by bank []) (by bank []))

omit [Tropical.Funded i] in
theorem torch (h : Front c) :
    c.torch.Bill (high 929.5 i)⁻¹ (fun b => ClimateLine.sky (c.s b)) :=
  ((bell_bill h.sky).prod h.scale).relax (.into (by bank []) (by bank []))

omit [Tropical.Funded i] in
theorem torch_jets (h : Front c) (t) :
    c.torch.Jets (m+2) (m+1) m 1 (high 929.5 i)⁻¹
      (fun b => (ClimateLine.sky (c.s b)).1 t) univ :=
  (h.sky t).relax le_rfl (.into (by bank []) (by bank []))

end Horizon.Front

namespace Relay

variable [TripFeed]

omit [Tropical.Funded i] in
theorem DockBill.flint [Arrival] (h : DockBill c) :
    c.flint.Cargo .late .accept c.kb c.kd (high 929.9 i) (high 941 i)⁻¹
      (fun b => Arrival.cargo (c.s b)) :=
  h.cargo.relax le_rfl (.into (by bank []) (by bank []))

omit [Tropical.Funded i] in
theorem SailBill.torch [Midpoint] (h : SailBill c) :
    c.torch.Cargo .early .pass (m+2) (m+1) (high 929.5 i) (high 929.5 i)⁻¹
      (fun b => Midpoint.cargo (c.s b)) :=
  h.cargo.relax le_rfl <|
    Sec.Relax.trans (Q := c.P') (N := 1)
      (.into (by bank []) (by bank [])) (.into (by bank []) (by bank []))

end Relay
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
