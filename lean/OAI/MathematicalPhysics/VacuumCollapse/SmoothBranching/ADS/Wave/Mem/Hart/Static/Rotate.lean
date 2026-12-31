module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static.Gap

/-!
# Radiality and anisotropy

Reflecting proof (ADS hmem). Parts:
- Turn: Main states under transverse orthogonal transformations
- Anis: Isotropy-breaking estimate
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped OTame ZoomCalc.KGrow
open ZoomCalc Pack
open scoped ComplexConjugate

/-!
## Turn — Main states under transverse orthogonal transformations

Reflecting proof, ADS hmem. We prove exact radiality on the primary
pair. We use the same argument to prepare the quantitative anisotropy
estimate in distant chambers. Orthogonal invariance of the templates
gives exact orthogonality for the differences; in estimating the source
terms, we can both center the trap and subtract the point approximation,
since scalar centers and point terms are orthogonally invariant.
-/

section Turn

open scoped Backing
variable [Zoom]

def twist (a : Y → Y) (w : Orbital) : Orbital := oPull a w - w

/-- Change in a pair potential, applied to the pulled receiver. -/
def turn (a : Y → Y) (s t : K) (w v : Orbital) : Orbital :=
  avgTrap s t w w (oPull a v) -
  avgTrap s t (oPull a w) (oPull a w) (oPull a v)

variable [Backing] {a : Y → Y} {s t : K} {w v : Orbital} {i j : Species}

theorem pull_ceil (hw : Ceil w) (ha : KOrth a) : Ceil (oPull a w) := by
  have e : cut (oPull a w) = oPull a (cut w) := kProj_orth hw.soft ha _
  rw [cut_eq hw] at e
  rw [← e]; exact cut_span (soft_oPull hw.soft ha)

theorem pull_sob (hw : SoftZ w) (ha : KOrth a) (j) : sob j (oPull a w) = sob j w :=
  sob_orth hw ha j

omit [Backing] in
theorem Match.pull (h : Match i w) (ha : KOrth a) : Match i (oPull a w) :=
  fun y => by simp only [oPull, Function.comp_apply, ha.linear.map_neg, h (a y)]

omit [Backing] in
theorem soft_twist (hw : SoftZ w) (ha : KOrth a) : SoftZ (twist a w) :=
  soft_sub (soft_oPull hw ha) hw

theorem twist_size (hw : SoftZ w) (ha : KOrth a) (j) :
    sob j (twist a w) ≲ₖ sob j w := by
  unfold twist
  otame [soft_oPull hw ha, pull_sob hw ha j]

section
variable (ha : KOrth a) (hw : SoftZ w) (hv : SoftZ v) (hs : s ≠ 0) (ht : t ≠ 0)
include ha hw hv hs ht

theorem soft_turn : SoftZ (turn a s t w v) :=
  soft_sub (soft_avgTrap hw hw (soft_oPull hv ha) hs ht)
    (soft_avgTrap (soft_oPull hw ha) (soft_oPull hw ha) (soft_oPull hv ha) hs ht)

theorem turn_small (mw : Match i w) (h : |s/t| ≤ 1)
    (bw : sob 8 w ≲ₖ 1) (bv : sob 10 v ≲ₖ 1) :
    sob 8 (turn a s t w v) ≲ₖ (s/t)^2 * sob 8 (twist a w) := by
  let x := oPull a w
  let y := oPull a v
  have hx := soft_oPull hw ha
  have hy := soft_oPull hv ha
  have mx := mw.pull ha
  have hz := soft_twist hw ha
  have mz : Match i (twist a w) := mx.sub mw
  rw [show turn a s t w v =
    -(shade0 s t (twist a w) w y + shade0 s t x (twist a w) y) by
      rw [twist, shade0_sub_w, shade0_sub_v, add_comm, sub_add_sub_cancel,
        neg_sub, shade0, shade0]
      unfold x
      rw [centerOne_pull hw hw ha ht, sub_sub_sub_cancel_right]
      rfl]
  have q := sob_shade0 hz hw hy hs ht (mz.twin mw) h 8
  have r := sob_shade0 hx hz hy hs ht (mx.twin mz) h 8
  rw [show max 8 4 = 8 from rfl] at q r
  otame [soft_shade0 hz hw hy hs ht, soft_shade0 hx hz hy hs ht, q, r, bw, bv,
    pull_sob hw ha 8, pull_sob hv ha 10]

end

/-! ### Active chamber -/

def Δ (u : States) (a : Y → Y) (i : Species) : K := sob 8 (twist a (u i 0))

def action (p : Pairing) (u : States) (a : Y → Y) (i j : Species) : Orbital :=
  mass p j • turn a (rad p i) (rad p j) (u j 0) (u i 0)

/-- Size of anisotropy. -/
def axisScale := mu / halo^2

omit [Backing] in
theorem axis_pos : 0 < axisScale := div_pos mu_pos (pow_pos halo_pos _)

local notation "N" => Species.narrow
local notation "B" => Species.broad

theorem ground_pull (ha : KOrth a) : oPull a Point.ground = Point.ground :=
  funext fun y => Point.Spectral.radial (ha y y)

theorem main_pull (ha : KOrth a) (b) :
    oPull a (Species.main b).template = (Species.main b).template := by
  cases b
  · funext y
    change squeezed (a y) = squeezed y
    rw [squeezed, squeezed, ha]
  · exact ground_pull ha

namespace Full

variable {P : Bool} {p : Pairing} {u : States} (h : Full P p u) (ha : KOrth a)
include h ha

theorem soft_action (hi : i ∈ active P) (hj : j ∈ active P) :
    SoftZ (action p u a i j) :=
  soft_real (soft_turn ha (h.soft hj 0) (h.soft hi 0)
    (h.rad_pos hi).ne' (h.rad_pos hj).ne') _

theorem D_twist (hi : i ∈ active P) :
    p.diagonal P u i 0 (twist a (u i 0)) = ∑ j ∈ opp P i.side, action p u a i j := by
  have x := h.soft hi 0
  have op v (hv : SoftZ v) : p.op P u i 0 v =
      ∑ j ∈ opp P i.side, mass p j • avgTrap (rad p i) (rad p j) (u j 0) (u j 0) v :=
    h.potential (h.rad_pos hi) (h.rad_exact hi).price hv
  rw [twist, (h.diag_form hi 0).linear.map_sub (soft_oPull x ha) x,
    h.null hi, sub_zero, Pairing.diagonal, ← oPull_smul,
    ← h.exact_sol.station hi, op _ (soft_oPull x ha), op _ x,
    oPull_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have y := h.soft (opp_active hj) 0
  rw [action, turn, smul_sub, avgTrap_pull y y x
    (h.rad_pos hi).ne' (h.rad_pos (opp_active hj)).ne' ha, oPull_smul]

theorem twist_ceil (hi : i ∈ active P) : Ceil (twist a (u i 0)) :=
  (pull_ceil (h.gal hi 0) ha).sub (h.gal hi 0)

theorem twist_orth (b) :
    kip2 (Species.main b).template (twist a (u (.main b) 0)) = 0 := by
  have e := kip2_oPull (Species.main b).template_soft (h.soft (main_active _ b) 0) ha
  rw [main_pull ha] at e
  rw [twist, kip2_sub_right, e, sub_self]

theorem twist_control (b) :
    let i := Species.main b
    Δ u a i ≲ₖ sob 8 (p.diagonal P u i 0 (twist a (u i 0))) / tau p i := by
  intro i
  have hi := main_active P b
  have gv := h.twist_ceil ha hi
  have g := (h.up 8).control hi (enough _) gv (.all (by cases b <;> rfl) _)
  rw [h.twist_orth ha, KC.abs_zero, zero_add] at g
  unfold Δ
  otame [g, (h.diag_form hi 0).soft gv.soft]

theorem delta_bound (hi : i ∈ active P) : Δ u a i ≲ₖ 1 :=
  (twist_size (h.soft hi 0) ha _).trans (h.sob_bound hi 8)

theorem delta_tiny (hi : i ∈ active P) (fixed : oPull a i.template = i.template) :
    Δ u a i ≺ₖ 1 := by
  have t := (twist_size (soft_sub (h.soft hi _) i.template_soft) ha 8).trans_strict
    (h.good hi |>.approx 8)
  rw [twist, oPull_sub, fixed, sub_sub_sub_cancel_right] at t
  exact t

theorem action_short (hi : i ∈ active P) (hj : j ∈ active P)
    (r : rad p i ≺ₖ rad p j) :
    sob 8 (action p u a i j) ≲ₖ mass p j * (rad p i / rad p j)^2 * Δ u a j := by
  have b : |rad p i / rad p j| ≤ 1 := by kgrow [r]
  unfold action Δ
  otame [soft_turn ha (h.soft hj 0) (h.soft hi 0) (h.rad_pos hi).ne' (h.rad_pos hj).ne',
    turn_small ha (h.soft hj 0) (h.soft hi 0) (h.rad_pos hi).ne' (h.rad_pos hj).ne'
      (h.match_species hj _) b (h.sob_bound hj 8) (h.sob_bound hi 10)]

theorem action_narrow :
    sob 8 (action p u a N B) ≲ₖ tau p N * Δ u a B := by
  have r : rad p N ≺ₖ rad p B := h.narrow_regime
  refine (h.action_short ha (narrow_active _) (broad_active _) r).trans ?_
  rw [show tau p N = (rad p N / rad p B)^2 from rfl]
  otame [h.mass_bound (broad_active _)]

theorem action_broad : sob 8 (action p u a B N) ≺ₖ₀ Δ u a N := by
  have i := broad_active P
  have j := narrow_active P
  have opp : N ∈ Static.opp P (B).side := opp_main _ true
  let w := u N 0
  let x := oPull a w
  let y := oPull a (u B 0)
  have w0 := h.soft j 0
  have y0 := soft_oPull (h.soft i 0) ha
  have bw := h.sob_bound j 8
  have bx : sob 8 x ≲ₖ 1 := (pull_sob w0 ha 8).symm ▸ bw
  have by' : sob (8+2) y ≲ₖ 1 := (pull_sob (h.soft i 0) ha _).symm ▸ (h.sob_bound i (8+2))
  have mw := h.match_species j 0
  have g := h.term_pair i opp w0 (soft_oPull w0 ha) y0 mw (mw.pull ha) (by decide)
    (by decide) bw bx (mass p N) (mass p N)
  have e : action p u a B N = mass p N • term p B N w w y - mass p N • term p B N x x y := by
    rw [← smul_sub, term, term, ite_eq_right (by decide), ite_eq_right (by decide), shade, shade]
    have ne : kip2 x x = kip2 w w := kip2_oPull w0 w0 ha
    rw [ne, sub_sub_sub_cancel_right]
    rfl
  have d : sob 8 (w - x) = Δ u a N := by rw [← neg_sub x w, sob_neg]; rfl
  rw [e]
  rw [sub_self, d] at g
  otame [g, by', h.mix_small i (by decide) opp]

theorem primary_delta (e : P = true) : Δ u a N = 0 ∧ Δ u a B = 0 := by
  subst P
  have n : Δ u a N ≲ₖ Δ u a B := by
    refine (h.twist_control ha false).trans ?_
    change sob 8 (p.diagonal true u N 0 (twist a (u N 0))) / tau p N ≲ₖ _
    rw [h.D_twist ha (narrow_active _), sum_opp_true]
    change sob 8 (action p u a N B) / tau p N ≲ₖ _
    otame [h.action_narrow ha, h.tau_pos N]
  have b : Δ u a B ≺ₖ₀ Δ u a N := by
    have g := h.twist_control ha true
    change Δ u a B ≲ₖ sob 8 (p.diagonal true u B 0 (twist a (u B 0))) / 1 at g
    rw [h.D_twist ha (broad_active _), sum_opp_true, div_one] at g
    exact g.trans_little (h.action_broad ha)
  constructor <;> kgrow [n, b]

end Full

omit [Backing] in
theorem via_reflection {x y : Y} (e : pairZ x x = pairZ y y) :
    ∃ a, KOrth a ∧ a x = y := by
  rcases eq_or_ne x y with rfl | ne
  · exact ⟨id, fun _ _ => rfl, rfl⟩
  let d := x - y
  have nz : pairZ d d ≠ 0 := pairZ_self_eq_zero.not.mpr (sub_ne_zero.mpr ne)
  refine ⟨fun z => z - (2 * pairZ z d / pairZ d d) • d, ?_, ?_⟩
  · intro z t
    simp only [pairZ_sub_left, pairZ_sub_right, pairZ_smul_right, pairZ_smul_left]
    rw [pairZ_comm d t]
    field_simp
    ring
  · have : 2 * pairZ x d = pairZ d d := by
      simp only [d, pairZ_sub_left, pairZ_sub_right, pairZ_comm y x, e]
      ring
    dsimp only
    rw [this, div_self nz, one_smul, show d = x - y from rfl, sub_sub_cancel]

theorem Full.radial {p : Pairing} {u} (h : Full true p u) (b)
    {x y : Y} (e : pairZ x x = pairZ y y) :
    u (.main b) 0 x = u (.main b) 0 y := by
  obtain ⟨a, ha, rfl⟩ := via_reflection e
  have p := h.primary_delta ha rfl
  have z : Δ u a (.main b) = 0 := by cases b; exact p.1; exact p.2
  have s := (sob_eq_zero (h.twist_ceil ha (main_active _ b)).soft 8).mp z
  exact (congrFun (sub_eq_zero.mp s) x).symm

/-! ### Distant chambers -/

local notation "O" => Species.outer

namespace Full
variable {p : Pairing} {u} (h : Full false p u)
include h

omit [Backing] in
theorem screen_small : rad p B ≐ₖ 1 := by
  change p.screen ≐ₖ 1
  kgrow [h.S.unit rfl, tol_tiny]

omit [Backing] in
theorem from_outer (b o) : rad p (.main b) ≺ₖ rad p (.outer o) := by
  kgrow [h.rad_main b, h.rad_outer rfl o, halo_mist]

omit [Backing] in
theorem outer_scale (b o) :
    mass p (O o) * (rad p (.main b) / rad p (O o))^2 ≐ₖ tau p (.main b) * axisScale := by
  unfold axisScale
  have t : (rad p (.main b))^2 ≐ₖ tau p (.main b) := by
    cases b
    · change (rad p N)^2 ≐ₖ p.ratio^2
      have e : rad p N = p.ratio * rad p B := h.S.narrow_eq
      kgrow [e, h.screen_small]
    · change (rad p B)^2 ≐ₖ 1
      kgrow [h.screen_small]
  kgrow [h.mass_outer rfl o, h.rad_outer rfl o, t]

variable (ha : KOrth a)
include ha

theorem action_outer (b o) :
    sob 8 (action p u a (.main b) (.outer o)) ≲ₖ tau p (.main b) * axisScale :=
  let i := main_active false b
  let j := outer_active o
  (h.action_short ha i j (h.from_outer b o)).trans
    (by otame [h.outer_scale b o, h.delta_bound ha j])

theorem main_delta :
    Δ u a N ≲ₖ axisScale ∧ Δ u a B ≲ₖ axisScale := by
  have aux b :
      let i := Species.main b
      Δ u a i ≲ₖ sob 8 (action p u a i (.main (!b))) / tau p i + axisScale := by
    intro i
    have hi := main_active false b
    refine (h.twist_control ha b).trans ?_
    rw [h.D_twist ha hi, show i.side = b by unfold i; cases b <;> rfl, sum_opp_false]
    let r := (!b, false)
    let c := (!b, true)
    otame [h.action_outer ha b r, h.action_outer ha b c,
      h.soft_action ha hi (main_active _ (!b)),
      h.soft_action ha hi (outer_active r), h.soft_action ha hi (outer_active c),
      h.tau_pos i, axis_pos]
  have n := aux false
  have b := aux true
  dsimp [Species.main] at n b
  rw [show tau p B = 1 from rfl, div_one] at b
  constructor <;> otame [n, b, h.action_broad ha, h.action_narrow ha, h.tau_pos N]

/-- Only the Cartesian source remains at leading order. -/
theorem cartesian :
    sob 8 (p.diagonal false u B 0 (twist a (u B 0)) -
      action p u a B (O (false, true))) ≺ₖ axisScale := by
  have i := broad_active false
  have r := outer_active (false, false)
  rw [h.D_twist ha i, sum_opp_false, ← add_assoc]
  change sob 8 (action p u a B N + action p u a B (O (false, false)) +
    action p u a B (O (false, true)) - _) ≺ₖ _
  rw [add_sub_cancel_right]
  have d := h.delta_tiny ha r (ground_pull ha)
  have s := h.outer_scale true (false, false)
  dsimp [Species.main] at s
  rw [show tau p B = 1 from rfl, one_mul] at s
  otame [h.action_broad ha, (h.main_delta ha).1, d, s,
    h.action_short ha i r (h.from_outer true _), axis_pos, h.soft_action ha i r,
    h.soft_action ha i (narrow_active _)]

end Full

end Turn

/-!
## Anis — Isotropy-breaking estimate

Reflecting proof, ADS hmem. Quantitative orbital anisotropy at the
broad species. The estimate must have a constant independent of all
cube parameters, even the kit: we need to track precisely the
quadratic suppression in source width (up to universal multiplicative
constant). Only one pair action is left at the leading scale after
the estimates of `Turn`. Here we supply:

* a compactness argument for that action alone;
* uniform coercivity using a single reference configuration
  (all broad diagonal blocks differ by negligible terms).
-/

section Anis

open scoped Backing
variable [Zoom] [Backing]

namespace Anis
open scoped OClear
open Construction

local notation "B" => Species.broad
local notation "C" => Species.outer (false, true)

omit [Backing] in
theorem compact_interval (l r : K) : CompactZ (Set.Icc l r) :=
  let ⟨_, h, g⟩ := rep_Icc l r
  ⟨_, fun {_} => h _, fun {a} ha => (g a ha).imp fun _ H => H.symm⟩

theorem max_bound {A X : Type} [Reps A X] {s : Set A} {f : A → K}
    (k : CompactZ s) (l : LiftsOn f s) (b : ∀ x ∈ s, f x ≲ₖ 1) :
    ∃ m, 0 ≤ m ∧ m ≲ₖ 1 ∧ ∀ x ∈ s, f x ≤ m := by
  rcases s.eq_empty_or_nonempty with rfl | ne
  · exact ⟨0, le_rfl, .zero, fun _ hx => hx.elim⟩
  obtain ⟨x, hx, h⟩ := k.exists_isMaxOn ne l
  exact ⟨|f x|, abs_nonneg _, by otame [b x hx],
    fun y hy => (h hy).trans (le_abs_self _)⟩

/-! ### Uniform action estimate -/

def target (p : Pairing) : K := mass p C * (rad p B / rad p C)^2

def domain : Set (K × K × Params) :=
  Set.Icc (1/2) 2 ×ˢ Set.Icc 2 (halo^2) ×ˢ box 12

def read (x : K × K × Params) : K :=
  sob 8 (turn flipXY x.1 x.2.1 (states x.2.2 C 0) (states x.2.2 B 0)) / (x.1 / x.2.1)^2

omit [Backing] in
theorem widths {x} (h : x ∈ domain) :
    x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ |x.1 / x.2.1| ≤ 1 := by
  have a : 0 < x.1 := lt_of_lt_of_le (by norm_num) h.1.1
  have b : 0 < x.2.1 := lt_of_lt_of_le (by norm_num) h.2.1.1
  rw [abs_of_pos (div_pos a b)]
  exact ⟨a.ne', b.ne', (div_le_one b).mpr (h.1.2.trans h.2.1.1)⟩

theorem read_lifts : LiftsOn read domain := by
  have s x (h : x ∈ domain) := (widths h).1
  have t x (h : x ∈ domain) := (widths h).2.1
  have price x (h : x ∈ domain) : Price 0 (x.1 / x.2.1) := by kgrow [(widths h).2.2]
  have c i : ClearOn 10 (fun x => states x.2.2 i 0) domain :=
    (states_clear _ _).comp (by oclear) (fun _ hx => hx.2.2)
  have w := (c C).pull flip_orth
  have v := (c B).pull flip_orth
  have z := ((c C).avg_trap (c C) v (by oclear) (by oclear) s t (by norm_num) price).sub
    (w.avg_trap w v (by oclear) (by oclear) s t (by norm_num) price)
  exact (z.lifts_sob _).div (by oclear) fun x h => pow_ne_zero _ (div_ne_zero (s _ h) (t _ h))

theorem read_bound x (h : x ∈ domain) : read x ≲ₖ 1 := by
  obtain ⟨s, t, l⟩ := widths h
  have g i := (gal h.2.2 i).soft
  have b i j (hj : j ≤ 12) : sob j (states x.2.2 i 0) ≲ₖ 1 := by
    refine (sob_weaker (g i) hj).trans ?_
    rw [← sub_add_cancel (states x.2.2 i 0) i.template]
    otame [g i, i.template_soft, near h.2.2 i, radius_small i, i.template_sob 12]
  have z := b C 8 (by decide)
  have e := turn_small flip_orth (g C) (g B) s t
    (center_match (sym ..).centered) l z (b B 10 (by decide))
  unfold read
  otame [e, z, twist_size (g C) flip_orth 8]

theorem target_bound :
    ∃ m, 0 ≤ m ∧ m ≲ₖ 1 ∧ ∀ {p u}, Full false p u →
      sob 8 (action p u flipXY B C) ≤ m * target p := by
  have k : CompactZ domain :=
    (compact_interval ..).prod ((compact_interval ..).prod (compact _))
  obtain ⟨m, m0, mb, v⟩ := max_bound k read_lifts read_bound
  refine ⟨m, m0, mb, ?_⟩
  intro p u h
  have i := broad_active false
  have j := outer_active (false, true)
  have x : rad p B - 1 ≲ₖ tol := h.S.unit rfl
  have a : rad p B ∈ Set.Icc (1/2) 2 := by
    have l : |rad p B - 1| ≤ 1/2 := le_of_little (by otame [x, tol_tiny]) (by norm_num)
    constructor <;> linarith only [(abs_le.mp l).1, (abs_le.mp l).2]
  have b : rad p C ∈ Set.Icc 2 (halo^2) := by
    constructor <;> kgrow [h.rad_outer rfl (false, true), halo_mist, h.rad_pos j]
  have l := v (rad p B, rad p C, pick false p) ⟨a, b, (pick_minim h.S).mem⟩
  have eq := full (solves h.S h.unif)
  dsimp only [read] at l
  rw [eq.unique h.toRest i, eq.unique h.toRest j,
    div_le_iff₀ (pow_pos (div_pos (h.rad_pos i) (h.rad_pos j)) _)] at l
  rw [action, sob_smulK, abs_of_pos (h.mass_pos j), target, mul_left_comm]
  exact mul_le_mul_of_nonneg_left l (h.mass_pos j).le

/-! ### Uniform cost to invert -/

variable {p p' : Pairing} {u u' : States} {v : Orbital}

def loss (p : Pairing) (u : States) (v : Orbital) : K :=
  (kip2 Point.ground v).abs + sob 8 (p.diagonal false u B 0 v)

omit [Backing] in
theorem loss_nn (p u v) : 0 ≤ loss p u v :=
  add_nonneg (KC.abs_nonneg _) (sob_nonneg ..)

theorem inverse_base (h : Full false p u) :
    ∃ m, 0 ≤ m ∧ m ≲ₖ 1 ∧ ∀ {v}, Ceil v → sob 8 v ≤ m * loss p u v := by
  have b := broad_active false
  have f := h.diag_form b 0
  let s := {v : MapZ Y KC | Ceil v ∧ sob 8 v = 1}
  have k : CompactZ s := compact_gal_sphere _ _ _
  have a := span_clear (s := s) (fun _ hx => hx.1)
  have l : LiftsOn (fun v => loss p u v.val) s := by
    have g : Band 10 Point.ground := band_ceiling (template_ceil B)
    unfold loss
    oclear (width := 10) [f.clear le_rfl a]
  have size v (hv : v ∈ s) : 1 ≲ₖ loss p u v.val := by
    have e := h.control b (enough_even (by decide : 8 ≤ 12) (by decide)) hv.1 (.all rfl _)
    rw [hv.2, show tau p B = 1 from rfl, div_one, show (B).template = Point.ground from rfl] at e
    unfold loss
    otame [e, f.soft hv.1.soft]
  have pos v (hv : v ∈ s) : 0 < loss p u v.val := by
    kgrow [size v hv, loss_nn p u v.val]
  obtain ⟨m, mp, mb, inv⟩ := max_bound k ((LiftsOn.const 1).div l (fun v hv => (pos v hv).ne'))
    (fun v hv => by otame [size v hv])
  refine ⟨m, mp, mb, ?_⟩
  intro v gv
  rcases (sob_nonneg 8 v).eq_or_lt with z | t
  · exact z.symm.trans_le (mul_nonneg mp (loss_nn ..))
  let c := (sob 8 v)⁻¹
  have cp : 0 < c := inv_pos.mpr t
  have w := gv.smulK c
  have e : c * sob 8 v = 1 := inv_mul_cancel₀ t.ne'
  let x : MapZ Y KC := ⟨_, w.soft.lifts⟩
  have hx : x ∈ s := ⟨w, by change sob 8 (c • v) = _; rwa [sob_smulK, abs_of_pos cp]⟩
  apply (mul_le_mul_iff_right₀ cp).mp
  have z := (div_le_iff₀ (pos x hx)).mp (inv x hx)
  rw [e, mul_left_comm]
  convert z using 2
  change c * loss p u v = loss p u (c • v)
  rw [loss, loss, kip2_real_right, KC.smul_def, KC.abs_mul, KC.abs_ofK,
    f.linear.map_real gv.soft, sob_smulK, abs_of_pos cp, mul_add]

theorem broad_close (h : Full false p u) (hv : SoftZ v) :
    sob 8 (p.diagonal false u B 0 v - background B v) ≺ₖ₀ sob 8 v := by
  have b := broad_active false
  have e := h.far_bound h.broad_regime 0 hv (by decide : 8 ≤ 12) (by decide)
  have s := (h.far_form h.broad_regime 0).soft hv
  rw [h.diagonal b, show tau p B = 1 from rfl, one_smul, scaled, background, ite_eq_right (by decide),
    ite_eq_right (by decide), shift, sub_right_comm, sub_sub_sub_cancel_right]
  change sob 8 (p.farTarget false u true _ _ v - Point.H v - _) ≺ₖ₀ _
  otame [Point.Kernel.soft_H hv, e, h.eta_tiny b, h.broad_regime.tiny]

theorem uniform_inverse :
    ∃ m, 0 ≤ m ∧ m ≲ₖ 1 ∧ ∀ {p u}, Full false p u → ∀ {v}, Ceil v →
      sob 8 v ≤ m * loss p u v := by
  by_cases z : ∃ p u, Full false p u
  · obtain ⟨p', u', g⟩ := z
    obtain ⟨m, mp, mb, l⟩ := inverse_base g
    refine ⟨2*m, by positivity, by otame [mb], ?_⟩
    intro p u h v gv
    have b := broad_active false
    let x := p'.diagonal false u' B 0 v
    let y := p.diagonal false u B 0 v
    have sx : SoftZ x := (g.diag_form b 0).soft gv.soft
    have sy : SoftZ y := (h.diag_form b 0).soft gv.soft
    have sb : SoftZ (background B v) :=
      soft_sub (Point.Kernel.soft_H gv.soft) (soft_real gv.soft _)
    have d : m * sob 8 (x - y) ≤ sob 8 v / 2 := by
      rw [← sub_sub_sub_cancel_right x y (background B v)]
      refine (le_abs_self _).trans (le_of_little ?_ (by have := sob_nonneg 8 v; positivity))
      otame [broad_close h gv.soft, broad_close g gv.soft, mb]
    have r := sob_add_le (soft_sub sx sy) sy 8
    rw [sub_add_cancel] at r
    have t : loss p' u' v ≤ loss p u v + sob 8 (x - y) := by
      rw [loss, loss, add_assoc, add_comm _ (sob 8 (_ - _))]
      exact add_le_add le_rfl r
    linarith only [mul_le_mul_of_nonneg_left t mp, d, l gv]
  · exact ⟨0, le_rfl, .zero, fun h => (z ⟨_, _, h⟩).elim⟩

theorem final_width :
    ∃ m, 0 ≤ m ∧ m ≲ₖ 1 ∧ ∀ {p u}, Full false p u →
      sob 8 (anis u) ≤ m * target p := by
  obtain ⟨i, ip, ib, inv⟩ := uniform_inverse
  obtain ⟨m, mp, mb, act⟩ := target_bound
  refine ⟨i*(1+m), by positivity, by otame [ib, mb], ?_⟩
  intro p u h
  have v := h.twist_ceil flip_orth (broad_active _)
  rw [show anis u = -twist flipXY (u B 0) from (neg_sub ..).symm,
    sob_neg, mul_assoc]
  refine (inv h v).trans (mul_le_mul_of_nonneg_left ?_ ip)
  have b := broad_active false
  have c := outer_active (false, true)
  have e := h.twist_orth flip_orth true
  dsimp [Species.main, Species.template] at e
  have t : target p ≐ₖ axisScale := by
    have s := h.outer_scale true (false, true)
    dsimp [Species.main] at s
    rwa [show tau p B = 1 from rfl, one_mul] at s
  have tp : 0 ≤ target p := mul_nonneg (h.mass_pos c).le (sq_nonneg _)
  rw [loss, e, KC.abs_zero, zero_add, add_mul, one_mul]
  have z := h.soft_action flip_orth b c
  have r := sob_add_le (soft_sub ((h.diag_form b 0).soft v.soft) z) z 8
  rw [sub_add_cancel] at r
  exact r.trans (add_le_add ((le_abs_self _).trans
    (le_of_little (by otame [h.cartesian flip_orth, t]) tp)) (act h))

end Anis

/-! ### Kit metric -/

section
omit [Backing]
variable {k : Kit} {f : Species → K} {z : K}

theorem kit_outer_mass (o) :
    mass (k.uniform f z) (.outer o) = mu * k.weight z o := rfl

theorem kit_outer_rad (hk : k.Plain) (hf : k.Tuned f) (hz : z ≺ₖ 1) (o) :
    rad (k.uniform f z) (.outer o) - halo * k.α o ≺ₖ halo := by
  let c : Parameters := ⟨k, |z|, 1⟩
  have hm : |z| ≺ₖ 1 := by kgrow [hz]
  have e : rad (k.uniform f z) (.outer o) - halo * k.α o ≲ₖ tol * (halo * k.α o) :=
    (Parameters.Distant.uniform (c := c) hf le_rfl).width_aim ⟨hk, hm⟩ (outer_active o) 0
  kgrow [e, hk.scale o, tol_tiny, halo_pos]

theorem kit_target (hk : k.Plain) (hf : k.Tuned f) (hz : z ≺ₖ 1) :
    Anis.target (k.uniform f z) ≤
      16 * axisScale * (k.b (false, true) / k.α (false, true)^2) := by
  let p := k.uniform f z
  let o : Outer := (false, true)
  have s := hk.sound hf hz
  have a : 0 < halo * k.α o := mul_pos halo_pos (hk.scale_pos _)
  have h : (halo * k.α o)/2 ≤ rad p (.outer o) := by
    have l : |rad p (.outer o) - halo*k.α o| ≤ halo*k.α o/2 := by
      unfold p
      kgrow [kit_outer_rad hk hf hz o, hk.scale o, a]
    linarith only [(abs_le.mp l).1]
  have r : p.screen ≤ 2 := by
    have l : p.screen - 1 ≤ 1 := by unfold p; kgrow [s.unit rfl, tol_tiny]
    linarith only [l]
  have l := div_le_div₀ (by norm_num) r (by positivity) h
  have n : 0 ≤ p.screen / rad p (.outer o) :=
    div_nonneg s.screen_pos.le (le_trans (by positivity) h)
  have m : mass p (.outer o) = mu * k.b o := by
    simp [p, kit_outer_mass, Kit.weight, o, tunedOuter]
  change mass p (.outer o) * (p.screen / rad p (.outer o))^2 ≤
    16 * axisScale * (k.b o / k.α o^2)
  rw [m]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n l 2)
    (mul_pos mu_pos (hk.weight_pos o)).le).trans ?_
  rw [div_div_eq_mul_div, axisScale, div_pow, mul_pow halo, ← div_div]
  exact le_of_eq (by ring)

end

theorem anis_bound :
    ∃ C : ℝ, ∀ {k : Kit} {f z u},
      k.Plain → k.Tuned f → z ≺ₖ 1 → Unmod false (k.uniform f z) u →
      sob 8 (anis u) ≤ K.real C * (mu / halo ^ 2) * (k.b (false, true) / k.α (false, true)^2) := by
  obtain ⟨m, mp, mb, l⟩ := Anis.final_width
  obtain ⟨c, e⟩ := kbound_one_iff.mp (show 16 * m ≲ₖ 1 by otame [mb])
  refine ⟨c, fun hk hf hz hu => (l (full hu)).trans
    ((mul_le_mul_of_nonneg_left (kit_target hk hf hz) mp).trans ?_)⟩
  rw [← mul_assoc, ← mul_assoc, mul_comm m 16]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans e) axis_pos.le)
    (div_nonneg (hk.weight_pos _).le (sq_nonneg _))

end Anis

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static
