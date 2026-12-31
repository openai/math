module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Site
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.Calculus.JetBounds.VectorCalculus

/-! # Instantaneous comparison (Paper IV, §§GH.s & GH.e)

In each column of a rig the model velocity is the finite sum of the
body velocities, placed in epoch coordinates. There are no inactive
velocity contributions installed at the top. We show:

* model size, peaks and seed estimates;
* residual curl bounds on-shell at every site imply curl agreement
  on the GH recovery ball;
* velocity agreement with the model on the GH active ball implies
  agreement with the single-site prediction at every active site,
  by the two transfer estimates of §GH.e.

These are the spatial comparisons at one mesh node. Input tests are
in raw site units.
-/

open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Panel

open scoped FastVector Real

@[expose] public section

variable {C : Type} (g : Panel C) (p : GeoBudget) (f : ℕ → Frame)

structure Good : Prop where
  placed : g.knots.Placed p.n p.B p.W f
  ok : ∀ a ≤ p.W, (g a).OK p a
  adjacent : ∀ a < p.W, Site.Adjacent p (g (a+1)) (g a)

def Aimed (u : R3 → R3) : Prop :=
  ∀ a ≤ p.W, (g a).Aimed ((f a).vel u)

/-- Model velocity in epoch units. -/
def field : R3 → R3 :=
  ∑ a ∈ Finset.range (p.W+1), (f a).symm.pull (g a).b

end

open Set PhysicalRecovery StableCascade.Frame

variable {C : Type} {g : Panel C} {p : GeoBudget} {f : ℕ → Frame}
variable {a b : ℕ} {X : R3}

local notation:max "x[" a "][" X "]" => space (Frame.symm (f a)) X

open Trop (Trigger)

@[local trop_rule]
theorem payD (x : R3) : Trop.Trigger (d x) (1 ≤ d x ∧ ‖x‖ ≤ d x) :=
  ⟨one_le_d x, le_add_of_nonneg_left zero_le_one⟩

@[local trop_rule]
theorem payB (p : Param) : Trop.Trigger p.B (100 ≤ p.B) := p.B_lb

@[local trop_rule]
theorem payL (F : Frame) : Trop.Trigger F.l (0 < F.l) := F.pos

@[local trop_rule]
theorem payHill (p : Param) (x) : Trigger (p.hill x) (d x ≤ p.hill x) := p.d_le x

theorem n_pow (p : GeoBudget) (hab : a ≤ b) : p.n ^ a ≤ p.n ^ b :=
  pow_le_pow_right₀ (le_trans (by norm_num) p.n_lb) hab

theorem n_pow_pos (p : GeoBudget) (a : ℕ) : 0 < p.n ^ a :=
  pow_pos (lt_of_lt_of_le (by norm_num) p.n_lb) _

public theorem width (p : GeoBudget) : (p.W : ℝ) + 1 ≤ p.B := by
  have h : (p.W : ℝ) + 1 ≤ 2 ^ p.W := by exact_mod_cast Nat.lt_two_pow_self (n := p.W)
  exact h.trans p.width

namespace Good

/-! ## Zone geometry

Use `x[a][X]` for the local coordinates in age `a`. We compare `d X`
to site length using the current center of age 0: it's small in epoch
coordinates; belongs to each age's base (`young`); is separated
from their zones at their respective scales (age > 0).
-/

variable (h : g.Good p f)
include h

theorem link (ha : a < p.W) : f a = (f (a+1)).comp (g (a+1)).arm :=
  h.placed.link a ha

public theorem inward (ha : a < p.W) :
    x[a+1][X] = (g (a+1)).arm.space x[a][X] := by
  rw [h.link ha, symm_comp, space_comp, space_space_symm]

theorem outward (ha : a < p.W) :
    x[a][X] = (g (a+1)).arm.symm.space x[a+1][X] := by
  rw [h.link ha, symm_comp, space_comp]

theorem young (ha : a ≤ p.W) : x[a][(f 0).c] ∈ (g a).base := by
  induction a with
  | zero =>
    rw [← space_zero, space_symm_space]
    exact (h.ok _ ha).young_base rfl
  | succ a ih =>
    rw [h.inward ha]
    exact (h.adjacent _ ha).base (ih (Nat.le_of_succ_le ha))

theorem young_near : ‖(f 0).c‖ ≤ p.B ^ 2 := by
  simpa only [h.placed.len_zero, mul_one] using h.placed.center 0 (Nat.zero_le _)

theorem hill (ha : a ≤ p.W) (X) :
    p.hill X ≤ p.B ^ 5 * ((f a).l * d x[a][X]) := by
  have tri : ‖X‖ ≤ ‖(f a).c‖ + (f a).l * ‖x[a][X]‖ := by
    rw [← dist_space_center, space_space_symm]
    rw [add_comm, dist_eq_norm]
    exact norm_le_norm_sub_add ..
  unfold Param.hill
  pay [tri, h.placed.one_le a ha, h.placed.center a ha]

public theorem radial (ha : a ≤ p.W) (X) : d X ≤ p.B ^ 5 * ((f a).l * d x[a][X]) :=
  (p.d_le X).trans (h.hill ha X)

public theorem inside_d (ha : a ≤ p.W) (hx : x[a][X] ∈ (g a).inside) :
    d X ≤ p.B ^ 7 * (f a).l := by
  pay [h.radial ha X, (h.ok a ha).size _ hx]

public theorem zone_d (ha : a ≤ p.W) (hx : x[a][X] ∈ (g a).zone) :
    d X ≤ p.B ^ 7 * (f a).l :=
  h.inside_d ha hx.1

public theorem zone_d' (ha : a ≤ p.W) (hx : x[a][X] ∈ (g a).zone) :
    (f a).l / p.B ^ 7 ≤ d X := by
  by_cases e : a = 0
  · rw [e, h.placed.len_zero]
    pay []
  have hfar := (h.ok a ha).far e _ (h.young ha) _ hx
  rw [dist_space, l_symm] at hfar
  pay [hfar, dist_le_norm_add_norm X (f 0).c, h.young_near]

theorem cap {r : ℝ} (ha : a ≤ p.W) (hab : a ≤ b) (hr : p.B ^ 10 * p.n ^ b ≤ r)
    (hx : x[a][X] ∈ (g a).zone) : d X ≤ r := by
  pay [h.zone_d ha hx, n_pow p hab, n_pow_pos p a, (h.placed.len a ha).2, hr]

public theorem active (ha : a ≤ p.D) (hx : x[a][X] ∈ (g a).zone) : d X ≤ p.A :=
  h.cap (ha.trans p.D_lt.le) ha p.active_large hx

theorem shell_of_room (ha : a ≤ p.W) (hx : x[a][X] ∈ (g a).room) :
    ∃ b ≤ p.W, x[b][X] ∈ (g b).shell := by
  induction a with
  | zero => exact ⟨0, ha, (h.ok _ ha).young_shell rfl hx⟩
  | succ a ih =>
    rcases (h.adjacent a ha).cover _ hx with h' | h'
    · exact ⟨_, ha, h'⟩
    · exact ih (Nat.le_of_succ_le ha) (h.outward ha ▸ h')

public theorem cover (hx : d X ≤ Real.sqrt p.R) : ∃ a ≤ p.W, x[a][X] ∈ (g a).shell := by
  apply h.shell_of_room le_rfl
  apply (h.ok _ le_rfl).protect _ (h.young le_rfl)
  rw [Metric.mem_closedBall, dist_space, l_symm]
  have hlarge : Real.sqrt p.R ≤ p.n ^ p.W / p.B ^ 10 := p.cover
  pay [hx, dist_le_norm_add_norm X (f 0).c, h.young_near, hlarge, (h.placed.len p.W le_rfl).1]

public theorem down (ha : a ≤ p.W) (hb : b ≤ a) (hx : x[a][X] ∈ (g a).outside) :
    x[b][X] ∈ (g b).outside := by
  induction hb using Nat.decreasingInduction with
  | self => exact hx
  | of_succ b hb ih =>
    rw [h.outward (hb.trans_le ha)]
    exact (h.adjacent _ (hb.trans_le ha)).outward ih

public theorem up (hab : a ≤ b) (hb : b ≤ p.W) (hx : x[a][X] ∈ (g a).inside) :
    x[b][X] ∈ (g b).inside := by
  induction b, hab using Nat.le_induction with
  | base => exact hx
  | succ b _ ih =>
    rw [h.inward hb]
    exact (h.ok _ hb).inside_of_cabin ((h.adjacent _ hb).inward (ih (Nat.le_of_succ_le hb)))

public theorem cabin (hab : a < b) (hb : b ≤ p.W) (hx : x[a][X] ∈ (g a).inside) :
    x[b][X] ∈ (g b).cabin := by
  cases b with
  | zero => exact False.elim (Nat.not_lt_zero _ hab)
  | succ b =>
    rw [h.inward hb]
    exact (h.adjacent _ hb).inward (h.up (Nat.le_of_lt_succ hab) (Nat.le_of_succ_le hb) hx)

public theorem younger (ha : a ≤ p.W) (hx : x[a][X] ∈ (g a).outside)
    (hb : b < a) : (g b).q x[b][X] = 0 := by
  rw [h.outward (hb.trans_le ha)]
  exact (h.adjacent b (hb.trans_le ha)).child_clear _ (h.down ha hb hx)

theorem clear (hn : 0 < p.leak) (ha : a ≤ p.W) (hx : x[a][X] ∈ (g a).zone)
    (hb : b ≤ p.W) (hne : b ≠ a) : ‖(g b).q x[b][X]‖ ≤ p.leak := by
  obtain ⟨hin, hout⟩ := hx
  rcases hne.lt_or_gt with hyoung | hold
  · rw [h.younger ha hout hyoung, norm_zero]
    exact hn.le
  · cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ hold)
    | succ b =>
      rw [h.inward hb]
      exact (h.adjacent _ hb).parent_clear _
        (h.up (Nat.le_of_lt_succ hold) (Nat.le_of_succ_le hb) hin)

end Good

public theorem localize (F : Frame) (x) : ∃ X, x = F.symm.space X :=
  ⟨_, (F.space_symm_space x).symm⟩

/-! ## Model bounds and vorticity -/

local notation:max "β[" a "]" => pull (Frame.symm (f a)) (Site.b (g a))

public theorem mem : a ∈ Finset.range (p.W+1) ↔ a ≤ p.W := Finset.mem_range.trans Nat.lt_succ_iff

public theorem Good.zone (h : g.Good p f) (ha : a ≤ p.W) {x} (hx : x ∈ (g a).zone) :
    (f a).l / p.B ^ 7 ≤ d ((f a).space x) ∧
    d ((f a).space x) ≤ p.B ^ 7 * (f a).l ∧ d ((f a).space x) ≤ p.R := by
  obtain ⟨X, rfl⟩ := localize (f a) x
  rw [space_space_symm]
  exact ⟨h.zone_d' ha hx, h.zone_d ha hx, h.cap ha ha p.trace_large hx⟩

public theorem field_eq :
    g.field p f = fun X => ∑ a ∈ Finset.range (p.W+1), β[a] X :=
  funext fun _ => Finset.sum_apply _ _ _

theorem bill (r : ℝ) : ∑ _ ∈ Finset.range (p.W+1), r = ((p.W : ℝ) + 1) * r := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

namespace Good

variable (h : g.Good p f)
include h

/-- Field from one body. The critical weight is `1 / p.hill X` and
we get suppression on either side of the observation scale. -/
theorem component {k} {D : ℝ} (ha : a ≤ p.W)
    (hD : 0 ≤ D) (hb : ∀ x, JetBoundAt k 1 (d x) (g a).b x (D / d x ^ 2)) (X) :
    JetBoundAt k 1 (p.hill X) β[a] X
      ((p.B ^ 5) ^ k * p.B ^ 11 * D * (f a).l / (p.hill X + (f a).l) ^ 2) := by
  have hd := h.hill ha X
  have hr : (f a).symm.l * p.hill X ≤ p.B ^ 5 * d x[a][X] := by
    rw [l_symm]; pay [hd]
  have lo : 1 ≤ p.B ^ 5 := by pay []
  apply (jet_pull _ (((hb _).scale lo).shrink hr)).weaken
  rw [l_symm]
  pay [hd, one_le_pow₀ (n := k) lo, hD]

theorem budget_jet {k} (hk : k ≤ p.k) {D : ℝ} (hD : p.Q ≤ D)
    (hb : ∀ a ≤ p.W, ∀ x, JetBoundAt k 1 (d x) (g a).b x (√D / d x ^ 2)) (X) :
    JetBoundAt k 1 (p.hill X) (g.field p f) X (D / 8 / p.hill X) := by
  have pos := p.Q_pos.trans_le hD
  have fee : ((p.B ^ 5) ^ k * p.B ^ 20) ^ 2 ≤ D := by
    rw [← pow_mul p.B, ← pow_add, ← pow_mul]
    exact (p.pow_le_Q (by omega)).trans hD
  rw [field_eq]
  refine JetBoundAt.weaken (A := ∑ _ ∈ Finset.range (p.W+1), D / p.B ^ 2 / p.hill X)
    (JetBoundAt.sum ?_) ?_
  · intro a ha
    have ha := mem.mp ha
    refine (h.component ha (Real.sqrt_nonneg _) (hb a ha) X).weaken ?_
    pay [fee, pos, one_le_pow₀ (n := k) (one_le_pow₀ (n := 5) p.one_le_B)]
  · rw [bill]
    pay [width p, pos]

/-- Extra decay with no controlled price, for Sobolev realization. -/
public theorem higher : HigherDecay (g.field p f) := by
  intro k
  choose! D body using fun a ha => (h.ok a ha).higher k
  refine ⟨∑ a ∈ Finset.range (p.W+1), (p.B ^ 5) ^ k * p.B ^ 11 * D a * (f a).l, fun X => ?_⟩
  rw [field_eq, Finset.sum_div]
  apply JetBoundAt.sum
  intro a ha
  have ha := mem.mp ha
  have pos : 0 ≤ D a := by simpa [d] using (body a ha 0).nonneg
  exact ((h.component ha pos (body a ha) X).shrink (p.d_le X)).weaken
      (by pay [pos, one_le_pow₀ (n := k) (one_le_pow₀ (n := 5) p.one_le_B)])

theorem body_diff (ha : a ≤ p.W) : Differentiable ℝ (g a).b :=
  (h.ok a ha).higher.smooth.differentiable (by simp)

theorem diff_term (X a) (ha : a ∈ Finset.range (p.W+1)) : DifferentiableAt ℝ β[a] X :=
  (smooth_pull _ (h.ok a (mem.mp ha)).higher.smooth).differentiable (by simp) X

theorem sol (X) : coordDivergence (g.field p f) X = 0 := by
  rw [field_eq, coordDivergence_op.sum (h.diff_term X)]
  apply Finset.sum_eq_zero
  intro a ha
  have ha' := mem.mp ha
  rw [divg_pull _ (h.body_diff ha'), (h.ok a ha').sol, mul_zero]

public theorem other (ha : a ≤ p.W) :
    curl (g.field p f) X - (f a).symm.vort (g a).q X =
      ∑ b ∈ (Finset.range (p.W+1)).erase a, (f b).symm.vort (g b).q X := by
  rw [Finset.sum_erase_eq_sub (mem.mpr ha), field_eq, curl_op.sum (h.diff_term X)]
  refine congrArg (· - _) (Finset.sum_congr rfl ?_)
  intro b hb
  rw [curl_pull _ (h.body_diff (mem.mp hb)), (h.ok b (mem.mp hb)).vorticity]

theorem curl_field (ha : a ≤ p.W) (hx : x[a][X] ∈ (g a).zone) :
    ‖curl (g.field p f) X - (f a).symm.vort ((g a).q) X‖ ≤
      p.slack / p.B / p.R ^ 2 := by
  have hn : 0 < p.leak := by
    unfold GeoBudget.leak
    pay [p.slack_pos, p.one_le_R]
  rw [h.other ha]
  refine (norm_sum_le_of_le _ (n := fun _ => p.leak) ?_).trans ?_
  · intro b hb
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    have hb' := mem.mp hb
    rw [norm_vort, l_symm]
    pay [h.clear hn ha hx hb' hne, h.placed.one_le b hb', hn]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..)
    (fun _ _ _ => hn.le)).trans ?_
  rw [bill]
  unfold GeoBudget.leak
  pay [p.slack_pos, p.one_le_R, width p]

theorem residual {u : R3 → R3} (hu : Differentiable ℝ u)
    (ha : a ≤ p.W) (hx : x[a][X] ∈ (g a).zone) :
    |‖curl ((f a).vel u) x[a][X] - (g a).q x[a][X]‖ -
      (f a).l ^ 2 * ‖curl u X - curl (g.field p f) X‖| ≤ p.slack / p.B := by
  have hL : (f a).l ≤ p.R := by
    have hl : p.B ^ 10 * p.n ^ p.W ≤ p.R := p.trace_large
    pay [(h.placed.len a ha).2, n_pow p ha, hl]
  rw [curl_vel _ hu, ← vort_vort_symm (f a) ((g a).q), ← Pi.sub_apply,
    ← vort_sub, norm_vort, space_space_symm, Pi.sub_apply,
    ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ..) (sq_nonneg _)).trans ?_
  rw [sub_sub_sub_cancel_left]
  pay [h.curl_field ha hx, hL, p.slack_pos]

theorem positive_zero (ha : a ≤ p.W) :
    0 < (g a).duration ↔ 0 < (g 0).duration := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [(h.adjacent a ha).sync, mul_pos_iff_of_pos_left (pow_pos (g _).arm.pos 2),
      ih (Nat.le_of_succ_le ha)]

public theorem model : p.toParam.Model (g.field p f) :=
  ⟨fun X => ((h.budget_jet p.k_lb p.Q_le (fun a ha => (h.ok a ha).body)
    X).shrink (p.d_le X)).weaken (by pay [p.P_pos]), h.sol⟩

theorem sharp (ht : 0 < (g 0).duration) (X) :
    JetBoundAt 1 1 (p.hill X) (g.field p f) X (p.Q / 8 / p.hill X) :=
  h.budget_jet (le_trans (by decide) p.k_lb) le_rfl
    (fun a ha => (h.ok a ha).sharp ((h.positive_zero ha).mpr ht)) X

public theorem footprint {u : R3 → R3} (hc : p.toParam.Close u (g.field p f))
    (ht : 0 < (g 0).duration) : p.toParam.Footprint u := by
  intro X hx
  have hd : d X ≤ p.A ^ 2 := by pay [hx, p.one_le_A, p.d_le X]
  have hl : p.hill X ≤ p.B ^ 5 * d X := by unfold Param.hill; pay []
  rw [← sub_add_cancel u (g.field p f)]
  have j := ((hc X hd).order (by decide : 1 ≤ 2)).scale (one_le_pow₀ (n := 5) p.one_le_B)
  refine ((j.shrink hl).add (h.sharp ht X)).weaken ?_
  rw [pow_one]
  pay [hl, p.delta_le, p.Q_le, p.pow_le_Q (m := 20) (by omega)]

public theorem curlClose {u : R3 → R3} (hu : Differentiable ℝ u) (haim : g.Aimed p f u) :
    p.toParam.CurlClose u (g.field p f) := by
  intro X hd
  obtain ⟨a, ha, hx⟩ := h.cover hd
  have hz := (h.ok a ha).shell_zone hx
  have hres := (h.ok a ha).aim_bound _ hx _ (haim a ha _)
  pay [sub_le_iff_le_add.mp (abs_sub_le_iff.mp (h.residual hu ha hz)).2, p.slack_pos, p.slack_le,
    hres, h.zone_d ha hz, p.curl_pos]

end Good

/-! ## Telescoping the velocity transfers

In epoch coordinates the single steps make errors at most
`fine / B^13 / d X`. Boost only the
regular field. Stop at both ends (young: no singular remainder;
top: the missing regular connection of size `P / (f W).l`).
-/

open Finset in
theorem telescope_sum {E : Type} [AddCommGroup E] {a w : ℕ}
    (B R S edge : ℕ → E) (ha : a ≤ w) (young : S 0 = 0)
    (lo : ∀ b < a, edge b = S (b+1) - (B b + S b))
    (hi : ∀ b, a ≤ b → b < w → edge b = R b - (R (b+1) + B (b+1))) :
    R a + B a + S a - ∑ b ∈ range (w+1), B b =
      (∑ b ∈ range w, edge b) + R w := by
  let F n := ∑ b ∈ range n, B b
  have step n : F (n+1) = F n + B n := sum_range_succ _ _
  have younger : ∑ b ∈ range a, edge b = S a - F a - (S 0 - F 0) := by
    refine Eq.trans (sum_congr rfl ?_) (sum_range_sub (fun b => S b - F b) a)
    intro b hb; rw [lo b (mem_range.mp hb), step]; abel
  have older : ∑ b ∈ Ico a w, edge b = (-R w - F (w+1)) - (-R a - F (a+1)) := by
    refine Eq.trans (sum_congr rfl ?_) (sum_Ico_sub (fun b => -R b - F (b+1)) ha)
    intro b hb
    rw [hi b (mem_Ico.mp hb).1 (mem_Ico.mp hb).2, step (b+1)]
    abel
  change _ - F (w+1) = _
  rw [← sum_range_add_sum_Ico edge ha, younger, older, step a,
    young, show F 0 = 0 from sum_range_zero _]
  abel

@[expose] public section

def inErr (g : Panel C) (b : ℕ) (w : R3 → R3) : R3 → R3 :=
  w - (g (b+1)).arm.vel ((g (b+1)).r + (g (b+1)).b)

def outErr (g : Panel C) (b : ℕ) : R3 → R3 :=
  (g (b+1)).s - (g (b+1)).arm.symm.pull ((g b).b + (g b).s)

/-- One forecast error in epoch units. -/
def edge (g : Panel C) (f : ℕ → Frame) (a : ℕ) (r : ℕ → R3 → R3) (b : ℕ) :=
  if b < a then (f (b+1)).symm.pull (g.outErr b) else (f b).symm.pull (g.inErr b (r b))

end

namespace Good

variable (h : g.Good p f)
include h

theorem positive (ha : a ≤ p.W) (ht : 0 < (g a).duration) (hb : b ≤ p.W) :
    0 < (g b).duration :=
  (h.positive_zero hb).mpr ((h.positive_zero ha).mp ht)

/-- Exact error formula (both inward and outward edges at once).
We can choose the inward prediction at the reference age freely. -/
public theorem telescope (ha : a < p.W)
    (r : ℕ → R3 → R3) (hr : ∀ b, a < b → r b = (g b).r) :
    (f a).symm.vel (r a + (g a).b + (g a).s) X - g.field p f X =
      (∑ b ∈ Finset.range p.W, g.edge f a r b X) + (f p.W).symm.pull (g p.W).r X := by
  have top : (f p.W).symm.vel (r p.W) X = (f p.W).symm.pull (g p.W).r X := by
    rw [hr _ ha, vel_eq, u_symm, h.placed.top]; simp
  rw [field_eq, vel_add, vel_add, ← top]
  refine telescope_sum (fun b => β[b] X)
    (fun b => (f b).symm.vel (r b) X) (fun b => (f b).symm.pull (g b).s X)
    (fun b => g.edge f a r b X) ha.le ?_ ?_ ?_
  · rw [(h.ok 0 (Nat.zero_le _)).young_sing rfl, pull, Pi.zero_apply, map_zero, smul_zero]
  · intro b hb
    rw [edge, ite_eq_left hb, outErr, pull_sub, h.link (hb.trans ha), symm_comp,
      ← pull_comp, pull_add]
    rfl
  · intro b hb hw
    rw [edge, ite_eq_right (not_lt.mpr hb), inErr, ← vel_sub_vel, hr (b+1) (by omega)]
    rw [h.link hw, symm_comp, vel_comp, vel_comp, vel_symm_vel, vel_add]
    rfl

theorem prediction (ha : a < p.W) (ht : 0 < (g a).duration)
    (hx : x[a][X] ∈ (g a).zone)
    {w : R3 → R3} (hw : ‖g.inErr a w x[a][X]‖ ≤ p.fine / p.B ^ 20) :
    dist ((f a).symm.vel (w + (g a).b + (g a).s) X) (g.field p f X) ≤
      p.W * (p.fine / p.B ^ 13 / d X) + p.P / (f p.W).l := by
  let r b := if b = a then w else (g b).r
  have same : r a = w := ite_eq_left rfl
  have older b (hab : a < b) : r b = (g b).r := ite_eq_right hab.ne'
  have term b (hb : b ∈ Finset.range p.W) :
      ‖g.edge f a r b X‖ ≤ p.fine / p.B ^ 13 / d X := by
    have hb := Finset.mem_range.mp hb
    have pos := h.positive ha.le ht (b := b+1) hb
    rw [edge]
    split
    next lt =>
      rw [norm_pull, l_symm, outErr, Pi.sub_apply]
      pay [(h.adjacent b hb).singular pos _ (h.down ha.le lt hx.2),
        h.radial (a := b+1) hb X, p.fine_pos]
    next ge =>
      have step : ‖g.inErr b (r b) x[b][X]‖ ≤ p.fine / p.B ^ 20 := by
        rcases (not_lt.mp ge).eq_or_lt with rfl | lt
        · rw [same]; exact hw
        · rw [older b lt]
          exact ((h.adjacent b hb).regular pos).2 _ (h.cabin lt hb.le hx.1)
      rw [norm_pull, l_symm]
      pay [step, h.inside_d hb.le (h.up (not_lt.mp ge) hb.le hx.1), p.fine_pos]
  rw [dist_eq_norm, ← same, h.telescope ha r older]
  apply norm_add_le_of_le
  · exact (norm_sum_le_of_le _ term).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  rw [norm_pull, l_symm, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((h.ok _ le_rfl).regular
    (h.positive ha.le ht le_rfl) _ (h.cabin ha le_rfl hx.1)) (inv_pos.2 (f _).pos).le

public theorem tail (ha : a ≤ p.D) :
    (f a).l * (p.P / (f p.W).l) ≤ p.fine / p.B := by
  have htail : p.P * p.n ^ p.D / p.n ^ p.W ≤ p.fine / p.B ^ 20 := p.tail
  pay [htail, (h.placed.len _ (ha.trans p.D_lt.le)).2, n_pow p ha,
    (h.placed.len _ le_rfl).1, n_pow_pos p p.W, p.P_pos]

public theorem ready {u : R3 → R3} (hc : p.toParam.Close u (g.field p f))
    (ha : a ≤ p.D) :
    (g a).Ready p ((f a).vel u) := by
  intro ht
  have hp := ha.trans_lt p.D_lt
  suffices ∀ x ∈ (g a).zone, ∀ w, ‖g.inErr a w x‖ ≤ p.fine / p.B ^ 20 →
      ‖(f a).vel u x - (w + (g a).b + (g a).s) x‖ ≤ p.fine by
    obtain ⟨eligible, step⟩ := (h.adjacent a hp).regular (h.positive hp.le ht hp)
    refine ⟨fun x hx => this x hx.1 (g a).r (step _ hx.2), _, eligible,
      fun x hx => this x hx _ ?_⟩
    rw [inErr, sub_self, Pi.zero_apply, norm_zero]
    pay [p.fine_pos]
  intro x hx w he
  obtain ⟨X, rfl⟩ := localize (f a) x
  have hw := ha.trans p.D_lt.le
  have hu := (hc.value X (h.active ha hx)).trans
    (div_le_div_of_nonneg_right (GeoBudget.vel_tol _) (d_pos X).le)
  rw [← dist_eq_norm] at hu
  conv_lhs =>
    rhs; rhs; rw [← vel_vel_symm (f a) (w + (g a).b + (g a).s)]
  rw [norm_vel_sub, space_space_symm, ← dist_eq_norm]
  have hh := (dist_triangle _ _ _).trans (add_le_add hu
    ((dist_comm _ _).trans_le (h.prediction hp ht hx he)))
  apply (mul_le_mul_of_nonneg_left hh (f a).pos.le).trans
  pay [h.tail ha, h.zone_d' hw hx, p.fine_pos, width p]

end Good

/-! ## Seed bounds -/

open Filter Topology

theorem small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] 0, 0 < ρ ∧ ρ < ε :=
  eventually_mem_nhdsWithin.and ((eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds)

namespace Good

variable (h : g.Good p f) (hp : ∀ a ≤ p.W, (g a).Preloaded p)
include h hp

theorem seed_good :
    ∀ᶠ ρ in 𝓝[>] 0, Certificate.Seed.Good ⟨g.field p f, ρ⟩ p := by
  have hR := one_le_pow₀ (n := p.k) p.one_le_R
  have hε : 0 < 1 / p.R / p.R ^ p.k := by pay [p.one_le_R, hR]
  refine (small hε).mono fun ρ hρ =>
    ⟨hρ.1, h.sol, h.higher, ?_⟩
  intro u hu
  have pert {k} (hk : k ≤ p.k) {D : ℝ} (hD : 10 ≤ D) (X)
      (hj : JetBoundAt k 1 (p.hill X) (g.field p f) X (D / 8 / p.hill X)) :
      JetBoundAt k 1 (p.core X) u X (D / 2 / p.core X) := by
    have hpnt : JetBoundAt p.k 1 1 (u - g.field p f) X ρ := hu X trivial
    have hdiff := (hpnt.scale p.one_le_R).order hk
    rw [mul_one] at hdiff
    rw [← sub_add_cancel u (g.field p f), p.core_eq]
    apply ((hdiff.shrink (min_le_left ..)).add (hj.shrink (min_le_right ..))).weaken
    pay [hρ, hR, p.one_le_R, hD]
  constructor
  · intro X
    have hj := h.budget_jet le_rfl p.Q_le (fun a ha => (hp a ha).decay) X
    exact (pert le_rfl p.P_lb X hj).weaken (by pay [p.P_pos, p.core.pos X])
  · exact fun X => pert (le_trans (by decide) p.k_lb) p.Q_lb X
      (h.sharp (hp 0 p.W.zero_le).pos X)

theorem seed_aim :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ a ≤ p.W, ∀ u, JetBoundOn p.k 1 1 (u - g.field p f) univ ρ →
      (g a).Aimed ((f a).vel u) := by
  apply (finite_Iic p.W).eventually_all.mpr
  intro a ha
  have hr : 0 < p.slack / p.B / (f a).l ^ 2 := by pay [p.slack_pos]
  refine (small hr).mono fun ρ hρ u hu x => (hp a ha).accepts x _ (fun hx => ?_)
  obtain ⟨X, rfl⟩ := localize (f a) x
  have hu' := hu.order (show 1 ≤ p.k from le_trans (by decide) p.k_lb)
  have hfield := h.higher.smooth.differentiable (by simp)
  have hud : Differentiable ℝ u := by
    rw [← sub_add_cancel u (g.field p f)]
    exact (hu'.contDiff.differentiable (by simp)).add hfield
  have hb := (abs_sub_le_iff.mp (h.residual hud ha hx)).1
  rw [← curl_op.sub_pi (hud X) (hfield X)] at hb
  have err := ((hu'.everywhere X).curl (k := 0) one_pos).norm_le
  norm_num at err
  pay [sub_le_iff_le_add.mp hb, hρ, err]

public theorem seeding :
    ∃ s : Certificate.Seed, s.Good p ∧ s.a = g.field p f ∧
      ∀ u, s.Accepts p.k u → g.Aimed p f u := by
  obtain ⟨ρ, hg, haim⟩ := ((h.seed_good hp).and (h.seed_aim hp)).exists
  exact ⟨_, hg, rfl, fun u hu a ha => haim a ha u hu⟩

end Good

end StableCascade.Panel

end

end OAI.MathematicalPhysics.NavierStokes
