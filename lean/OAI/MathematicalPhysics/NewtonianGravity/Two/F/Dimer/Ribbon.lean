module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Solver

import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff

/-!
# Escape ascent

Transport a disk arc all the way through an escaping series of dimers,
with point, tangent and physical passage control. At each step we can
restrict the arc to a height range, since the new heights are nearly
the squares of the old heights. This formulation works with an unlimited
hyper-integer number of steps: there is no need to track distortion costs.

Also discusses entry to the escaping cone, via compact model steps.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
open Set Metric

abbrev Disk := Rn 2 → PC 2
abbrev Curve := ℝ → State

/-- Physical passage, fiberwise along an arc of dimer states. `cast` is
the dock label at launch (after winding). -/
structure Carries (T : Setup) (b : Bool) (u : ℝ) (p : Plate) (e : Disk)
    (cast : State → Dock) (l r : ℝ) (g : Curve) : Prop where
  smooth : ∀ t ∈ Icc l r, ContDiffAt ℝ 1 g t
  paid : ∃ (k : ℝ → Rn 2) (fee : ℝ → Pair), ∀ t ∈ Icc l r,
    ContDiffAt ℝ 1 k t ∧ k t ∈ ball 0 p.t.δ ∧
    Plate.target b p (e (k t)) ∈ p.t.cut ∧ ContinuousAt fee t ∧
    Receipt T u b (Plate.here T b u p (e (k t))) .past (cast (g t)) (fee t)

/-- Trimmed arc in the escaping cone. Height range `[A/2, 2 A]`. -/
structure Ribbon (deep : Bool) (A l r : ℝ) (g : Curve) : Prop where
  lt : l < r
  low : height (g l) = A/2
  high : height (g r) = 2*A
  range : ∀ t ∈ Icc l r, height (g t) ∈ Icc (A/2) (2*A)
  cone : ∀ t ∈ Icc l r, cone (g t) ∧ cone (deriv g t)
  deep : deep = true → ∀ t ∈ Icc l r,
    Deep (height (g t)) (g t) ∧ Deep (height (g t)) (deriv g t)

def Reaches (T : Setup) (b : Bool) (u : ℝ) (p : Plate) (e : Disk)
    (cast : State → Dock) (A : ℝ) (deep : Bool) : Prop :=
  ∃ l r g, Carries T b u p e cast l r g ∧ Ribbon deep A l r g

section
variable {T : Setup} {b : Bool} {u : ℝ} {p : Plate} {e : Disk} {cast : State → Dock}
  {A l r : ℝ} {g : Curve}

theorem Receipt.trans {x a y δ c z ε} (h : Receipt T u b x a y δ)
    (k : Sail T u a c y z ε) (hT : T.Good) : Receipt T u b x c z (δ + ε) := by
  cases b
  · exact Fare.trans h k.2.2 hT
  · rw [add_comm]; exact (k.reverse hT).2.2.trans h hT

theorem Carries.mono (h : Carries T b u p e cast l r g)
    {l' r'} (s : Icc l' r' ⊆ Icc l r) : Carries T b u p e cast l' r' g where
  smooth t ht := h.smooth t (s ht)
  paid := by
    obtain ⟨k, f, hf⟩ := h.paid
    exact ⟨k, f, fun t ht => hf t (s ht)⟩

theorem Carries.after (h : Carries T b u p e cast l r g) (hT : T.Good)
    {cast' : State → Dock} {f : State → State} {fee : State → Pair}
    (hf : ∀ t ∈ Icc l r, ContDiffAt ℝ 1 f (g t) ∧ ContinuousAt fee (g t) ∧
      Sail T u .past .past (cast (g t)) (cast' (f (g t))) (fee (g t))) :
    Carries T b u p e cast' l r (f ∘ g) where
  smooth t ht := (hf t ht).1.comp t (h.smooth t ht)
  paid := by
    obtain ⟨k, δ, hδ⟩ := h.paid
    refine ⟨k, δ + fee ∘ g, fun t ht => ?_⟩
    obtain ⟨h₁, h₂, h₃, hc, hp⟩ := hδ t ht
    obtain ⟨_, c, s⟩ := hf t ht
    exact ⟨h₁, h₂, h₃, hc.add (c.comp (h.smooth t ht).continuousAt), hp.trans s hT⟩

theorem height_deriv {t} (hg : ContDiffAt ℝ 1 g t) :
    HasDerivAt (height ∘ g) (height (deriv g t)) t := by
  unfold height
  cd [hg]; rfl

/-- A cone arc can be trimmed to the height range. -/
theorem Reaches.trim {d : Bool} (h : Carries T b u p e cast l r g)
    (ha : 0 < A) (hlr : l ≤ r)
    (lo : height (g l) ≤ A/2) (hi : 2*A ≤ height (g r))
    (hc : ∀ t ∈ Icc l r, cone (g t) ∧ cone (deriv g t))
    (hd : d = true → ∀ t ∈ Icc l r,
      Deep (height (g t)) (g t) ∧ Deep (height (g t)) (deriv g t)) :
    Reaches T b u p e cast A d := by
  have c : ContinuousOn (height ∘ g) (Icc l r) :=
    fun t ht => (height_deriv (h.smooth t ht)).continuousAt.continuousWithinAt
  have m := strictMonoOn_of_deriv_pos (convex_Icc l r) c (fun t ht => by
    replace ht := interior_subset ht
    rw [(height_deriv (h.smooth t ht)).deriv]
    exact height_pos (hc t ht).2)
  have lt : A/2 < 2*A := by est [ha]
  obtain ⟨a, ha, ea⟩ := intermediate_value_Icc hlr c ⟨lo, lt.le.trans hi⟩
  obtain ⟨b, hb, eb⟩ := intermediate_value_Icc hlr c ⟨lo.trans lt.le, hi⟩
  have ab : a < b := (m.lt_iff_lt ha hb).mp (by rw [ea, eb]; exact lt)
  have s : Icc a b ⊆ Icc l r := Icc_subset_Icc ha.1 hb.2
  refine ⟨a, b, g, h.mono s,
    ab, ea, eb, ?_, fun t ht => hc t (s ht), fun d t ht => hd d t (s ht)⟩
  intro t ht
  exact ⟨ea ▸ m.monotoneOn ha (s ht) ht.1, eb ▸ m.monotoneOn (s ht) hb ht.2⟩

private theorem Reaches.next {d g'}
    (hc : Carries T b u p e cast l r g')
    (ha : 0 < A) (rib : Ribbon d A l r g)
    (hr : ∀ t ∈ Icc l r, Rise (g t) (g' t) (deriv g' t)) :
    Reaches T b u p e cast (A^2) true := by
  refine trim hc (by positivity) rib.lt.le ?_ ?_
    (fun t ht => ⟨(hr t ht).2.2.1.1, (hr t ht).2.2.2.1⟩)
    (fun _ t ht => (hr t ht).2.2)
  · have h := (hr l ⟨le_rfl, rib.lt.le⟩).2.1
    rw [rib.low] at h
    est [h]
  · have h := (hr r ⟨rib.lt.le, le_rfl⟩).1
    rw [rib.high] at h
    est [h]

end

/-! ## Hyper-arcs -/

open Ul
open scoped Gauge Pair
local notation "std" => Ul.std

section
variable [World]

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

@[ultra] def COne (f : Ul (E → F)) (x : Ul E) : Prop :=
  std (ContDiffAt ℝ 1 (E := E) (F := F)) f x

theorem COne.pack {f : Ul E → Ul F} {x} (h : UCont 1 f x) : COne (pack f) x := by
  obtain ⟨f, rfl⟩ := h.internal
  transfer [h.cont 1 (by simp)]
  intro h; simpa only [Nat.cast_one] using h

theorem COne.cont {f : Ul (E → F)} {x} (h : COne f x) : UCont 1 f x := by
  refine ⟨internal_app _, fun j hj => ?_⟩
  transfer [h]
  exact fun h => h.of_le (by exact_mod_cast hj)

/-- Velocity. -/
@[ultra] def vel (g : Ul (ℝ → E)) (t : Ul ℝ) :=
  ud g t 1
end

namespace Scene

variable (S : Scene)

/-- Packed launch map. -/
def send (q : Bool) := pack (S.castOff q)

@[ultra] def carries (b : Bool) (p : Ul Plate) (e : Ul Disk) (q : Bool)
    (l r : Ul ℝ) (g : Ul Curve) : Prop :=
  std (Carries S.T b) S.t.u p e (S.send q) l r g

@[ultra] def reaches (b : Bool) (p : Ul Plate) (e : Ul Disk) (A : Ul ℝ) (d : Bool) : Prop :=
  std (Reaches S.T b) S.t.u p e (S.send true) A (std d)

variable {S} {b : Bool} {p : Ul Plate} {e : Ul Disk} {l r : Ul ℝ} {q : Bool} {g : Ul Curve}

theorem carries.smooth (c : S.carries b p e q l r g) {t} (ht : t ∈ Icc l r) : COne g t := by
  transfer [c, ht]
  exact fun c => c.smooth _

theorem reaches.get {A d} (h : S.reaches b p e A d) :
    ∃ l r g, S.carries b p e true l r g ∧ std (Ribbon d) A l r g := by
  transfer [h]
  exact id

theorem Valid.cast_diff (h : S.Valid) (q : Bool) {x}
    (hx : un x ≼⟦S.g⟧ S.s (-6)) : UCont 1 (S.castOff q) x := by
  have hx' : un (pair x (0 : Ul Pair)) ≼⟦S.g⟧ S.s (-6) := by tide [hx]
  unfold castOff
  ujet [(h.safe_launch q).diff (h.launch_dom q hx')]

theorem Valid.send_eq (h : S.Valid) (q x) : S.send q x = S.castOff q x :=
  (h.cast_diff q (x := 0) (by tide [])).internal.pack_apply x

/-- Single state authorized to take the direct step. -/
structure Pass (S : Scene) (q : Bool) (x : Ul State) : Prop where
  runs : (S.tack q).Runs (pair x 0) (pair (S.run q x) 0)
  diff : UCont 1 (S.run q) x

namespace Valid

variable (h : S.Valid)
include h

theorem pass {a x} (ha : S.Span a) (hx : S.InBox a 1 x) (q) : S.Pass q x :=
  ⟨(h.window ha hx q).1, h.run_diff ha hx q⟩

theorem pass_bounded {x} (hx : un x ≼⟦⊥⟧ 1) (q) : S.Pass q x :=
  h.pass h.span_one (S.in_one hx) q

/-- Advance a supplied arc, with velocity. -/
theorem advance (c : S.carries b p e q l r g)
    (hp : ∀ t ∈ Icc l r, S.Pass q (g t)) :
    ∃ g', S.carries b p e true l r g' ∧
      ∀ t ∈ Icc l r, g' t = S.run q (g t) ∧ vel g' t = ud (S.run q) (g t) (vel g t) := by
  obtain ⟨_, more, hm⟩ := h.tickets q
  let f := pack (S.run q)
  let fee := pack (fun x => more (pair x 0))
  have hf : ∀ t ∈ Icc l r, COne f (g t) ∧
      std (ContinuousAt (X := State) (Y := Pair)) fee (g t) ∧
      Sails S.T S.t.u .past .past (S.send q (g t)) (S.send true (f (g t))) (fee (g t)) := by
    intro t ht
    obtain ⟨hr, df⟩ := hp t ht
    obtain ⟨_, _, sail, _, dm⟩ := hm _ hr.dom
    have dc : UCont 1 (fun x => pair x (0 : Ul Pair)) (g t) := by ujet
    have cc := dm.comp (f := fun x => pair x 0) dc.cts
    refine ⟨COne.pack df, cc.cont, ?_⟩
    rw [hr.eqn] at sail
    dsimp only [fee, f]
    rw [df.internal.pack_apply, cc.internal.pack_apply, h.send_eq, h.send_eq]
    exact sail
  refine ⟨pack (fun t => f (g t)), ?_, ?_⟩
  · transfer [c, hf]
    exact fun c hf => c.after h.setup hf
  intro t ht
  have df := (hp t ht).diff
  have dg := (c.smooth ht).cont
  unfold vel f
  rw [df.internal.app_pack, (df.comp dg).internal.app_pack]
  exact ⟨rfl, ud_comp df dg 1⟩

theorem next {A d} (c : S.reaches b p e A d)
    (big : 200000 ≤ A) (small : A^(2:ℕ) ≤ S.s (-peak)) :
    S.reaches b p e (A^(2:ℕ)) true := by
  obtain ⟨l, r, g, c, rib⟩ := c.get
  have hg t (ht : t ∈ Icc l r) :
      S.Pass true (g t) ∧ std Rise (g t) (S.run true (g t)) (ud (S.run true) (g t) (vel g t)) := by
    have hx : std cone (g t) ∧ std cone (vel g t) ∧ high (g t) ∈ Icc (A/2) (2*A) := by
      transfer [rib, ht]
      exact fun rib ht => ⟨(rib.cone _ ht).1, (rib.cone _ ht).2, rib.range _ ht⟩
    obtain ⟨hx, hv, lo, hi⟩ := hx
    have big' : 100000 ≤ high (g t) := by
      transfer [lo, big]; intro l b; est [l, b]
    have span : S.Span (high (g t)) := by
      tide [big', hi, small, h.small.tiny] unfolding [Span, peak]
    exact ⟨h.pass span (span.box (high_bound hx S.g)) true, h.rise hx hv big' span⟩
  obtain ⟨g', c', hg'⟩ := h.advance c (fun t ht => (hg t ht).1)
  have hr : ∀ t ∈ Icc l r, std Rise (g t) (g' t) (vel g' t) := by
    intro t ht
    rw [(hg' t ht).1, (hg' t ht).2]
    exact (hg t ht).2
  transfer [c', big, rib, hr]
  exact fun c b => Reaches.next c (by est [b])

end Valid
end Scene
end

/-! ## Ladder of sizes -/

open Filter

def ladder (A : ℝ) : ℕ → ℝ
  | 0 => A
  | n+1 => (ladder A n)^2

/-- Choose physical scales so the last step lands in the desired range. -/
def scaleHeight (A : ℝ) (n : ℕ) :=
  Real.log (ladder A (n+1)) / (peak : ℝ)

variable {A : ℝ}

private theorem ladder_ge (ha : 200000 ≤ A) (n : ℕ) : 200000 + n ≤ ladder A n := by
  induction n with
  | zero => simpa [ladder]
  | succ n ih => rw [ladder, Nat.cast_succ]; est [ih]

private theorem pos_peak : (0 : ℝ) < peak := by norm_num [peak]

theorem scaleHeight_tendsto (ha : 200000 ≤ A) : Tendsto (scaleHeight A) atTop atTop := by
  have h : Tendsto (fun n => ladder A (n+1)) atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
    intro n
    change (n : ℝ) ≤ ladder A (n+1)
    have h := ladder_ge ha (n+1)
    rw [Nat.cast_succ] at h
    est [h]
  exact (Real.tendsto_log_atTop.comp h).atTop_div_const pos_peak

private theorem climb {P : ℝ → Bool → Prop}
    (ha : 200000 ≤ A) (init : P A false)
    {M : ℝ}
    (step : ∀ a d, P a d → 200000 ≤ a → a^2 ≤ M → P (a^2) true) (n : ℕ)
    (hm : ladder A (n+1) ≤ M) : P (ladder A (n+1)) true := by
  induction n with
  | zero => exact step _ _ init ha hm
  | succ n ih =>
    rw [ladder] at hm ⊢
    have h := ladder_ge ha (n+1)
    exact step _ _ (ih (by est [h, hm])) (by est [h]) hm

/-- Climb to the summit window, at a hyper-integer level. -/
theorem Scene.Valid.ascent [World] {S : Scene} (h : S.Valid)
    {b : Bool} {p : Ul Plate} {e : Ul Disk}
    (ha : 200000 ≤ A) (init : S.reaches b p e (std A) false)
    (n : Ul ℕ) (hs : S.s = Gauge.Scale.ofHeight (std (scaleHeight A) n)) :
    S.reaches b p e (S.s (-peak)) true := by
  have hm : S.s (-peak) = std (fun n => ladder A (n+1)) n := by
    rw [hs, Gauge.Scale.ofHeight_apply]
    suffices ∀ n : ℕ,
        Real.exp (-scaleHeight A n * ((-peak : ℚ) : ℝ)) = ladder A (n+1) by
      transfer; exact this _
    intro j
    unfold scaleHeight
    rw [Rat.cast_neg, neg_mul_neg, div_mul_cancel₀ _ pos_peak.ne', Real.exp_log]
    est [ladder_ge ha (j+1)]
  have step : ∀ a d, S.reaches b p e a d → 200000 ≤ a → a^(2:ℕ) ≤ S.s (-peak) →
      S.reaches b p e (a^(2:ℕ)) true := fun _ _ => h.next
  rw [hm]
  transfer [init, step, hm]
  intro init step hm
  exact climb ha init step _ hm.ge

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

/-!
## Entry to the escaping ribbons

First work entirely in the standard soft model. Inside any test disk get an
arc meeting prescribed conditions. The conditions on its 1-jets at the
start are compact, and ensure that a fixed number of steps later (weak
step first in case of reversed launch) we are in the open cone and spanning
an initial height range. Time, range and compact depend on the model, but
are uniform over the disk class. This uses disk access in the model and
escape of the model arc.

In the ultrapower this makes the passage from limiting model steps to
actual dimer steps easy, since we are doing standardly many steps starting
on the compact. Counting in the initial funding to get to the launching
dock, this gives all the data needed to call the ribbon induction.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Entry

open U Metric Set Filter
open scoped ContDiff Topology

/-! ### 1-jets -/

abbrev Pose (E : Type) := ℝ × E × E

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def pose (g : ℝ → E) (t : ℝ) : Pose E := (t, g t, deriv g t)
def push (f : E → F) (p : Pose E) : Pose F :=
  (p.1, f p.2.1, fderiv ℝ f p.2.1 p.2.2)

theorem pose_cont {g : ℝ → E} {t} (hg : ContDiffAt ℝ 1 g t) :
    ContinuousAt (pose g) t :=
  continuousAt_id.prodMk (hg.continuousAt.prodMk
    (hg.derivWithin (m := 0) (by simp)).continuousAt)

theorem push_cont {f : E → F} (hf : ContDiff ℝ 1 f) :
    Continuous (push f) :=
  continuous_fst.prodMk ((hf.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
    (((hf.continuous_fderiv one_ne_zero).comp
      (continuous_fst.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd)))

theorem push_pose {f : E → F} {g : ℝ → E} {t} (hf : ContDiff ℝ 1 f)
    (hg : ContDiffAt ℝ 1 g t) :
    push f (pose g t) = pose (f ∘ g) t := by
  unfold push pose
  fd rhs [hf, hg]
  rfl

theorem push_push {f : F → G} {g : E → F} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (p : Pose E) : push f (push g p) = push (f ∘ g) p := by
  unfold push
  fd rhs [hf, hg]

theorem push_id (p : Pose E) : push id p = p := by
  unfold push; fd

theorem one {f : E → F} {x η} (h : CBound 1 f x η) :
    ContDiffAt ℝ 1 f x := by simpa only [Nat.cast_one] using h.contDiffAt

theorem plus {f g : E → F} {x η} (h : CBound 1 (f-g) x η)
    (hg : ContDiffAt ℝ 1 g x) : ContDiffAt ℝ 1 f x :=
  sub_add_cancel f g ▸ (one h).add hg

theorem pose_close {f g : ℝ → E} {t η} (h : CBound 1 (f-g) t η)
    (hg : ContDiffAt ℝ 1 g t) : ContDiffAt ℝ 1 f t ∧ dist (pose f t) (pose g t) ≤ η := by
  have hf := plus h hg
  have a := h.bound 0 (by decide)
  have b := h.bound 1 le_rfl
  rw [norm_iteratedFDeriv_zero, Pi.sub_apply, ← dist_eq_norm] at a
  rw [norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv,
    deriv_sub (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero),
    ← dist_eq_norm] at b
  refine ⟨hf, ?_⟩
  simp only [pose, Prod.dist_eq, dist_self]
  exact max_le (dist_nonneg.trans a) (max_le a b)

end

/-! ### Model maps -/

variable (M : D.Model) (E : PC 2 ≃ State) (b : Bool)

def place (E : PC 2 ≃ State) (b : Bool) (x : PC 2) :=
  if b then turn (E x) else E x

def beginMap : PC 2 → State := place E b ∘ M.target b

/-- Orientation of soft step in disk access. -/
def shift : PC 2 ≃ PC 2 := if b then M.T.symm else M.T

/-- Orient a soft coordinate forward. -/
def face : PC 2 → PC 2 := if b then (Soft.rev M.m : PC 2 → PC 2) else id

/-- Logical journey beginning with the appropriate parity. `n` more dimers. -/
def route (n : ℕ) :=
  (aim M.m M.b true)^[n] ∘ aim M.m M.b (!b)

/-- Pull back disk-access pose to the beginning of the journey. -/
def pull (n : ℕ) := place E b ∘ (shift M b).symm^[n]

/-- From disk-access pose on, take the final `j` steps in model coordinates. -/
def forward (j : ℕ) := E ∘ M.T^[j] ∘ face M b

private theorem iter_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → X} (hf : ContDiff ℝ 1 f) (n : ℕ) : ContDiff ℝ 1 (f^[n]) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih => exact ih.comp hf

theorem route_smooth (n) : ContDiff ℝ 1 (route M b n) :=
  (iter_smooth (aim_smooth ..) _).comp (aim_smooth ..)

theorem face_smooth : ContDiff ℝ 1 (face M b) := by
  cases b
  · exact contDiff_id
  · exact (Soft.analytic_rev _).of_le le_top

private theorem smooth_T : ContDiff ℝ 1 M.T :=
  (Soft.analytic_T ..).of_le le_top

theorem face_face (x) : face M b (face M b x) = x := by
  cases b
  · rfl
  · exact Soft.rev_rev _ _

private theorem face_shift : Function.Semiconj (face M b) (shift M b) M.T := by
  intro x
  cases b
  · rfl
  · exact Soft.rev_T_symm ..

theorem route_succ (n) :
    route M b (n+1) = aim M.m M.b true ∘ route M b n := by
  unfold route
  rw [Function.iterate_succ']
  rfl

section
variable {M E b} (h : Conjugacy M.m M.b E)
include h

theorem pull_smooth (n) : ContDiff ℝ 1 (pull M E b n) := by
  have hp : ContDiff ℝ 1 (place E b) := by
    have he := h.chart.analytic.of_le (show 1 ≤ ω from le_top)
    cases b
    · exact he
    · exact (show ContDiff ℝ 1 turn from by unfold turn; cd).comp he
  have hs : ContDiff ℝ 1 (shift M b).symm := by
    cases b
    · exact Soft.contDiff_T_symm (m := fun _ => M.m) (b := fun _ => M.b)
        contDiff_const contDiff_const contDiff_id
    · exact smooth_T M
  exact hp.comp (iter_smooth hs n)

theorem forward_smooth (j) : ContDiff ℝ 1 (forward M E b j) :=
  (h.chart.analytic.of_le le_top).comp ((iter_smooth (smooth_T M) j).comp (face_smooth ..))

private theorem depart (x) :
    aim M.m M.b (!b) (place E b x) = E (M.T (face M b x)) := by
  cases b
  · exact h.step _
  · change weak _ _ (turn (E x)) = _
    rw [h.reversal]
    exact h.step _

/-- Disk access takes `n+1` soft steps; the journey has `j` more steps. -/
theorem timeline (j n : ℕ) :
    route M b (j+n) ∘ pull M E b (n+1) = forward M E b j := by
  have he : Function.Semiconj E M.T (aim M.m M.b true) := fun x => (h.step x).symm
  funext x
  let y := (shift M b).symm^[n+1] x
  have hy : (shift M b)^[n+1] y = x := (shift M b).right_inv.iterate _ _
  change (aim M.m M.b true)^[j+n] (aim M.m M.b (!b) (place E b y)) =
    E (M.T^[j] (face M b x))
  rw [depart h, ← he.iterate_right (j+n), Function.iterate_add_apply,
    ← Function.iterate_succ_apply, ← (face_shift M b).iterate_right (n+1), hy]

end

/-! ### Conditions for initialization -/

def mark (l r A : ℝ) : Set (Pose State) :=
  {p | cone p.2.1 ∧ cone p.2.2 ∧
    (p.1 ≠ l ∨ height p.2.1 < A/2) ∧ (p.1 ≠ r ∨ 2*A < height p.2.1)}

private theorem height_c : Continuous height :=
  continuous_const.mul (continuous_fst.comp continuous_snd)

private theorem cone_open : IsOpen {x | cone x} := by
  apply IsOpen.inter (isOpen_lt _ height_c)
  · exact (isOpen_lt ((continuous_snd.comp continuous_fst).abs)
        (continuous_const.mul height_c)).inter
      (isOpen_lt (continuous_const.mul (continuous_snd.comp continuous_snd).abs) height_c)
  · exact continuous_const.mul (continuous_fst.comp continuous_fst).abs

theorem mark_open (l r A) : IsOpen (mark l r A) := by
  have x : Continuous (fun p : Pose State => p.2.1) := continuous_fst.comp continuous_snd
  exact (cone_open.preimage x).inter
    ((cone_open.preimage (continuous_snd.comp continuous_snd)).inter
      (((isOpen_ne_fun continuous_fst continuous_const).union
        (isOpen_lt (height_c.comp x) continuous_const)).inter
        ((isOpen_ne_fun continuous_fst continuous_const).union
          (isOpen_lt continuous_const (height_c.comp x)))))

def ReadyDisk (l r : ℝ) (K : Set (Pose State)) (e : Disk) : Prop :=
  ∃ k : ℝ → Rn 2,
    let g := beginMap M E b ∘ e ∘ k
    ∀ t ∈ Icc l r, ContDiffAt ℝ 1 k t ∧ k t ∈ ball 0 M.δ ∧
      e (k t) ∈ M.box ∧ ContinuousAt (e ∘ k) t ∧
      ContDiffAt ℝ 1 g t ∧ pose g t ∈ K

def Seed (A : ℝ) : Prop :=
  ∃ l r n K, l ≤ r ∧ IsCompact K ∧ MapsTo (push (route M b n)) K (mark l r A) ∧
    ∀ e : Disk, D.Aimed M.δ (M.δ/3) e → ReadyDisk M E b l r K e

/-! ### Making seeds -/

/-- Access at the given radius. -/
private def Access (g : ℝ → PC 2) (r : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ n : ℕ, 0 < n ∧ ∀ e : Disk, D.Aimed M.δ (M.δ/3) e →
      ∃ k : ℝ → Rn 2, ∀ t ∈ closedBall 0 r,
        ‖k t‖ < M.δ ∧ CBound 1 k t M.δ ∧ ‖e (k t)‖ < M.δ ∧
        CBound 1 ((shift M b)^[n] ∘ M.target b ∘ e ∘ k - g) t η

variable {M E b} {l r A : ℝ}

private theorem disk_cont {e : Disk} (he : D.Aimed M.δ (M.δ/3) e)
    {y} (hy : y ∈ ball 0 M.δ) : ContinuousAt e y :=
  (plus (g := fun x => (0, x)) (he y (ball_subset_closedBall hy))
    (contDiffAt_const.prodMk contDiffAt_id)).continuousAt

private theorem seed_of_access (h : Conjugacy M.m M.b E)
    {g : ℝ → PC 2} {R : ℝ} (ha : Access M b g R) (lr : l ≤ r)
    (hR : Icc l r ⊆ closedBall 0 R)
    (hg : ∀ t ∈ Icc l r, ContDiffAt ℝ 1 g t)
    (j : ℕ) (hm : ∀ t ∈ Icc l r, pose (forward M E b j ∘ g) t ∈ mark l r A) :
    Seed M E b A := by
  have hf := forward_smooth (b := b) h j
  have hc : IsCompact (pose g '' Icc l r) :=
    isCompact_Icc.image_of_continuousOn fun t ht =>
      (pose_cont (hg t ht)).continuousWithinAt
  obtain ⟨η, hη, sub⟩ := hc.exists_cthickening_subset_open
    ((mark_open l r A).preimage (push_cont hf)) (by
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_preimage, push_pose hf (hg t ht)]
      exact hm t ht)
  obtain ⟨_ | n, hn, ha⟩ := ha η hη
  · omega
  have hp := pull_smooth (b := b) h (n+1)
  refine ⟨l, r, j+n, _, lr, (hc.cthickening (r := η)).image (push_cont hp), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [push_push (route_smooth ..) hp, timeline h]
    exact sub hx
  intro e he
  obtain ⟨k, hk⟩ := ha e he
  refine ⟨k, fun t ht => ?_⟩
  obtain ⟨y, ky, ey, z⟩ := hk t (hR ht)
  have by' : k t ∈ ball 0 M.δ := by simpa [mem_ball] using y
  have be : e (k t) ∈ M.box := by
    rw [D.Model.box, mem_closedBall, dist_zero_right]
    est [ey]
  refine ⟨one ky, by', be, (disk_cont he by').comp (one ky).continuousAt, ?_⟩
  obtain ⟨hz, close⟩ := pose_close z (hg t ht)
  have eqn : beginMap M E b ∘ e ∘ k =
      pull M E b (n+1) ∘ ((shift M b)^[n+1] ∘ M.target b ∘ e ∘ k) := by
    funext x
    exact congrArg (place E b) ((shift M b).left_inv.iterate _ _).symm
  rw [eqn, ← push_pose hp hz]
  exact ⟨hp.contDiffAt.comp t hz,
    mem_image_of_mem _ (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ ht) close)⟩

/-- Both deliveries can be started at the same height scale. -/
theorem seeds (hM : M.Valid) (h : Conjugacy M.m M.b E) :
    ∃ A, 200000 ≤ A ∧ ∀ b, Seed M E b A := by
  obtain ⟨g, hg, ⟨a, pa, ha⟩, ⟨c, pc, hc⟩⟩ := hM.access
  have ha' : Access M false (face M false ∘ g) a := ha
  have hc' : Access M true (face M true ∘ g) c := hc
  obtain ⟨r, pr, hr⟩ := Metric.eventually_nhds_iff.mp (hg.smooth.eventually (by decide))
  obtain ⟨ρ, ⟨pp, lt⟩, j, _, esc, lo, hi⟩ :=
    h.escape g hg (min (min a c) r) (lt_min (lt_min pa pc) pr) 200000
  let f := E ∘ M.T^[j] ∘ g
  change Escapes f ρ at esc
  change 200000 < height (f (-ρ)) at lo
  change 200000 * height (f (-ρ)) < height (f ρ) at hi
  refine ⟨3 * height (f (-ρ)), by est [lo], fun b => ?_⟩
  have pick : ∃ R, Access M b (face M b ∘ g) R ∧ ρ ≤ R := by
    cases b
    · exact ⟨a, ha', by est [lt]⟩
    · exact ⟨c, hc', by est [lt]⟩
  obtain ⟨R, acc, hR⟩ := pick
  have lr : -ρ ≤ ρ := by est [pp]
  refine seed_of_access h acc lr ?_ ?_ j ?_
  · rintro t ⟨u, v⟩
    rw [mem_closedBall]
    est [hR, u, v]
  · rintro t ⟨u, v⟩
    exact (face_smooth ..).contDiffAt.comp t (hr (by est [lt, u, v]))
  intro t ht
  have eqn : forward M E b j ∘ face M b ∘ g = f := by
    funext t
    exact congrArg (E ∘ M.T^[j]) (face_face M b (g t))
  rw [eqn]
  obtain ⟨_, h₁, h₂⟩ := esc t ht
  simp only [mark, mem_ofPred, pose]
  refine ⟨h₁, h₂, or_iff_not_imp_left.mpr ?_, or_iff_not_imp_left.mpr ?_⟩
  · rw [not_ne_iff]
    rintro rfl; est [lo]
  · rw [not_ne_iff]
    rintro rfl; est [lo, hi]

/-- With funding, ready disks supply the initial paid arc. -/
private theorem sponsor {T : Setup} {p : Plate} {e : Disk} {u : ℝ} {cast : State → Dock}
    {K : Set (Pose State)} {fee : PC 2 → Pair}
    (hd : ReadyDisk M E b l r K e)
    (δ : p.t.δ = M.δ)
    (target : MapsTo (Plate.target b p) M.box p.t.cut)
    (fund : ∀ x ∈ M.box,
      Receipt T u b (Plate.here T b u p x) .past (cast (beginMap M E b x)) (fee x) ∧
      ContinuousAt fee x) :
    ∃ g, Carries T b u p e cast l r g ∧ ∀ t ∈ Icc l r, pose g t ∈ K := by
  obtain ⟨k, hk⟩ := hd
  refine ⟨_, ⟨?_, ?_⟩, fun t ht => (hk t ht).2.2.2.2.2⟩
  · exact fun t ht => (hk t ht).2.2.2.2.1
  refine ⟨k, fee ∘ e ∘ k, fun t ht => ?_⟩
  obtain ⟨hs, hy, hx, hc, _⟩ := hk t ht
  have z : (e ∘ k) t ∈ M.box := hx
  obtain ⟨h, f⟩ := fund _ z
  exact ⟨hs, by rw [δ]; exact hy, target hx, f.comp hc, h⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Entry

/-! ### Compact shadowing -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

open Ul Entry Set
open scoped Gauge Pair
local notation "std" => Ul.std

variable [World]

namespace Scene

/-- Actual arc 1-jet. -/
@[ultra] def jet (g : Ul Curve) (t : Ul ℝ) : Ul (Pose State) :=
  pair t (pair (g t) (vel g t))

/-- An actual paid arc whose 1-jets are near standard model images. -/
def Shadow (S : Scene) (b : Bool) (p : Ul Plate) (e : Ul Disk)
    (l r : Ul ℝ) (K : Set (Pose State)) (q : Bool) (f : State → State) : Prop :=
  ∃ g, S.carries b p e q l r g ∧
    ∀ t ∈ Icc l r, ∃ y ∈ K, un (jet g t - std (push f y)) ≺⟦⊥⟧ 1

variable {S : Scene} {b : Bool} {p : Ul Plate} {e : Ul Disk}
  {K : Set (Pose State)}

namespace Valid

variable (h : S.Valid)
include h

private theorem shadow_step {l r q f} (c : S.Shadow b p e l r K q f)
    (hf : ContDiff ℝ 1 f) :
    S.Shadow b p e l r K true (aim S.m S.b q ∘ f) := by
  obtain ⟨g, cg, near⟩ := c
  have bdd t (ht : t ∈ Icc l r) : un (g t) ≼⟦⊥⟧ 1 ∧ un (vel g t) ≼⟦⊥⟧ 1 := by
    obtain ⟨_, _, n⟩ := near t ht
    pgrade [n] unfolding [jet]
  obtain ⟨a, ca, ha⟩ := h.advance cg (fun t ht => h.pass_bounded (bdd t ht).1 q)
  refine ⟨a, ca, fun t ht => ?_⟩
  obtain ⟨y, hy, n⟩ := near t ht
  obtain ⟨bx, bv⟩ := bdd t ht
  have smooth := aim_smooth S.m S.b q
  have m := near_continuous (push_cont smooth).continuousAt n
  have err : un (jet a t - std (push (aim S.m S.b q)) (jet g t)) ≺⟦⊥⟧ 1 := by
    have e' := h.compact_d bx bv q
    have e : un (S.run q (g t) - std (aim S.m S.b q) (g t)) ≺⟦⊥⟧ 1 := by
      tide [h.compact bx q, h.small.tiny]
    have eqn : std (push (aim S.m S.b q)) (jet g t) =
        pair t (pair (std (aim S.m S.b q) (g t)) (ud (std (aim S.m S.b q)) (g t) (vel g t))) := by
      transfer; rfl
    rw [eqn, jet, (ha t ht).1, (ha t ht).2]
    pgrade [e, e']
  refine ⟨y, hy, ?_⟩
  rw [← push_push smooth hf]
  pgrade [err, m]

private theorem shadow_route {l r} (c : S.Shadow b p e l r K (!b) id)
    {M : D.Model} (hm : M.m = S.m) (hb : M.b = S.b) (n : ℕ) :
    S.Shadow b p e l r K true (route M b n) := by
  induction n with
  | zero =>
    rw [route, hm, hb]
    exact h.shadow_step c contDiff_id
  | succ n ih =>
    rw [route_succ, hm, hb]
    exact h.shadow_step ih (route_smooth ..)

end Valid

variable {l r A : ℝ}

private theorem Shadow.trim {f}
    (c : S.Shadow b p e (std l) (std r) K true f)
    (ha : 0 < A) (lr : l ≤ r) (hm : MapsTo (push f) K (mark l r A)) :
    S.reaches b p e (std A) false := by
  obtain ⟨g, c, n⟩ := c
  have m : ∀ t ∈ Icc (std l) (std r), jet g t ∈ std (mark l r A) := by
    intro t ht
    obtain ⟨y, hy, hn⟩ := n t ht
    exact near_mem ((mark_open ..).mem_nhds (hm hy)) hn
  transfer [c, m]
  intro c m
  refine Reaches.trim c ha lr ?_ ?_
    (fun t ht => ⟨(m t ht).1, (m t ht).2.1⟩) (by simp)
  · exact ((m l ⟨le_rfl, lr⟩).2.2.1.resolve_left (not_not.mpr rfl)).le
  · exact ((m r ⟨lr, le_rfl⟩).2.2.2.resolve_left (not_not.mpr rfl)).le

namespace Prepared

variable {q : D.Job} {low : ℕ} {H : Ul ℝ}

private theorem shadow_start (h : S.Prepared q H) (hp : S.Funded q low H p)
    (hc : IsCompact K) (hd : std (ReadyDisk q.model S.e b l r K) e) :
    S.Shadow b p e (std l) (std r) K (!b) id := by
  obtain ⟨f, hf⟩ := hp.funded b
  let fee := pack f
  have paid : ∀ x ∈ std q.model.box,
      S.receipts b (std (Plate.here S.T b) S.t.u p x) .past
        (S.send (!b) (std (beginMap q.model S.e b) x)) (fee x) ∧
      std (ContinuousAt (X := PC 2) (Y := Pair)) fee x := by
    intro x hx
    obtain ⟨a, c⟩ := hf x hx
    refine ⟨?_, c.cont⟩
    dsimp only [fee]
    rw [c.internal.pack_apply, h.send_eq]
    exact a
  obtain ⟨g, cg, hg⟩ : ∃ g, S.carries b p e (!b) (std l) (std r) g ∧
      ∀ t ∈ Icc (std l) (std r), jet g t ∈ std K := by
    transfer [hd, hp.valid, paid]
    exact fun hd valid paid => sponsor hd valid.witness.δ_eq (valid.target_mem b) paid
  refine ⟨g, cg, fun t ht => ?_⟩
  simpa only [push_id] using near_compact hc (hg t ht)

theorem enter (h : S.Prepared q H) (hp : S.Funded q low H p)
    (ha : 0 < A) (seed : Seed q.model S.e b A)
    (test : std (fun p : Plate => p.t.Test) p e) :
    S.reaches b p e (std A) false := by
  obtain ⟨l, r, n, K, lr, hc, m, prep⟩ := seed
  have d : std (ReadyDisk q.model S.e b l r K) e := by
    transfer [hp.valid, test]
    intro valid test
    apply prep
    rw [← valid.witness.δ_eq]
    exact test
  have c := h.shadow_start hp hc d
  exact (h.shadow_route c h.m h.b n).trim ha lr m

end Prepared
end Scene
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
