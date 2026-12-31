module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Salon.Dispatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Park.Goal
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Salon

open Stabilization

/-!
# Smooth feedback with passive inputs

Finite board of active devices as in Loop (`Jack`), with arbitrary
smooth cut kernels. Passive measurements, border variables, profiled
passive inputs. See IV.Hk–Hl.

Instead of using a quantitative margin and transfer estimate, we'll
argue directly with the ideal games in the limit. So keep the finite
conditions separate here:

* Fix the averaged active readings, mode state and actuator inputs.
* Solve the profile problem `Trial` with these as trial values, by
  Loop's contraction (`Board.Fix`). This handles self interaction
  and the high-rank tails of the active couplings.
* That leaves finitely many rows for consistency, state and sensor
  equations.
* Homogenize all external data with **one** scalar, so by dimension
  we can always achieve zero residual with unit trial data (Lemma
  `projective`).

There will be two kinds of inputs:

* To solve inhomogeneous equations, we don't care which sensor values
  are achieved; the rows can be auxiliary conditions ignoring even
  contributions of external forcing. External costs can grow subpower;
  the normalization can weight the homogenizing variable accordingly.
* With no external offsets, one can test passive readings exactly;
  under the ideal scalar hypothesis we'll also get estimates for them
  and for the actuator obstruction.

For the finite rows we can test actual smooth fields directly (no need
to commute source and receiver tests).

Then we use the limiting game to actually close the smooth net, with
estimates.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Port
  Stabilization.Branching.Stab.Port.Control

open Filter Ultra Loop
open scoped Topology ContDiff FastInstances

open Stabilization.Branching.Stab.Port.Control.Design Pole

section Finite

/-! ## Profiles from kernels -/

variable [Rig]

/-- Cut kernels.

* credit to unstable state (`owe`)
* carried modes read by ports (`leak`)
* smooth responses between ports (even diagonal, omitting direct self) -/
structure Kernels (U : Type) where
  owe : U → Fin Rig.d → Sky → ℂ
  leak : U → (State →ₗ[ℂ] (Sky → ℂ))
  cross : U → U → Sky × Sky → ℂ

namespace Kernels

variable {U : Type} (k : Kernels U)

structure Smooth : Prop where
  owe (i j) : ContDiff ℝ ∞ (k.owe i j)
  leak (i s) : ContDiff ℝ ∞ (k.leak i s)
  cross (i r) : ContDiff ℝ ∞ (k.cross i r)

def credit (i : U) (L : Dispatch Sky) : State := fun j => L (k.owe i j)

def voice (i r : U) (L : Dispatch Sky) : Sky → ℂ :=
  fun z => L (fun w => k.cross i r (z,w))

variable [Fintype U]

def payment (L : U → Dispatch Sky) : State := ∑ i, k.credit i (L i)

def air (s : State) (L : U → Dispatch Sky) (i : U) : Sky → ℂ :=
  k.leak i s + ∑ r, k.voice i r (L r)

variable {L K J : U → Dispatch Sky}

lemma payment_smul (z : ℂ) :
    k.payment (z • L) = z • k.payment L := by
  rw [payment, payment, Finset.smul_sum]; rfl

lemma air_smul (z : ℂ) (s : State) (i : U) :
    k.air (z • s) (z • L) i = z • k.air s L i := by
  rw [air, air, map_smul, smul_add, Finset.smul_sum]; rfl

variable {k} (d : k.Smooth)
include d

lemma Smooth.cd_air (h : ∀ i, (L i).Regular) (s : State) (i : U) :
    ContDiff ℝ ∞ (k.air s L i) := by
  refine (d.leak i s).add ?_
  rw [show ∑ r, k.voice i r (L r) = (fun x => ∑ r, k.voice i r (L r) x) from
    funext fun x => Finset.sum_apply ..]
  exact ContDiff.sum fun r _ => (h r).lift (d.cross i r)

lemma Smooth.payment_add
    (e : ∀ i f, ContDiff ℝ ∞ f → J i f = L i f + K i f) :
    k.payment J = k.payment L + k.payment K := by
  unfold payment
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => funext fun j => e i _ (d.owe i j)

lemma Smooth.air_add
    (e : ∀ i f, ContDiff ℝ ∞ f → J i f = L i f + K i f)
    (s t : State) (i : U) :
    k.air (s+t) J i = k.air s L i + k.air t K i := by
  unfold air
  rw [map_add, add_add_add_comm (k.leak i s) _ (k.leak i t), ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun r _ => funext fun z =>
    e r _ (cd_slice (d.cross i r) z))

end Kernels

/-! ## Net inputs and equations -/

abbrev Slots (I : Type) (n : ℕ) := I ⊕ Passive n

structure Format (I : Type) (n : ℕ) where
  chart : Slots I n → Desk → Sky
  P : ℕ
  border : Bool
  scale : Passive n → ℝ

variable {I : Type} {n : ℕ}

/-- Inputs to one smooth system.

`q` is reciprocal twist.
`f` and `r` are external offset contributions for active and state
equations respectively. `target` is sensor data (no offset needed).
-/
structure Net (b : Format I n) extends Kernels (Slots I n) where
  q : ℂ
  jack : I → Jack
  f : I → Strip
  r : State
  target : Fin n → ℂ
  passive : Passive n → Dispatch Sky

/-- Finite values to close on the trial profiles:
mode state, actuator unknowns, averaged active readings. -/
abbrev Coin (I : Type) (n : ℕ) := State × (Fin n → ℂ) × (I → ℂ)

abbrev Bid (I : Type) (n : ℕ) := Coin I n × ℂ

namespace Bid

variable (w : Bid I n)

abbrev state := w.1.1
abbrev act := w.1.2.1
abbrev avg := w.1.2.2

def amp : Passive n → ℂ
  | .sensor _ => 0
  | .act i => w.act i
  | .win _ => w.2

lemma amp_add (w' : Bid I n) (p) : amp (w+w') p = w.amp p + w'.amp p := by
  rcases p with _ | _ | _
  · exact (add_zero _).symm
  · rfl
  · rfl

lemma amp_smul (z : ℂ) (p) : amp (z • w) p = z * w.amp p := by
  rcases p with _ | _ | _
  · exact (mul_zero _).symm
  · rfl
  · rfl

end Bid

namespace Net

variable {b : Format I n} (a : Net b)

def predict (w : Bid I n) : Slots I n → Dispatch Sky
  | .inl i => point (b.chart (.inl i)) ((a.jack i).g * w.avg i)
  | .inr p => w.amp p • a.passive p

def actual (w : Bid I n) (y : I → Strip) : Slots I n → Dispatch Sky
  | .inl i => .via (b.chart (.inl i)) ((a.jack i).emit (y i))
  | .inr p => w.amp p • a.passive p

variable [Fintype I]

def board : Board I Empty where
  active := Finset.univ
  jack := a.jack
  K i r := a.cross (.inl i) (.inl r) ∘
    Prod.map (b.chart (.inl i)) (b.chart (.inl r))
  C := 0
  E := 0
  D := 0

/-- Anticipated shape: inputs to contraction. -/
def shape (w : Bid I n) (i : I) : Strip :=
  w.2 • a.f i + (a.air w.state (a.predict w) (.inl i)) ∘ b.chart (.inl i)

def wave (w : Bid I n) (y : I → Strip) := a.air w.state (a.actual w y)

def cup (w : Bid I n) (y : I → Strip) (p : Passive n) : ℂ :=
  b.scale p * eye (a.wave w y (.inr p) ∘ b.chart (.inr p))

def due (w : Bid I n) (y : I → Strip) : Coin I n :=
  (w.state - carry b.P a.q w.state - w.2 • a.r - a.payment (a.actual w y),
    if b.border then (fun j => a.cup w y (.sensor j)) - w.2 • a.target else w.act,
    w.avg - fun i => (a.jack i).avg (y i))

def Trial (w : Bid I n) := a.board.Fix (a.shape w)

/-- Zero residual trial. -/
structure Plays (w : Bid I n) (y : I → Strip) : Prop where
  trial : a.Trial w y
  zero : a.due w y = 0

structure Suitable (M t : ℝ) : Prop where
  smooth : a.toKernels.Smooth
  passive (p) : (a.passive p).Regular
  data (i) : SmoothB (a.f i)
  chart (i) : Ripe (b.chart i) (b.chart i)
  stable : a.board.Stable (Fintype.card I) M t

lemma mem (i : I) : i ∈ a.board.active := Finset.mem_univ _

variable {a} {w w' : Bid I n} {y y' : I → Strip}

lemma Trial.cd (p : a.Trial w y) (i : I) : ContDiff ℝ ∞ (y i) :=
  p.fair.cd i (a.mem i)

namespace Plays

variable (p : a.Plays w y)
include p

lemma balance :
    w.state = carry b.P a.q w.state + w.2 • a.r + a.payment (a.actual w y) := by
  have e : w.state - _ - _ - _ = 0 := congrArg Prod.fst p.zero
  simpa only [← sub_add_eq_sub_sub, add_assoc, sub_eq_zero] using e

lemma unbordered (hb : b.border = false) : w.act = 0 := by
  simpa only [due, hb, Bool.false_eq_true, ↓reduceIte, Prod.snd_zero, Prod.fst_zero]
    using congrArg (fun p => p.2.1) p.zero

lemma sensor (hb : b.border = true) (j) : a.cup w y (.sensor j) = w.2 * a.target j := by
  have e : (fun j => a.cup w y (.sensor j)) = w.2 • a.target := by
    simpa only [due, hb, ↓reduceIte, Prod.snd_zero, Prod.fst_zero, sub_eq_zero]
      using congrArg (fun p => p.2.1) p.zero
  exact congrFun e j

lemma avg (i) : w.avg i = (a.jack i).avg (y i) :=
  sub_eq_zero.mp (congrArg (fun p => p.2.2 i) p.zero)

end Plays

/-! ## Trial profiles -/

omit [Fintype I] in
lemma predict_add (a : Net b) (w w' : Bid I n) : a.predict (w+w') = a.predict w + a.predict w' := by
  funext i f
  rcases i with i|p
  · simp only [Pi.add_apply, predict, point, Bid.avg, Prod.fst_add, Prod.snd_add, mul_add]
  · simp only [Pi.add_apply, predict, Bid.amp_add, add_smul]

omit [Fintype I] in
lemma predict_smul (a : Net b) (w : Bid I n) (z : ℂ) :
    a.predict (z • w) = z • a.predict w := by
  funext i f
  rcases i with i|p
  · simp only [Pi.smul_apply, predict, point, Bid.avg, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_left_comm _ z]
  · simp only [Pi.smul_apply, predict, Bid.amp_smul, smul_smul]

namespace Suitable

variable {M t : ℝ} (h : a.Suitable M t)
include h

lemma ready (i) : (a.jack i).Ready M t :=
  h.stable.jack i (a.mem i)

lemma shape_ok (w : Bid I n) (i) : SmoothB (a.shape w i) := by
  refine ((h.data i).smul _).add (pull_smoothB (h.chart _) (h.smooth.cd_air ?_ _ _))
  rintro (i|p)
  · exact point_cd (h.chart _).smooth _
  · exact (h.passive _).smul _

lemma total (w : Bid I n) : ∃ y, a.Trial w y :=
  h.stable.exists_fix (fun i _ => h.shape_ok w i)

lemma trial_add (p : a.Trial w y) (p' : a.Trial w' y') :
    a.Trial (w+w') (y+y') := by
  have eq : a.shape (w+w') = a.shape w + a.shape w' := by
    funext i
    rw [Pi.add_apply, shape, shape, shape, predict_add,
      show (w+w').state = w.state + w'.state from rfl, Prod.snd_add, add_smul]
    rw [h.smooth.air_add (L := a.predict w) (K := a.predict w')
      (J := a.predict w + a.predict w') (fun _ _ _ => rfl)]
    exact add_add_add_comm ..
  rw [Trial, eq]
  exact h.stable.fix_add p p'

lemma trial_smul (p : a.Trial w y) (z : ℂ) :
    a.Trial (z • w) (z • y) := by
  have eq : a.shape (z • w) = z • a.shape w := by
    funext i
    rw [Pi.smul_apply, shape, shape, predict_smul,
      show (z • w).state = z • w.state from rfl, Prod.smul_snd,
      smul_add, smul_smul, Kernels.air_smul]
    rfl
  rw [Trial, eq]
  exact h.stable.fix_smul p z

lemma density (p : a.Trial w y) (i) : Dispatch.Density ((a.jack i).emit (y i)) :=
  density_emit (h.ready i) (p.cd i)

lemma cd_wave (p : a.Trial w y) (i) : ContDiff ℝ ∞ (a.wave w y i) := by
  refine h.smooth.cd_air ?_ _ _
  rintro (i | p')
  · exact (h.density p i).regular (h.chart _).smooth
  · exact (h.passive _).smul _

lemma due_add (p : a.Trial w y) (p' : a.Trial w' y') :
    a.due (w+w') (y+y') = a.due w y + a.due w' y' := by
  have e : ∀ i f, ContDiff ℝ ∞ f →
      a.actual (w+w') (y+y') i f = a.actual w y i f + a.actual w' y' i f := by
    rintro (i|r) f d
    · rw [actual, Pi.add_apply, (h.ready i).emit_add (p.cd i) (p'.cd i)]
      exact Dispatch.via_add (h.chart _).smooth (h.density p i) (h.density p' i) d
    · simp only [actual, Bid.amp_add, add_smul, Pi.add_apply]
  have cups (r) : a.cup (w+w') (y+y') r = a.cup w y r + a.cup w' y' r := by
    rw [cup, cup, cup, wave, show (w+w').state = w.state + w'.state from rfl,
      h.smooth.air_add e, ← mul_add]
    exact congrArg _ (eyeAt_add ((h.cd_wave p _).comp (h.chart _).smooth)
      ((h.cd_wave p' _).comp (h.chart _).smooth) 0)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [due, Bid.state, Prod.fst_add, Prod.snd_add, map_add, add_smul, add_sub_add_comm,
      h.smooth.payment_add e]
  · by_cases bdr : b.border = true
    · funext j
      simp only [due, bdr, ↓reduceIte, Prod.fst_add, Prod.snd_add, add_smul,
        Pi.sub_apply, Pi.add_apply, cups, add_sub_add_comm]
    · simp [due, bdr]; rfl
  · funext i
    simp only [due, Bid.avg, Prod.snd_add, Prod.fst_add, Pi.sub_apply, Pi.add_apply, Jack.avg,
      (h.ready i).avgOn_add _ (p.cd i) (p'.cd i), add_sub_add_comm]

lemma due_smul (p : a.Trial w y) (z : ℂ) :
    a.due (z • w) (z • y) = z • a.due w y := by
  have e : a.actual (z • w) (z • y) = z • a.actual w y := by
    funext i
    rcases i with i|r
    · rw [actual, Pi.smul_apply, (h.ready i).emit_smul (p.cd i), Dispatch.via_smul]
      rfl
    · simp only [Pi.smul_apply, actual, Bid.amp_smul, smul_smul]
  have cups (r) : a.cup (z • w) (z • y) r = z * a.cup w y r := by
    rw [cup, cup, wave, e, show (z • w).state = z • w.state from rfl,
      Kernels.air_smul, mul_left_comm z]
    exact congrArg _ (eyeAt_smul ((h.cd_wave p _).comp (h.chart _).smooth) z 0)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [due, Bid.state, Prod.smul_fst, Prod.smul_snd, map_smul,
      smul_eq_mul, smul_sub, smul_smul, e, Kernels.payment_smul]
  · by_cases bdr : b.border = true
    · funext j
      simp only [due, bdr, ↓reduceIte, Prod.smul_fst, Prod.smul_snd,
        Pi.smul_apply, Pi.sub_apply, cups, smul_eq_mul, mul_sub, mul_assoc]
    · simp [due, bdr]; rfl
  · funext i
    simp only [due, Bid.avg, Prod.smul_snd, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, Jack.avg,
      Jack.avgOn_smul _ _ (p.cd i), smul_eq_mul, mul_sub]

lemma scale (p : a.Plays w y) (z : ℂ) :
    a.Plays (z • w) (z • y) :=
  ⟨h.trial_smul p.trial z, by rw [h.due_smul p.trial, p.zero, smul_zero]⟩

end Suitable
end Net

/-! ## Projective solve -/

omit [Rig] in
private lemma short_rect {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (R : E × ℂ → E → Prop)
    (add : ∀ {x y x' y'}, R x y → R x' y' → R (x+x') (y+y'))
    (scale : ∀ {x y}, R x y → ∀ c : ℂ, R (c • x) (c • y))
    (total : ∀ x, ∃ y, R x y) :
    ∃ x, R x 0 ∧ x ≠ 0 := by
  by_contra! inj
  let W : Submodule ℂ ((E × ℂ) × E) := {
    carrier := {w | R w.1 w.2}
    zero_mem' := by
      obtain ⟨_, h⟩ := total 0
      change R 0 0
      simpa only [zero_smul] using scale h 0
    add_mem' := fun ha hb => add ha hb
    smul_mem' := fun c _ h => scale h c }
  let p := (LinearMap.fst ℂ (E × ℂ) E).comp W.subtype
  let q := (LinearMap.snd ℂ (E × ℂ) E).comp W.subtype
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨y, h⟩ := total x
    exact ⟨⟨(x,y), h⟩, rfl⟩
  have hq : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨x,y⟩, h⟩ (rfl : y = 0)
    obtain rfl := inj x h
    rfl
  have le := (LinearMap.finrank_le_finrank_of_surjective hp).trans
    (LinearMap.finrank_le_finrank_of_injective hq)
  simp at le

namespace Net.Suitable

variable [Fintype I] {b : Format I n} {a : Net b} {M t : ℝ} (h : a.Suitable M t)
include h

lemma projective {A : ℝ} (ha : 0 < A) :
    ∃ w y, a.Plays w y ∧ max ‖w.1‖ (‖w.2‖ * A) = 1 := by
  have u : ∃ w, (∃ y, a.Trial w y ∧ a.due w y = 0) ∧ w ≠ 0 := by
    apply short_rect (fun w d => ∃ y, a.Trial w y ∧ a.due w y = d)
    · rintro _ _ _ _ ⟨_, p, rfl⟩ ⟨_, p', rfl⟩
      exact ⟨_, h.trial_add p p', h.due_add p p'⟩
    · rintro _ _ ⟨_, p, rfl⟩ z
      exact ⟨_, h.trial_smul p z, h.due_smul p z⟩
    · intro w
      obtain ⟨_, p⟩ := h.total w
      exact ⟨_, _, p, rfl⟩
  obtain ⟨w, ⟨y, p, e⟩, nz⟩ := u
  let r := max ‖w.1‖ (‖w.2‖ * A)
  have hr : 0 < r := by
    by_cases x : w.1 = 0
    · have z : w.2 ≠ 0 := fun v => nz (Prod.ext x v)
      exact (mul_pos (norm_pos_iff.mpr z) ha).trans_le (le_max_right ..)
    · exact (norm_pos_iff.mpr x).trans_le (le_max_left ..)
  refine ⟨_, _, h.scale ⟨p, e⟩ (r:ℂ)⁻¹, ?_⟩
  rw [Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, mul_assoc,
    ← mul_max_of_nonneg _ _ (norm_nonneg _), norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]
  exact inv_mul_cancel₀ hr.ne'

/-! ## Zero residual recovers actual feedback -/

variable {w : Bid I n} {y : I → Strip} (p : a.Plays w y)
include p

lemma active (i k : I) (l : Desk) :
    let r := Sum.inl i
    let s := Sum.inl k
    let z := b.chart r l
    a.voice r s (a.actual w y s) z =
      a.voice r s (a.predict w s) z + (a.jack k).blur Set.univ (a.board.K i k) (y k) l := by
  dsimp only [Kernels.voice, actual, predict, point]
  rw [via_push (h.chart _).smooth (h.density p.trial _)
      (cd_slice (h.smooth.cross _ _) _), p.avg k]
  exact (add_sub_cancel ..).symm

lemma air_eq (i : I) (l : Desk) :
    let r := Sum.inl i
    let z := b.chart r l
    a.wave w y r z = a.air w.state (a.predict w) r z +
      ∑ k, (a.jack k).blur Set.univ (a.board.K i k) (y k) l := by
  simp only [wave, Kernels.air, Pi.add_apply, Finset.sum_apply,
    Fintype.sum_sum_type (α₁ := I), h.active p, Finset.sum_add_distrib]
  simp only [add_assoc]
  rw [add_comm (∑ k, (a.jack k).blur Set.univ (a.board.K i k) (y k) l)]
  rfl

lemma feedback (i : I) :
    y i = w.2 • a.f i + a.wave w y (.inl i) ∘ b.chart (.inl i) + (a.jack i).echo (y i) := by
  refine (p.trial.eqn i (a.mem i)).trans ?_
  funext l
  simp only [shape, Board.mist, Pi.add_apply, Function.comp_apply, Finset.sum_apply]
  rw [h.air_eq p]
  simp only [add_assoc]
  rfl

end Net.Suitable

end Finite

/-!
## Closing the smooth net

Here is the main use of the point-loop design IV.Hk. From smooth
nets with a standard limiting game satisfying `Park.Works`, we
derive:

* a solution with tame emissions, for arbitrary tame offsets;
* at zero external offsets (so only passive inputs), control on
  readings, response and derivatives in the prediction of that game.

The homogenized plays with finite low costs are what we need to
analyze. We pass to actual scalar plays in the limit (with some
disturbed gains). No control on profile time derivatives is needed
for that passage. We use the no-kernel property to dehomogenize.

Compared to a direct perturbation proof, this approach only requires
*qualitative* passage in some projective plays, rather than pre-assign
an accuracy for the smooth solve and its measurements. The
small fixed bias allowed in the scalar game (not infinitesimal)
takes care of short-range interaction at active nodes.
-/

open Stabilization

variable {I : Type} {n : ℕ}

/-! ## Convergence to an ideal game -/

namespace Kernels

variable [Rig] {U : Type} [Fintype U]

structure Arrive (k : Hy (Kernels U)) (k₀ : Kernels U) : Prop where
  owe (i j) : Ripe (k.owe i j) (k₀.owe i j)
  leak (i) {s : Hy State} {s₀} : s ≈> s₀ → Ripe (k.leak i s) (k₀.leak i s₀)
  cross (i r) : Ripe (k.cross i r) (k₀.cross i r)

variable {k : Hy (Kernels U)} {k₀ : Kernels U} {L : Hy (U → Dispatch Sky)}
    {L₀ : U → Dispatch Sky}

lemma Arrive.payment (h : Arrive k k₀) (hL : ∀ i, Dispatch.Weak (L i) (L₀ i)) :
    k.payment L ≈> k₀.payment L₀ :=
  tendsto_finsetSum _ fun i _ => near_pi.mpr fun j => (hL i).send (h.owe i j)

lemma Arrive.air (h : Arrive k k₀) (hL : ∀ i, Dispatch.Weak (L i) (L₀ i))
    {s : Hy State} {s₀} (hs : s ≈> s₀) (i : U) :
    Ripe (k.air s L i) (k₀.air s₀ L₀ i) :=
  (h.leak i hs).add (.sum _ fun r => (hL r).lift (h.cross i r))

def points (c : U → Desk → Sky) (u : U → ℂ) (i : U) := point (c i) (u i)

/-- Testing these smooth kernels gives the right scalar readings. -/
structure Model (P : ℕ) (q : ℂ) (nodes : U → Node)
    (c : U → Desk → Sky) (k : Kernels U) : Prop where
  credit (i z) : k.credit i (point (c i) z) = z • post (nodes i)
  level (s u i) : eye (k.air s (points c u) i ∘ c i) = level P q nodes s u i

end Kernels

structure Game (I : Type) (n : ℕ) where
  P : ℕ
  nodes : Slots I n → Node
  k : Park.Knurl I n
  r : ℝ
  ε : ℝ
  η : ℝ
  border : Bool
  test : Park.Trial n
  entry : Park.Ports n

def power (scale : Passive n → ℝ) (entry : Park.Ports n) : Passive n → ℂ
  | .sensor _ => 0
  | .act i => scale (.act i)
  | .win p => scale (.win p) * entry.2 p

def fader (act : Fin n → ℂ) : Passive n → ℂ
  | .sensor _ => 0
  | .act i => act i
  | .win _ => 1

namespace Game

variable (g : Game I n)

def format (c : Slots I n → Desk → Sky) : Format I n :=
  ⟨c, g.P, g.border, g.k.readScale⟩

def strength := power g.k.sendScale g.entry

variable [Rig]

def send (w : Bid I n) : Slots I n → ℂ
  | .inl i => g.k.gain g.test.1 i * w.avg i
  | .inr p => w.amp p * g.strength p

lemma send_passive (w : Bid I n) (y : Fin n × Fin n → ℂ) (p : Passive n) :
    g.send w (.inr p) =
      g.k.sendScale p * Park.emit (w.2 • g.entry) (w.act, y) p := by
  rcases p with _ | _ | _
  · exact (mul_zero _).trans (mul_zero _).symm
  · exact mul_comm ..
  · exact mul_left_comm ..

/-- Rating the passive output vector against predictions. -/
def Score (v : Hy (Park.Ports n)) :=
  ∃ v₀, v ≈> v₀ ∧ ‖v₀ - Park.prediction g.P g.test g.entry‖ ≤ g.η * ‖g.entry‖

variable [Fintype I]

structure Good : Prop where
  works : Park.Works g.P g.nodes g.k g.r g.ε g.η
  tested : g.test ∈ Park.Tests g.P g.r g.border
  empty : g.border = false → g.entry = 0

def inVol (w : Bid I n) := level g.P g.test.2 g.nodes w.state (g.send w)

def cup (w : Bid I n) (p : Passive n) : ℂ :=
  g.k.readScale p * g.inVol w (.inr p)

def out (w : Bid I n) : Park.Ports n :=
  (w.act, fun p => g.cup w (.win p))

end Game

namespace Net

variable [Rig] [Fintype I]

def out {b : Format I n} (a : Net b) (w : Bid I n) (y : I → Strip) : Park.Ports n :=
  (w.act, fun p => a.cup w y (.win p))

variable {g : Game I n} {c : Slots I n → Desk → Sky}
    (β : Budget) (a : Hy (Net (g.format c)))
    (M : ℝ) (t : Hy ℝ) (k₀ : Kernels (Slots I n))

structure Tuned : Prop where
  good : g.Good
  q : a.q ≈> g.test.2
  gain (i) : (a.jack i).g ≈> g.k.gain g.test.1 i
  bias (i) : Ev (2 * ‖(a.jack i).bias‖ ≤ g.ε)
  width : t ≈> 0
  suitable : Ev (a.Suitable M t)
  passive (p) : Dispatch.Weak (a.passive p) (point (c (.inr p)) (g.strength p))
  target : a.target ≈> g.entry.1
  model : Kernels.Model g.P g.test.2 g.nodes c k₀
  arrive : Kernels.Arrive a.toKernels k₀
  jack (i) : Jack.Tamed β (a.jack i)
  profiles (i) : Tame β (a.f i)
  cost : ‖a.r‖ ≲[β] 1

variable (w : Hy (Bid I n)) (y : Hy (I → Strip))

/-- Solution at actual input scale. -/
structure TunedPlay : Prop where
  plays : Ev ((a.Plays w y ∧ w.2 = 1) ∧ ∃ M t, a.Suitable M t)
  bound : ‖w‖ ≲[β] 1
  source (i) : Tame β ((a.jack i).emit (y i))
  pure : Ev (a.f = 0 ∧ a.r = 0) →
    g.Score (a.out w y) ∧ ∀ i, Tame .base (a.wave w y i)

variable (w₀ : Bid I n) (D : ℝ)

/-- Bounds on (scaled) external data. -/
structure Cap {b : Format I n} (a : Net b) (z : ℂ) (d : ℝ) : Prop where
  profiles (i) : Soft (z • a.f i) d
  cost : ‖z • a.r‖ ≤ d

/-- Setup for bounded homogenized plays, external low cost converging
to `D`, possibly zero. -/
structure Round : Prop extends Tuned β a M t k₀ where
  plays : Ev (a.Plays w y)
  bid : w ≈> w₀
  cap : ∃ d : Hy ℝ, d ≈> D ∧ Ev (a.Cap w.2 d)

variable {β a M t k₀ w y w₀ D}

/-! ## Bounded rounds -/

lemma Tuned.chart (h : Tuned β a M t k₀) (i) : Ripe (c i) (c i) :=
  ev_const.mp (h.suitable.mono fun e => e.chart i)

namespace Round

variable (h : Round β a M t k₀ w y w₀ D)
include h

lemma active_near (i) : (a.jack i).g * w.avg i ≈> g.send w₀ (.inl i) :=
  ((h.gain i).map_nhds Complex.continuous_ofReal.continuousAt).mul (h.bid.fst.snd.snd.apply i)

lemma passive_weak (p) :
    Dispatch.Weak (w.amp p • a.passive p) (point (c (.inr p)) (g.send w₀ (.inr p))) := by
  have near : w.amp p ≈> w₀.amp p := by
    rcases p with _ | i | _
    · exact .const _
    · exact h.bid.fst.snd.fst.apply i
    · exact h.bid.snd
  have e : point (c (.inr p)) (g.send w₀ (.inr p)) =
      w₀.amp p • point (c (.inr p)) (g.strength p) :=
    funext fun _ => mul_left_comm _ (w₀.amp p) _
  rw [e]
  exact (h.passive p).smul near

lemma predict (i) :
    Dispatch.Weak (a.predict w i) (Kernels.points c (g.send w₀) i) := by
  rcases i with i|p
  · exact point_weak (h.chart _) (h.active_near i)
  · exact h.passive_weak p

lemma shape (i) : ∀ᶠ A in atTop, Ev (Soft (a.shape w i) A) := by
  have rp := (h.arrive.air h.predict h.bid.fst.fst (.inl i)).comp (h.chart (.inl i))
  obtain ⟨B, flat⟩ := tame_flat rp.toTame 3
  obtain ⟨d, hd, cap⟩ := h.cap
  filter_upwards [eventually_ge_atTop (D+1+B)] with A le
  filter_upwards [cap, flat, hd.ev_lt (.const _) (lt_add_one D)] with _ e f t
  exact ((e.profiles i).add f.soft).mono ((add_le_add_left t.le B).trans le)

lemma low (i) : ∃ A : ℝ, Ev (Soft (y i) A) := by
  obtain ⟨A, nn, hf⟩ := ((eventually_ge_atTop 0).and (eventually_all.mpr h.shape)).exists
  refine ⟨N M * (2*A), ?_⟩
  filter_upwards [h.plays, h.suitable, eventually_all.mpr hf] with _ p s f
  exact (s.stable.fix_cost p.trial ⟨nn, fun j _ => f j⟩).soft i (a.mem i)

lemma avg (i) : (a.jack i).avg (y i) ≈> w₀.avg i :=
  (h.bid.fst.snd.snd.apply i).congr (h.plays.mono fun p => p.avg i)

lemma actual (i) :
    Dispatch.Weak (a.actual w y i) (Kernels.points c (g.send w₀) i) := by
  rcases i with i|p
  · obtain ⟨_, l⟩ := h.low i
    exact weak_emit (h.chart _) h.width (h.suitable.mono fun s => s.ready i) l
      ((h.active_near i).congr (h.plays.mono fun p => congrArg _ (p.avg i)))
  · exact h.passive_weak p

lemma wave (i) :
    Ripe (a.wave w y i) (k₀.air w₀.state (Kernels.points c (g.send w₀)) i) :=
  h.arrive.air h.actual h.bid.fst.fst i

lemma loop (i) :
    Ev (y i = w.2 • a.f i + a.wave w y (.inl i) ∘ c (.inl i) + (a.jack i).echo (y i)) :=
  (h.suitable.and h.plays).mono fun e => e.1.feedback e.2 i

lemma tame (i) : Tame β (y i) := by
  obtain ⟨_, l⟩ := h.low i
  refine (h.jack i).bootstrap ⟨_, bconst _, l⟩ ?_ (h.loop i)
  exact ((h.profiles i).cscale (β.of_bound (near_bound h.bid.snd))).add
    (tame_mono ((h.wave _).comp (h.chart _)).toTame β)

lemma cup (p) : a.cup w y p ≈> g.cup w₀ p := by
  rw [Game.cup, Game.inVol, ← h.model.level]
  exact (Near.const _).mul ((h.wave _).comp (h.chart _)).eye

lemma out : a.out w y ≈> g.out w₀ :=
  h.bid.fst.snd.fst.prodMk (near_pi.mpr fun p => h.cup (.win p))

lemma observe :
    Park.Observe g.border (w₀.2 • g.entry) (g.out w₀) (g.cup w₀) where
  unbordered b := ⟨by rw [h.good.empty b, smul_zero],
    h.bid.fst.snd.fst.eq_of_const (h.plays.mono fun p => p.unbordered b)⟩
  sensors b i := (h.cup _).eq_of_eq (h.bid.snd.mul (h.target.apply i))
    (h.plays.mono fun p => p.sensor b i)
  windows _ := rfl

end Round

/-! ## Vanishing external low cost -/

namespace Round

variable (h : Round β a M t k₀ w y w₀ 0)
include h

lemma paid : debt g.P g.test.2 g.nodes w₀.state (g.send w₀) = 0 := by
  obtain ⟨d, hd, cap⟩ := h.cap
  have tiny : w.2 • a.r ≈> (0 : State) := squeeze_zero_norm' (cap.mono fun e => e.cost) hd
  have car : carry g.P a.q w.state ≈> carry g.P g.test.2 w₀.state :=
    h.q.smul ((Near.const (act g.P)).clm_apply h.bid.fst.fst)
  have e := h.bid.fst.fst.eq_of_eq ((car.add tiny).add (h.arrive.payment h.actual))
    (h.plays.mono fun p => p.balance)
  simpa only [add_zero, Kernels.payment, Kernels.points, h.model.credit, debt,
    sub_eq_zero, sub_eq_iff_eq_add'] using e

lemma factor (i) : ∃ z : ℂ, ‖z - 1‖ ≤ g.ε ∧ w₀.avg i = z * g.inVol w₀ (.inl i) := by
  obtain ⟨d, hd, cap⟩ := h.cap
  obtain ⟨_, l⟩ := h.low i
  rw [Game.inVol, ← h.model.level]
  exact error_factor h.good.works.margin.le
    (feedback h.width (h.suitable.mono fun e => e.ready i) l hd
      (cap.mono fun e => e.profiles i) ((h.wave _).comp (h.chart _))
      (h.loop i) (h.bias i) (h.avg i))

lemma win :
    (w₀.1 = 0 ∧ w₀.2 • g.entry = 0 ∧ g.out w₀ = 0) ∨
      Park.Goal g.P g.η g.border g.test (w₀.2 • g.entry) (g.out w₀) := by
  choose z hz ez using h.factor
  have p : Park.Plays g.P g.nodes g.k g.border g.test z w₀.state (g.send w₀)
      (w₀.2 • g.entry) (g.out w₀) := by
    refine ⟨h.paid, fun i => ?_, fun p => g.send_passive w₀ _ p, h.observe⟩
    rw [Game.send, ez, ← mul_assoc, mul_comm _ (z i)]
    rfl
  rcases h.good.works.wins h.good.tested hz p with ⟨es, eu, ex, ey⟩|win
  · have ea := congrArg Prod.fst ey
    refine .inl ⟨Prod.ext es (Prod.ext ea (funext fun i => ?_)), ex, ey⟩
    change w₀.avg i = 0
    rw [ez, Game.inVol, level, es, eu]
    simp [readout]
  · exact .inr win

lemma kernel (z : w₀.2 = 0) : w₀.1 = 0 := by
  rcases h.win with win|⟨-, e⟩
  · exact win.1
  rw [z, zero_smul, norm_zero, mul_zero] at e
  exact (e.not_ge (norm_nonneg _)).elim

lemma score (z : w₀.2 = 1) : g.Score (a.out w y) := by
  refine ⟨_, h.out, ?_⟩
  have win := h.win
  rw [z, one_smul] at win
  rcases win with ⟨-, x, y⟩|e
  · have p : Park.prediction g.P g.test 0 = 0 := by
      ext
      all_goals simp [Park.prediction, Park.dream]
    simp [x, y, p]
  exact e.2.le

end Round

/-! ## Dehomogenizing -/

section
variable {b : Format I n} {a' : Net b}

omit [Fintype I] in
lemma Cap.zero (h : a'.f = 0 ∧ a'.r = 0) (z : ℂ) : a'.Cap z 0 :=
  ⟨fun i => by rw [h.1, Pi.zero_apply, smul_zero]; exact Soft.zero, by simp [h.2]⟩

omit [Fintype I] in
lemma Cap.mono {z : ℂ} {A B : ℝ} (h : a'.Cap z A) (le : A ≤ B) : a'.Cap z B :=
  ⟨fun i => (h.profiles i).mono le, h.cost.trans le⟩

omit [Fintype I] in
lemma Cap.smul {A} (h : a'.Cap 1 A) (z : ℂ) : a'.Cap z (‖z‖ * A) := by
  obtain ⟨f, r⟩ := h
  simp only [one_smul] at f r
  exact ⟨fun i => (f i).smul z,
    (norm_smul ..).trans_le (mul_le_mul_of_nonneg_left r (norm_nonneg _))⟩

end

omit [Rig] [Fintype I] in
lemma bsum {v : I → Hy ℝ} (s : Finset I) (h : ∀ i, v i ≲[β] 1) :
    ∑ i ∈ s, v i ≲[β] 1 := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using bconst 0
  | insert _ _ hi ih => simpa only [Finset.sum_insert hi] using (h _).add ih

namespace Tuned

variable (h : Tuned β a M t k₀)
include h

lemma weight : ∃ A : Hy ℝ, A ≲[β] 1 ∧ Ev (1 ≤ A ∧ a.Cap 1 A) ∧
    (Ev (a.f = 0 ∧ a.r = 0) → A ≲ 1) := by
  by_cases pure : Ev (a.f = 0 ∧ a.r = 0)
  · exact ⟨1, .rfl, pure.mono fun p => ⟨le_rfl, (Cap.zero p 1).mono zero_le_one⟩, fun _ => .rfl⟩
  choose v b f using fun i => (h.profiles i).flat 3
  refine ⟨_, ((bconst 1).add h.cost).add (bsum Finset.univ b), ?_, fun e => (pure e).elim⟩
  filter_upwards [eventually_all.mpr f] with _ d
  have nn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (d i).nn)
  refine ⟨le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) nn,
    fun i => ?_, ?_⟩
  · rw [one_smul]
    exact (d i).soft.mono ((Finset.single_le_sum (fun i _ => (d i).nn)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (by positivity)))
  · rw [one_smul]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) nn

lemma lift_projective {A : Hy ℝ} (cap : Ev (1 ≤ A ∧ a.Cap 1 A)) :
    ∃ (w : Hy (Bid I n)) (y : Hy (I → Strip)), ∃ w₀ D, Round β a M t k₀ w y w₀ D ∧
      D ≠ 0 ∧ ‖w.2‖ * A ≈> D := by
  have tot := (h.suitable.and cap).mono fun e => e.1.projective (zero_lt_one.trans_le e.2.1)
  obtain ⟨w, s⟩ := ev_exists.mp tot
  obtain ⟨y, s⟩ := ev_exists.mp s
  obtain ⟨plays, eq⟩ := ev_and.mp s
  have maxle := eq.mono fun e => max_le_iff.mp e.le
  have le := cap.mono fun c => le_mul_of_one_le_right (norm_nonneg w.2) c.1
  obtain ⟨w₀, nw⟩ := exists_near_of_norm_le (x := w)
    ((maxle.and le).mono fun e => max_le e.1.1 (e.2.trans e.1.2))
  obtain ⟨D, hd⟩ := exists_near_of_norm_le (x := ‖w.2‖ * A)
    ((maxle.and le).mono fun e =>
      (abs_of_nonneg ((norm_nonneg _).trans e.2)).trans_le e.1.2)
  have rd : Round β a M t k₀ w y w₀ D :=
    ⟨h, plays, nw, _, hd, cap.mono fun c => c.2.smul w.2⟩
  refine ⟨w, y, w₀, D, rd, ?_, hd⟩
  rintro rfl
  have z := norm_le_zero_iff.mp (nw.snd.norm.le hd le)
  have ne := (nw.fst.norm.max hd).eq_of_const eq
  rw [rd.kernel z, norm_zero, max_self] at ne
  exact zero_ne_one ne

lemma pure_score
    (p : Ev (a.Plays w y ∧ w.2 = 1))
    (b : ‖w‖ ≲ 1) (z : Ev (a.f = 0 ∧ a.r = 0)) :
    g.Score (a.out w y) ∧ ∀ i, Tame .base (a.wave w y i) := by
  obtain ⟨w₀, nw⟩ := extract b
  have rd : Round β a M t k₀ w y w₀ 0 :=
    ⟨h, p.left, nw, _, .const 0, z.mono fun e => .zero e w.2⟩
  exact ⟨rd.score (nw.snd.eq_of_const p.right), fun i => (rd.wave i).toTame⟩

omit h [Rig] [Fintype I] in
lemma inv_bound {z : Hy ℂ} {A : Hy ℝ} (hd : ‖z‖ * A ≈> D) (ne : D ≠ 0) :
    Ev (z ≠ 0) ∧ ‖z⁻¹‖ ≲ A := by
  have nz := hd.ev_ne (.const 0) ne
  refine ⟨nz.mono fun e => norm_ne_zero_iff.mp (left_ne_zero_of_mul e), ?_⟩
  obtain ⟨B, b, h⟩ := (hd.inv ne).bounded
  refine ⟨B, b, ?_⟩
  filter_upwards [nz, h] with _ hz hb
  have le := mul_le_mul_of_nonneg_right hb.le (abs_nonneg A)
  rwa [Real.norm_eq_abs, ← abs_mul, mul_inv, mul_assoc,
    inv_mul_cancel₀ (right_ne_zero_of_mul hz), mul_one, ← norm_inv] at le

theorem solve : ∃ (w : Hy (Bid I n)) (y : Hy (I → Strip)), TunedPlay β a w y := by
  obtain ⟨A, sub, cap, light⟩ := h.weight
  obtain ⟨w, y, w₀, D, rd, ne, hd⟩ := h.lift_projective cap
  obtain ⟨nz, b⟩ := inv_bound hd ne
  let r : Hy ℂ := w.2⁻¹
  have p : Ev (a.Plays (r • w) (r • y) ∧ (r • w).2 = 1) := by
    filter_upwards [rd.plays, h.suitable, nz] with _ p s nz using ⟨s.scale p r, inv_mul_cancel₀ nz⟩
  have cost : ‖r • w‖ ≲ A := by
    simpa only [norm_smul, mul_one] using b.mul (near_bound rd.bid)
  refine ⟨_, _, (p.and h.suitable).mono (fun e => ⟨e.1, _, _, e.2⟩), (β.of_bound cost).trans sub,
    fun i => (h.jack i).emission ((rd.tame i).cscale ((β.of_bound b).trans sub)),
    fun z => h.pure_score p (cost.trans (light z)) z⟩

end Tuned
end Net

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Salon
