module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Grade
public import OAI.MathematicalPhysics.NewtonianGravity.UltraTaylor

/-!
# Normal modulation: forcing on a passage

Vary the endpoints of an edge away from the reference edge (formal zero
states). To first order the short site motion dominates the eliminated long
site motion; in a passage window this appears, to required accuracy, solely
as a motion in the center variable at the entrance to calibration. Thus only
one directional derivative of the passage matrix will contribute.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

noncomputable section

open Ul
open scoped Gauge Pair

local notation "std" => Ul.std

namespace Scene.Modulation

variable [World]

section

/-!
## Error algebra

A first-order step (`Step`), its Taylor propagation, and the multiplicative
specialization for determinant-one normal matrices (`Wave`).
-/

variable {g : Gauge (Ul ℝ)} {a b d w : Ul ℝ}

theorem scaled {x y : Ul ℝ} (hx : x ≼⟦g⟧ 1) (hy : y ≼⟦g⟧ a) : x * y ≼⟦g⟧ a :=
  one_mul a ▸ hx.mul hy

theorem scaled' {x y : Ul ℝ} (hx : x ≼⟦g⟧ a) (hy : y ≼⟦g⟧ 1) : x * y ≼⟦g⟧ a :=
  mul_one a ▸ hx.mul hy

section Vector

variable {E : Type} [NormedAddCommGroup E] {x y z : Ul E}

theorem vzero : un (0 : Ul E) ≼⟦g⟧ a := by
  rw [un_zero]
  exact Gauge.of_abs_le _ (by rw [abs_zero]; exact abs_nonneg _)

theorem vstd (c : E) : un (std c) ≼⟦g⟧ 1 := by rw [un_std]; grade []

theorem vadd (hx : un x ≼⟦g⟧ a) (hy : un y ≼⟦g⟧ a) :
    un (x + y) ≼⟦g⟧ a :=
  (g.of_le (un_nonneg _) (un_add_le ..)).trans (hx.add hy)

theorem vclose (hx : un (x - y) ≼⟦g⟧ a) (hy : un (y - z) ≼⟦g⟧ a) :
    un (x - z) ≼⟦g⟧ a :=
  sub_add_sub_cancel x y z ▸ vadd hx hy

theorem vbound (hx : un (x - y) ≼⟦g⟧ a) (hy : un y ≼⟦g⟧ a) : un x ≼⟦g⟧ a :=
  sub_add_cancel x y ▸ vadd hx hy

theorem vsymm (hx : un (x - y) ≼⟦g⟧ a) : un (y - x) ≼⟦g⟧ a := by
  rwa [← neg_sub, un_neg]

variable [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem vsmul (c : Ul ℝ) (x : Ul E) : un (c • x) ≼⟦g⟧ c * un x := by
  rw [un_smul]
  exact (g.of_abs_le (abs_abs _).le).mul (.refl ..)

theorem vapp {L : Ul (E →L[ℝ] F)} (hL : un L ≼⟦g⟧ a) (hx : un x ≼⟦g⟧ b) :
    un (uclm L x) ≼⟦g⟧ a * b := by
  refine Gauge.LE.trans (g.of_le (un_nonneg _) ?_) (hL.mul hx)
  transfer
  exact ContinuousLinearMap.le_opNorm ..

theorem vlinear (L : E →L[ℝ] F) (hx : un x ≼⟦g⟧ a) : un (uclm (std L) x) ≼⟦g⟧ a :=
  one_mul a ▸ vapp (vstd L) hx

end Vector

section Variation

variable {E : Type} [NormedAddCommGroup E] {x r c v : Ul E}

/-- First-order variation at two levels:
the reference `r` is near `c`, and `x` varies from `r` by a
first-order term `v` (size at most `w`) plus error.
`d` is the precision. -/
structure Step (g : Gauge (Ul ℝ)) (d w : Ul ℝ) (x r c v : Ul E) : Prop where
  near : un (r - c) ≼⟦g⟧ d
  amp : un v ≼⟦g⟧ w
  err : un (x - (r + v)) ≼⟦g⟧ d * w

namespace Step

/-- To feed all fields through `pgrade`. -/
theorem iff :
    Step g d w x r c v ↔
      (un (r - c) ≼⟦g⟧ d ∧ un v ≼⟦g⟧ w ∧ un (x - (r + v)) ≼⟦g⟧ d * w) :=
  ⟨fun h => ⟨h.near, h.amp, h.err⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

variable (h : Step g d w x r c v)
include h

theorem weaken (hd : d ≼⟦g⟧ a) : Step g a w x r c v :=
  ⟨h.near.trans hd, h.amp, h.err.trans (hd.mul (.refl ..))⟩

theorem err' : un ((x - r) - v) ≼⟦g⟧ d * w :=
  (sub_sub x r v).symm ▸ h.err

theorem delta (hd : d ≼⟦g⟧ 1) : un (x - r) ≼⟦g⟧ w :=
  vbound (h.err'.trans (scaled hd (.refl ..))) h.amp

theorem move {c' : Ul E} (hc : un (c - c') ≼⟦g⟧ d) : Step g d w x r c' v :=
  ⟨vclose h.near hc, h.amp, h.err⟩

theorem adjust {v' : Ul E} (hd : d ≼⟦g⟧ 1) (hv : un (v - v') ≼⟦g⟧ d * w) :
    Step g d w x r c v' :=
  ⟨h.near,
    vbound ((vsymm hv).trans (scaled hd (.refl ..))) h.amp,
    vclose h.err (by rwa [add_sub_add_left_eq_sub])⟩

variable [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Propagation through a smooth map. Use the second-order bound on the
short chord; only Lipschitz move of the derivative needed over the longer
distance from center to reference. -/
theorem map {f : Ul E → Ul F} (hf : Good g ⊤ f c a)
    (hd : d ≺⟦g⟧ 1) (hw : w ≼⟦g⟧ d) (ha : a ≼⟦g⟧ 1) :
    Step g d (a * w) (f x) (f r) (f c) (ud f c v) := by
  have hr := h.near.trans_lt hd
  have hx := h.delta hd.le
  refine ⟨(hf.lip le_top hr).trans (scaled ha h.near),
    (hf.ud_le le_top _).trans ((Gauge.LE.refl ..).mul h.amp), ?_⟩
  rw [mul_left_comm]
  have ht := (hf.shift hr).taylor_one_sub le_top (hx.trans_lt (hw.trans_lt hd))
  rw [sq] at ht
  refine vclose (ht.trans ((Gauge.LE.refl ..).mul ((hx.trans hw).mul hx))) ?_
  rw [add_sub_add_left_eq_sub]
  refine vclose (y := ud f c (x - r)) ?_ ?_
  · have key (L M : Ul (E →L[ℝ] F)) (u : Ul E) :
        uclm L u - uclm M u = uclm (L - M) u := by transfer; rfl
    unfold ud
    rw [key, ← mul_assoc]
    have hD := (hf.fderiv le_top).lip (le_top : (1 : ℕ∞) ≤ ⊤) hr
    exact vapp (hD.trans ((Gauge.LE.refl ..).mul h.near)) hx
  · rw [← ud_sub_input]
    exact (hf.ud_le le_top _).trans ((Gauge.LE.refl ..).mul h.err')

theorem linear (L : E →L[ℝ] F) :
    Step g d w (uclm (std L) x) (uclm (std L) r) (uclm (std L) c) (uclm (std L) v) := by
  refine ⟨?_, vlinear L h.amp, ?_⟩
  · rw [← uclm_sub_input]; exact vlinear L h.near
  · rw [← uclm_add_input, ← uclm_sub_input]; exact vlinear L h.err

end Step

end Variation

abbrev Mat := Ul Pair.End

@[ultra] def det (x : Mat) : Ul ℝ := std (ContinuousLinearMap.det : Pair.End → ℝ) x

@[ultra] def cof (x : Mat) : Mat := uclm (std Pair.adj) x

theorem vmul {x y : Mat} (hx : un x ≼⟦g⟧ a) (hy : un y ≼⟦g⟧ b) :
    un (x * y) ≼⟦g⟧ a * b := by
  refine Gauge.LE.trans (g.of_le (un_nonneg _) ?_) (hx.mul hy)
  transfer
  exact norm_mul_le ..

theorem vleft {x y : Mat} (hx : un x ≼⟦g⟧ 1) (hy : un y ≼⟦g⟧ b) :
    un (x * y) ≼⟦g⟧ b :=
  one_mul b ▸ vmul hx hy

theorem vright {x y : Mat} (hx : un x ≼⟦g⟧ a) (hy : un y ≼⟦g⟧ 1) :
    un (x * y) ≼⟦g⟧ a :=
  mul_one a ▸ vmul hx hy

theorem vone : un (1 : Mat) ≼⟦g⟧ 1 := by
  rw [show (1 : Mat) = std 1 by transfer; rfl]
  exact vstd _

theorem smul_mul (a : Ul ℝ) (x y : Mat) : (a • x) * y = a • (x * y) := by
  transfer; exact smul_mul_assoc ..

theorem mul_smul' (x : Mat) (a : Ul ℝ) (y : Mat) : x * (a • y) = a • (x * y) := by
  transfer; exact mul_smul_comm ..

/-- Variation of normal matrices with determinant-one reference. -/
structure Wave (g : Gauge (Ul ℝ)) (d w : Ul ℝ) (x r c v : Mat) : Prop
    extends Step g d w x r c v where
  bounded : un c ≼⟦g⟧ 1
  unit : det r = 1

namespace Wave

variable {x r c v x' r' c' v' : Mat}

theorem const (hc : un c ≼⟦g⟧ 1) (hr : un (r - c) ≼⟦g⟧ d) (hu : det r = 1) :
    Wave g d w r r c 0 where
  near := hr
  amp := vzero
  err := by rw [add_zero, sub_self]; exact vzero
  bounded := hc
  unit := hu

/-- Compose variations to first order. -/
theorem mul (h : Wave g d w x r c v) (k : Wave g d w x' r' c' v')
    (hd : d ≼⟦g⟧ 1) (hw : w ≼⟦g⟧ d) :
    Wave g d w (x * x') (r * r') (c * c') (v * c' + c * v') where
  bounded := vleft h.bounded k.bounded
  unit := by
    rw [show det (r * r') = det r * det r' by transfer; exact Pair.det_mul ..,
      h.unit, k.unit, mul_one]
  amp := vadd (vright h.amp k.bounded) (vleft h.bounded k.amp)
  near := by
    refine vclose (y := c * r') ?_ ?_
    · rw [← sub_mul]; exact vright h.near (vbound (k.near.trans hd) k.bounded)
    · rw [← mul_sub]; exact vleft h.bounded k.near
  err := by
    have ek := k.delta hd
    rw [← sub_sub, show x * x' - r * r' = (x - r) * x' + r * (x' - r') by
          rw [sub_mul, mul_sub, sub_add_sub_cancel],
        add_sub_add_comm]
    apply vadd
    · refine vclose (y := (x - r) * c') ?_ ?_
      · rw [← mul_sub, mul_comm d w]
        exact vmul (h.delta hd) (vclose (ek.trans hw) k.near)
      · rw [← sub_mul]
        exact vright h.err' k.bounded
    · refine vclose (y := c * (x' - r')) ?_ ?_
      · rw [← sub_mul]
        exact vmul h.near ek
      · rw [← mul_sub]
        exact vleft h.bounded k.err'

theorem weaken (h : Wave g d w x r c v) (hd : d ≼⟦g⟧ a) :
    Wave g a w x r c v :=
  ⟨h.toStep.weaken hd, h.bounded, h.unit⟩

theorem cofactor (h : Wave g d w x r c v) :
    Wave g d w (cof x) (cof r) (cof c) (cof v) where
  toStep := h.toStep.linear Pair.adj
  bounded := vlinear Pair.adj h.bounded
  unit := (show det (cof r) = det r by transfer; exact Pair.det_adj ..).trans h.unit

end Wave

section Rotation

omit [World] in
theorem mirror_eq : mirror = Pair.mat 1 0 0 (-1) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [Pair.mat_apply, one_mul, zero_mul, add_zero, zero_mul, neg_one_mul, zero_add]
  rfl

theorem Wave.reverse {x r c v : Mat} (h : Wave g d w x r c v) :
    Wave g d w (adj x) (adj r) (adj c) (adj v) := by
  have e (x : Mat) :
      adj x = uclm (std (ContinuousLinearMap.mulLeftRight ℝ Pair.End mirror mirror))
        (cof x) := by unfold adj; transfer; rfl
  have u : det (adj r) = det r := by
    unfold adj
    transfer
    rw [Pair.det_mul, Pair.det_mul, Pair.det_adj, mirror_eq, Pair.det_mat,
      one_mul, zero_mul, sub_zero, neg_one_mul, mul_neg_one, neg_neg]
  refine ⟨?_, ?_, u.trans h.unit⟩
  · rw [e, e, e, e]; exact h.cofactor.toStep.linear _
  · rw [e]; exact vlinear _ h.cofactor.bounded

@[ultra] def rot (α : Ul ℝ) : Mat := std Pair.rot α

theorem vrot (α : Ul ℝ) : un (rot α) ≼⟦g⟧ 1 := by
  have h : un (rot α) ≤ 2 := by transfer; exact Pair.norm_rot_le _
  exact (g.of_le (un_nonneg _) h).trans (by grade [])

theorem Wave.spin (α : Ul ℝ) : Wave g d w (rot α) (rot α) (rot α) 0 :=
  Wave.const (vrot α) (by rw [sub_self]; exact vzero) (by transfer; exact Pair.det_rot _)

theorem rot_add (α β : Ul ℝ) : rot (α + β) = rot α * rot β := by
  transfer; exact Pair.rot_add ..

theorem rot_zero : rot 0 = 1 := by transfer; exact Pair.rot_zero

theorem cof_rot (α : Ul ℝ) : cof (rot α) = rot (-α) := by
  transfer; exact Pair.adj_rot ..

@[ultra] def J : Mat := std mirror

theorem J_sq : J * J = 1 := by
  transfer
  refine ContinuousLinearMap.ext fun x => Prod.ext rfl ?_
  exact neg_neg _

theorem J_rot (α : Ul ℝ) : J * rot α = rot (-α) * J := by
  transfer
  rw [mirror_eq, Pair.rot_eq_mat, Pair.rot_eq_mat, Real.cos_neg, Real.sin_neg,
    Pair.mat_mul, Pair.mat_mul]
  simp

theorem adj_eq (x : Mat) : adj x = J * cof x * J := rfl

theorem adj_rot (α : Ul ℝ) : adj (rot α) = rot α := by
  rw [adj_eq, cof_rot, J_rot, neg_neg, mul_assoc, J_sq, mul_one]

end Rotation

variable (S : Scene)

/-- Two successive motion scales, in dimer observable units. -/
def ξ : Ul ℝ := S.t.X * S.t.ρ / 2
def η : Ul ℝ := ξ S * ud S.t.y 0 Patch.es

abbrev ξRate : ℚ := Exp.n / 2 + Exp.p + Exp.χ

/-- Signed modulation scale. -/
def L : Ul ℝ := 2 * (uclm S.c.tangent (std Pair.e₁)).fst * η S

variable {S : Scene} (h : S.Valid)

local notation "δ" => S.s Focus.precision
local notation "W" => S.s coupling
local notation "α" => (S.θ / 8)

include h

theorem ξ_rate : ξ S ≍⟦S.g⟧ S.s ξRate := by
  grade h.focus.small [h.tuned.X, h.tuned.ρ] unfolding [ξ]

theorem η_rate : η S ≍⟦S.g⟧ W := by
  grade h.focus.small [ξ_rate h, h.tuned.ys] unfolding [η]

theorem L_rate : L S ≍⟦S.g⟧ W := by
  grade h.focus.small [η_rate h, h.focus.active] unfolding [L]

theorem fine : δ ≺⟦S.g⟧ 1 := by grade h.focus.small []
theorem gap : W ≼⟦S.g⟧ δ := by grade h.focus.small []
theorem gap' : S.s ξRate ≼⟦S.g⟧ δ := by grade h.focus.small []

end

/-! ## Response of the sites and windows -/

variable (S : Scene)

/-- Observable in dimer coordinates. -/
@[ultra] def obs (x : Ul State) : Ul ℝ := 2 * x.fst.fst

/-- A proxy for the observable at this accuracy; lets us track the
same label through the strong edge. -/
structure Track (x : Ul State) (X : Ul ℝ) : Prop where
  state : un x ≼⟦S.g⟧ 1
  value : X ≼⟦S.g⟧ 1
  follows : x.fst.fst - X / 2 ≼⟦S.g⟧ S.s Focus.precision

def ends (q : Bool) (x y : Ul State) : Ul Patch :=
  S.t.ends q (S.enc q x).fst (S.enc (!q) y).fst

def leftPatch (a : Ul Patch) : Ul Patch := pair a.fst (S.t.elim a)
def rightPatch (a : Ul Patch) : Ul Patch := pair (flect a.snd) (flect (S.t.elim a))

structure Pulse (p p' : Ul Patch) (X : Ul ℝ) : Prop where
  value : X ≼⟦S.g⟧ 1
  step : Step S.g (S.s Focus.precision) (S.s ξRate) p p' 0 ((ξ S * X) • Patch.es)

theorem qsize (q : Bool) : signQ q ≼⟦S.g⟧ 1 := by
  cases q
  · change (-1 : Ul ℝ) ≼⟦S.g⟧ 1; grade []
  · exact Gauge.LE.refl ..

variable {S : Scene} (h : S.Valid)

local notation "δ" => S.s Focus.precision
local notation "W" => S.s coupling
local notation "α" => (S.θ / 8)

include h

variable {x y : Ul State} {X Y : Ul ℝ}

theorem Track.self (hx : un x ≼⟦S.g⟧ 1) : Track S x (obs x) where
  state := hx
  value := by pgrade [hx] unfolding [obs]
  follows := by pgrade h.focus.small [] unfolding [obs]

theorem Track.across (hx : Track S x X) (hy : un y ≼⟦S.g⟧ 1)
    (he : y.fst.fst - x.fst.fst ≼⟦S.g⟧ S.s 0.01) : Track S y X where
  state := hy
  value := hx.value
  follows := by grade h.focus.small [he, hx.follows]

theorem short_step (q : Bool) (hx : Track S x X) :
    Step S.g δ (S.s ξRate)
      (S.t.decode q (S.enc q x).fst) (S.t.decode q (S.enc q 0).fst) 0
      (pair (ξ S * (signQ q * X)) 0) := by
  apply Step.iff.mpr
  pgrade h.focus.small [h.tuned.X, h.tuned.Y, h.tuned.ρ, h.tuned.A, h.tuned.f,
    hx.state, hx.value, hx.follows, qsize S q] unfolding [Tuned.decode, enc, ξ]

theorem ends_step (q : Bool) (hx : Track S x X) (hy : Track S y Y) :
    Step S.g δ (S.s ξRate) (ends S q x y) (ends S q 0 0) 0
      ((ξ S * (signQ q * X)) • Patch.es + (ξ S * (-(signQ q * Y))) • Patch.eu) := by
  have hq : signQ (!q) = -signQ q := by
    cases q
    · exact (neg_neg _).symm
    · rfl
  apply Step.iff.mpr
  have h₁ := short_step h q hx
  have h₂ := short_step h (!q) hy
  pgrade h.focus.small [h₁.near, h₁.err, h₂.near, h₂.err,
    hq, qsize S q, ξ_rate h, hx.value, hy.value] unfolding [Patch.es, Patch.eu, ends, Tuned.ends]

variable {p p' : Ul Patch}

/-- The response of the eliminated long site is below first order. -/
theorem long_step {A B : Ul ℝ} (hA : A ≼⟦S.g⟧ S.s ξRate) (hB : B ≼⟦S.g⟧ S.s ξRate)
    (hp : Step S.g δ (S.s ξRate) p p' 0 (A • Patch.es + B • Patch.eu)) :
    Step S.g δ (S.s ξRate) (S.t.elim p) (S.t.elim p') 0 0 := by
  have hv := hp.map h.tuned.v (fine h) (gap' h) (.refl ..)
  rw [ud_add_input, ud_smul_input, ud_smul_input] at hv
  have hm := hp.map h.tuned.m (fine h) (gap' h) (by grade h.focus.small [])
  apply Step.iff.mpr
  pgrade h.focus.small [hv.near, hv.err, hA, hB, h.tuned.vs, h.tuned.vu,
    Step.iff.mp hm, h.tuned.elim_zero] unfolding [Tuned.elim]

theorem pulse_pair (hx : X ≼⟦S.g⟧ 1) (hy : Y ≼⟦S.g⟧ 1)
    (hp : Step S.g δ (S.s ξRate) p p' 0
      ((ξ S * X) • Patch.es + (ξ S * (-Y)) • Patch.eu)) :
    Pulse S (leftPatch S p) (leftPatch S p') X ∧
    Pulse S (rightPatch S p) (rightPatch S p') Y := by
  have hl := long_step h (by grade h.focus.small [ξ_rate h, hx])
    (by grade h.focus.small [ξ_rate h, hy]) hp
  suffices h₁ : Step S.g δ (S.s ξRate) (leftPatch S p) (leftPatch S p') 0
        ((ξ S * X) • Patch.es) ∧
      Step S.g δ (S.s ξRate) (rightPatch S p) (rightPatch S p') 0
        ((ξ S * Y) • Patch.es) from ⟨⟨hx, h₁.1⟩, ⟨hy, h₁.2⟩⟩
  rw [Step.iff, Step.iff]
  pgrade h.focus.small [hx, hy, ξ_rate h, hp.near, hp.err, hl.near, hl.err]
    unfolding [leftPatch, rightPatch, flect, Patch.es, Patch.eu]

theorem edge_pulse (q : Bool) (hx : Track S x X) (hy : Track S y Y) :
    Pulse S (leftPatch S (ends S q x y)) (leftPatch S (ends S q 0 0)) (signQ q * X) ∧
    Pulse S (rightPatch S (ends S q x y)) (rightPatch S (ends S q 0 0)) (signQ q * Y) :=
  pulse_pair h (scaled (qsize S q) hx.value) (scaled (qsize S q) hy.value)
    (ends_step h q hx hy)

theorem Pulse.tick_step (hp : Pulse S p p' X) :
    Step S.g δ W (S.t.tick p) (S.t.tick p') (pair 0 S.c.i) (pair (η S * X) 0) := by
  have hy := hp.step.map h.tuned.y (fine h) (gap' h) (by grade h.focus.small [])
  rw [ud_smul_input] at hy
  have hi := hp.step.map h.tuned.i (fine h) (gap' h) (by grade h.focus.small [])
  have hir := (h.tuned.i (hp.step.near.trans_lt (fine h))).val
  have hid := hi.delta (fine h).le
  rw [sub_sub_sub_cancel_right] at hid
  apply Step.iff.mpr
  pgrade h.focus.small [hy.near, hy.err, hp.value, ξ_rate h, h.tuned.ys, h.tuned.y.val, hir, hid]
    unfolding [Half.tick, η]

/-- Leading motion of both passage windows. -/
theorem Pulse.windows (hp : Pulse S p p' X) :
    Step S.g δ W (S.t.fwd p) (S.t.fwd p') S.c.base ((η S * X) • Window.ey) ∧
    Step S.g δ W (S.t.back p) (S.t.back p') S.c.base ((-(η S * X)) • Window.ey) := by
  have ht := hp.tick_step h
  rw [Step.iff, Step.iff]
  pgrade h.focus.small [ht.near, ht.err, hp.value, η_rate h,
    hp.step.near, hp.step.delta (fine h).le,
    h.tuned.u, h.tuned.Z, h.tuned.J, h.tuned.short, h.tuned.long]
    unfolding [Half.fwd, Half.back, Half.base, flect, Cal.base, Window.ey]

/-! ### Matrix variation at a passage -/

omit [World] h in
private theorem tangency {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → Pair.End) (a v : E) {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableAt ℝ f a) (hd : ∀ z, ‖z - a‖ < r → (f z).det = 1) :
    Pair.tr (Pair.adj (f a) * fderiv ℝ f a v) = 0 := by
  have he := (Pair.hasFDerivAt_det _).comp a hf.hasFDerivAt
  have hc : HasFDerivAt (ContinuousLinearMap.det ∘ f) (0 : E →L[ℝ] ℝ) a :=
    (hasFDerivAt_const 1 a).congr_of_eventuallyEq (Metric.eventually_nhds_iff.mpr
      ⟨r, hr, fun z hz => hd z (by rwa [← dist_eq_norm])⟩)
  exact DFunLike.congr_fun (he.unique hc) v

omit h in
private theorem ultratangency (f : Ul Window → Mat) (a v : Ul Window)
    {r : Ul ℝ} (hr : 0 < r) (hi : Internal f) (hf : ucont 1 f a)
    (hd : ∀ z, un (z - a) < r → det (f z) = 1) :
    uclm (std Pair.tr) (cof (f a) * ud f a v) = 0 := by
  obtain ⟨F, rfl⟩ := hi
  transfer [hr, hf, hd]
  intro hp hg he
  exact tangency _ _ _ hp (hg.differentiableAt (by simp)) he

theorem trace_zero : uclm (std Pair.tr) S.c.tangent = 0 :=
  ultratangency S.c.mat S.c.base Window.ey (S.s.pos Focus.precision)
    h.focus.mat.internal (h.focus.mat.jets.cont 1 le_top)
    (fun _ hz => h.focus.det ((S.g.of_le (un_nonneg _) hz.le).trans_lt (fine h)))

theorem mul_tangent :
    S.c.mat S.c.base * S.c.tangent = ud S.c.mat S.c.base Window.ey := by
  have e (A : Mat) : det A = 1 → A * cof A = 1 := by transfer; exact Pair.mul_adj_cancel
  have d : det (S.c.mat S.c.base) = 1 := h.focus.det (by rw [sub_self, un_zero]; grade [])
  unfold Focus.tangent
  rw [← mul_assoc, ← cof, e _ d, one_mul]

theorem tangent_bound : un S.c.tangent ≼⟦S.g⟧ 1 := by
  have v : un Window.ey ≼⟦S.g⟧ 1 := by pgrade [] unfolding [Window.ey]
  exact vleft (vlinear Pair.adj h.focus.mat.val)
    ((h.focus.mat.ud_le le_top _).trans (scaled (.refl ..) v))

theorem wave_mat {z z' : Ul Window} {a : Ul ℝ} (ha : a ≼⟦S.g⟧ W)
    (hz : Step S.g δ W z z' S.c.base (a • Window.ey)) :
    Wave S.g δ W (S.c.mat z) (S.c.mat z') (rot α)
      (a • (rot α * S.c.tangent)) := by
  refine ⟨?_, vrot _, h.focus.det (hz.near.trans_lt (fine h))⟩
  have hw := hz.map h.focus.mat (fine h) (gap h) (.refl ..)
  rw [one_mul, ud_smul_input, ← mul_tangent h] at hw
  refine (hw.move h.focus.aim).adjust (fine h).le ?_
  rw [← smul_sub, ← sub_mul, mul_comm δ W]
  exact (vsmul ..).trans (ha.mul (vright h.focus.aim (tangent_bound h)))

omit [World] h in
private theorem diagonal (A : Pair.End) (ht : Pair.tr A = 0) :
    A + mirror * A * mirror = (2 * (A Pair.e₁).1) • mirror := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, Pair.mat a b c d = A :=
    ⟨_, _, _, _, Pair.mat_recover A⟩
  rw [Pair.tr_mat, add_comm, add_eq_zero_iff_eq_neg] at ht
  subst d
  rw [mirror_eq, Pair.mat_mul, Pair.mat_mul, Pair.mat_add, Pair.mat_e₁, Pair.smul_mat]
  simp [two_mul]

/-- For a mirrored pair of passages with opposite first variations,
only a single squeeze remains. -/
theorem collapse (X : Ul ℝ) :
    ((η S * X) • (rot α * S.c.tangent)) * rot α +
      rot α * adj ((-(η S * X)) • (rot α * S.c.tangent))
      = (L S * X) • J := by
  have cf (A : Mat) (t : Ul ℝ) (ht : uclm (std Pair.tr) A = 0) :
      cof ((-t) • (rot α * A)) = t • (A * rot (-α)) := by
    transfer [ht]
    intro he
    rw [map_smul, Pair.adj_mul, Pair.adj_rot, Pair.adj_eq, he, zero_smul, zero_sub,
      neg_mul, neg_smul, smul_neg, neg_neg]
  have diag : S.c.tangent + J * S.c.tangent * J =
      (2 * (uclm S.c.tangent (std Pair.e₁)).fst) • J := by
    transfer [trace_zero h]
    exact diagonal _
  rw [adj_eq, cf _ _ (trace_zero h), mul_smul', smul_mul, smul_mul, mul_smul',
    ← smul_add]
  simp only [mul_assoc]
  rw [← J_rot, ← mul_add,
    show J * (S.c.tangent * (J * rot α)) = J * S.c.tangent * J * rot α by
      simp only [mul_assoc],
    ← add_mul, diag, smul_mul, mul_smul',
    J_rot, ← mul_assoc, ← rot_add, add_neg_cancel, rot_zero, one_mul, ← mul_smul]
  rw [L, mul_comm (η S * X), ← mul_assoc]

theorem pair_wave {z z' r r' : Ul Window} (hX : X ≼⟦S.g⟧ 1)
    (hz : Step S.g δ W z z' S.c.base ((η S * X) • Window.ey))
    (hr : Step S.g δ W r r' S.c.base ((-(η S * X)) • Window.ey)) :
    Wave S.g δ W (S.c.mat z * adj (S.c.mat r)) (S.c.mat z' * adj (S.c.mat r'))
      (rot (2 * α)) ((L S * X) • J) := by
  have a := wave_mat h (by grade h.focus.small [η_rate h, hX]) hz
  have b := wave_mat h (by grade h.focus.small [η_rate h, hX]) hr
  have e := a.mul b.reverse (fine h).le (gap h)
  rw [adj_rot, collapse h, ← rot_add, ← two_mul] at e
  exact e

theorem Pulse.out (hp : Pulse S p p' X) :
    Wave S.g δ W (S.outMat p) (S.outMat p') (rot (2 * α)) ((L S * X) • J) := by
  obtain ⟨ha, hb⟩ := hp.windows h
  exact pair_wave h hp.value ha hb

theorem Pulse.arrive (hp : Pulse S p p' X) :
    Wave S.g δ W (S.inMat p) (S.inMat p') (rot (2 * α)) ((L S * (-X)) • J) := by
  obtain ⟨ha, hb⟩ := hp.windows h
  unfold inMat
  apply pair_wave
  · exact h
  · grade [hp.value]
  · rw [mul_neg]; exact hb
  · rw [mul_neg, neg_neg]; exact ha

/-! ### Dimer variation -/

omit h in
/-- Squeeze direction (mirror, followed by rotation). -/
@[ultra] def dir (β : Ul ℝ) : Mat := rot β * J

omit h in
theorem dir_rot (β γ : Ul ℝ) : dir β * rot γ = dir (β - γ) := by
  rw [dir, dir, mul_assoc, J_rot, ← mul_assoc, ← rot_add, sub_eq_add_neg]

omit h in
theorem rot_dir (β γ : Ul ℝ) : rot β * dir γ = dir (β + γ) := by
  rw [dir, dir, rot_add, mul_assoc]

theorem edge_wave (q : Bool) (hx : Track S x X) (hy : Track S y Y) :
    Wave S.g δ W (S.edgeMat q x y) (S.edgeMat q 0 0) (rot (4 * α))
      ((L S * (-(signQ q * Y))) • dir (-(2 * α)) + (L S * (signQ q * X)) • dir (2 * α)) := by
  obtain ⟨ha, hb⟩ := edge_pulse h q hx hy
  have e := (hb.arrive h).mul (ha.out h) (fine h).le (gap h)
  rw [← rot_add, show 2 * α + 2 * α = 4 * α by grade [], smul_mul, mul_smul', J_rot] at e
  exact e

def pairMat (S : Scene) (x y z : Ul State) : Mat :=
  S.edgeMat false y z * S.edgeMat true x y

/-- Reference dimer (using formal endpoints). -/
def refMat (S : Scene) : Mat := pairMat S 0 0 0

variable {z : Ul State} {Z : Ul ℝ}

theorem dimer_wave (hx : Track S x X) (hy : Track S y X) (hz : Track S z Z) :
    Wave S.g δ W (pairMat S x y z) (refMat S) (rot S.θ)
      ((L S * Z) • dir (-(6 * α)) +
        (L S * X) • (-dir (-(2 * α)) + (-dir (2 * α) + dir (6 * α)))) := by
  have e := (edge_wave h false hy hz).mul (edge_wave h true hx hy) (fine h).le (gap h)
  rw [← rot_add, add_mul, mul_add] at e
  simp only [smul_mul, mul_smul', dir_rot, rot_dir] at e
  rw [show 4 * α + 4 * α = S.θ by grade [],
      show -(2 * α) - 4 * α = -(6 * α) by grade [],
      show 2 * α - 4 * α = -(2 * α) by grade [],
      show 4 * α + -(2 * α) = 2 * α by grade [],
      show 4 * α + 2 * α = 6 * α by grade [],
      show (signQ true : Ul ℝ) = 1 by rfl, show (signQ false : Ul ℝ) = -1 by rfl,
      add_assoc] at e
  simp only [one_mul, neg_one_mul, neg_neg, mul_neg, neg_smul] at e
  rw [smul_add, smul_neg, smul_add, smul_neg]
  exact e

theorem ref_data : det (refMat S) = 1 ∧ un (refMat S - rot S.θ) ≼⟦S.g⟧ δ := by
  have hz := Track.self h (x := 0) vzero
  have e := dimer_wave h hz hz hz
  exact ⟨e.unit, e.near⟩

end Scene.Modulation
end
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
