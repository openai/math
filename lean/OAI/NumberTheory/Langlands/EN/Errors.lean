module

public import OAI.NumberTheory.Langlands.EN.Metric
public import OAI.NumberTheory.Langlands.ALab.ApproxGate

/-!
# Small errors

For a plan of negligible labels compatible with the geometry (`RatesOK`),
we develop the emitter calculus of approximately additive maps (as in P7
wave-entropy EN6).

`EmErrorTheorem` captures the key steps, including an auxiliary saturation
theorem. One consequence, `emit_pull_iff`, characterizes a pullback emitter
constructed using a shear gate and grading.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab ALab

variable {K : LabelKit} {G : Geo K} {N : Nulls K}

/-- Negligible implies rate zero. -/
def RatesOK (G : Geo K) (N : Nulls K) : Prop :=
  ∀ A, N.null A → rate G A.lab = 0

/-- Approximate gate action and error bounds. -/
structure Errors (G : Geo K) (N : Nulls K) : Prop where
  /-- Compose when the second map is approximately additive. -/
  comp {A B} {J : Lab K} {f : Map J A.lab} (g : Approx N A B)
    {x : State G J} {y : State G A.lab} {z : State G B.lab}
    (hy : Capped A y) (hz : Capped B z) :
    Emit A f x y → Emit B g.toMap y z → Emit B (g.toMap.comp f) x z
  /-- Capped inputs tolerate small perturbations of the map. -/
  congr {A B : ALab K} (f g : Map A.lab B.lab)
    {x : State G A.lab} {y : State G B.lab}
    (hx : Capped A x) (hy : Capped B y)
    (h : Small N A.lab B.lab (fun u => (f u : B) - (g u : B))) :
    Emit B f x y ↔ Emit B g x y
  /-- An approximately additive bijection preserves emitters. -/
  push {A B} (e : ApproxGate N A B) (x : Em G A) :
    Capped B (push e.gate x.state) ∧ Emits B (push e.gate x.state) (push e.gate x.state)
  /-- Forward emission. -/
  fwd {A B} (e : ApproxGate N A B) (x : Em G A) :
    Emit B e.fwd.toMap x.state (EN.push e.gate x.state)
  /-- Backward emission. -/
  rev {A B} (e : ApproxGate N A B) (x : Em G A) :
    Emit A e.symm.fwd.toMap (EN.push e.gate x.state) x.state

class EmErrorTheorem : Prop extends EmMetricTheorem where
  errors {K : LabelKit} {G : Geo K} [Control G] [Split G] {N : Nulls K}
    (hr : RatesOK G N) : Errors G N
  /-- The emitter itself is the projection of a low anchor onto the
  closed convex set of states emitting it. -/
  saturation {K : LabelKit} {G : Geo K} [Control G] [Split G]
    {A} (y : Em G A) {a : ℝ} (hy : Em.c G A a ≤ y)
    (x : State G A.lab) (h : Emits A x y.state) :
    dist x y.state ^ 2 + dist y (Em.c G A a) ^ 2 ≤ dist x (anchor G _ a) ^ 2

variable {A B C : ALab K} {J : Lab K}

/-- The positive shear of an approximate map. -/
def approxShear (f : Approx N A B) : ApproxGate N (A.prod B) (A.prod B) :=
  let p := Approx.exact N (.fst A B)
  let q := Approx.exact N (.snd A B)
  ⟨shear B f.toMap, (p.pair (q + f.comp p)).err⟩

@[simp] theorem approxShear_gate (f : Approx N A B) :
    (approxShear f).gate = shear B f.toMap := rfl

variable [EmErrorTheorem] [Control G] [Split G] (hr : RatesOK G N)

include hr in
theorem Emit.trans_approx {f : Map J A.lab} {g : Approx N A B}
    {z : State G J} {x : Em G A} {y : Em G B}
    (h : Emit A f z x.state) (k : Emit B g.toMap x.state y.state) :
    Emit B (g.toMap.comp f) z y.state :=
  (EmErrorTheorem.errors hr).comp g x.capped y.capped h k

namespace Em

/-- Action of an approximately additive gate. -/
def act (e : ApproxGate N A B) (x : Em G A) : Em G B :=
  ⟨_, ((EmErrorTheorem.errors hr).push e x).1, ((EmErrorTheorem.errors hr).push e x).2⟩

variable (e : ApproxGate N A B)

@[simp] theorem state_act (x : Em G A) : (x.act hr e).state = push e.gate x.state := rfl

theorem emit_act (x : Em G A) :
    Emit B e.fwd.toMap x.state (x.act hr e).state :=
  (EmErrorTheorem.errors hr).fwd e x

theorem act_emit (x : Em G A) :
    Emit A e.symm.fwd.toMap (x.act hr e).state x.state :=
  (EmErrorTheorem.errors hr).rev e x

theorem emit_act_iff (x : Em G A) (g : Map J B.lab) (z : State G J) :
    Emit B g z (x.act hr e).state ↔ Emit A (e.symm.fwd.toMap.comp g) z x.state := by
  refine ⟨fun h => h.trans_approx hr (x.act_emit hr e), fun h => ?_⟩
  have t := h.trans_approx hr (x.emit_act hr e)
  rw [show e.fwd.toMap.comp (e.symm.fwd.toMap.comp g) = g from
    Map.ext fun u => e.gate.apply_symm_apply (g u)] at t
  exact t

theorem act_mono : Monotone (act hr e) := by
  intro x y h
  exact le_def.mpr ((x.emit_act_iff hr e _ _).mpr ((y.act_emit hr e).trans_id h))

@[simp] theorem act_inv_act (x : Em G A) : (x.act hr e).act hr e.symm = x :=
  ext (push_symm_push ..)

@[simp] theorem act_act_inv (y : Em G B) : (y.act hr e.symm).act hr e = y :=
  ext (push_push_symm ..)

/-- Action as an order isomorphism. -/
def action (hr : RatesOK G N) (e : ApproxGate N A B) : Em G A ≃o Em G B where
  toFun := act hr e
  invFun := act hr e.symm
  left_inv := act_inv_act hr e
  right_inv := act_act_inv hr e
  map_rel_iff' {x y} := by
    change act hr e x ≤ act hr e y ↔ _
    exact ⟨fun h => by simpa using act_mono hr e.symm h, fun h => act_mono hr e h⟩

@[simp] theorem rk_act (x : Em G A) : rk (x.act hr e) = rk x :=
  lon_push ..

@[simp] theorem act_c (t : ℝ) : (c G A t).act hr e = c G B t :=
  ext (push_anchor ..)

/-- Pullback in predicate language, i.e. direct image in the
dual-register language. Here `a` serves as window floor. -/
def pull (f : Approx N A B) (a : ℝ) (y : Em G B) : Em G A :=
  (((c G A a).pair y).act hr (approxShear f).symm).ker (.right A B)

variable (f : Approx N A B) (a : ℝ)

theorem emit_pull_iff (y : Em G B) (g : Map J A.lab) (z : State G J) :
    Emit A g z (y.pull hr f a).state ↔
      Low A g z a ∧ Emit B (f.toMap.comp g) z y.state := by
  rw [pull, emit_ker_iff, emit_act_iff]
  have h : (approxShear f).symm.symm.fwd.toMap.comp ((Flag.right A B).i.toMap.comp g) =
      g.pair (f.toMap.comp g) :=
    Map.ext fun u => Prod.ext rfl (zero_add (f (g u)))
  rw [h, emit_pair_iff]
  rfl

theorem pull_le {x : Em G A} {y : Em G B} :
    y.pull hr f a ≤ x ↔ c G A a ≤ x ∧ Emit B f.toMap x.state y.state :=
  emit_pull_iff hr f a y (.id _) _

theorem le_pull (y : Em G B) : c G A a ≤ y.pull hr f a :=
  ((pull_le hr f a).mp le_rfl).1

theorem pull_emit (y : Em G B) : Emit B f.toMap (y.pull hr f a).state y.state :=
  ((pull_le hr f a).mp le_rfl).2

end Em
end OAI.NumberTheory.Langlands.EN
