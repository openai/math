module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Runs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Change
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Field
import OAI.MathematicalPhysics.NewtonianGravity.NC.Power
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bits

/-!
# Computability of shears and lifts

`RunsUnit` asks for computability also of the inverse of a scalar.
`RunsSp` asks for computability of a symplectic linear map's columns.
`RunsLift` asks for bi-evaluation in equal or larger budgets.
We provide `@[nc]` closure lemmas.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter NC

universe u v
variable {d : ℕ} {K : Type} [RCLike K] [Coord K]
variable {α : Type u} {β : Type v} {m : Mode} {C : Ctx α}

/-! ## Scalar units -/

@[nc_pred] structure RunsUnit (m : Mode) (C : Ctx α) (u : α → Kˣ) : Prop where
  val : RunsR m C (fun a => ↑(u a) : α → K)
  down : RunsR m C (fun a => ↑((u a)⁻¹) : α → K)

namespace RunsUnit

variable {u v : α → Kˣ}

attribute [nc] val

theorem congr (h : RunsUnit m C u) (e : u =ᶠ[C.l] v) : RunsUnit m C v :=
  ⟨h.val.congr (e.mono fun _ => congrArg _),
    h.down.congr (e.mono fun _ => congrArg fun t : Kˣ => (t⁻¹ : Kˣ).val)⟩

@[nc_forward] theorem lift {D : Ctx β} {p : β → α} (h : RunsUnit m C u) (e : Ext C D p) :
    RunsUnit m D (fun b => u (p b)) :=
  ⟨h.val.lift e, h.down.lift e⟩

@[nc_via] theorem up (h : RunsUnit .nc C u) : RunsUnit m C u := ⟨h.val.up, h.down.up⟩

theorem guarded (h : RunsUnit m C u) : Guarded C (fun a => ‖(u a : K)‖) := by
  refine Guarded.of_inv (Eventually.of_forall fun a => norm_pos_iff.mpr (u a).ne_zero) ?_
  simpa only [Units.val_inv_eq_inv_val, norm_inv] using h.down.moderate

@[nc] theorem inv (h : RunsUnit m C u) : RunsUnit m C (fun a => (u a)⁻¹) :=
  ⟨h.down, by simpa only [inv_inv] using h.val⟩

@[nc] theorem neg (h : RunsUnit m C u) : RunsUnit m C (fun a => -u a) :=
  ⟨h.val.neg, by simpa only [inv_neg, Units.val_neg] using h.down.neg⟩

@[nc] theorem ite {p : α → Prop} [DecidablePred p] (hp : Runs m C p)
    (hu : RunsUnit m C u) (hv : RunsUnit m C v) :
    RunsUnit m C (fun a => if p a then u a else v a) :=
  ⟨(RunsR.ite hp hu.val hv.val).congr
      (Eventually.of_forall fun _ => (apply_ite _ _ _ _).symm),
    (RunsR.ite hp hu.down hv.down).congr
      (Eventually.of_forall fun _ => (apply_ite (fun t : Kˣ => (t⁻¹).val) _ _ _).symm)⟩

theorem switch [Finite β] [Encode β] {u : α → β → Kˣ} {i : α → β}
    (hu : ∀ j, RunsUnit m C (fun a => u a j)) (hi : Runs m C i) :
    RunsUnit m C (fun a => u a (i a)) :=
  ⟨RunsR.switch (x := fun a j => (u a j).val) (fun j => (hu j).val) hi,
    RunsR.switch (x := fun a j => ((u a j)⁻¹).val) (fun j => (hu j).down) hi⟩

variable [NCRCLike K]

theorem of_val (h : RunsR m C (fun a => (u a : K))) (hg : Guarded C (fun a => ‖(u a : K)‖)) :
    RunsUnit m C u :=
  ⟨h, by simpa only [Units.val_inv_eq_inv_val] using h.inv hg⟩

theorem const (t : Kˣ) (ht : RunsR m C (fun _ => (t : K))) :
    RunsUnit m C (fun _ => t) :=
  of_val ht (.const (norm_pos_iff.mpr t.ne_zero))

@[nc] theorem mk0 {x : α → K} {hx : ∀ a, x a ≠ 0}
    (h : RunsR m C x) (hg : Guarded C (fun a => ‖x a‖)) :
    RunsUnit m C (fun a => Units.mk0 (x a) (hx a)) :=
  of_val h hg

@[nc 1100] theorem mk0_const {x : K} {hx : x ≠ 0}
    (h : RunsR m C (fun _ => x)) :
    RunsUnit m C (fun _ => Units.mk0 x hx) :=
  const _ h

@[nc] theorem one : RunsUnit m C (fun _ => (1 : Kˣ)) := const _ .one

@[nc] theorem mul (hu : RunsUnit m C u) (hv : RunsUnit m C v) :
    RunsUnit m C (fun a => u a * v a) :=
  ⟨hu.val.mul hv.val, by simpa only [mul_inv, Units.val_mul] using hu.down.mul hv.down⟩

@[nc] theorem pow {n : α → ℕ} (hu : RunsUnit m C u) (hn : Runs m C n) (hp : C.Poly n) :
    RunsUnit m C (fun a => u a ^ n a) where
  val := by simpa only [Units.val_pow_eq_pow_val] using hu.val.pow_nat hn hp
  down := by simpa only [← inv_pow, Units.val_pow_eq_pow_val] using hu.down.pow_nat hn hp

@[nc] theorem zpow {n : α → ℤ}
    (hu : RunsUnit m C u) (hn : Runs m C n) (hp : C.Poly (fun a => (n a).natAbs)) :
    RunsUnit m C (fun a => u a ^ n a) where
  val := by simpa only [Units.val_zpow_eq_zpow_val] using hu.val.zpow hn hp hu.guarded
  down := by
    simpa only [← inv_zpow, Units.val_zpow_eq_zpow_val] using hu.down.zpow hn hp hu.inv.guarded

@[nc] theorem ofReal {u : α → ℝˣ} (hu : RunsUnit m C u) :
    RunsUnit m C (fun a => Units.map Complex.ofRealHom.toMonoidHom (u a)) :=
  ⟨hu.val.ofReal, hu.down.ofReal⟩

end RunsUnit

/-! ## Finite types -/

section

variable {x y : α → Axis d}

@[nc] theorem Axis.runs_pair (hx : Runs m C x) :
    Runs m C (fun a => Axis.pair (x a)) :=
  hx.finite Axis.pair

@[nc] theorem Axis.runs_swap (hx : Runs m C x) :
    Runs m C (fun a => Sum.swap (x a)) :=
  hx.finite Sum.swap

@[nc] theorem Shape.runs_lin (hx : Runs m C x) :
    Runs m C (fun a => Shape.lin (x a)) :=
  hx.finite Shape.lin

@[nc] theorem Shape.runs_quad (hx : Runs m C x) :
    Runs m C (fun a => Shape.quad (x a)) :=
  hx.finite Shape.quad

@[nc] theorem Shape.runs_cubic (hx : Runs m C x) :
    Runs m C (fun a => Shape.cubic (x a)) :=
  hx.finite Shape.cubic

@[nc] theorem Shape.runs_mix (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => Shape.mix (x a) (y a)) :=
  (hx.pair hy).finite (fun p => Shape.mix p.1 p.2)

@[nc] theorem Root.runs_long (hx : Runs m C x) :
    Runs m C (fun a => Root.long (x a)) :=
  hx.finite Root.long

@[nc] theorem Root.runs_short (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => Root.short (x a) (y a)) :=
  (hx.pair hy).finite (fun p => Root.short p.1 p.2)

@[nc] theorem Shape.runs_degree {s : α → Shape d} (hs : Runs m C s) :
    Runs m C (fun a => (s a).degree) := hs.finite degree

@[nc] theorem Root.runs_shape {r : α → Root d} (hr : Runs m C r) :
    Runs m C (fun a => (r a).shape) := hr.finite shape

end

/-! ## Coordinates -/

section

variable [NCRCLike K]
variable {x : α → Axis d} {z w : α → Pairs d K} {t : α → K}

@[nc] theorem Axis.runs_sign (hx : Runs m C x) :
    RunsR m C (fun a => Axis.sign (x a) : α → K) := by
  refine RunsR.switch (x := fun _ x => (x.sign : K)) ?_ hx
  rintro (_ | _) <;> simp only [sign] <;> nc

@[nc] theorem Axis.runs_vec (hx : Runs m C x) :
    RunsR m C (fun a => Axis.vec (x a) : α → Pairs d K) := by unfold vec; nc

@[nc] theorem Pairs.runs_pq (hz : RunsR m C z) (hw : RunsR m C w) :
    RunsR m C (fun a => pq (z a) (w a)) := by simp only [pq_apply]; nc

@[nc] theorem Pairs.runs_bracket (hz : RunsR m C z) (hw : RunsR m C w) :
    RunsR m C (fun a => bracket (z a) (w a)) :=
  (runs_pq hw hz).sub (runs_pq hz hw)

theorem Pairs.runs_smul (ht : RunsR m C t) (hz : RunsR m C z) :
    RunsR m C (fun a => t a • z a) :=
  RunsR.pi fun i => ht.mul (hz.apply i)

@[nc] theorem Pairs.runs_units_smul {u : α → Kˣ} (hu : RunsUnit m C u) (hz : RunsR m C z) :
    RunsR m C (fun a => u a • z a) :=
  runs_smul hu.val hz

theorem runsScalar_qsmul (q : ℚ) (ht : RunsR m C t) :
    RunsR m C (fun a => q • t a) :=
  ((RunsR.ratCast q).mul ht).congr
    (Eventually.of_forall fun a => Rat.cast_smul_eq_qsmul K q (t a))

end

attribute [local nc] Pairs.runs_smul runsScalar_qsmul

namespace Shape

variable [NCRCLike K]
variable {s : α → Shape d} {z : α → Pairs d K} {t : α → K}

@[nc] theorem runs_H (hs : Runs m C s) (hz : RunsR m C z) :
    RunsR m C (fun a => (s a).H (z a)) := by
  refine RunsR.switch (x := fun a s => H s (z a)) ?_ hs
  intro s
  cases s <;> simp only [H] <;> nc

@[nc] theorem runs_contact (hs : Runs m C s) (hz : RunsR m C z) :
    RunsR m C (fun a => (s a).contact (z a)) := by
  refine RunsR.switch (x := fun a s => contact s (z a)) ?_ hs
  intro s
  cases s <;> simp only [contact] <;> nc

@[nc] theorem runs_X (hs : Runs m C s) (hz : RunsR m C z) :
    RunsR m C (fun a => (s a).X (z a)) := by
  refine RunsR.switch (x := fun a s => X s (z a)) ?_ hs
  intro s
  cases s <;> simp only [X] <;> nc

@[nc] theorem runs_step (hs : Runs m C s) (ht : RunsR m C t) (hz : RunsR m C z) :
    RunsR m C (fun a => (s a).step (t a) (z a)) := by unfold step; nc

end Shape

@[nc] theorem Pairs.runs_castVec {z : α → Pairs d ℝ} (hz : RunsR m C z) :
    RunsR m C (fun a => castVec Complex.ofRealHom (z a)) :=
  RunsR.pi fun i => (hz.apply i).ofReal

/-! ## Symplectic linear maps -/

/-- The columns are computable (in the signed basis `Axis.vec` of the source). -/
@[nc_pred] def RunsSp (m : Mode) (C : Ctx α) (A : α → Sp d K) : Prop :=
  ∀ i : Axis d, RunsR m C (fun a => A a i.vec)

namespace RunsSp

variable {A B : α → Sp d K} {z : α → Pairs d K}

theorem congr (h : RunsSp m C A) (e : A =ᶠ[C.l] B) : RunsSp m C B :=
  fun i => (h i).congr (e.mono fun _ => congrArg fun s : Sp d K => s i.vec)

@[nc_forward] theorem lift {D : Ctx β} {p : β → α} (h : RunsSp m C A) (e : Ext C D p) :
    RunsSp m D (fun b => A (p b)) :=
  fun i => (h i).lift e

@[nc_via] theorem up (h : RunsSp .nc C A) : RunsSp m C A :=
  fun i => (h i).up

@[nc] theorem ite {p : α → Prop} [DecidablePred p] (hp : Runs m C p)
    (ha : RunsSp m C A) (hb : RunsSp m C B) :
    RunsSp m C (fun a => if p a then A a else B a) :=
  fun i => (RunsR.ite hp (ha i) (hb i)).congr
    (Eventually.of_forall fun _ => (apply_ite (fun s : Sp d K => s i.vec) _ _ _).symm)

theorem switch [Finite β] [Encode β] {A : α → β → Sp d K} {i : α → β}
    (h : ∀ j, RunsSp m C (fun a => A a j)) (hi : Runs m C i) :
    RunsSp m C (fun a => A a (i a)) :=
  fun k => RunsR.switch (x := fun a j => A a j k.vec) (fun j => h j k) hi

variable [NCRCLike K]

@[nc] theorem one : RunsSp m C (fun _ => (1 : Sp d K)) :=
  fun i => Axis.runs_vec (.const i)

theorem apply_inv (h : RunsSp m C A) (hz : RunsR m C z) :
    RunsR m C (fun a => (A a)⁻¹ (z a)) :=
  RunsR.pi fun i => (Pairs.runs_bracket (h i) hz).congr
    (Eventually.of_forall fun a => by
      dsimp only
      rw [← Pairs.bracket_vec_left i ((A a)⁻¹ (z a)),
        ← (A a).bracket_apply i.vec, Sp.apply_inv_apply])

@[nc] theorem inv (h : RunsSp m C A) : RunsSp m C (fun a => (A a)⁻¹) :=
  fun i => h.apply_inv (Axis.runs_vec (.const i))

@[nc] theorem apply (h : RunsSp m C A) (hz : RunsR m C z) :
    RunsR m C (fun a => A a (z a)) := by
  simpa only [inv_inv] using h.inv.apply_inv hz

@[nc] theorem mul (ha : RunsSp m C A) (hb : RunsSp m C B) :
    RunsSp m C (fun a => A a * B a) :=
  fun i => ha.apply (hb i)

@[nc] theorem root {r : α → Root d} {t : α → K} (hr : Runs m C r) (ht : RunsR m C t) :
    RunsSp m C (fun a => (r a).sp (t a)) :=
  fun i => Shape.runs_step (Root.runs_shape hr) ht (Axis.runs_vec (.const i))

@[nc] theorem scale {u : α → Fin d → Kˣ} (hu : ∀ i, RunsUnit m C (fun a => u a i)) :
    RunsSp m C (fun a => Sp.scale (u a)) := by
  intro i
  apply RunsR.pi
  rintro (_ | _) <;> simp only [Sp.scale_apply, Axis.factor] <;> nc

variable {i : α → Fin d} {u : α → Kˣ}

@[nc] theorem squeeze (hi : Runs m C i) (hu : RunsUnit m C u) :
    RunsSp m C (fun a => Sp.squeeze (i a) (u a)) := by unfold Sp.squeeze; nc

@[nc] theorem rotate (hi : Runs m C i) (hu : RunsUnit m C u) :
    RunsSp m C (fun a => Sp.rotate (i a) (u a)) := by unfold Sp.rotate; nc

@[nc] theorem turn (hi : Runs m C i) :
    RunsSp m C (fun a => Sp.turn (i a) : α → Sp d K) :=
  rotate hi .one

@[nc] theorem ofReal {A : α → Sp d ℝ} (h : RunsSp m C A) :
    RunsSp m C (fun a => Sp.map Complex.ofRealHom (A a)) := by
  intro k
  simpa only [← Sp.map_castVec, Pairs.castVec_vec] using Pairs.runs_castVec (h k)

end RunsSp

theorem RunsUnit.mono {u : α → Kˣ} {n : Mode}
    (h : RunsUnit m C u) (he : Below m n) : RunsUnit n C u :=
  ⟨he.runsR h.val, he.runsR h.down⟩

theorem RunsSp.mono {A : α → Sp d K} {n : Mode}
    (h : RunsSp m C A) (he : Below m n) : RunsSp n C A :=
  fun i => he.runsR (h i)

/-! ## Lift operations -/

namespace RunsLift

variable {A : α → Lift d ℂ} {z : α → Pairs d ℂ}

@[nc] theorem eval (h : RunsLift m C A) {x : α → Pairs d ℂ × ℂ} (hx : RunsR m C x) :
    RunsR m C (fun a => (A a).eval (x a)) :=
  (h (.refl _) (.refl _) hx).1

@[nc] theorem f (h : RunsLift m C A) (hz : RunsR m C z) :
    RunsR m C (fun a => (A a).f (z a)) :=
  (h.eval (hz.pair .zero)).fst

@[nc] theorem k (h : RunsLift m C A) (hz : RunsR m C z) :
    RunsR m C (fun a => (A a).k (z a)) :=
  (h.eval (hz.pair .zero)).snd.congr (Eventually.of_forall fun _ => zero_add _)

@[nc] theorem cot (h : RunsLift m C A) (hz : RunsR m C z) :
    RunsR m C (fun a => (A a).cot (z a)) := by unfold Lift.cot; nc

@[nc] theorem central {t : α → ℂ} (ht : RunsR m C t) :
    RunsLift m C (fun a => Lift.central (t a) : α → Lift d ℂ) := by
  intro β D p e m' he x hx
  have ht' := he.runsR (ht.lift e)
  simp only [← Lift.central_neg]
  exact ⟨hx.fst.pair (hx.snd.add ht'), hx.fst.pair (hx.snd.add ht'.neg)⟩

@[nc] theorem linear {F : α → Sp d ℂ} (h : RunsSp m C F) :
    RunsLift m C (fun a => Lift.linear (F a)) := by
  intro β D p e m' he x hx
  have h' := (h.lift e).mono he
  simp only [← map_inv, Lift.eval, Lift.f_linear, Lift.k_linear, add_zero]
  exact ⟨(h'.apply hx.fst).pair hx.snd, (h'.apply_inv hx.fst).pair hx.snd⟩

@[nc] theorem translate (hz : RunsR m C z) :
    RunsLift m C (fun a => Lift.translate (z a)) := by
  intro β D p e m' he x hx
  have hz' := he.runsR (hz.lift e)
  simp only [← Lift.translate_neg, Lift.eval, Lift.f_translate, Lift.k_translate]
  constructor <;> nc only [hz', hx]

@[nc] theorem center (hz : RunsR m C z) :
    RunsLift m C (fun a => Lift.center (z a)) := by unfold Lift.center; nc

@[nc] theorem shape {s : α → Shape d} {t : α → ℂ} (hs : Runs m C s) (ht : RunsR m C t) :
    RunsLift m C (fun a => (s a).lift (t a)) := by
  intro β D p e m' he x hx
  simp only [← Shape.lift_neg, Lift.eval, Shape.f_lift, Shape.k_lift]
  constructor <;> nc only [hx, he.runs (hs.lift e), he.runsR (ht.lift e)]

@[nc] theorem rescale {u : α → ℂˣ} (h : RunsLift m C A) (hu : RunsUnit m C u) :
    RunsLift m C (fun a => Lift.rescale (u a) (A a)) := by
  intro β D p e m' he x hx
  simp only [← Lift.rescale_inv, Lift.eval, Lift.f_rescale, Lift.k_rescale]
  constructor <;> nc only [hx, (h.lift e).mono he, (hu.lift e).mono he]

variable {w : α → Pairs d ℝ}

@[nc] theorem real_f (h : RunsLift m C A) (hw : RunsR m C w)
    (hr : ∀ᶠ a in C.l, (A a).Real) :
    RunsR m C (fun a => (A a).realPart.f (w a)) := by
  refine RunsR.pi fun i =>
    ((h.f (Pairs.runs_castVec hw)).apply i).re.congr (hr.mono fun a ha => ?_)
  dsimp only
  rw [ha.rel.f]
  rfl

@[nc] theorem real_k (h : RunsLift m C A) (hw : RunsR m C w)
    (hr : ∀ᶠ a in C.l, (A a).Real) :
    RunsR m C (fun a => (A a).realPart.k (w a)) :=
  (h.k (Pairs.runs_castVec hw)).re.congr (hr.mono fun _ ha => congrArg Complex.re (ha.rel.k _))

@[nc] theorem real_cot (h : RunsLift m C A) (hw : RunsR m C w)
    (hr : ∀ᶠ a in C.l, (A a).Real) :
    RunsR m C (fun a => (A a).realPart.cot (w a)) :=
  (h.cot (Pairs.runs_castVec hw)).re.congr
    (hr.mono fun _ ha => congrArg Complex.re (ha.rel.cot _))

theorem finite_cases [Finite β] [Encode β] {i : α → β} (hi : Runs m C i)
    (h : ∀ j, RunsLift m (C.on {a | i a = j}) A) :
    RunsLift m C A := by
  intro γ D p e m' he x hx
  have hp := he.runs (hi.lift e)
  let s (j : β) := {b | i (p b) = j}
  have ej (j) : Ext (C.on {a | i a = j}) (D.on (s j)) p :=
    (e.trans (Ext.on D (s j))).of_on D.mem_on
  exact ⟨RunsR.finite_cases hp (fun j => (h j (ej j) he (hx.on (s j))).1),
    RunsR.finite_cases hp (fun j => (h j (ej j) he (hx.on (s j))).2)⟩

theorem switch [Finite β] [Encode β] {A : α → β → Lift d ℂ} {i : α → β}
    (h : ∀ j, RunsLift m C (fun a => A a j)) (hi : Runs m C i) :
    RunsLift m C (fun a => A a (i a)) :=
  finite_cases hi fun j =>
    ((h j).on _).congr (C.mem_on.mono fun a ha => congrArg (A a) (Eq.symm ha))

end RunsLift
end OAI.MathematicalPhysics.NewtonianGravity.Three
