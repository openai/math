module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Token
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.State
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-! Vertical translation acts on probes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type}
variable {I L M : Type}

private theorem map_pair {S T J : Type} (F : Format S I) (G : Format S J) (r : S → T) :
    (F.prod G).map r = (F.map r).prod (G.map r) := by
  ext
  simp only [Tensor.Format.map_eqAt, Tensor.Format.prod_eqAt]
  exact ⟨fun h => ⟨fun _ he => (h _ he).1, fun _ he => (h _ he).2⟩,
    fun h _ he => ⟨h.1 _ he, h.2 _ he⟩⟩

/-- Translate a site vertically. -/
def higher (t : ℝ) (x : H × ℝ) : H × ℝ := (x.1, x.2 + t)

theorem Legal.vert {A B : Ports C} {F : Format (H × ℝ) I} {s} {f : L → I → Mor A.obj B.obj}
    (h : Legal good A B F s f) (t : ℝ) :
    Legal good (A.mapTime (· + t)) (B.mapTime (· + t))
      (F.map (higher t)) s f :=
  ⟨h.source, h.target, h.scores.map _, fun _ _ => (h.runs ..).mapTime (r := (· + t))
    (fun _ _ h => add_le_add h le_rfl)⟩

namespace Trial

def vert (t : ℝ) (x : Trial H good L) : Trial H good L :=
  ⟨_, _, _, _, _, x.legal.vert t⟩

theorem vert_mul (t : ℝ) (x y : Trial H good L) :
    (x.mul y).vert t = (x.vert t).mul (y.vert t) := by
  simp only [vert, mul]
  congr 1
  exact map_pair ..

private theorem map_eq {S T : Type} (F : Format S I) {r : S → T} (x)
    (y : S) (hy : ∀ z, r z = x ↔ z = y) (i j) :
    (F.map r).eqAt x i j ↔ F.eqAt y i j := by simp [hy]

theorem map_vert {I : Type} (F : Format (H × ℝ) I) (t : ℝ) (x i j) :
    (F.map (higher t)).eqAt x i j ↔ F.eqAt (higher (-t) x) i j := by
  refine map_eq _ _ _ ?_ _ _
  rcases x with ⟨x, a⟩
  rintro ⟨y, b⟩
  simp [higher, ← sub_eq_add_neg, eq_sub_iff_add_eq]

private theorem change {A B : Ports C} [Finite I]
    {x x' : A.pos → ℝ} {y y' : B.pos → ℝ}
    {F G : Format (H × ℝ) I} {s} {f : L → I → Mor A.obj B.obj}
    {h : Legal good (A.retime x) (B.retime y) F s f}
    {k : Legal good (A.retime x') (B.retime y') G s f}
    (hx : x = x') (hy : y = y') (hF : F = G) :
    mk _ _ _ _ _ h = mk _ _ _ _ _ k := by subst_vars; rfl

theorem vert_vert (t u : ℝ) (x : Trial H good L) :
    (x.vert t).vert u = x.vert (t + u) := by
  simp only [vert, Ports.mapTime]
  apply change (A := x.A) (B := x.B)
  · simp [Ports.vectors_eq, add_assoc]
  · simp [Ports.vectors_eq, add_assoc]
  ext
  rw [map_vert, map_vert, map_vert]
  simp [higher, add_assoc]

theorem vert_zero (x : Trial H good L) : x.vert 0 = x := by
  simp only [vert, Ports.mapTime]
  refine change (A := x.A) (B := x.B) (k := x.legal) ?_ ?_ ?_
  · simp [Ports.vectors_eq]
  · simp [Ports.vectors_eq]
  ext
  rw [map_vert]
  simp [higher]

theorem price_vert [Finite L] [Zero H] (p : Scene C H good) (t : ℝ)
    (x : Trial H good L) : price p (x.vert t) = price p x :=
  p.law.translate x.legal.total t

end Trial


namespace Scene

variable [Zero H] [Finite L] [Finite M] (p : Scene C H good)

/-- Vertical translation on probes. -/
@[no_expose]
def vert (t : ℝ) (x : Probe p.data L) : Probe p.data L :=
  ⨆ y : {y // p.ofTrial y ≤ x}, p.ofTrial (y.val.vert t)

private theorem adj_trial (x y : Trial H good L) (t : ℝ) :
    (p.ofTrial (x.vert t) * p.ofTrial y).price =
      (p.ofTrial x * p.ofTrial (y.vert (-t))).price := by
  rw [← ofTrial_mul, ← ofTrial_mul, price_ofTrial, price_ofTrial,
    ← Trial.price_vert p (-t) ((x.vert t).mul y), Trial.vert_mul,
    Trial.vert_vert, add_neg_cancel, Trial.vert_zero]

theorem price_vert_trial (t : ℝ) (x : Probe p.data L) (y : Trial H good L) :
    (p.vert t x * p.ofTrial y).price = (x * p.ofTrial (y.vert (-t))).price := by
  conv_rhs => rw [← p.iSup_trials x]
  rw [vert, Probe.iSup_mul, Probe.iSup_mul, Probe.price_iSup, Probe.price_iSup]
  exact iSup_congr fun _ => p.adj_trial _ _ _

theorem vert_ofTrial (t : ℝ) (x : Trial H good L) :
    p.vert t (p.ofTrial x) = p.ofTrial (x.vert t) :=
  p.probe_ext fun y => (p.price_vert_trial ..).trans (p.adj_trial x y t).symm

theorem vert_mono (t : ℝ) {x y : Probe p.data L} (h : x ≤ y) :
    p.vert t x ≤ p.vert t y := by
  refine p.le_iff.mpr fun z => ?_
  rw [price_vert_trial, price_vert_trial]
  exact Probe.price_mono (mul_le_mul' h le_rfl)

theorem vert_iSup {J : Sort*} (t : ℝ) (x : J → Probe p.data L) :
    p.vert t (⨆ j, x j) = ⨆ j, p.vert t (x j) := by
  refine p.probe_ext fun y => ?_
  simp_rw [price_vert_trial, Probe.iSup_mul, Probe.price_iSup, price_vert_trial]

@[simp]
theorem vert_zero (x : Probe p.data L) : p.vert 0 x = x := by
  induction x using p.induction with
  | trial => rw [vert_ofTrial, Trial.vert_zero]
  | iSup _ ih => rw [vert_iSup]; exact iSup_congr ih

theorem vert_vert (t u : ℝ) (x : Probe p.data L) :
    p.vert u (p.vert t x) = p.vert (t + u) x := by
  induction x using p.induction with
  | trial => simp [vert_ofTrial, Trial.vert_vert]
  | iSup _ ih => rw [vert_iSup, vert_iSup, vert_iSup]; exact iSup_congr ih

@[simp]
theorem vert_le_vert (t : ℝ) {x y : Probe p.data L} :
    p.vert t x ≤ p.vert t y ↔ x ≤ y :=
  ⟨fun h => by simpa [vert_vert] using p.vert_mono (-t) h, p.vert_mono t⟩

@[simp]
theorem price_vert (t : ℝ) (x : Probe p.data L) :
    (p.vert t x).price = x.price := by
  induction x using p.induction with
  | trial => simp [vert_ofTrial, price_ofTrial, Trial.price_vert]
  | iSup _ ih => simp_rw [vert_iSup, Probe.price_iSup, ih]

theorem vert_mul (t : ℝ) (x y : Probe p.data L) :
    p.vert t (x * y) = p.vert t x * p.vert t y := by
  induction x using p.induction with
  | iSup _ ih => simp_rw [Probe.iSup_mul, vert_iSup, ih, Probe.iSup_mul]
  | trial =>
    induction y using p.induction with
    | iSup _ ih => simp_rw [Probe.mul_iSup, vert_iSup, ih, Probe.mul_iSup]
    | trial => simp [← ofTrial_mul, vert_ofTrial, Trial.vert_mul]

theorem vert_pull (t : ℝ) (r : L → M) (x : Probe p.data M) :
    p.vert t (x.pull r) = (p.vert t x).pull r := by
  induction x using p.induction with
  | trial => rw [← ofTrial_pull, vert_ofTrial, vert_ofTrial, ← ofTrial_pull]; rfl
  | iSup _ ih => simp_rw [Probe.pull_iSup, vert_iSup, ih, Probe.pull_iSup]

theorem vert_push (t : ℝ) (r : L → M) (x : Probe p.data L) :
    p.vert t (x.push r) = (p.vert t x).push r := by
  induction x using p.induction with
  | trial => rw [← ofTrial_push, vert_ofTrial, vert_ofTrial, ← ofTrial_push]; rfl
  | iSup _ ih => simp_rw [Probe.push_iSup, vert_iSup, ih, Probe.push_iSup]

@[simp]
theorem point_vert (t : ℝ) (x : Probe p.data L) (l) :
    (p.vert t x).point l = x.point l := by rw [Probe.point_eq, ← vert_pull, price_vert, Probe.point_eq]

theorem vert_scalar (t : ℝ) (c : EReal) :
    p.vert t (Probe.scalar c : Probe p.data L) = Probe.scalar c := by
  let f (_ : L) := ()
  rw [← Probe.pull_scalar f, vert_pull]
  exact congrArg _ (Probe.ext_unit (p.price_vert ..))

@[simp]
theorem vert_one (t : ℝ) : p.vert t (1 : Probe p.data L) = 1 := by
  rw [← Probe.scalar_zero, vert_scalar]

theorem vert_shift (t : ℝ) (x : Probe p.data L) (c) :
    p.vert t (x.shift c) = (p.vert t x).shift c := by
  rw [Probe.shift_eq, vert_mul, vert_scalar, Probe.shift_eq]

@[simp]
theorem gap_vert (t : ℝ) (x y : Probe p.data L) :
    (p.vert t x).gap (p.vert t y) = x.gap y := by
  refine eq_of_forall_ge_iff fun c => ?_
  by_cases hc : c = ⊤
  · simp [hc]
  rw [Probe.gap_le_iff hc, Probe.gap_le_iff hc, ← vert_shift, vert_le_vert]

theorem vert_token {A B : Ports C} [Finite I] {F : Format (H × ℝ) I}
    {s : I → ℝ} {f : L → I → Mor A.obj B.obj} (h : Legal good A B F s f) (t : ℝ) :
    p.vert t (p.token A B F s f) = p.token (A.mapTime (· + t)) (B.mapTime (· + t))
      (F.map (higher t)) s f := by
  rw [p.token_eq h, p.token_eq (h.vert t), vert_ofTrial]
  rfl

/-- Vertical translation acts by order automorphisms on states. -/
def vertState (t : ℝ) : State p.data L ≃o State p.data L where
  toFun x := ⟨p.vert t x.val, by simpa using p.vert_mono t x.one_le,
    by rw [← vert_mul, x.mul_self], fun _ => by simp⟩
  invFun x := ⟨p.vert (-t) x.val, by simpa using p.vert_mono (-t) x.one_le,
    by rw [← vert_mul, x.mul_self], fun _ => by simp⟩
  left_inv _ := State.ext (by simp [vert_vert])
  right_inv _ := State.ext (by simp [vert_vert])
  map_rel_iff' := p.vert_le_vert t

@[simp]
theorem vertState_val (t : ℝ) (x : State p.data L) :
    (p.vertState t x).val = p.vert t x.val := rfl

@[simp]
theorem gap_vertState (t : ℝ) (x y : State p.data L) :
    (p.vertState t x).gap (p.vertState t y) = x.gap y :=
  p.gap_vert ..

theorem vertState_pull (t : ℝ) (r : L → M) (x : State p.data M) :
    p.vertState t (x.pull r) = (p.vertState t x).pull r :=
  State.ext (p.vert_pull ..)

end Scene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
