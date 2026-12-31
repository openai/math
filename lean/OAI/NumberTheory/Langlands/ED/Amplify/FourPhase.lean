module

public import OAI.NumberTheory.Langlands.ED.Amplify.Minor

/-!
# Amplification: phase averaging

Technical algebraic step. Working in a live pair of states and a
fresh state, differentiate after adjoining, then calculate the
change in pairings and anomaly after averaging over four phases.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Amplify

open scoped ComplexConjugate ComplexOrder

def unit (z : ℂ) : Prop := z * conj z = 1

/-- Four-phase average. -/
def avg (f : ℂ → ℂ) : ℂ :=
  (f 1 + f (-1) + f Complex.I + f (-Complex.I))/4

variable {f g : ℂ → ℂ}

theorem avg_congr (h : ∀ z, unit z → f z = g z) : avg f = avg g := by
  unfold avg
  rw [h 1, h (-1), h Complex.I, h (-Complex.I)] <;> simp [unit]

theorem avg_add (f g : ℂ → ℂ) :
    avg (fun z => f z + g z) = avg f + avg g := by unfold avg; ring

theorem avg_const (x : ℂ) : avg (fun _ => x) = x := by unfold avg; ring

theorem avg_mul (c : ℂ) (f : ℂ → ℂ) :
    avg (fun z => c * f z) = c * avg f := by unfold avg; ring

theorem avg_neg (f : ℂ → ℂ) :
    avg (fun z => -f z) = -avg f := by unfold avg; ring

theorem avg_conj (f : ℂ → ℂ) :
    avg (fun z => conj (f z)) = conj (avg f) := by simp [avg, map_ofNat]

theorem avg_nonneg (h : ∀ z, 0 ≤ f z) : 0 ≤ avg f :=
  div_nonneg (by exact add_nonneg (add_nonneg (add_nonneg (h _) (h _)) (h _)) (h _)) (by positivity)

section Wave

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- First harmonic. -/
def Wave (g : ℂ → V) (a p n : V) : Prop :=
  ∀ z, unit z → g z = a + z • p + conj z • n

theorem Wave.map {W : Type} [AddCommGroup W] [Module ℂ W]
    {g : ℂ → V} {a p n : V}
    (h : Wave g a p n) (L : V →ₗ[ℂ] W) :
    Wave (fun z => L (g z)) (L a) (L p) (L n) := by
  intro z hz
  dsimp only
  rw [h z hz, map_add, map_add, map_smul, map_smul]

variable {a p n : ℂ}

theorem Wave.center (h : Wave f a p n) : avg f = a := by
  refine (avg_congr h).trans ?_
  simp [avg]
  ring

theorem Wave.pos (h : Wave f a p n) : avg (fun z => conj z * f z) = p := by
  refine (avg_congr (g := fun z => conj z * a + p + (conj z * conj z) * n)
    (fun z hz => by
      rw [h z hz, smul_eq_mul, smul_eq_mul]
      unfold unit at hz
      linear_combination p * hz)).trans ?_
  simp [avg]
  ring

theorem Wave.neg (h : Wave f a p n) : avg (fun z => z * f z) = n := by
  refine (avg_congr (g := fun z => z * a + (z*z)*p + n)
    (fun z hz => by
      rw [h z hz, smul_eq_mul, smul_eq_mul]
      unfold unit at hz
      linear_combination n * hz)).trans ?_
  simp [avg]
  ring

end Wave

variable {d : Type}

theorem Wave.deriv {a p n : MatPoly d} {F : ℂ → MatPoly d}
    (h : Wave F a p n) (x y : d → ℂ) :
    Wave (fun z => dxy x y (F z)) (dxy x y a) (dxy x y p) (dxy x y n) :=
  h.map (dxyL x y)

theorem Wave.base {a p n : MatPoly d} {F : ℂ → MatPoly d}
    (h : Wave F a p n) :
    Wave (fun z => F z 0) (a 0) (p 0) (n 0) := by
  intro z hz
  exact congrFun (h z hz) 0

theorem square_wave {P : MatPoly d} (hp : Rect P) (x u : d → ℂ) :
    Wave (fun z => dxy (x + z • u) (x + z • u) P)
      (dxy x x P + dxy u u P) (dxy u x P) (dxy x u P) := by
  intro z hz
  dsimp only
  rw [hp.dxy_add_left, hp.dxy_add_right, hp.dxy_smul_left, hp.dxy_add_right,
    hp.dxy_smul_right, hp.dxy_smul_right, smul_add, smul_smul, hz, one_smul]
  abel

theorem Wave.square {a p n : MatPoly d} {F : ℂ → MatPoly d}
    (h : Wave F a p n) (hf : ∀ z, Rect (F z)) (y v : d → ℂ) :
    avg (fun z => dxy (y + conj z • v) (y + conj z • v) (F z) 0) =
      dxy y y a 0 + dxy v v a 0 + dxy v y p 0 + dxy y v n 0 := by
  rw [← (h.deriv y y).base.center, ← (h.deriv v v).base.center,
    ← (h.deriv v y).base.pos, ← (h.deriv y v).base.neg, ← avg_add, ← avg_add, ← avg_add]
  apply avg_congr
  intro z hz
  have e : unit (conj z) := by unfold unit; rw [starRingEnd_self_apply, mul_comm]; exact hz
  have k := square_wave (hf z) y v (conj z) e
  rw [starRingEnd_self_apply] at k
  exact congrFun k 0

theorem Wave.linear {a p n : MatPoly d} {F : ℂ → MatPoly d}
    (h : Wave F a p n) (hf : ∀ z, Rect (F z)) (u y v : d → ℂ) :
    avg (fun z => dxy u (y + conj z • v) (F z) 0) =
      dxy u y a 0 + dxy u v n 0 := by
  rw [← (h.deriv u y).base.center, ← (h.deriv u v).base.neg, ← avg_add]
  apply avg_congr
  intro z _
  rw [(hf z).dxy_add_right, (hf z).dxy_smul_right, starRingEnd_self_apply]
  rfl

/-- One-point and two-point moments. -/
def onePt (P : MatPoly d) (x : d → ℂ) : ℂ :=
  dxy x x P 0

def twoPt (P : MatPoly d) (x y : d → ℂ) : ℂ :=
  dxy y y (dxy x x P) 0

open ArithmeticIntersections

local notation "L" => leftRow
local notation "Rr" => rightRow

variable {e : Type}

/-- Differentiated state after adjoining, for a single phase. -/
def step (Q : MatPoly (d ⊕ e)) (u : d → ℂ) (x : e → ℂ) (z : ℂ) : MatPoly (d ⊕ e) :=
  dxy (Rr x + z • L u) (Rr x + z • L u) Q

/-- Modified second row after adjoining. -/
def second (v : d → ℂ) (y : e → ℂ) (z : ℂ) : d ⊕ e → ℂ :=
  Rr y + conj z • L v

namespace Live

variable [Division] [Division.Laws] [PencilExtension.{0}] {R : Arith}
    [R.Coherent] {s : Scalar R} [Fintype d] [Fintype e]
variable {A : Arena s d} {P : MatPoly e} {Q : MatPoly (d ⊕ e)}
  {U : MatPoly (d ⊕ d ⊕ e)}
variable (h : Live A P Q) (u v : d → ℂ) (x y : e → ℂ)

include h

theorem avg_first :
    avg (fun z => onePt (step Q u x z) (Rr x)) =
      onePt (rk A) u * onePt P x := by
  have t := h.next.toRect
  rw [onePt, onePt]
  unfold onePt step
  rw [((square_wave t (Rr x) (L u)).deriv (Rr x) (Rr x)).base.center, dxy_add,
    t.dxy_repeat_left, zero_add]
  exact ((h.split.left u u).right x x).zero

/-- The anomaly occurs as a cross term of the second-row statistic. -/
theorem avg_second (ht : twoPt (rk A) u v = 0) :
    avg (fun z => onePt (step Q u x z) (second v y z)) =
      (rk A) 0 * twoPt P x y + onePt (rk A) u * onePt P y +
      onePt (rk A) v * onePt P x - anomaly Q u v x y - conj (anomaly Q u v x y) := by
  have t := h.next.toRect
  unfold onePt step second twoPt anomaly
  rw [(square_wave t (Rr x) (L u)).square (fun _ => t.deriv ..) (Rr y) (L v),
    dxy_add, dxy_add, Pi.add_apply, Pi.add_apply,
    ((h.split.right x x).right y y).zero,
    ((h.split.left u u).right y y).zero,
    ((h.split.right x x).left v v).zero,
    ((h.split.left u u).left v v).zero]
  unfold twoPt at ht
  rw [ht, map_neg, conj_dd h.next.real,
    dxy_comm (L v), dxy_comm (Rr y)]
  ring

theorem avg_two (ht : twoPt (rk A) u v = 0) :
    avg (fun z => twoPt (step Q u x z) (Rr x) (second v y z)) =
      onePt (rk A) u * twoPt P x y := by
  have ex (z : ℂ) : twoPt (step Q u x z) (Rr x) (second v y z) =
      onePt (step (dxy (Rr x) (Rr x) Q) u x z) (second v y z) := by
    rw [twoPt, onePt, step, step, dxy_comm (Rr x) _ Q]
  have az : anomaly (dxy (Rr x) (Rr x) Q) u v x y = 0 := by
    rw [anomaly, dxy_comm, h.next.toRect.dxy_repeat_right, dxy_zero]
    simp
  simp only [ex]
  rw [(h.derive x).avg_second u v x y ht, az, map_zero]
  unfold twoPt onePt
  rw [h.base.toRect.dxy_repeat_left, dxy_zero]
  simp

omit h

/-- The state after fresh extension, with the same differentiation. -/
def stepExt (U : MatPoly (d ⊕ d ⊕ e)) (u : d → ℂ) (x : e → ℂ) (z : ℂ) :
    MatPoly (d ⊕ d ⊕ e) :=
  dxy (Rr (Rr x + z • L u)) (Rr (Rr x + z • L u)) U

omit [R.Coherent] in
theorem Fresh.next_step (hf : Fresh A P Q U) (z : ℂ) :
    Live A (step Q u x z) (stepExt U u x z) :=
  hf.live.derive (Rr x + z • L u)

/-- In the anomaly statistic against a fresh copy, the self-anomaly
occurs. This allows a quadratic amplification bound. -/
theorem Fresh.avg_anomaly (hf : Fresh A P Q U) :
    avg (fun z => anomaly (stepExt U u x z) u v (Rr x) (second v y z)) =
      onePt (rk A) u * anomaly Q u v x y -
        anomaly (rk (A ⍟ A)) u v u v * onePt P x := by
  have t := hf.live.next.toRect
  conv_lhs => unfold anomaly stepExt second
  simp only [rightRow_add, rightRow_smul, dxy_comm (L u) _ _ (L v)]
  rw [avg_neg,
    ((square_wave t (Rr (Rr x)) (Rr (L u))).deriv (L u) (Rr (Rr x))).linear
      (fun _ => (t.deriv ..).deriv ..),
    dxy_add, t.dxy_repeat_right, zero_add]
  rw [t.dxy_swap_right (L u) _ (Rr (Rr x)) (Rr (L u)), dxy_neg,
    dxy_comm (L v) (Rr (Rr y)), dxy_comm (L v) (Rr (L v)), Pi.neg_apply,
    neg_add, hf.split_second, hf.split_double]
  rfl

end Live
end OAI.NumberTheory.Langlands.ED.Amplify
