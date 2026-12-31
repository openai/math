module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic

/-! Calculus with sample packs. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples

variable {N L K I J : Type} (B : Samples N) [Finite L] [Finite K]

@[gcongr] theorem price_mono {x y : B.Pack L} (h : x ≤ y) :
    B.price x ≤ B.price y :=
  B.price_le fun p i => (Probe.price_mono (h p i)).trans (B.le_price ..)

@[simp] theorem price_push (f : L → K) (x) :
    B.price (B.push f x) = B.price x := by
  simp [price, push]

@[simp] theorem price_shift (x : B.Pack L) (c) :
    B.price (B.shift x c) = B.price x + c := by
  simp [price, shift, Probe.iSup_add]

@[simp] theorem price_vert (b) (x : B.Pack L) :
    B.price (B.vert b x) = B.price x := by
  simp [price, vert]

@[simp] theorem av_push (p) (f : L → K) (x) : B.av p (B.push f x) = B.av p x := by
  simp [av, push]

@[simp] theorem av_vert (p) (b) (x : B.Pack L) : B.av p (B.vert b x) = B.av p x := by
  simp [av, vert]

@[simp] theorem av_mix (p) (x : Nat.Primes → B.Pack L) : B.av p (B.mix x) = B.av p (x p) := rfl

theorem price_prod_le (x : B.Pack L) (y : B.Pack K) :
    B.price (B.pull Prod.fst x * B.pull Prod.snd y) ≤ B.price x + B.price y :=
  B.price_le fun _ _ => (Probe.price_prod ..).trans_le
    (add_le_add (B.le_price ..) (B.le_price ..))

@[simp] theorem pull_mul (f : L → K) (x y) :
    B.pull f (x * y) = B.pull f x * B.pull f y := by
  funext p i
  exact Probe.pull_mul ..

@[simp] theorem pull_one (f : L → K) :
    B.pull f 1 = 1 := by
  funext p i
  exact Probe.pull_one ..

theorem projection (f : L → K) (x y) :
    B.push f (x * B.pull f y) = B.push f x * y := by
  funext p i
  exact Probe.projection ..

@[simp] theorem pull_shift (f : L → K) (x c) :
    B.pull f (B.shift x c) = B.shift (B.pull f x) c := by
  funext p i
  exact Probe.pull_shift ..

@[simp] theorem push_shift (f : L → K) (x c) :
    B.push f (B.shift x c) = B.shift (B.push f x) c := by
  funext p i
  exact Probe.push_shift ..

@[simp] theorem shift_zero (x : B.Pack L) :
    B.shift x 0 = x := by
  funext p i
  exact Probe.shift_zero ..

theorem shift_shift (x : B.Pack L) (c d) :
    B.shift (B.shift x c) d = B.shift x (c + d) := by
  funext p i
  exact Probe.shift_shift ..

theorem mul_shift (x y : B.Pack L) (c) :
    x * B.shift y c = B.shift (x * y) c := by
  funext p i
  exact Probe.mul_shift ..

theorem shift_mul (x y : B.Pack L) (c) :
    B.shift x c * y = B.shift (x * y) c := by
  funext p i
  exact Probe.shift_mul ..

@[simp] theorem pull_id (x : B.Pack L) :
    B.pull id x = x := by
  funext p i
  exact Probe.pull_id ..

@[simp] theorem push_id (x : B.Pack L) :
    B.push id x = x := by
  funext p i
  exact Probe.push_id ..

@[simp] theorem vert_zero (x : B.Pack L) :
    B.vert 0 x = x := by
  funext p i
  exact (B.loc p i).D.vert_zero ..

@[simp] theorem vert_mul (t) (x y : B.Pack L) :
    B.vert t (x * y) = B.vert t x * B.vert t y := by
  funext p i
  exact (B.loc p i).D.vert_mul ..

@[simp] theorem vert_one (t) :
    B.vert t (1 : B.Pack L) = 1 := by
  funext p i
  exact (B.loc p i).D.vert_one ..

theorem vert_vert (t u) (x : B.Pack L) :
    B.vert u (B.vert t x) = B.vert (t + u) x := by
  funext p i
  exact (B.loc p i).D.vert_vert ..

theorem vert_shift (t) (x : B.Pack L) (c) :
    B.vert t (B.shift x c) = B.shift (B.vert t x) c := by
  funext p i
  exact (B.loc p i).D.vert_shift ..

theorem vert_pull (t) (f : L → K) (x) :
    B.vert t (B.pull f x) = B.pull f (B.vert t x) := by
  funext p i
  exact (B.loc p i).D.vert_pull ..

theorem vert_push (t) (f : L → K) (x) :
    B.vert t (B.push f x) = B.push f (B.vert t x) := by
  funext p i
  exact (B.loc p i).D.vert_push ..

theorem vert_score (t) (b) (f : L → K) (s) :
    B.vert t (B.score b f s) = B.score (higher t b) f s := by
  funext p i
  exact (B.loc p i).D.vert_score ..

@[simp] theorem pull_score [Finite I] (b) (f : K → I) (s) (g : L → K) :
    B.pull g (B.score b f s) = B.score b (fun l => f (g l)) s := by
  funext p i
  exact (B.loc p i).D.pull_score ..

@[simp] theorem record_mul_score (b) (f : L → K) (s) :
    B.record b f * B.score b f s = B.score b f s := by
  funext p i
  exact (B.loc p i).D.record_mul_score ..

theorem score_shift (b) (f : L → K) (s : K → ℝ) (c : ℝ) :
    B.score b f (fun k => s k + c) = B.shift (B.score b f s) c := by
  funext p i
  exact (B.loc p i).D.score_shift ..

theorem score_add (b) (f : L → K) (s t : K → ℝ) :
    B.score b f (fun k => s k + t k) = B.score b f s * B.score b f t := by
  funext p i
  exact (B.loc p i).D.score_add ..

@[gcongr] theorem shift_mono {x y : B.Pack L} {c d}
    (h : x ≤ y) (k : c ≤ d) : B.shift x c ≤ B.shift y d :=
  fun p i => Probe.shift_mono (h p i) k

@[gcongr] theorem pull_mono (f : L → K) {x y}
    (h : x ≤ y) : B.pull f x ≤ B.pull f y :=
  fun p i => Probe.pull_mono _ (h p i)

@[gcongr] theorem push_mono (f : L → K) {x y}
    (h : x ≤ y) : B.push f x ≤ B.push f y :=
  fun p i => Probe.push_mono _ (h p i)

@[gcongr] theorem vert_mono (t) {x y : B.Pack L}
    (h : x ≤ y) : B.vert t x ≤ B.vert t y :=
  fun p i => (B.loc p i).D.vert_mono _ (h p i)

variable [Finite I]

theorem blend_const [Nontrivial N] (w : Weight I) (x : B.Pack L) :
    B.Blend w x (fun _ => x) :=
  fun p i => (B.loc p i).D.blend_const ..

theorem blend_one (w : Weight I) :
    B.Blend w (1 : B.Pack L) (fun _ => 1) :=
  fun p i => (B.loc p i).D.blend_one ..

theorem blend_score (w : Weight I) (a : Apt N) (f : L → K)
    {v : I → Plane} {s : I → K → ℝ} {v' s'}
    (hv : v' = w.bary v) (hs : s' = w.bary s) :
    B.Blend w (B.score (a.site v') f s') (fun i => B.score (a.site (v i)) f (s i)) :=
  fun p i => (B.loc p i).D.blend_score _ _ _ hv hs

namespace Blend
variable {B} {w : Weight I} {x x' : B.Pack L} {y y' : I → B.Pack L}

theorem price (h : B.Blend w x y) :
    B.price x ≤ w.ebary (fun i => B.price (y i)) :=
  B.price_le fun p i =>
    ((h p i).price (B.loc p i).bookLaw).trans (w.ebary_mono fun _ => B.le_price ..)

omit [Finite I] in
theorem mono (h : B.Blend w x y) (hx : x' ≤ x) (hy : ∀ i, y i ≤ y' i) :
    B.Blend w x' y' :=
  fun p i => (h p i).mono (hx p i) (fun j => hy j p i)

omit [Finite I] in
theorem pull (h : B.Blend w x y) (f : K → L) :
    B.Blend w (B.pull f x) (fun i => B.pull f (y i)) :=
  fun p i => (h p i).pull f

omit [Finite I] in
theorem push (h : B.Blend w x y) (f : L → K) :
    B.Blend w (B.push f x) (fun i => B.push f (y i)) :=
  fun p i => (h p i).push f

theorem mul (h : B.Blend w x y) (k : B.Blend w x' y') :
    B.Blend w (x * x') (fun i => y i * y' i) :=
  fun p i => (h p i).mul (k p i)

theorem vert (h : B.Blend w x y) {t : I → ℝ} {b} (hb : b = w.bary t) :
    B.Blend w (B.vert b x) (fun i => B.vert (t i) (y i)) :=
  fun p i => (h p i).vert hb

theorem shift (h : B.Blend w x y) {t : I → ℝ} {b} (hb : b = w.bary t) :
    B.Blend w (B.shift x b) (fun i => B.shift (y i) (t i)) :=
  fun p i => (h p i).shift hb

end Blend

omit [Finite I] in
theorem sensor_mul_record [VerticalSystem] [Nontrivial N]
    (a : Apt N) (y : I → L → AlgClosure ℚ) {r : Receiver I J} (hr : 0 ∈ r.w) (t v) :
    B.sensor a y r t v * B.record 0 id = B.sensor a y r t v := by
  funext p i
  unfold sensor
  refine (State.val_sup _ ((B.loc p i).D.record 0 id)).symm.trans ?_
  congr 1
  apply sup_eq_left.mpr
  apply le_sup_of_le_left
  exact le_iSup_of_le ⟨0, hr⟩ (by simp)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples
