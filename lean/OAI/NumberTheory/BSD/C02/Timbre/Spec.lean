module

public import OAI.NumberTheory.BSD.C02.Timbre.Term
public import OAI.NumberTheory.BSD.C02.Chime.Signals
public import OAI.NumberTheory.RankCircuits.Momentum.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open RankCircuits Spectrum Momentum
open Set Filter MeasureTheory
open Real (exp)
open scoped RealInnerProductSpace

namespace Bell

variable {p : Nat.Primes} {A B : Type}
  [CommRing A] [Algebra (Cp p) A] [CommRing B] [Algebra (Cp p) B]

def Live (b : Bell p A) (x : Base) (y : A) : Prop :=
  ∃ a, b.Absorbs (tap p y (loc x) a)

variable {b : Bell p A} {x : Base} {y : A}

lemma Live.mul_left (hy : b.Live x y) (c) : (c * b).Live x y :=
  hy.imp fun _ h => h.mul_left c

lemma Live.mul_right (hy : b.Live x y) (c) : (b * c).Live x y :=
  hy.imp fun _ h => h.mul_right c

lemma Live.send (hy : b.Live x y) (f : A →ₐ[Cp p] B) : (send f b).Live x (f y) :=
  hy.imp fun _ h => by simpa using h.send f

lemma slides_absorbs {c : Bell p A} (h : b.Absorbs c) (d) :
    (slide d b).Absorbs (slide d c) := by
  rw [Absorbs, ← map_mul]
  exact (slide d).monotone' h.le

lemma Live.slide (hy : b.Live x y) (d : Base) : (slide d b).Live (x + d) y := by
  refine hy.imp fun a h => ?_
  have hi := slides_absorbs h d
  rw [tap, Bell.slide, move_taps] at hi
  exact hi

end Bell

open Bell Timbre

class Timbre where
  model {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
      (b : Bell p A) (x : Base) : Model.{1} scene (Cp p)
  val {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
      (b : Bell p A) (x : Base) (y : A) : (model b x).A
  test (p : Nat.Primes) {A : Type} [CommRing A] [Algebra (Cp p) A]
      (x : Base) (w : Term scene A) (r : ℝ) : Bell p A

  val_scalar {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
      (b : Bell p A) (x) (c : Cp p) :
      val b x (algebraMap (Cp p) A c) = algebraMap (Cp p) _ c
  val_add {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
      {b : Bell p A} {x : Base} {y z} (hy : b.Live x y) (hz : b.Live x z) :
      val b x (y + z) = val b x y + val b x z
  val_mul {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
      {b : Bell p A} {x : Base} {y z} (hy : b.Live x y) (hz : b.Live x z) :
      val b x (y * z) = val b x y * val b x z

  test_leaf (p : Nat.Primes) {A : Type} [CommRing A] [Algebra (Cp p) A]
      (x) (y : A) (r) : test p x (.leaf y) r = tap p y (loc x) r
  test_pos (p : Nat.Primes) {A : Type} [CommRing A] [Algebra (Cp p) A]
      (x) (w : Term scene A) (r) : 1 ≤ test p x w r
  send_test {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
      {B : Type} [CommRing B] [Algebra (Cp p) B] (f : A →ₐ[Cp p] B) (x w r) :
      send f (test p x w r) = test p x (w.map f) r
  slide_test (p : Nat.Primes) {A : Type} [CommRing A] [Algebra (Cp p) A]
      (d x) (w : Term scene A) (r) :
      slide d (test p x w r) = test p (x + d) w r
  mix_test (p : Nat.Primes) {A : Type} [CommRing A] [Algebra (Cp p) A]
      (w : Term scene A) {s} (hs : s ∈ Icc (0 : ℝ) 1) (x y) {a d r} (hr : r ≤ (1-s)*a + s*d) :
      Mix s (test p x w a) (test p y w d) (test p ((1-s) • x + s • y) w r)

  test_sound {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
      {b : Bell p A} {x : Base} {w : Term scene A} (hw : w.All (b.Live x)) {r} (h : b.Absorbs (test p x w r)) :
      ‖w.eval (model b x) (val b x)‖ ≤ exp (-r)
  test_of_lt {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
      {b : Bell p A} {x : Base} {w : Term scene A} (hw : w.All (b.Live x)) {r}
      (h : ‖w.eval (model b x) (val b x)‖ < exp (-r)) :
      b.Absorbs (test p x w r)
  test_twice {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
      {b : Bell p A} {x : Base} {w : Term scene A} (hw : w.All (b.Live x)) (r) :
      (b * test p x w r).Absorbs (test p x w r)
  test_cost {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
      {b : Bell p A} {x : Base} {w : Term scene A} (hw : w.All (b.Live x))
      (F : Frame scene) {U} (hU : IsCell U) (h0 : 0 ∉ U) {a}
      (h : ‖(model b x).act.e F U (w.eval (model b x) (val b x))‖ ≤ exp (-a)) (r) :
      b * test p x (.cut F U hU w) r ≤ b * cash ((Λ F.M).real U * max (r - a) 0)

  transport {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
      {b : Bell p A} {x x' : Base} {w : Term scene A}
      (hw : w.All (b.Live x)) (hw' : w.All (b.Live x'))
      (F : Frame scene) {U : Set F.M} (hU : IsCell U)
      (z : F.M) (hz : F.site z = loc (x' - x))
      {loss} (h : ∀ q ∈ U, ⟪z,q⟫ ≤ loss) :
      ‖(model b x').act.e F U (w.eval (model b x') (val b x'))‖ ≤
        exp loss * ‖(model b x).act.e F U (w.eval (model b x) (val b x))‖
  wall {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
      {b : Bell p A} {x : Base} {y} (hy : b.Live x y)
      (F : Frame scene) {U : Set F.M} (hU : IsCell U) {z a}
      (hz : b.Absorbs (tap p y (shift x (F.site z)) a))
      {r} (hr : ∀ q ∈ U, r ≤ ⟪z,q⟫ + a) :
      ‖(model b x).act.e F U (val b x y)‖ ≤ exp (-r)

  mask_sound {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
      {b : Bell p A} {x : Base} {y} (hy : b.Live x y)
      (F : Frame scene) {U : Set F.M} (hU : IsCell U)
      {v w : F.M} {a d} (gap : d < a)
      (h : b.Absorbs (mask p y ⟨shift x (F.site v), a⟩ ⟨shift x (F.site w), d⟩))
      {r} (hr : ∀ q ∈ U, r ≤ min (⟪v,q⟫ + a) (⟪w,q⟫ + d)) :
      ‖(model b x).act.e F U (val b x y)‖ ≤ exp (-r)

  /-- To place a binary mask one may pay its integral excess over
  cell-projection valuation estimates. Different cells can be used
  at different frequencies. The signal must have a center reading
  with intercept strictly above the target profile at zero. -/
  mask_cost {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
      {b : Bell p A} {x : Base} {y}
      (F : Frame scene) (v w : F.M) {a d} (gap : d < a)
      {l} (hy : b.Absorbs (tap p y (loc x) l)) (loss : d < l)
      (bd : BddAbove (range fun q => min (⟪v,q⟫ + a) (⟪w,q⟫ + d)))
      {H} (hi : Integrable H (Λ F.M))
      (pay : ∀ᵐ q ∂Λ F.M, 0 ≤ H q ∧
        ∀ r < min (⟪v,q⟫ + a) (⟪w,q⟫ + d) - H q,
        r ≤ l ∨ ∃ U, IsCell U ∧ q ∈ U ∧
          ‖(model b x).act.e F U (val b x y)‖ ≤ exp (-r)) :
      b * mask p y ⟨shift x (F.site v), a⟩ ⟨shift x (F.site w), d⟩ ≤
        b * cash (∫ q, H q ∂Λ F.M)

  tap_of_split {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]
      {b : Bell p A} {x : Base} {y z} {l}
      (h : b.Absorbs (tap p (y+z) (loc x) l))
      (F : Frame scene) {v w : F.M} {a d}
      (hy : b.Absorbs (tap p y (shift x (F.site v)) a))
      (hz : b.Absorbs (tap p z (shift x (F.site w)) d))
      (cover : ∀ q, l ≤ max (⟪v,q⟫ + a) (⟪w,q⟫ + d)) :
      b.Absorbs (tap p y (loc x) l)

namespace Timbre
variable [Timbre]
variable {p : Nat.Primes} {A B : Type}
  [CommRing A] [Algebra (Cp p) A] [CommRing B] [Algebra (Cp p) B]

abbrev play (b : Bell p A) (x : Base) := Term.eval (model b x) (val b x)

lemma val_zero (b : Bell p A) (x) : val b x 0 = 0 := by
  simpa using val_scalar b x 0

lemma val_one (b : Bell p A) (x) : val b x 1 = 1 := by
  simpa using val_scalar b x 1

variable {b : Bell p A} {x : Base} {w : Term scene A}

lemma norm_val_le {y r} (h : b.Absorbs (tap p y (loc x) r)) : ‖val b x y‖ ≤ exp (-r) :=
  test_sound (w := .leaf y) (show b.Live x y from ⟨_,h⟩) (by rwa [test_leaf])

lemma tap_of_lt {y r} (hy : b.Live x y) (h : ‖val b x y‖ < exp (-r)) :
    b.Absorbs (tap p y (loc x) r) := by
  rw [← test_leaf]
  apply test_of_lt
  · exact hy
  · exact h

lemma absorbs_test_cut_iff (hw : w.All (b.Live x))
    (F : Frame scene) {U} (hU : IsCell U) (h0 : 0 ∉ U) (r) :
    b.Absorbs (test p x (.cut F U hU w) r) ↔
      ‖(model b x).act.e F U (play b x w)‖ ≤ exp (-r) := by
  refine ⟨fun h => test_sound ?_ h, fun h => ?_⟩
  · exact hw
  · simpa [Bell.Absorbs] using test_cost hw F hU h0 h r

lemma norm_play_test_le (hw : w.All (b.Live x)) (r) :
    ‖play (b * test p x w r) x w‖ ≤ exp (-r) :=
  test_sound (hw.mono fun _ h => h.mul_right _) (test_twice hw r)

lemma stock_mul_test (hb : b.Stock) (hw : w.All (b.Live x)) (r) :
    (b * test p x w r).Stock := by
  refine ⟨one_le_mul hb.pos (test_pos ..), ?_⟩
  rw [mul_mul_mul_comm, hb.idem, ← mul_assoc]
  exact (test_twice hw r).eq (test_pos ..)

private lemma play_le
    {c : Bell p B} {z : Base} {v : Term scene B}
    (hw : w.All (b.Live x)) (hv : v.All (c.Live z))
    (h : ∀ r, b.Absorbs (test p x w r) → c.Absorbs (test p z v r)) :
    ‖play c z v‖ ≤ ‖play b x w‖ := by
  refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
  have e : exp (- -Real.log s) = s := by
    rw [neg_neg, Real.exp_log ((norm_nonneg _).trans_lt hs)]
  rw [← e]
  exact test_sound hv (h _ (test_of_lt hw (by rwa [e])))

lemma play_mul_le (hw : w.All (b.Live x)) (c) :
    ‖play (b * c) x w‖ ≤ ‖play b x w‖ :=
  play_le hw (hw.mono fun _ h => h.mul_right _) (fun _ h => h.mul_right _)

lemma play_send_le (hw : w.All (b.Live x)) (f : A →ₐ[Cp p] B) :
    ‖play (send f b) x (w.map f)‖ ≤ ‖play b x w‖ :=
  play_le hw (hw.map fun _ h => h.send f) fun _ h => by simpa [send_test] using h.send f

lemma play_ext_le (hw : w.All (b.Live x)) (f : A →ₐ[Cp p] B) (c) :
    ‖play (send f b * c) x (w.map f)‖ ≤ ‖play b x w‖ :=
  (play_mul_le (hw.map fun _ h => h.send f) c).trans (play_send_le hw f)

private lemma slide_le (hw : w.All (b.Live x)) (d) :
    ‖play (slide d b) (x + d) w‖ ≤ ‖play b x w‖ :=
  play_le hw (hw.mono fun _ h => h.slide d)
    fun _ h => by simpa [slide_test] using slides_absorbs h d

lemma play_slide (hw : w.All (b.Live x)) (d) :
    ‖play (slide d b) (x + d) w‖ = ‖play b x w‖ := by
  refine le_antisymm (slide_le hw d) ?_
  have h := slide_le (hw.mono fun _ h => h.slide d) (-d)
  rwa [slide_slide, add_assoc, add_neg_cancel, slide_zero, add_zero] at h

end Timbre
end OAI.NumberTheory.BSD.C02
