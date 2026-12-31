module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Tune.Listener
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Skein
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Accuracy

/-!
Skein signals: insensitivity to the blur in choral pulse evaluations.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Scale Filter

variable {C : ℕ → Type}

def Blurry (x y : RowSeq C ℝ) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, |x n i - y n i| ≤ blur n

namespace Blurry

lemma symm {x y : RowSeq C ℝ} (h : Blurry x y) : Blurry y x :=
  h.mono fun _ e i => (abs_sub_comm ..).trans_le (e i)

private lemma tiny (k : ℕ) : ∀ᶠ n in uf.f, blur n ≤ ((q n : ℝ)^k)⁻¹ := by
  have o : QP' (fun _ => 1) := by
    exact qp_std 1
  simpa using blur_space' o k

lemma qp {x : Aqp C} {y} (h : Blurry x.1 y) : y ∈ Aqp C := by
  apply rowQP_iff.mp
  apply ((rowQP_iff.mpr x.2).abs.add RowQP.one).of_abs_le
  filter_upwards [h.symm, tiny 0] with n e b
  intro i
  simpa using (abs_add_le (x.1 n i) (y n i - x.1 n i)).trans
    (add_le_add (le_refl _) ((e i).trans b))

lemma round {d : HZ} {z : Zrows C} {x y : Aqp C}
    (h : Blurry x.1 y.1) (r : Round d z x) : Round d z y := by
  refine ⟨r.den, fun a => ?_⟩
  rw [← sub_add_sub_cancel _ (a.eval x.1), mul_add]
  refine (r.error a).add (qp_one.of_abs_le ?_)
  unfold Q
  unfold Blurry at h
  ultra [a.large, a.eval_eq x.1, a.eval_eq y.1, tiny 1, h] with n hn hx hy b e
  rw [abs_mul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), hx hn, hy hn]
  rw [pow_one] at b
  exact (mul_le_mul_of_nonneg_left ((e _).trans b) (Nat.cast_nonneg _)).trans
    mul_inv_le_one

end Blurry

variable {Λ : Type} [Ring Λ] {V : Type} [AddCommGroup V] [Module Λ V]
    {ball : Ball Λ V} {σ : Zrows C →+ V}

lemma Blurry.spin_mul {Y : Type} [AddCommGroup Y] [Module Λ Y] (W : Window ball Y)
    (skein : Skein ball σ) {a b : Aqp C} (h : Blurry a.1 b.1) (x : Aqp C) :
    skein.spin W (a*x) = skein.spin W (b*x) :=
  let r := Round.floor_round a
  let s := Round.floor_round x
  (skein.rep W (r.mul s)).unique (skein.rep W ((h.round r).mul s)) (r.den.mul s.den)

namespace Tune

variable {I : ℕ → Type} {J L B : Type} [Ring B] {X : DC Λ}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable {l : LieQuotient K} {q : RowSeq I Nat.Primes}
    {c : J → HT I} {α : L → TimeGroup K → ℝ}

lemma hear_blur {t : Tune I J L B} {ρ : B →+* DC.End X}
    (idx : ∀ n, C n → I n)
    (wt : J → L → Aqp C)
    (samples : ∀ᶠ n in uf.f, ∀ i, ∃ z,
      Chimes l (q n (idx n i)) (fun j => reps (c j) n (idx n i)) z ∧
      ∀ j k, |cuffed (reps (c j) n (idx n i)) (α k) (z j) - (wt j k).1 n i| ≤ blur n)
    (W : Window ball X) (skein : Skein ball σ)
    (cash : ∀ a x, (ρ (t.cash a)).f (skein.spin W x) = skein.spin W (plug idx a * x))
    (key : ∀ j k x, (ρ (t.key j k)).f (skein.spin W x) = skein.spin W (wt j k * x))
    (x : Aqp C) : skein.spin W x ∈ listeners l q c α t ρ := by
  let raw j k n i (z : J → TimeGroup K) := cuffed (reps (c j) n (idx n i)) (α k) (z j)
  let ok n i z := Chimes l (q n (idx n i)) (fun j => reps (c j) n (idx n i)) z ∧
    ∀ j k, |raw j k n i z - (wt j k).1 n i| ≤ blur n
  let ζ n i := Classical.epsilon (ok n i)
  have o : ∀ᶠ n in uf.f, ∀ i, ok n i (ζ n i) :=
    samples.mono fun _ h i => Classical.epsilon_spec (h i)
  have close j k : Blurry (wt j k).1 (fun n i => raw j k n i (ζ n i)) :=
    .symm (o.mono fun _ h i => (h i).2 j k)
  let v (j k) : Aqp C := ⟨_, (close j k).qp⟩
  apply hear idx v _ _ _ cash
  · intro j k t
    rw [key]
    exact (close j k).spin_mul W skein t
  · exact o.mono fun _ h i => ⟨_, (h i).1, fun _ _ => rfl⟩
  · intro a b e
    have h : Blurry a.1 b.1 := e.mono fun n eq i => by
      rw [eq, sub_self, abs_zero]
      exact (blur_pos n).le
    simpa using h.spin_mul W skein 1

end Tune

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
