module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Collar.Collar


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
open CategoryTheory Log Collar

variable {R S : Type*} [Ring R] [Ring S] {L M H : Subring R}
variable {a b i j k : Shape}
local notation "u" => (1 : Shape)

/-- Evaluate a scalar-valued pairing with just one vector inserted on the left. -/
def tap (e : Matrix u (a * b : Shape) R) (y : Matrix a u R) : Matrix u b R :=
  cutCol (e * mkron y (1 : Matrix b b R))

lemma cross_bot : Cross (⊥ : Subring R) ⊤ ⊤ := ⟨bot_le, le_rfl, fun r hr v _ => by
  rw [Subring.mem_bot] at hr
  obtain ⟨z,rfl⟩ := hr
  exact Int.cast_commute z v⟩

lemma tap_mul (e : Matrix u (a * b : Shape) R) (y : Matrix a u R) (x : Matrix b i R) :
    tap e y * x = cutCol (e * mkron y x) := by
  change cutCol (cutCol (e * mkron y (1 : Matrix b b R)) * pad x) = _
  rw [cutCol_pad, Matrix.mul_assoc, cross_bot.mul _ _ (1 : Matrix u u R) _
    (fun _ _ => Subring.one_mem _) (fun _ _ => trivial), Matrix.mul_one, Matrix.one_mul]

lemma tap_eq
    (c : Cross L M H)
    (e : Matrix u (a * b : Shape) R)
    (f : Matrix a i R) (g : Matrix b j R)
    (mute : e * mkron f g = 0)
    (hg : ∀ i j, g i j ∈ M)
    (y y' : Matrix a u R) (z : Matrix i u R)
    (hz : ∀ i j, z i j ∈ L)
    (eq : y - y' = f * z) :
    tap e y * g = tap e y' * g := by
  have m : mkron (y - y') g = mkron y g - mkron y' g :=
    Matrix.ext fun _ _ => sub_mul ..
  rw [tap_mul, tap_mul]
  congr 1
  apply sub_eq_zero.mp
  rw [← Matrix.mul_sub, ← m, eq]
  nth_rw 1 [← Matrix.mul_one g]
  rw [← c.mul _ _ _ _ hz hg, ← Matrix.mul_assoc, mute, Matrix.zero_mul]

/-- Transposed operation; leave the output matrix intact. -/
def liftCol (d : Matrix (a * b : Shape) u R) (r : Matrix u a R) :
    Matrix b u R :=
  cutRow (mkron r (1 : Matrix b b R) * d)

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

lemma liftCol_read
    {K : Type*} [Field K] [Algebra K R]
    (d : Matrix (a * b : Shape) u R) (y : σ → Matrix a u R) (x : σ → Matrix b u R)
    (h : pad d = ∑ s, mkron (y s) (x s))
    (r : Matrix u a R) (w : σ → K)
    (hr : ∀ s, r * y s = w s • 1) :
    liftCol d r = ∑ s, w s • x s := by
  have hb (i j) : (1 : Matrix b b R) i j ∈ (⊥ : Subring R) := by
    rw [Matrix.one_apply]; split <;> simp
  ext l v
  change (mkron r (1 : Matrix b b R) * pad d) ((),l) ((),v) = _
  rw [h, Matrix.mul_sum, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [cross_bot.swap.mul _ _ _ _ (fun _ _ => trivial) hb, hr, Matrix.one_mul, mkron_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_mul_assoc]
  exact congrArg (w s • ·) (one_mul _)

lemma mute_of
    (c : Cross L M H)
    (e : Matrix u (a * b : Shape) R)
    (y : σ → Matrix a u R) (ry : σ → Matrix u i R)
    (x : τ → Matrix b u R) (rx : τ → Matrix u j R)
    (hy : ∀ s i j, ry s i j ∈ L)
    (hx : ∀ t i j, x t i j ∈ M)
    (m : ∀ s t, e * mkron (y s) (x t) = 0) :
    e * mkron (∑ s, y s * ry s) (∑ t, x t * rx t) = 0 := by
  have h :
      mkron (∑ s, y s * ry s) (∑ t, x t * rx t) =
      ∑ s, ∑ t, mkron (y s * ry s) (x t * rx t) := by
    ext
    simp only [mkron_apply, Matrix.sum_apply, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [h, Matrix.mul_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [Matrix.mul_sum]
  refine Finset.sum_eq_zero (fun t _ => ?_)
  rw [← c.mul _ _ _ _ (hy s) (hx t), ← Matrix.mul_assoc, m, Matrix.zero_mul]

lemma tap_map (f : R →+* S) (e : Matrix u (a * b : Shape) R) (y : Matrix a u R) :
    (tap e y).map f = tap (e.map f) (y.map f) := by
  rw [tap, tap, cutCol_map, Matrix.map_mul, map_mkron, Matrix.map_one] <;> simp

lemma liftCol_map (f : R →+* S) (d : Matrix (a * b : Shape) u R)
    (r : Matrix u a R) :
    (liftCol d r).map f = liftCol (d.map f) (r.map f) := by
  rw [liftCol, liftCol, cutRow_map, Matrix.map_mul, map_mkron, Matrix.map_one] <;> simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
