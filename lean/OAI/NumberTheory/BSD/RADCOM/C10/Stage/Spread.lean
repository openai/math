module

public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Defs

/-!
# Normalized averaging algebra

Tools for linear equalities/inequalities that can be checked sample-by-sample.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open MeasureTheory

/-- Spread a scalar quantity over the samples. `Spread Ω r x f` records
that `f` is integrable and `x*r` equals its integral; here `r` should be
positive. Intended for homogeneous linear comparisons of stage ranks etc. -/
structure Spread (Ω : Samples) (r x : ℝ) (f : Ω → ℝ) : Prop where
  integrable : Integrable f Ω.μ
  eq : x * r = ∫ ω, f ω ∂Ω.μ

variable {Ω : Samples}

namespace Spread

variable {r x y : ℝ} {f g : Ω → ℝ}

theorem add (a : Spread Ω r x f) (b : Spread Ω r y g) :
    Spread Ω r (x+y) (fun ω => f ω + g ω) :=
  ⟨a.integrable.add b.integrable, by
    rw [add_mul, a.eq, b.eq, integral_add a.integrable b.integrable]⟩

theorem neg (a : Spread Ω r x f) :
    Spread Ω r (-x) (fun ω => -f ω) :=
  ⟨a.integrable.neg, by rw [neg_mul, a.eq, integral_neg]⟩

theorem sub (a : Spread Ω r x f) (b : Spread Ω r y g) :
    Spread Ω r (x-y) (fun ω => f ω - g ω) :=
  ⟨a.integrable.sub b.integrable, by
    rw [sub_mul, a.eq, b.eq, integral_sub a.integrable b.integrable]⟩

theorem const_mul (c : ℝ) (a : Spread Ω r x f) :
    Spread Ω r (c*x) (fun ω => c*f ω) :=
  ⟨a.integrable.const_mul _, by rw [mul_assoc, a.eq, integral_const_mul]⟩

theorem mul_const (a : Spread Ω r x f) (c : ℝ) :
    Spread Ω r (x*c) (fun ω => f ω*c) :=
  ⟨a.integrable.mul_const _, by rw [mul_right_comm, a.eq, integral_mul_const]⟩

theorem div_const (a : Spread Ω r x f) (c : ℝ) :
    Spread Ω r (x/c) (fun ω => f ω/c) := by
  simpa only [div_eq_mul_inv] using a.mul_const c⁻¹

theorem const (c : ℝ) : Spread Ω r c (fun _ => c*r) :=
  ⟨integrable_const _, by simp⟩

theorem const_one (c : ℝ) : Spread Ω 1 c (fun _ => c) := by
  simpa only [mul_one] using (const (Ω := Ω) (r := 1) c)

theorem zero : Spread Ω r 0 (fun _ => 0) := by
  simpa only [zero_mul] using (const (Ω := Ω) (r := r) 0)

theorem sum {ι : Type*} (s : Finset ι) {x : ι → ℝ} {f : ι → Ω → ℝ}
    (h : ∀ i ∈ s, Spread Ω r (x i) (f i)) :
    Spread Ω r (∑ i ∈ s, x i) (fun ω => ∑ i ∈ s, f i ω) := by
  have hi : ∀ i ∈ s, Integrable (f i) Ω.μ := fun i hi => (h i hi).integrable
  refine ⟨integrable_finsetSum s hi, ?_⟩
  rw [integral_finsetSum s hi, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => (h i hi).eq

theorem of_integral (h : Integrable f Ω.μ) :
    Spread Ω 1 (∫ ω, f ω ∂Ω.μ) f :=
  ⟨h, mul_one _⟩

theorem rescale (a : Spread Ω r x f) (h : 0 < r) (r' : ℝ) :
    Spread Ω r' x (fun ω => f ω / r * r') :=
  ⟨(a.integrable.div_const r).mul_const _, by
    rw [integral_mul_const, integral_div, ← a.eq, mul_div_cancel_right₀ _ h.ne']⟩

theorem normalized (a : Spread Ω r x f) (h : 0 < r) :
    Spread Ω 1 x (fun ω => f ω / r) := by
  simpa only [mul_one] using a.rescale h 1

theorem le (h : 0 < r) (a : Spread Ω r x f) (b : Spread Ω r y g)
    (e : ∀ ω, f ω ≤ g ω) : x ≤ y := by
  apply le_of_mul_le_mul_right _ h
  rw [a.eq, b.eq]
  exact integral_mono a.integrable b.integrable e

theorem abs_le (h : 0 < r) (a : Spread Ω r x f) (b : Spread Ω r y g)
    (e : ∀ ω, |f ω| ≤ g ω) : |x| ≤ y :=
  abs_le'.mpr ⟨a.le h b (fun ω => (abs_le'.mp (e ω)).1),
    a.neg.le h b (fun ω => (abs_le'.mp (e ω)).2)⟩

theorem congr (h : 0 < r) (a : Spread Ω r x f) (b : Spread Ω r y g)
    (e : ∀ ω, f ω = g ω) : x = y :=
  mul_right_cancel₀ h.ne' (by rw [a.eq, b.eq, funext e])

end Spread

namespace Stage

variable {s : Kit} {D C : Type} {a : D → C} (S : Stage s Ω a)

theorem spread_avg {f : Ω → ℝ} (hf : Integrable f Ω.μ) :
    Spread Ω S.r (S.avg f) f :=
  ⟨hf, div_mul_cancel₀ _ S.r_pos.ne'⟩

theorem spread_total :
    Spread Ω S.r S.total (fun _ => S.Y.rk) :=
  ⟨integrable_const _, by simp [Scale.total, S.r_pos.ne']⟩

end Stage
end OAI.NumberTheory.BSD.RADCOM.C10
