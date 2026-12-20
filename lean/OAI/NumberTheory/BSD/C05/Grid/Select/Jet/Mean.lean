module

public import OAI.NumberTheory.BSD.C05.Grid.Select.Shift.ExactLaw
import OAI.NumberTheory.BSD.C04.Herm.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Topology
open scoped Matrix
namespace OAI.NumberTheory.BSD.C05.Select

namespace Jet

abbrev Pair := Sh (Fin 2)

def base : Pair
  | false => ⟨!![1/4, 3/8; 3/8, 3/4], by
      ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  | true => ⟨!![3/4, 3/8; 3/8, 1/4], by
      ext i j; fin_cases i <;> fin_cases j <;> simp⟩

def I : Bool → Fin 2
  | false => 0
  | true => 1

/-- First summands in the charge: `cross false` is ac; `cross true` is bh. -/
def cross (k : Bool) (X : Pair) : ℝ :=
  X false (I k) (I k) * X true (I (!k)) (I (!k))

def D (b : Bool) (X : Pair) : ℝ := X b (I b) (I b) - (X b).det

def charge (X : Pair) : ℝ := cross false X + cross true X - D false X * D true X

/-- Constant coefficient of either D. -/
def d₀ : ℝ := 13/64

/-- Linear coefficient of D. -/
def L (b : Bool) (z : Pair) : ℝ :=
  z b (I b) (I b) / 4 - z b (I (!b)) (I (!b)) / 4 + 3/4 * z b 0 1

def jet (z : Pair) : ℝ :=
  cross false (base + z) + cross true (base + z)
  - d₀ * (D false (base + z) + D true (base + z) - d₀)
  - L false z * L true z

lemma D_expand (b : Bool) (z : Pair) :
    D b (base + z) = d₀ + L b z - (z b).det := by
  rw [D, Pi.add_apply, Herm.add_apply, Herm.det_eq, Matrix.det_fin_two,
    Herm.det_eq, Matrix.det_fin_two]
  simp only [Herm.add_apply, (z b).symm 1 0]
  cases b <;> simp [L,I,base,d₀] <;> ring

lemma continuous_cross (b) : Continuous (cross b) := by
  unfold cross
  fun_prop

lemma continuous_D (b) : Continuous (D b) := by
  unfold D
  fun_prop

lemma L_smul (t : ℝ) (b : Bool) (z : Pair) : L b (t • z) = t * L b z := by
  simp only [L, Pi.smul_apply, Herm.smul_apply, smul_eq_mul]
  ring

section
variable {x y X Y : ℝ}

private lemma bmul (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x*y| ≤ X*Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private lemma badd (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x+y| ≤ X+Y :=
  (abs_add_le ..).trans (add_le_add hx hy)

private lemma bsub (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x-y| ≤ X+Y :=
  (abs_sub ..).trans (add_le_add hx hy)

end

lemma coord_le (z : Pair) (b i j) : |z b i j| ≤ ‖z‖ :=
  ((z b).norm_apply_le ..).trans (norm_le_pi_norm z b)

lemma abs_cross (b : Bool) (z : Pair) : |cross b (base + z)| ≤ (1 + ‖z‖)^2 := by
  have h (b : Bool) (i : Fin 2) : |(base + z) b i i| ≤ 1 + ‖z‖ := by
    rw [Pi.add_apply, Herm.add_apply]
    refine badd ?_ (coord_le ..)
    cases b <;> fin_cases i <;> norm_num [base]
  rw [cross, sq]
  exact bmul (h _ _) (h _ _)

lemma abs_L (b : Bool) (z : Pair) : |L b z| ≤ 2*‖z‖ := by
  unfold L
  apply abs_le.mpr
  have h := abs_le.mp (coord_le z b (I b) (I b))
  have h' := abs_le.mp (coord_le z b (I (!b)) (I (!b)))
  have h'' := abs_le.mp (coord_le z b 0 1)
  constructor <;> linarith

lemma abs_det (b : Bool) (z : Pair) : |(z b).det| ≤ 2*‖z‖^2 := by
  rw [Herm.det_eq, Matrix.det_fin_two, two_mul, sq]
  exact bsub (bmul (coord_le ..) (coord_le ..)) (bmul (coord_le ..) (coord_le ..))

private lemma abs_d₀ : |d₀| ≤ 1 := by norm_num [d₀]

lemma abs_D (b : Bool) (z : Pair) : |D b (base + z)| ≤ 2*(1 + ‖z‖)^2 := by
  rw [D_expand]
  refine (bsub (badd abs_d₀ (abs_L ..)) (abs_det ..)).trans ?_
  linarith [norm_nonneg z]

lemma abs_jet (z : Pair) : |jet z| ≤ 11*(1 + ‖z‖)^2 := by
  refine (bsub (bsub (badd (abs_cross ..) (abs_cross ..))
    (bmul abs_d₀ (bsub (badd (abs_D ..) (abs_D ..)) abs_d₀)))
    (bmul (abs_L ..) (abs_L ..))).trans ?_
  linarith [norm_nonneg z, sq_nonneg ‖z‖]

lemma abs_charge_sub_jet (z : Pair) (h : ‖z‖ ≤ 1) :
    |charge (base + z) - jet z| ≤ 12*‖z‖^3 := by
  have he : charge (base + z) - jet z =
      L false z * (z true).det + L true z * (z false).det - (z false).det * (z true).det := by
    rw [charge, jet, D_expand, D_expand]
    ring
  rw [he]
  refine (bsub (badd (bmul (abs_L ..) (abs_det ..)) (bmul (abs_L ..) (abs_det ..)))
    (bmul (abs_det ..) (abs_det ..))).trans ?_
  linarith [mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg z) 3)]

end Jet
end OAI.NumberTheory.BSD.C05.Select

namespace OAI.NumberTheory.BSD.C05.Select

namespace Jet

variable {P : Bool → OpenProb} {g : ∀ b, (P b).Ω → Pair} {β C : ℝ}
variable (h : ExactLaw P g β C) {t : ℝ} (ht : |t| ≤ 1)

include h ht in
private lemma integrable (f : Pair → ℝ) (hf : Continuous f)
    (A : ℝ) (ha : 0 ≤ A) (hf' : ∀ z, |f (base + z)| ≤ A * (1 + ‖z‖)^2) (b) :
    Integrable (fun w => f (base + t • g b w)) (P b).μ := by
  have hc : Continuous (fun w => f (base + t • g b w)) := by
    have := h.continuous b
    fun_prop
  refine (h.allPow b).integrable (B := A) (k := 2) hc.aestronglyMeasurable
    (fun w => (hf' _).trans ?_)
  rw [norm_smul]
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg _) ht

include h ht in
private lemma cross_price (k : Bool) :
    Disc P g (fun x => cross k (base + t • x)) 0 where
  integrable := integrable h ht _ (continuous_cross _) 1 zero_le_one
    (fun z => by rw [one_mul]; exact abs_cross k z)
  eq := by
    let i : Bool → Fin 2 := fun b => if b then I (!k) else I k
    let S : Bool → Set (Fin 2 → ℝ) := fun b => {Pi.single (i b) 1}
    have hc : Continuous (fun x => cross k (base + t • x)) :=
      (continuous_cross k).comp (by fun_prop)
    refine sub_eq_zero.mpr (h.ortho S ?_ hc ?_)
    · simp only [S, Set.mem_singleton_iff, forall_eq]
      cases k <;> simp [i, I]
    · intro x y he
      have hz (b) : (base + t • x) b (i b) (i b) = (base + t • y) b (i b) (i b) := by
        have hx := he b _ (Set.mem_singleton _)
        rw [Herm.quad_single, Herm.quad_single] at hx
        simp only [Pi.add_apply, Pi.smul_apply, Herm.add_apply, Herm.smul_apply, hx]
      exact congrArg₂ (· * ·) (hz false) (hz true)

include h ht in
private lemma D_price (b : Bool) :
    Disc P g (fun x => D b (base + t • x)) 0 where
  integrable := integrable h ht _ (continuous_D b) 2 (by norm_num) (abs_D b)
  eq := by
    have hc : Continuous (fun x => D b (base + t • x)) :=
      (continuous_D b).comp (by fun_prop)
    refine sub_eq_zero.mpr (h.color b hc ?_)
    intro x y he
    simp only [D, Pi.add_apply, Pi.smul_apply, he]

private def v : Bool → Fin 2 → ℝ
  | false => ![2,3]
  | true => ![3,2]

private def w : Bool → Fin 2 → ℝ
  | false => ![0,1]
  | true => ![1,0]

private lemma L_quad (b : Bool) (x : Pair) :
    L b x = ((x b).quad (v b) - 13 * (x b).quad (w b)) / 16 := by
  rw [L, Herm.quad_eq, Herm.quad_eq]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, (x b).symm 1 0]
  cases b <;> simp [I,v,w] <;> ring

include h in
private lemma L_price :
    Disc P g (fun x => L false (t • x) * L true (t • x)) (5/32 * β * t^2) := by
  have vv := h.mixed (v false) (v true)
  have vw := h.mixed (v false) (w true)
  have wv := h.mixed (w false) (v true)
  have ww := h.mixed (w false) (w true)
  have comb := ((vv.sub ((vw.add wv).mul 13)).add (ww.mul 169)).mul (t^2 / 16^2)
  refine comb.congr (fun x => ?_) ?_
  · rw [L_smul, L_smul, L_quad, L_quad]
    ring
  · simp [v,w,dotProduct,Fin.sum_univ_two]
    ring

include h ht in
theorem jet_price :
    Disc P g (fun x => jet (t • x)) (-(5/32 * β * t^2)) := by
  have hc := (cross_price h ht false).add (cross_price h ht true)
  have hd := (D_price h ht false).add (D_price h ht true)
  exact ((hc.sub ((hd.sub (.const d₀)).mul d₀)).sub (L_price h)).congr
    (fun _ => rfl) (by ring)

end Jet
end OAI.NumberTheory.BSD.C05.Select
