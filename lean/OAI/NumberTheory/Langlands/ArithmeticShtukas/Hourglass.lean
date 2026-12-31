module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Caliper
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Rho

/-!
# Mixed-panel estimate

A deal is being read in a chamber where both rays are visible.
Choose plate grids at prices launched in directions Y and X
respectively; there is no need that these be nominally equal.
We use quotes calibrated there with charges **transported into
this chamber**. The contact volume calculation gives us mass on
individual points of this particular test only. This suffices
for bounding the intrinsic pairing by the leading coefficient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hourglass

open LatticeModifications Pair Filter

universe u

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {d : ℕ} (p : Plate d 0)
    (r : Leg → ℝ) (w : c.Panel → ℝ)
    (vol : ℝ) (X Y : c.Jump → ℝ)

/-- Heading from the two half-step widths. -/
def ray (i j : p.Point) : c.Jump → ℝ :=
  (p.notch j : ℝ) • X + (p.notch i : ℝ) • Y

def cost : ℝ :=
  ∑ᶠ i, ∑ᶠ j, c.lenRR r (ray p X Y (p.pin i) (p.pin j))

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
    {x y : Hall.{u} S} {M : Type} (D : Deal y x M) (Ω : M)

def Loaded (n : ℕ) (b : Caliper p y) (a : Caliper p x) : Prop :=
  ∀ i j, D.mass (b.tile i) (a.tile j) Ω =
    vol * c.ctRR r w ((n : ℝ) • ray p X Y i j) 1

variable {p r w vol X Y D Ω}
  [TensorMeasured S] [ValueAPI.{max u 1,max u 1}] [PlotAPI.{max u 1,max u 1,max u 1}]
  [GeneralizedBooleanAlgebra M] {bank : Bank S}
  {χ : x.cat → ℂ} {ψ : y.cat → ℂ} {m : ℕ}

lemma bound
    (he : Even (∑ i, c.dim (.inl i))) (hw : ∀ i, 0 < w i) (hd : c.totalDim = m+m)
    (h : D.Plays bank) {K L : ℝ}
    (runs : ∀ᶠ n : ℕ in atTop, ∃ b a, Loaded p r w vol X Y D Ω n b a ∧
      b.Quotes bank ψ (L / n^m) ∧ a.Quotes bank χ (K / n^m)) :
    ‖D.color bank Ω ψ χ‖ ≤ 16 * L * K * vol * c.kappa r w * cost p r X Y := by
  let := Fintype.ofFinite p.Pin
  let f (ij : p.Pin × p.Pin) : ℝ := p.notch (p.pin ij.2)
  let g (ij : p.Pin × p.Pin) : ℝ := p.notch (p.pin ij.1)
  simp only [cost,finsum_eq_sum_of_fintype]
  rw [← Fintype.sum_prod_type']
  apply c.ctRR_launch_sum r (x := X) (y := Y) f g he hw
  filter_upwards [runs] with n rn
  obtain ⟨_,_,bill,yq,xq⟩ := rn
  refine (Caliper.bound h yq xq Ω).trans (le_of_eq ?_)
  simp only [bill _,finsum_eq_sum_of_fintype,Fintype.sum_prod_type]
  simp only [f,g,ray, ← Finset.mul_sum, hd, pow_add]
  ring

/-- Proposed meter coefficient for unit normalization, with
uniform conversion factor P between wages and quotes. -/
def weight (vol : ℝ) (C : ℂ) (P : ℝ) : ℝ := 16 * P * P * vol / ‖C‖

omit [ValueAPI] [PlotAPI] in
lemma weight_pos {C : ℂ} {P : ℝ} (hv : 0 < vol) (hc : C ≠ 0) (hp : 0 < P) :
    0 < weight vol C P := by unfold weight; positivity

lemma reading
    (he : Even (∑ i, c.dim (.inl i))) (hw : ∀ i, 0 < w i) (hd : c.totalDim = m+m)
    (h : D.Plays bank) {P K L : ℝ}
    (runs : ∀ᶠ n : ℕ in atTop, ∃ b a, Loaded p r w vol X Y D Ω n b a ∧
      b.Quotes bank ψ (P * (L / n^m)) ∧ a.Quotes bank χ (P * (K / n^m)))
    {C V : ℂ} (hc : C ≠ 0) (hk : 0 < c.kappa r w)
    (eq : (c.kappa r w : ℂ) * C * V = D.color bank Ω ψ χ) :
    ‖V‖ ≤ weight vol C P * K * L * cost p r X Y := by
  simp_rw [← mul_div_assoc] at runs
  have b := bound he hw hd h runs
  rw [← eq,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk] at b
  apply le_of_mul_le_mul_left _ (mul_pos hk (norm_pos_iff.mpr hc))
  refine b.trans (le_of_eq ?_)
  unfold weight
  field_simp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hourglass
