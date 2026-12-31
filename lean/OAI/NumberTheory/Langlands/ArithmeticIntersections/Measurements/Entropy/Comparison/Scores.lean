module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Photo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Growth

/-!
# Aggregate physical scores and MGF slopes

We test the measured short-seam price at inflated scores (dividing by
`θ`). This amplifies the small score response above all the geometry
errors. The short-seam MGF increment after extrapolating back then
asymptotes to the *uniform* mean score. No description of local
subgradients is needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)

lemma tendsto_finsum_real {ι : Type} [Finite ι] {f : ι → ℕ → ℝ} {x : ι → ℝ} {l : Filter ℕ}
    (h : ∀ i, Tendsto (f i) l (𝓝 (x i))) :
    Tendsto (fun s => ∑ᶠ i, f i s) l (𝓝 (∑ᶠ i, x i)) := by
  let := Fintype.ofFinite ι
  simp only [finsum_eq_sum_of_fintype]
  exact tendsto_finsetSum _ fun i _ => h i

lemma mgf_prod {ι : Type} [Finite ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (h : ℝ) (f : ∀ i, X i → ℝ) :
    mgf h (fun (w : ∀ i, X i) => ∑ᶠ i, f i (w i)) = ∑ᶠ i, mgf h (f i) := by
  classical
  let := Fintype.ofFinite ι
  let := fun i => Fintype.ofFinite (X i)
  simp only [mgf, finsum_eq_sum_of_fintype, Finset.sum_div, Real.exp_sum]
  rw [← Fintype.prod_sum (fun i x => exp (f i x / h)), Real.log_prod, Finset.mul_sum]
  exact fun _ _ => by positivity

def logPrice {X : Type} (f : X → ℝ) (t : ℝ) := log (∑ᶠ x, exp (t * f x))

lemma logPrice_deriv {X : Type} [Finite X] [Nonempty X] (f : X → ℝ) :
    HasDerivAt (logPrice f) (favg f) 0 := by
  let := Fintype.ofFinite X
  have h : HasDerivAt (fun t => ∑ x, exp (t * f x)) (∑ x, f x) 0 := by
    refine .fun_sum fun x _ => ?_
    simpa using ((hasDerivAt_id' 0).mul_const (f x)).exp
  unfold logPrice
  simp only [finsum_eq_sum_of_fintype, favg_eq]
  simpa using h.log (by positivity)

namespace Show

variable (g : Show)

/-- Inverse amplification. -/
def θ (s : ℕ) := steep s / (g.h s * scale s)

lemma θ_pos (s) : 0 < g.θ s :=
  div_pos (steep_pos _) (mul_pos (g.h_pos _) (scale_pos _))

lemma θ_scaled : Tendsto (fun s => g.θ s * scale s) atTop (𝓝 0) := by
  have hs : Tendsto (fun s => (steep s)^2) atTop atTop := reach_top
  have ht := hs.const_mul_atTop (mul_pos g.κ_pos g.Jpos)
  refine (tendsto_inv_atTop_zero.comp ht).congr fun s => ?_
  rw [Function.comp_apply, θ, h, H, scale]
  have := g.κ_pos
  have := g.Jpos
  have := steep_pos s
  field_simp

lemma θ_zero : Tendsto g.θ atTop (𝓝 0) :=
  (g.θ_scaled.div_atTop scale_top).congr fun s =>
    mul_div_cancel_right₀ _ (scale_pos s).ne'

end Show

variable (g : Show)

/-- Extrapolated price increment. -/
def tip (s : ℕ) {X : Type} (f : X → ℝ) :=
  g.θ s * (mgf (g.h s) (fun x => f x / g.θ s) - mgf (g.h s) (0 : X → ℝ))

lemma tip_zero (s) (X : Type) : tip g s (0 : X → ℝ) = 0 := by
  simp [tip, Pi.zero_def]

lemma tip_limit {X : Type} [Finite X] [Nonempty X] (f : X → ℝ) :
    Tendsto (fun s => tip g s (fun x => f x / scale s) * scale s)
      atTop (𝓝 (favg f)) := by
  have ht : Tendsto (fun s => (steep s)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atTop_zero.comp steep_top, .of_forall fun s => inv_ne_zero (steep_pos s).ne'⟩
  apply ((logPrice_deriv f).tendsto_slope.comp ht).congr
  intro s
  have := scale_pos s
  have := g.h_pos s
  have := steep_pos s
  simp only [Function.comp_apply, tip, mgf, slope_def_field, logPrice, Show.θ, zero_mul,
    Pi.zero_apply, zero_div, sub_zero]
  field_simp

lemma tip_prod {ι : Type} [Finite ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (s) (f : ∀ i, X i → ℝ) :
    tip g s (fun (w : ∀ i, X i) => ∑ᶠ i, f i (w i)) = ∑ᶠ i, tip g s (f i) := by
  have hz := mgf_prod (g.h s) (X := X) (fun _ _ => 0)
  simp only [finsum_zero] at hz
  unfold tip
  rw [show (0 : ((i : ι) → X i) → ℝ) = (fun _ => 0) from rfl, hz]
  let := Fintype.ofFinite ι
  have h := mgf_prod (g.h s) (fun i x => f i x / g.θ s)
  simp only [finsum_eq_sum_of_fintype, Finset.sum_div] at h ⊢
  rw [h, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rfl

variable (x : Story) (s : ℕ)

def slotFee : x.Slot s → ℝ
  | .inl i => Photo.fee (x.phys i.1) g / scale s
  | .inr _ => 0

def slotScore : ∀ i : x.Slot s, x.lab i → ℝ
  | .inl i => fun y => Photo.due (x.phys i.1) g y / scale s
  | .inr _ => 0

def fee : ℝ := ∑ᶠ i, slotFee g x s i

/-- Normalized levy on the bottom word. -/
def score (w : x.Word s) : ℝ := ∑ᶠ i, slotScore g x s i (w i)

def premium := fee g x s + g.R * tip g s (score g x s)

lemma premium_sum :
    premium g x s =
      ∑ᶠ i : x.P, Nat.card ((x.phys i).copies.index s) *
        (Photo.fee (x.phys i) g / scale s +
          g.R * tip g s (fun y => Photo.due (x.phys i) g y / scale s)) := by
  let := Fintype.ofFinite (x.Slot s)
  unfold premium fee score
  rw [tip_prod, mul_finsum,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib,
    ← finsum_eq_sum_of_fintype]
  have he : (fun i => slotFee g x s i + g.R * tip g s (slotScore g x s i)) =
      bySlot (fun i => Photo.fee (x.phys i) g / scale s +
        g.R * tip g s (fun y => Photo.due (x.phys i) g y / scale s))
      (fun _ _ => 0) (fun _ => 0) := by
    funext i
    rcases i with _|(_|_)
    · rfl
    all_goals simp [slotFee, slotScore, bySlot, tip_zero]
  rw [he, sum_bySlot]
  simp

lemma premium_limit {S : Story.Schedule} {l : Filter ℕ} (hl : l ≤ atTop)
    (h : x.Valid S g.E l g.e) :
    Tendsto (fun s => premium g x s / scale s) l
      (𝓝 (g.K / g.J * ∑ᶠ i, (x.phys i).bill)) := by
  rw [mul_finsum]
  simp_rw [premium_sum, div_eq_mul_inv, finsum_mul, ← div_eq_mul_inv]
  refine tendsto_finsum_real fun i => ?_
  have ht := (h.phys i).rate.mul ((tendsto_const_nhds (x := Photo.fee (x.phys i) g)).add
    (((tip_limit g (Photo.due (x.phys i) g)).mono_left hl).const_mul g.R))
  have he : g.K / g.J * (x.phys i).bill =
      2 * ((x.phys i).w * (Photo.fee (x.phys i) g +
        g.R * favg (Photo.due (x.phys i) g))) := by
    rw [Story.Phys.bill, Photo.fee, Job.width, sub_add_cancel]
    dsimp [physJob]
    ring
  rw [he]
  apply (ht.const_mul 2).congr
  intro s
  have := scale_pos s
  field_simp

end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
