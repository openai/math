module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Glass.Tags
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Glass.Levels
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Zoom.Margin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileTools

/-!
# Spectra with coefficients

The Cup spectrum assembled on a Window. This file handles evaluation
and the transfer between profile, tag and margin inequalities for a
single spectrum.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Glass

open ArithmeticGeometry.Langlands

open NumberField Zoom Film DigitRing
open scoped ENNReal RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {N L X : Type} [Finite X]
    {holds : Book N → Set L → Prop} (S : Spectrum p holds)
    {O : Type} [CommRing O]
    {t : ℝ} {x : L → X} (a : Apt N) (b : Frame O)

local notation "W" => DigitRing p (S.A t)
local notation "C" => Cup W O
local notation "D" => S.cutData t a

section Margin

def cuts (t : ℝ) (a : Apt N) (b : Frame O) :
    CellCuts Plane (Cup (DigitRing p (S.A t)) O) :=
  Cup.cuts b (S.digitCuts t a)

lemma cuts_part (d) (z : C) (i) :
    Cup.part b i ((cuts S t a b).proj d z) =
      (D).digitCuts.proj d (Cup.part b i z) :=
  Cup.part_proj ..

variable [DigitLaws]

private lemma separate {z : W} (hz : ∀ k, depth k z = ∞) : z = 0 := by
  refine ghost_ext fun i => ?_
  rw [map_zero]
  refine eq_zero_of_grade fun r => ?_
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k,hk⟩ := exists_nat_gt (r / Real.log p)
  show Grade (theta ((phi ^ i) z)) r
  refine grade_theta k ((div_lt_iff₀ (Real.log_pos hp)).mp hk).le ?_
  have : 0 < ENNReal.ofReal ((p : ℝ)^i) :=
    ENNReal.ofReal_pos.mpr (zpow_pos (zero_lt_one.trans hp) _)
  rw [depth_phi_zpow,hz,ENNReal.mul_top this.ne']; exact le_top

lemma blank (d) (z : C) :
    (cuts S t a b).proj d z = 0 ↔
    ∀ q ∈ d, ∀ i k, (D).digitProfile k (Cup.part b i z) q = ∞ := by
  constructor
  · intro h q hq i k
    refine (D).digitProfile_top_of_proj_zero k ?_ hq
    rw [← cuts_part,h,map_zero]
  · intro h
    refine Cup.ext b fun i => ?_
    rw [cuts_part,map_zero]
    refine separate S fun k => top_unique <| (D).le_depth_proj_of_forall fun q hq => ?_
    rw [h q hq]

lemma margin (v r) (z : C) :
    Margin (cuts S t a b) v r z ↔
    ∀ q, r < ⟪v,q⟫ → ∀ i k, (D).digitProfile k (Cup.part b i z) q = ∞ := by
  simp only [Margin,inside,blank,mem_high]
  constructor
  · intro h q hq
    obtain ⟨e,he,he'⟩ := Bar.between hq
    exact h e he q he'
  · exact fun h _ he q hq => h q (he.trans hq)

lemma tight : Tight (cuts S t a b) :=
  fun _ _ _ h _ _ hd => (blank ..).mpr fun q hq => (margin ..).mp h q (hd q hq)

end Margin


section Paint

/-- Evaluating an O-valued signal in the spectrum. -/
def paint (t) (x : L → X) (y : X → O) : Cup (DigitRing p (S.A t)) O :=
  ∑ᶠ i, sap O (S.weigh t x i) * oil _ (y i)

lemma paint_part (y) (i) :
    Cup.part b i (paint S t x y) = S.evalDigit t x (fun j => b.coord (y j) i) := by
  let := Fintype.ofFinite X
  simp only [paint,S.evalDigit_apply,finsum_eq_sum_of_fintype,map_sum,Cup.part_pair,
    Int.cast_smul_eq_zsmul]

lemma paint_cut (d) (y : X → O) :
    (cuts S t a b).proj d (paint S t x y) =
      ∑ᶠ i, sap O ((S.digitCuts t a).proj d (S.weigh t x i)) * oil _ (y i) := by
  let := Fintype.ofFinite X
  simp only [paint,finsum_eq_sum_of_fintype,map_sum]
  exact Finset.sum_congr rfl fun _ _ => Cup.push_pair ..

variable [ProfileAPI]

lemma paint_const (hx : Bits holds (0,t) x) (k : O) :
    paint S t x (fun _ => k) = oil W k := by
  let := Fintype.ofFinite X
  have h : ∑ i, S.weigh t x i = 1 := by
    simpa [S.evalDigit_apply,finsum_eq_sum_of_fintype] using S.evalDigit_const hx 1
  rw [paint,finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← map_sum, h,map_one,one_mul]


lemma paint_mul (hx : Bits holds (0,t) x) (y z : X → O) :
    paint S t x (y*z) = paint S t x y * paint S t x z := by
  classical
  let := Fintype.ofFinite X
  have orth (i j : X) :
      S.weigh t x i * S.weigh t x j = if i = j then S.weigh t x i else 0 := by
    let e (i : X) : X → AinfC p := ({i} : Set X).indicator 1
    have eq (i) : S.evalDigit t x (e i) = S.weigh t x i := S.evalDigit_indicator hx _
    rw [← eq i, ← eq j, ← S.evalDigit_mul hx]
    split
    · subst j
      congr 1; ext k; by_cases h : k = i <;> simp [e,h]
    · rename_i h
      rw [← map_zero (S.evalDigit t x)]
      congr 1; ext k
      by_cases he : k = i <;> simp [e,he,h]
  simp_rw [paint,finsum_eq_sum_of_fintype,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.mul_apply,map_mul,mul_mul_mul_comm (sap O _), ← map_mul (sap O),orth,ite_eq_left rfl]
  · intro j _ h
    rw [mul_mul_mul_comm, ← map_mul,orth,ite_eq_right (Ne.symm h),map_zero,zero_mul]


def brush (hx : Bits holds (0,t) x) : (X → O) →+* C where
  toFun := paint S t x
  map_one' := (paint_const S hx 1).trans (map_one _)
  map_mul' := paint_mul S hx
  map_zero' := (paint_const S hx 0).trans (map_zero _)
  map_add' y z := by
    let := Fintype.ofFinite X
    simp [paint,finsum_eq_sum_of_fintype,mul_add,Finset.sum_add_distrib]

lemma paint_margin (v r) (y : X → O) [DigitLaws] :
    Margin (cuts S t a b) v r (paint S t x y) ↔
    ∀ q, r < ⟪v,q⟫ → ∀ i k,
      S.profile a t x (Reading.digit k (fun j => (b.coord (y j) i : AinfC p))) q = ∞ := by
  simp only [margin,paint_part,S.profile_digit]

end Paint

section Tags
variable [ProfileAPI] {K : Type} [Field K] [NumberField K]

lemma paint_tag (b : Frame (𝓞 K)) (d) (σ : K →+* Cp p) (m) (y : X → 𝓞 K) :
    (cuts S t a b).proj d (paint S t x y) ∈ varnish σ m ↔
    ∀ q ∈ d, S.profile a t x (Reading.branch σ m (fun i => algebraMap _ _ (y i))) q = ∞ := by
  let := Fintype.ofFinite X
  let k : X → AinfOrder p K := fun i => algebraMap _ _ (y i)
  rw [paint_cut,finsum_eq_sum_of_fintype,varnish.mem]
  simp only [sum_mem]
  have e (r : ℚ) := S.branch_cell σ m k a t x d r
  simp only [finsum_eq_sum_of_fintype] at e
  constructor
  · intro h q hq
    exact top_unique (depth_order p fun r _ => (e r).mp (h r) q hq)
  · intro h r
    refine (e r).mpr fun q hq => ?_
    exact le_top.trans_eq (h q hq).symm

end Tags


lemma scalar (d) (k) (z : C) :
    (cuts S t a b).proj d (oil W k * z) = oil W k * (cuts S t a b).proj d z :=
  Cup.push_oil_mul ..

variable [DigitLaws]

lemma shared (a') (v : Plane)
    (hp : a.site v = (a' : Apt N).site v) (hn : a.site (-v) = a'.site (-v))
    (r : Bar) :
    (cuts S t a b).proj (low v r) = (cuts S t a' b).proj (low v r) := by
  refine AddMonoidHom.ext fun z => Cup.ext b fun i => ?_
  rw [cuts_part,cuts_part]
  exact S.digitProj_half_eq r.ne hp hn _

lemma level.cuts_preserve (d) {u : O} {n} {z : C} (hz : z ∈ level u n) :
    (cuts S t a b).proj d z ∈ level u n :=
  level.push b ((D).digitProjLinear d) hz

lemma varnish.cuts_preserve {K : Type} [Field K]
    (b : Frame (𝓞 K)) (d) {σ : K →+* Cp p} {m} {z : Cup W (𝓞 K)}
    (hz : z ∈ varnish σ m) :
    (cuts S t a b).proj d z ∈ varnish σ m :=
  varnish.push ((D).digitProjLinear d) hz

end Glass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
