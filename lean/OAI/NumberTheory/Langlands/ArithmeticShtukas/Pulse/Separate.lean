module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Twist
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
import OAI.NumberTheory.Langlands.WittVector.Unit
import OAI.NumberTheory.Langlands.Digit.Shift
import OAI.NumberTheory.Langlands.Fr.Span

/-!
# Separation of disjoint sheets

No common turns implies the sum of digit lattices has bounded colength,
even as the individual colengths grow linearly. First the corresponding
sum of product ideals contains a sufficiently deep bracket, by multiplying
Bézout relations. Here distinct factors already differ by an exact bracket
times a unit. Then transfer via columns. We also include compatibility
with `Digit`'s bracket and Frobenius conventions.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open ArithmeticGeometry.Langlands

open LatticeModifications Period Digit Fr Sheet Filter

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "P" => logP p

public lemma beta_eq (n : ℤ) : beta p n = p - boxBracket p ((p : ℚ) ^ n) := by
  have : boxTilt p ((p : ℚ) ^ n) = bead p n := Subtype.ext (boxTilt_val p (by positivity))
  rw [beta, boxBracket_eq, this]

public lemma phi_beta (m n : ℤ) : boxPhi p m (beta p n) = beta p (m+n) := by
  have : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [beta_eq, map_sub, map_natCast, boxPhi_boxBracket, ← zpow_add₀ this, beta_eq]

private def Separates (x y : A) :=
  ∃ q : ℚ, 0 ≤ q ∧ ∃ a b : A, x*a + y*b = boxBracket p q

namespace Separates

variable {x y z : AinfC p}

lemma one : Separates 1 x := ⟨0, le_rfl, 1, 0, by simp⟩

lemma symm (h : Separates x y) : Separates y x := by
  obtain ⟨q,hq,a,b,e⟩ := h
  exact ⟨q,hq,b,a,(add_comm ..).trans e⟩

lemma mul (h : Separates x z) (k : Separates y z) : Separates (x*y) z := by
  obtain ⟨q,hq,a,b,e⟩ := h
  obtain ⟨r,hr,c,d,f⟩ := k
  refine ⟨q+r,add_nonneg hq hr,a*c,x*a*d+b*(y*c+z*d), ?_⟩
  rw [boxBracket_add p hq hr, ← e, ← f]
  ring

lemma deep (h : Separates x y) :
    ∀ᶠ q in atTop, ∃ a b : A, x*a + y*b = boxBracket p q := by
  obtain ⟨r,_,a,b,e⟩ := h
  filter_upwards [eventually_ge_atTop r] with q hq
  obtain ⟨z,g⟩ := boxBracket_dvd p hq
  exact ⟨a*z,b*z, by rw [g, ← e, add_mul, mul_assoc, mul_assoc]⟩

lemma pow (h : Separates x y) (n : ℕ) : Separates (x ^ n) y := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma prod {s : Finset ℤ} {f : ℤ → A} (h : ∀ j ∈ s, Separates (f j) x) :
    Separates (∏ j ∈ s, f j) x :=
  Finset.prod_induction f (fun y => Separates y x) (fun _ _ => mul) one h

lemma unit {q : ℚ} (hq : 0 < q) : IsUnit (1 - boxBracket p q) := by
  have ht : unitBall.residue _ (boxTilt p q) = 0 := by
    rw [unitBall.residue_eq_zero]
    change ‖(boxTilt p q).val‖ < _
    rw [boxTilt_val p hq.le, Tilt.norm_scale, ← pRad_zero p]
    exact pRad_strictAnti p (by exact_mod_cast hq)
  rw [boxBracket_eq, WittVector.isUnit_iff_coeff_zero]
  change IsUnit (WittVector.constantCoeff (1 - WittVector.teichmuller p (boxTilt p q)))
  rw [map_sub, map_one]
  have e : WittVector.constantCoeff (WittVector.teichmuller p (boxTilt p q)) = boxTilt p q :=
    WittVector.teichmuller_coeff_zero p (boxTilt p q)
  rw [e, unitBall.isUnit_iff]
  refine (unitBall.norm_le_one _).eq_or_lt.resolve_right ?_
  rw [← unitBall.residue_eq_zero, map_sub, ht, map_one, sub_zero]
  exact one_ne_zero

lemma beta_lt {n m : ℤ} (le : n < m) : Separates (beta p n) (beta p m) := by
  rw [beta_eq, beta_eq]
  let r := (p : ℚ) ^ n
  let s := (p : ℚ) ^ m
  have hr : 0 ≤ r := by unfold r; positivity
  have h : 0 < s - r := sub_pos.mpr
    (zpow_right_strictMono₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) le)
  have e : boxBracket p s = boxBracket p r * boxBracket p (s-r) := by
    rw [← boxBracket_add p hr h.le, add_sub_cancel]
  obtain ⟨a, ha⟩ := (unit (p := p) h).exists_right_inv
  refine ⟨r,hr,-a,a,?_⟩
  rw [e]
  linear_combination boxBracket p r * ha

end Separates

variable {ι κ κ' : Type} [Fintype κ] [Fintype κ']
  (θ : Equiv.Perm ι) (S : Sheet ι κ) (Z : Sheet ι κ')

private lemma sep (h : ∀ r i, S.count r i = 0 ∨ Z.count r i = 0) (u : ℝ) (i : ι) :
    Separates (S.fold P θ (beta p) u i) (Z.fold P θ (beta p) u i) := by
  rw [S.fold_eq θ _ (logP_pos p) (Finset.Subset.refl _),
    Z.fold_eq θ _ (logP_pos p) (Finset.Subset.refl _)]
  refine .prod fun n _ => .symm (.prod fun m _ => ?_)
  rcases lt_trichotomy m n with hlt|rfl|hgt
  · exact .pow (.symm (.pow (Separates.beta_lt hlt).symm _)) _
  · unfold turn
    rcases h (u + m * P) ((θ ^ m)⁻¹ i) with h'|h'
    · rw [h', pow_zero]; exact .symm .one
    · rw [h', pow_zero]; exact .one
  · exact .pow (.symm (.pow (Separates.beta_lt hgt) _)) _

variable [Fintype ι]

private lemma deep_uniform (h : ∀ r i, S.count r i = 0 ∨ Z.count r i = 0) :
    ∀ᶠ q in atTop, ∀ u ∈ slit p, ∀ i, ∃ a b : A,
      S.fold P θ (beta p) u i * a + Z.fold P θ (beta p) u i * b = boxBracket p q := by
  let f (u : ℝ) := (S.fold P θ (beta p) u, Z.fold P θ (beta p) u)
  have hf : StepOn f (slit p) :=
    ((S.step_fold θ (beta p) (logP_pos p) _ _).pair
      (Z.step_fold θ (beta p) (logP_pos p) _ _)).mono Set.Ioc_subset_Icc_self
  have e : ∀ᶠ q in atTop, ∀ z ∈ f '' slit p, ∀ i,
      ∃ a b : A, z.1 i * a + z.2 i * b = boxBracket p q := by
    refine (eventually_all_finite hf.finite_image).mpr ?_
    rintro _ ⟨u,_,rfl⟩
    exact eventually_all.mpr fun i => (sep (p := p) θ S Z h u i).deep
  exact e.mono fun _ k u hu => k (f u) ⟨u,hu,rfl⟩

omit [Fintype ι] in
public lemma Sheet.val_fold (u : ℝ) (i : ι) :
    (S.fold P θ (betaU p) u i).val =
      algebraMap A R (S.fold P θ (beta p) u i) :=
  (S.fold_map θ _ (logP_pos p) (Units.coeHom R) u i).trans
    (S.fold_map θ (beta p) (logP_pos p) (algebraMap A R).toMonoidHom u i).symm

variable [DecidableEq ι] {U : Fr p ι} {g : GL ι ℚ_[p]}

open Matrix

public lemma FrSplit.charts (s : FrSplit U g) :
    ∃ W : Fr p ι, (∀ d, Fr.span d (rat g) = Fr.span d W) ∧
      ∀ a d, Fr.span d (Pulse.twist U g a) = Fr.span d (W * gdiag a) := by
  obtain ⟨c,h⟩ := s
  let W := U⁻¹ * gdiag c
  have e (a) (d) : Fr.span d (Pulse.twist U g a) = Fr.span d (W * gdiag a) := by
    unfold W
    rw [mul_assoc, ← map_mul, mul_comm c, map_mul, ← mul_assoc]
    exact le_antisymm ((h d).1.left _).span ((h d).2.left _).span
  exact ⟨W, fun d => by simpa only [twist_one, map_one, mul_one] using e 1 d, e⟩

private lemma cols_mul_diag (W : Fr p ι) {a : ι → Rˣ} {b : ι → A}
    (h : ∀ i, (a i).val = algebraMap A R (b i)) (z : ι → A) :
    cols (W * gdiag a).val z = cols W.val (b * z) := by
  rw [cols_apply, cols_apply, Units.val_mul, ← mulVec_mulVec, val_gdiag]
  congr 1
  funext i
  rw [mulVec_diagonal, Function.comp_apply, Function.comp_apply, Pi.mul_apply, h, map_mul]

private lemma bezout_vec (W : Fr p ι) (d : ℝ) (a a' : ι → Rˣ) {b b' : ι → A}
    (h : ∀ i, (a i).val = algebraMap A R (b i))
    (h' : ∀ i, (a' i).val = algebraMap A R (b' i)) (c : A)
    (e : ∀ i, ∃ u v, b i * u + b' i * v = c) {x} (hx : x ∈ Fr.span d W) :
    c • x ∈ Fr.span d (W * gdiag a) ⊔ Fr.span d (W * gdiag a') := by
  obtain ⟨_,⟨z,rfl⟩,_,hxx,rfl⟩ := Submodule.mem_sup.mp hx
  rw [smul_add, ← map_smul]
  refine add_mem ?_ (Submodule.mem_sup_left (deep_le_span (Submodule.smul_mem _ _ hxx)))
  choose u v e using e
  have e' : c • z = b * (u * z) + b' * (v * z) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply, ← e i]
    rw [add_mul, mul_assoc, mul_assoc]
  rw [e', map_add, ← cols_mul_diag W h, ← cols_mul_diag W h']
  exact add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left (LinearMap.mem_range_self ..)))
    (Submodule.mem_sup_right (Submodule.mem_sup_left (LinearMap.mem_range_self ..)))

private lemma to_raw [API p] (b : GL ι ℚ_[p]) (d : ℝ) (q : ℚ) (hq : 0 ≤ q) (x y : Fr p ι)
    (hx : SubAt d x (rat g))
    (h : ∀ z ∈ Fr.span d (rat g), boxBracket p q • z ∈ Fr.span d x ⊔ Fr.span d y) :
    qshift q (std p _) ≤ raw g b x d ⊔ raw g b y d := by
  rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
  obtain ⟨a,rfl⟩ := present_surj g b z
  rw [qmul_of_nonneg hq]
  change boxBracket p q • dp g b a ∈ _
  rw [← map_smul]
  have ha := h (cols (rat g).val a) (Submodule.mem_sup_left (LinearMap.mem_range_self ..))
  rw [← map_smul] at ha
  generalize boxBracket p q • a = w at ha ⊢
  obtain ⟨x₀,h₀,y₀,h₁,e⟩ := Submodule.mem_sup.mp ha
  obtain ⟨_,⟨v,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp (hx.span h₀)
  rw [← add_sub_cancel v w]
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ⟨v, ?_, rfl⟩)
    (Submodule.mem_sup_right ⟨w-v, ?_, rfl⟩)
  · change cols (rat g).val v ∈ Fr.span d x
    simpa using sub_mem h₀ (deep_le_span hz)
  · change cols (rat g).val (w - v) ∈ Fr.span d y
    rw [map_sub, ← e, add_assoc, add_sub_cancel_left]
    exact add_mem (deep_le_span hz) h₁

public lemma separate [API p] (s : FrSplit U g)
    (h : ∀ r i, S.count r i = 0 ∨ Z.count r i = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : GL ι ℚ_[p]) (T : ℝ), ∀ u ∈ slit p,
      Digit.shift (C * Real.exp (-u)) (std p _) ≤
        Fr.path g b (S.path p θ U g) T u ⊔ Fr.path g b (Z.path p θ U g) T u := by
  obtain ⟨q,hq,e⟩ := ((eventually_ge_atTop (0 : ℚ)).and
    (deep_uniform (p := p) θ S Z h)).exists
  have hC : 0 ≤ q * P := mul_nonneg (by positivity) (logP_pos p).le
  obtain ⟨W,w₀,w⟩ := s.charts
  refine ⟨_,hC,fun b T u hu =>
    (shift_le_qshift (le_mul_of_one_le_right hC (exp_neg_bounds p hu).1)).trans ?_⟩
  refine to_raw b _ q hq _ _ (S.upper θ s u) ?_
  rw [Sheet.path, Sheet.path, w₀, w, w]
  exact fun _ hx => bezout_vec W _ _ _ (S.val_fold θ u) (Z.val_fold θ u) _ (e u hu) hx

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
