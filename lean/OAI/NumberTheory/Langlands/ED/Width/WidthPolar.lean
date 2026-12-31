module

public import OAI.NumberTheory.Langlands.ED.Width.WidthBasic

/-!
# Polarization on widths

Squares generate widths as an additive group. In fact, rational widths
are universal for row functions into abelian groups that respect zero,
the parallelogram law and invariance under `i`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED.Width

open Matrix

noncomputable section

variable {d K : Type} [CommRing K] [StarRing K]

/-- Polarization of the row-square. -/
def cross (x y : d → K) : Width d K := sq (x + y) - sq x - sq y

@[simp] lemma cross_apply (x y : d → K) (i j : d) :
    (cross x y).val i j = star (x i) * y j + star (y i) * x j := by
  simp [cross]
  ring

lemma cross_add_right (x y z : d → K) : cross x (y + z) = cross x y + cross x z := by
  apply ext
  intros
  simp
  ring

lemma cross_add_left (x y z : d → K) : cross (x + y) z = cross x z + cross y z := by
  apply ext
  intros
  simp
  ring

lemma sum_cross_row [Fintype d] [DecidableEq d] (W : Width d K) :
    ∑ i, cross (Pi.single i 1) (W.val i) = W + W := by
  apply ext
  intro a b
  simp [Pi.single_apply, Finset.sum_add_distrib, Matrix.sum_apply, W.hermitian.apply, apply_ite star]

variable [Algebra ℚ K]

lemma sum_cross_half_row [Fintype d] [DecidableEq d] (W : Width d K) :
    ∑ i, cross (Pi.single i 1) ((2 : ℚ)⁻¹ • W.val i) = W :=
  (sum_cross_row ((2 : ℚ)⁻¹ • W)).trans (by rw [← add_smul]; norm_num)

/-- Squares generate widths as an additive group. -/
lemma closure_sq [Finite d] : AddSubgroup.closure (Set.range (sq (K := K) (d := d))) = ⊤ := by
  classical
  let := Fintype.ofFinite d
  rw [eq_top_iff]
  intro W _
  have hs := fun (x : d → K) =>
    AddSubgroup.subset_closure (Set.mem_range_self (f := sq) x)
  rw [← sum_cross_half_row W]
  exact AddSubgroup.sum_mem _ fun i _ => sub_mem (sub_mem (hs _) (hs _)) (hs _)

@[elab_as_elim] lemma sq_induction [Finite d] {P : Width d K → Prop} (W : Width d K)
    (square : ∀ x, P (sq x))
    (add : ∀ U V, P U → P V → P (U + V))
    (neg : ∀ U, P U → P (-U)) : P W := by
  have h : W ∈ AddSubgroup.closure (Set.range sq) := by rw [closure_sq]; trivial
  induction h using AddSubgroup.closure_induction with
  | mem W h => obtain ⟨x, rfl⟩ := h; exact square x
  | zero => simpa using square 0
  | add U V _ _ hu hv => exact add U V hu hv
  | neg U _ hu => exact neg U hu

section Universal

variable {A : Type*} [AddCommGroup A]
variable (q : (d → GaussRat) → A)
  (hz : q 0 = 0)
  (h : ∀ x y, q (x + y) + q (x - y) = q x + q x + q y + q y)
  (hi : ∀ x, q (GaussRat.I • x) = q x)

private def polar (x y : d → GaussRat) : A := q (x + y) - q x - q y

private lemma polar_comm (x y : d → GaussRat) : polar q x y = polar q y x := by
  unfold polar
  rw [add_comm]
  abel

include h in
private lemma polar_jensen (x y z : d → GaussRat) :
    polar q x (y + z) + polar q x (y - z) = polar q x y + polar q x y := by
  unfold polar
  rw [← add_assoc, ← add_sub_assoc x, eq_sub_iff_add_eq.mpr (h (x + y) z),
    eq_sub_iff_add_eq.mpr (h y z)]
  abel

include hz h

private lemma polar_double (x y : d → GaussRat) :
    polar q x (y + y) = polar q x y + polar q x y := by
  have pz : polar q x 0 = 0 := by simp [polar, hz]
  simpa only [sub_self, pz, add_zero] using polar_jensen q h x y y

private lemma polar_add (x y z : d → GaussRat) :
    polar q x (y + z) = polar q x y + polar q x z := by
  let t := (2 : ℚ)⁻¹ • (y + z)
  have ht : t + t = y + z := by dsimp [t]; rw [← add_smul]; norm_num
  have aux := polar_jensen q h x t (t - z)
  rw [← add_sub_assoc, ht, add_sub_cancel_right, sub_sub_cancel,
    ← polar_double q hz h, ht] at aux
  exact aux.symm

private def polarAdd (x : d → GaussRat) : (d → GaussRat) →+ A where
  toFun := polar q x
  map_zero' := by simp [polar, hz]
  map_add' := polar_add q hz h x

private lemma polar_rat (x y : d → GaussRat) (r : ℚ) :
    polar q (r • x) y = polar q x (r • y) := by
  have hr : (r.den : ℚ) * r = r.num := Rat.den_mul_eq_num _
  let z := (r.den : ℚ)⁻¹ • y
  have hy : r.den • z = y := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact smul_inv_smul₀ (by positivity) _
  rw [← hy]
  have hy' : r • (r.den • z) = r.num • z := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm, hr, Int.cast_smul_eq_zsmul]
  have hx : r.den • (r • x) = r.num • x := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hr, Int.cast_smul_eq_zsmul]
  rw [hy']
  have pn : ∀ a b (n : ℕ), polar q a (n • b) = n • polar q a b :=
    fun a b n => map_nsmul (polarAdd q hz h a) _ _
  have pi' : ∀ a b (n : ℤ), polar q a (n • b) = n • polar q a b :=
    fun a b n => map_zsmul (polarAdd q hz h a) _ _
  rw [pn, polar_comm, ← pn, hx, pi', pi', polar_comm]

include hi in
private lemma polar_star (x y : d → GaussRat) (a : GaussRat) :
    polar q x (star a • y) = polar q y (a • x) := by
  have aux (x : d → GaussRat) : polar q x (-GaussRat.I • y) = polar q y (GaussRat.I • x) := by
    have e : ∀ u v, polar q (GaussRat.I • u) (GaussRat.I • v) = polar q u v := by
      intro u v
      simp [polar, ← smul_add, hi]
    rw [← e, smul_smul, mul_neg, GaussRat.I_mul_I, neg_neg, one_smul, polar_comm]
  have ea : a = a.re • 1 + a.im • GaussRat.I := by ext <;> simp
  have es : star a = a.re • 1 + a.im • (-GaussRat.I) := by ext <;> simp
  nth_rw 2 [ea]
  rw [es]
  simp only [add_smul, smul_assoc, one_smul, polar_add q hz h]
  congr 1
  · rw [polar_comm, polar_rat q hz h]
  · rw [← polar_rat q hz h, aux, smul_comm]

private lemma polar_diag_half (x : d → GaussRat) :
    polar q ((2 : ℚ)⁻¹ • x) x = q x := by
  let y := (2 : ℚ)⁻¹ • x
  have hy : y + y = x := by dsimp [y]; rw [← add_smul]; norm_num
  change polar q y x = _
  rw [← hy, polar_double q hz h]
  have hy' := h y y
  rw [sub_self, hz, add_zero] at hy'
  unfold polar
  rw [hy']
  abel

include hi

theorem exists_lift [Finite d] : ∃ f : Width d →+ A, ∀ x, f (sq x) = q x := by
  classical
  let := Fintype.ofFinite d
  let f (W : Width d) := ∑ i, polar q (Pi.single i 1) ((2 : ℚ)⁻¹ • W.val i)
  have hf : ∀ U V, f (U + V) = f U + f V := by
    intro U V
    unfold f
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← polar_add q hz h, ← smul_add]
    rfl
  refine ⟨⟨⟨f, ?_⟩, hf⟩, ?_⟩
  · simpa using hf 0 0
  intro x
  change f (sq x) = _
  let y := (2 : ℚ)⁻¹ • x
  have aux (i : d) : (2 : ℚ)⁻¹ • (sq x).val i = star (x i) • y :=
    smul_comm (2 : ℚ)⁻¹ (star (x i)) x
  simp only [f, aux, polar_star q hz h hi]
  change ∑ i, polarAdd q hz h y (x i • Pi.single i 1) = _
  have ex : ∑ i, x i • Pi.single i (1 : GaussRat) = x := by
    funext i
    simp [Pi.single_apply]
  rw [← map_sum, ex]
  exact polar_diag_half q hz h x

end Universal

end

end OAI.NumberTheory.Langlands.ED.Width
