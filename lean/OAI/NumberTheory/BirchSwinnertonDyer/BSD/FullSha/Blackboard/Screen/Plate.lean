module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch.Pins.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen.Scan

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen

/-!
# Evaluation plates

Mixed columns of jets over a local ring. Two geometric calculations:

* `plate_skip`: transmission upon a change of centres has deep off-site
  coefficients away from a thin boundary of the jet.
* `plate_pair`: common factorization with multipliers, through a
  Hilbert-function-sized index at a slightly elevated degree.
-/

open Common
open MvPowerSeries

abbrev Row (I : Type) (g j : ℕ) := I × Idx g j

variable {O R S : Type} [CommRing O] [CommRing R] [CommRing S]
variable {g n s k j : ℕ} {I : Type} {M : Sketch O n} (P : M.Pins g)
variable {i : O →+* R} {i' : O →+* S} [IsLocalRing R] [IsLocalRing S]

/-- Rectangular array of jet evaluations at the listed centres, with all words. -/
def raw (s k j : ℕ) (b : Fin n → R) (x : I → M.G.pt i) :
    Matrix (Row I g j) (Word n s k j) R :=
  .of fun r w => coeff r.2.val (P.taylor b w (x r.1))

/-- After mixing to make it square. -/
def plate (b : Fin n → R) (μ : Matrix (Word n s k j) (Row I g j) R)
    (x : I → M.G.pt i) : Matrix (Row I g j) (Row I g j) R :=
  raw P s k j b x * μ

variable {b : Fin n → R} {x : I → M.G.pt i}

theorem map_raw (hb : ∀ t, M.Frame b (stride s • x t)) (f : R →+* S)
    (h : f.comp i = i') (k j : ℕ) :
    (raw P s k j b x).map f =
      raw P s k j (f ∘ b) (fun t => M.G.map f h (x t)) := by
  ext r w
  simp only [raw, Matrix.map_apply, Matrix.of_apply, ← P.map_taylor (hb _) w f h, coeff_map]

theorem map_plate (hb : ∀ t, M.Frame b (stride s • x t)) (f : R →+* S)
    (h : f.comp i = i') (μ : Matrix (Word n s k j) (Row I g j) R) :
    (plate P b μ x).map f =
      plate P (f ∘ b) (μ.map f) (fun t => M.G.map f h (x t)) := by
  rw [plate, plate, Matrix.map_mul, map_raw P hb f h]

theorem plate_apply (μ : Matrix (Word n s k j) (Row I g j) R) (r t : Row I g j) :
    plate P b μ x r t =
      coeff r.2.val (∑ w, C (μ w t) * P.taylor b w (x r.1)) := by
  rw [plate, Matrix.mul_apply,map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [raw, Matrix.of_apply, coeff_C_mul,mul_comm]

section Shift

/-- Coincidence in local rings modulo a scalar. -/
def CloseAt (π : R) (y z : M.G.pt i) : Prop :=
  ∀ {S : Type} [CommRing S] [IsLocalRing S] (f : R →+* S), f π = 0 →
    M.G.map (g := f.comp i) f rfl y = M.G.map f rfl z

variable {π : R} {y z : M.G.pt i}

private theorem nil_transfer (hy : M.Frame b (stride s • y))
    (hz : M.Frame b (stride s • z)) (hyz : CloseAt π y z)
    (a : Word n s k j → R)
    (ha : (∑ w, C (a w) * P.taylor b w z) ∈ aug ^ j)
    (q : MvPowerSeries (Fin g) R →+* S) (D : Ideal S)
    (hπ : q (C π) ∈ D) (hX : ∀ t, q (X t) ∈ D) (hD : D ^ j = 0) :
    q (∑ w, C (a w) * P.taylor b w y) = 0 := by
  have hnt : Nontrivial (S ⧸ D) := Ideal.Quotient.nontrivial_iff.mpr (by
    rintro rfl
    rw [← Ideal.one_eq_top, one_pow] at hD
    exact one_ne_zero hD)
  let d := Ideal.Quotient.mk D
  have : IsLocalRing (S ⧸ D) := .of_surjective' d Ideal.Quotient.mk_surjective
  let f := q.comp C
  let t : M.G.pt (f.comp i) := M.G.map q rfl (P.jet y)
  have ht : M.G.map (g := d.comp (f.comp i)) d rfl t =
      M.G.map d rfl (M.G.map f rfl z) := by
    refine (M.G.map_map q rfl d rfl (P.jet y)).trans
      (Eq.trans ?_ (M.G.map_map f rfl d rfl z).symm)
    rw [Sketch.Pins.jet, map_add, GS.map_map]
    rw [P.zero_map_delta _ _ (fun r => Ideal.Quotient.eq_zero_iff_mem.mpr (hX r)), add_zero]
    exact hyz (d.comp f) (Ideal.Quotient.eq_zero_iff_mem.mpr hπ)
  obtain ⟨ev,hC,hV,he⟩ := P.taylor_universal hz f rfl t D ⟨j,hD⟩ ht
  have h := map_aug_pow ev hV ha
  rw [hD,Ideal.zero_eq_bot,Submodule.mem_bot] at h
  rw [← h,map_sum,map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul,map_mul,hC,he, Sketch.Pins.taylor,
    Sketch.map_column (P.jet_frame_nsmul hy) q (show q.comp (C.comp i) = f.comp i from rfl)]
  rfl

private theorem deep_coeff (hy : M.Frame b (stride s • y))
    (hz : M.Frame b (stride s • z)) (hyz : CloseAt π y z)
    (a : Word n s k j → R)
    (ha : (∑ w, C (a w) * P.taylor b w z) ∈ aug ^ j)
    {r : Fin g →₀ ℕ} {m : ℕ} (hr : r.degree < j - m) :
    π^m ∣ coeff r (∑ w, C (a w) * P.taylor b w y) := by
  let D : Ideal (MvPowerSeries (Fin g) R) := aug ⊔ Ideal.span {C π}
  have h : (∑ w, C (a w) * P.taylor b w y) ∈ D ^ j := by
    let q := Ideal.Quotient.mk (D ^ j)
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    cases subsingleton_or_nontrivial (MvPowerSeries (Fin g) R ⧸ D ^ j)
    · exact Subsingleton.elim _ _
    have := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
    refine nil_transfer P hy hz hyz a ha q (D.map q) ?_ ?_ ?_
    · exact Ideal.mem_map_of_mem _ (Submodule.mem_sup_right (Ideal.subset_span (by simp)))
    · exact fun r => Ideal.mem_map_of_mem _ (Submodule.mem_sup_left (X_mem_aug r))
    · rw [← Ideal.map_pow, Ideal.map_quotient_self]
      rfl
  have hh : D ^ j ≤ aug ^ (j-m) ⊔ Ideal.span {C π} ^ m := by
    rw [show D ^ j = D ^ (j-m+m) by rw [Nat.sub_add_cancel (by omega : m ≤ j)]]
    exact Ideal.sup_pow_add_le_pow_sup_pow
  obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp (hh h)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← map_pow] at hv
  obtain ⟨v,rfl⟩ := hv
  rw [← e, map_add, mem_aug_pow_iff.mp hu _ hr, zero_add, coeff_C_mul]
  exact dvd_mul_right _ _

/-- Deep off-site coefficients of plate ratio away from the top jet layers. -/
theorem plate_skip [Fintype I] [DecidableEq I]
    (μ : Matrix (Word n s k j) (Row I g j) R) (x x' : I → M.G.pt i)
    (hb : ∀ t, M.Frame b (stride s • x t))
    (hb' : ∀ t, M.Frame b (stride s • x' t))
    (hc : ∀ t, CloseAt π (x t) (x' t))
    (hu : IsUnit (plate P b μ x'))
    {t l : Row I g j} (hne : t.1 ≠ l.1)
    {m : ℕ} (ht : t.2.val.degree < j - m) :
    π^m ∣ (plate P b μ x * (plate P b μ x')⁻¹) t l := by
  let ν := μ * (plate P b μ x')⁻¹
  have hn : plate P b ν x' = 1 := by
    unfold ν; rw [plate, ← Matrix.mul_assoc, ← plate,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]
  rw [plate, Matrix.mul_assoc, ← plate, plate_apply]
  refine deep_coeff P (hb _) (hb' _) (hc _) (fun w => ν w l) ?_ ht
  rw [mem_aug_pow_iff]
  intro r hr
  let z : Row I g j := (t.1, ⟨r,hr⟩)
  have hz : z ≠ l := fun e => hne (show z.1 = l.1 from congrArg Prod.fst e)
  have e : plate P b ν x' z l = 0 := by rw [hn, Matrix.one_apply_ne hz]
  rw [plate_apply] at e
  exact e

end Shift

section Pair

variable [DecidableEq I]

/-- Matrix for jet multiplication, site by site, by a power of the ratio `L/D`. -/
def through (j m : ℕ) (L D : Fin n → R) (x : I → M.G.pt i) :
    Matrix (Row I g j) (Row I g j) R := .of fun t u =>
  if t.1 = u.1 ∧ u.2.val ≤ t.2.val then
    coeff (t.2.val - u.2.val) (P.lens L D (x t.1) ^ m)
  else 0

variable [Fintype I]

private theorem through_apply (L D : Fin n → R) (m : ℕ)
    (t : Row I g j) (w : Word n s k j) :
    (through P j m L D x * raw P s k j b x) t w =
      coeff t.2.val (P.lens L D (x t.1) ^ m * P.taylor b w (x t.1)) := by
  let U := P.lens L D (x t.1) ^ m
  let V := P.taylor b w (x t.1)
  have hm := mem_aug_pow_iff.mp
    (Ideal.mul_mem_left _ U (sub_trunc_mem V j)) _ t.2.prop
  rw [mul_sub,map_sub,sub_eq_zero, Finset.mul_sum,map_sum] at hm
  change _ = coeff _ (U * V)
  rw [hm, Matrix.mul_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [coeff_mul_monomial, Finset.sum_eq_single t.1]
  · simp only [through, raw,Matrix.of_apply,true_and,ite_mul,zero_mul,U,V]
  · intro t' _ hn
    simp [through, Ne.symm hn]
  · simp

private theorem through_self (μ : Matrix (Word n s k j) (Row I g j) R)
    (D : Fin n → R) (hd : ∀ t, M.Frame D (x t)) (m : ℕ) :
    through P j m D D x * plate P b μ x = plate P b μ x := by
  rw [plate, ← Matrix.mul_assoc]
  congr 1
  ext t w
  have hu := (P.jet_frame (hd t.1)).unit (M.coords_coords _)
  rw [through_apply, Sketch.Pins.lens, Sketch.ratio,
    Ring.mul_inverse_cancel _ hu, one_pow, one_mul]
  rfl

/- The product of the two numerators, as a single homogeneous polynomial.
Both evaluations will use (possibly different) normalizations; a Hilbert
bound provides the common span coefficients before either evaluation. -/

omit [IsLocalRing S]

open MvPolynomial (eval₂)

private def pol (M : Sketch O n) (i' : O →+* S) (m : ℕ) (L : Fin n → S)
    (w : Word n s k j) : MvPolynomial (Fin n) S :=
  (M.num w).map i' * (∑ t, MvPolynomial.C (L t) * MvPolynomial.X t)^m

private theorem pol_hom (m : ℕ) (L : Fin n → S) (w : Word n s k j) :
    (pol M i' m L w).IsHomogeneous (stride s ^ 2 * (j+k) + m) := by
  refine ((M.num_homog w).map i').mul ?_
  have h := MvPolynomial.IsHomogeneous.sum Finset.univ _ 1
    (fun t _ => MvPolynomial.isHomogeneous_C_mul_X (L t) t)
  simpa only [one_mul] using h.pow m

private theorem pol_eval (f : S →+* R) (s k j m : ℕ)
    (D : Fin n → R) (u : M.G.pt (f.comp i')) (b : Fin n → R) :
    ∃ c : MvPowerSeries (Fin g) R, ∀ L : Fin n → S, ∀ w : Word n s k j,
      P.lens (f ∘ L) D u ^ m * P.taylor b w u =
        c * eval₂ (C.comp f) (M.coords (P.jet u)) (pol M i' m L w) := by
  let a := M.coords (P.jet u)
  refine ⟨(Ring.inverse ((C ∘ D) ⬝ᵥ a))^m *
    Ring.inverse (((C ∘ b) ⬝ᵥ M.jump s (C.comp (f.comp i')) a)^(j+k)),
    fun L w => ?_⟩
  simp only [pol,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_pow,MvPolynomial.eval₂_sum,
    MvPolynomial.eval₂_map,MvPolynomial.eval₂_C,MvPolynomial.eval₂_X]
  rw [Sketch.Pins.taylor,Sketch.Pins.lens,Sketch.column,Sketch.ratio,mul_pow]
  exact (show ∀ a b c d : MvPowerSeries (Fin g) R,
    a*b*(c*d) = b*d*(c*a) by intros; ac_rfl) _ _ _ _

/-- Common factorization on two evaluation plates (e.g. over power series).
On the first, divide by a power of `g₁`; on the second by the same
power of `g₂`. This asymmetry avoids a multiplier inversion. -/
theorem plate_pair {r c : ℕ} (h : M.Bounds i' g r c) (f : S →+* R)
    (μ : Matrix (Word n s k j) (Row I g j) R)
    (x₁ x₂ : I → M.G.pt (f.comp i')) (b : Fin n → R) (g₁ g₂ : Fin n → S)
    (h₁ : ∀ t, M.Frame (f ∘ g₁) (x₁ t)) (h₂ : ∀ t, M.Frame (f ∘ g₂) (x₂ t)) (m : ℕ) :
    PairFactor (Fin (r * (stride s ^ 2 * (j+k) + m + c + g).choose g))
      (plate P b μ x₁) (plate P b μ x₂)
      (through P j m (f ∘ g₂) (f ∘ g₁) x₁)
      (through P j m (f ∘ g₁) (f ∘ g₂) x₂) := by
  let d := stride s ^ 2 * (j+k) + m
  let H := Fin (r * (d+c+g).choose g)
  obtain ⟨p,-,hp⟩ := h d
  choose q hq using fun L (w : Word n s k j) => hp (pol M i' m L w) (pol_hom m L w)
  let A (L) : Matrix H (Word n s k j) R := .of fun t w => f (q L w t)
  have side (x : I → M.G.pt (f.comp i')) (D : Fin n → R) :
      ∃ B : Matrix (Row I g j) H R, ∀ L,
        B * (A L * μ) = through P j m (f ∘ L) D x * plate P b μ x := by
    choose a ha using fun t => pol_eval P f s k j m D (x t) b
    refine ⟨.of fun t v => coeff t.2.val (a t.1 *
      eval₂ (C.comp f) (M.coords (P.jet (x t.1))) (p v)), fun L => ?_⟩
    rw [plate, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    ext t w
    rw [through_apply, ha, hq L w (C.comp f) (P.jet (x t.1)) _ (M.coords_coords (P.jet (x t.1))),
      Finset.mul_sum, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [RingHom.comp_apply, mul_left_comm (a t.1), coeff_C_mul,mul_comm]
    rfl
  obtain ⟨B,hB⟩ := side x₁ (f ∘ g₁)
  obtain ⟨B',hB'⟩ := side x₂ (f ∘ g₂)
  exact ⟨B, B', A g₂ * μ, A g₁ * μ,
    hB _, (hB _).trans (through_self P μ _ h₁ m),
    (hB' _).trans (through_self P μ _ h₂ m), hB' _⟩

end Pair

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen
