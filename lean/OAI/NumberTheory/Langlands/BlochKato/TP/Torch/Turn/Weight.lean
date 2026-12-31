module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.TestBasic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Coefficient bounds for twist tests

Tools for realizing archimedean pins by honest complex embeddings,
finite pins and integrality, and passing height bounds to literal books.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open _root_.NumberField MvPolynomial

abbrev Emb := K →+* ℂ

lemma ultrafinite {ι X : Type*} (U : Ultrafilter ι) (f : ι → X)
    {s : Set X} (hs : s.Finite) (hf : ∀ᶠ i in U, f i ∈ s) : ∃ x, ∀ᶠ i in U, f i = x := by
  by_contra h
  have ne : ∀ᶠ i in U, ∀ x ∈ s, ¬ f i = x := (eventually_all_finite hs).mpr fun x _ =>
    U.compl_mem_iff_notMem.mpr fun e => h ⟨x,e⟩
  obtain ⟨i,hi,hn⟩ := (hf.and ne).exists
  exact hn _ hi rfl

lemma ultraemb {ι : Type*} (U : Ultrafilter ι) (σ : ι → Emb) :
    ∃ τ : Emb, ∀ x, ∀ᶠ i in U, σ i x = τ x := by
  choose τ h using fun x => ultrafinite U (fun i => σ i x) (emb_finite_range x)
    (Eventually.of_forall fun i => Set.mem_range_self _)
  refine ⟨⟨⟨⟨τ,?_⟩,?_⟩,?_,?_⟩, h⟩
  · obtain ⟨i,hi⟩ := (h 1).exists; rw [← hi,map_one]
  · intro x y
    obtain ⟨i,h1,h2,h3⟩ := ((h x).and ((h y).and (h (x*y)))).exists
    simp only [← h1,← h2,← h3,map_mul]
  · obtain ⟨i,hi⟩ := (h 0).exists; change τ 0 = 0; rw [← hi,map_zero]
  · intro x y
    obtain ⟨i,h1,h2,h3⟩ := ((h x).and ((h y).and (h (x+y)))).exists
    simp only [← h1,← h2,← h3,map_add]

variable {x : PinPoint}

lemma arch_emb_partial (hx : x.rational = noon) (F : LField) :
    ∃ σ : Emb, ∀ a ∈ F.subfield, ‖σ a‖ = x.abv a := by
  cases hv : x.place F with
  | finite =>
    rw [← x.rational_place F,hv,Place.restrict_finite] at hx
    cases hx
  | infinite v =>
    let : Algebra F K := F.emb.toAlgebra
    let : Algebra F ℂ := v.embedding.toAlgebra
    have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.tower_top (K := ℚ) F
    let σ : K →ₐ[F] ℂ := IsAlgClosed.lift
    refine ⟨σ.toRingHom, fun a ha => ?_⟩
    obtain ⟨a,rfl⟩ := LField.mem_subfield.mp ha
    rw [← PinPoint.abv_place,hv]
    change ‖σ (algebraMap F K a)‖ = _
    rw [σ.commutes]
    exact v.norm_embedding_eq _

lemma arch_emb (hx : x.rational = noon) : ∃ σ : Emb, ∀ a, ‖σ a‖ = x.abv a := by
  choose σ h using fun F : GField => arch_emb_partial hx F
  obtain ⟨τ,hτ⟩ := ultraemb (Ultrafilter.of atTop) σ
  refine ⟨τ,fun a => ?_⟩
  obtain ⟨F,he,ha⟩ := ((hτ a).and ((over_eventually a).filter_mono (Ultrafilter.of_le _))).exists
  rw [← he,h F a ha]

lemma finite_le_one (hx : x.rational ≠ noon) {a : K} (ha : IsIntegral ℤ a) : x.abv a ≤ 1 := by
  obtain ⟨F,hF⟩ := (over_eventually a).exists
  obtain ⟨a,rfl⟩ := LField.mem_subfield.mp hF
  obtain ⟨v,hv⟩ := finite_restrict_of_ne hx F
  have ha' : IsIntegral ℤ a := (isIntegral_algHom_iff F.emb.toIntAlgHom
    F.emb.toIntAlgHom.injective).mp ha
  rw [← PinPoint.abv_place,hv]
  exact v.abv_int_le_one ⟨a,ha'⟩

lemma H_arch (hx : x.rational = noon) : Pin.H x = 1 := by simp [Pin.H,hx,noon]

lemma H_finite (hx : x.rational ≠ noon) : Pin.H x = 0 := by
  unfold noon at hx
  simp [Pin.H,hx]

variable {μ : Type} {f g : Poly μ}

lemma coeff_le_mass (f : Poly μ) (σ : Emb) (e : μ →₀ ℕ) :
    ‖σ (f.coeff e)‖ ≤ mass f σ := by
  by_cases he : e ∈ f.support
  · exact Finset.single_le_sum (f := fun i => ‖σ (f.coeff i)‖) (fun _ _ => norm_nonneg _) he
  · rw [notMem_support_iff.mp he, map_zero, norm_zero]; exact mass_nonneg ..

lemma bound_integral (hf : Integral f) {n : ℕ} {b : ℝ}
    (hb : ∀ σ, mass f σ ≤ Real.exp (n.factorial * b)) :
    boundAt n (b • Pin.H) 0 f := by
  intro x e
  by_cases hx : x.rational = noon
  · obtain ⟨σ,hσ⟩ := arch_emb hx
    rw [← hσ]
    apply (coeff_le_mass ..).trans ((hb σ).trans _)
    simp [cap,H_arch hx]
  · exact (finite_le_one hx (hf e)).trans (by simp [cap,H_finite hx])

lemma over_eventually_poly (f : Poly μ) : ∀ᶠ F in atTop, overAt F f := by
  filter_upwards [(eventually_all_finset f.support).mpr
    (fun i _ => over_eventually (f.coeff i))] with F h i
  by_cases hi : i ∈ f.support
  · exact h i hi
  · rw [notMem_support_iff.mp hi]
    exact F.subfield.zero_mem

lemma mass_one (σ : Emb) : mass (1 : Poly μ) σ = 1 := by
  rw [← map_one (C : K →+* Poly μ), mass_C,map_one,norm_one]

lemma mass_natCast (σ : Emb) (n : ℕ) : mass (n : Poly μ) σ = n := by
  rw [← map_natCast (C : K →+* Poly μ), mass_C,map_natCast,Complex.norm_natCast]

lemma mass_pow (f : Poly μ) (k : ℕ) (σ : Emb) : mass (f^k) σ ≤ mass f σ ^ k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,mass_one]
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (mass_mul_le ..).trans (mul_le_mul_of_nonneg_right ih (mass_nonneg ..))

lemma mass_exp (f : Poly μ) (σ : Emb) : mass f σ ≤ Real.exp (h f) :=
  (mass_le ..).trans (exp_h _).ge

lemma mass_pow_exp {σ : Emb} {b : ℝ} (hf : mass f σ ≤ Real.exp b) (k : ℕ) :
    mass (f^k) σ ≤ Real.exp (k * b) := by
  rw [Real.exp_nat_mul]
  exact (mass_pow ..).trans (pow_le_pow_left₀ (mass_nonneg ..) hf k)

lemma mass_rate {σ : Emb} {a b c : ℝ}
    (hf : mass f σ ≤ Real.exp a) (hg : mass g σ ≤ Real.exp b) (h : a + b ≤ c) :
    mass (f*g) σ ≤ Real.exp c :=
  (mass_mul_le ..).trans <| (mul_le_mul hf hg (mass_nonneg ..) (Real.exp_pos _).le).trans <|
    (Real.exp_add ..).ge.trans (Real.exp_le_exp.mpr h)

lemma width_mul (hf : f ≠ 0) (hg : g ≠ 0) (i : μ) :
    width (f*g) i = width f i + width g i := by
  unfold width
  rw [degreeOf_mul_eq hf hg,Nat.cast_add]

lemma width_pow (f : Poly μ) (k : ℕ) (i : μ) :
    width (f^k) i = k * width f i := by
  rcases eq_or_ne f 0 with rfl|hf
  · cases k <;> simp [width_one,width_zero]
  · unfold width
    rw [degreeOf_pow_eq i f k hf,Nat.cast_mul]

lemma le_width {e : μ →₀ ℕ} (he : e ∈ f.support) (i : μ) : (e i : ℝ) ≤ width f i :=
  Nat.cast_le.mpr (degreeOf_le_iff.mp le_rfl e he)

variable {ι : Type*} {F : GField}

lemma width_sum (s : Finset ι) (f : ι → Poly μ) {i : μ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ j ∈ s, width (f j) i ≤ b) : width (∑ j ∈ s, f j) i ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [width_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (width_add_le _ _ i).trans (max_le (hf j (by simp)) (ih fun k hk => hf k (by simp [hk])))

lemma over_sum (s : Finset ι) (f : ι → Poly μ)
    (hf : ∀ j ∈ s, overAt F (f j)) : overAt F (∑ j ∈ s, f j) := by
  intro e
  rw [coeff_sum]
  exact F.subfield.sum_mem fun _ hj => hf _ hj e

/-- Per-index travel allowance. Closed on both ends: a multiplying polynomial
with this allowance shifts a half-open book into the summed context. -/
structure Ticket (n : ℕ) (F : GField) (q : Base μ) (f : Poly μ) : Prop where
  over : overAt F f
  bound : boundAt n q.1 0 f
  box : ∀ e ∈ f.support, ∀ i,
    n.factorial * lo q i ≤ (e i : ℝ) ∧ (e i : ℝ) ≤ n.factorial * hi q i

lemma ticketFee {n : ℕ} {b : ℝ} {w : μ → ℝ} (ho : overAt F f) (hf : Integral f)
    (hw : ∀ i, width f i ≤ n.factorial * w i)
    (hb : ∀ σ, mass f σ ≤ Real.exp (n.factorial * b)) :
    Ticket n F (fee b w) f :=
  ⟨ho,bound_integral hf hb,fun e he i => ⟨by simp [lo,fee], (le_width he i).trans (hw i)⟩⟩

lemma ride [Finite μ] {u : Ultrafilter ℕ} {p q : Base μ}
    {f : ℕ → Poly μ} (hf : ∀ᶠ n in u, Ticket n F q (f n))
    {x : Raw μ u} (hx : x ∈ bare u p F) : (↑f : Raw μ u)*x ∈ bare u (p+q) F := by
  classical
  induction x using Germ.inductionOn with | _ g =>
  obtain ⟨ho,hb,hr⟩ := mem_book.mp hx
  rw [mul_comm]
  refine mem_book.mpr ⟨over_mul ho (mem_over.mpr (hf.mono fun _ h => h.over)), bound_mul hb hr ?_, ?_⟩
  · exact mem_bound'.mpr fun _ _ hε => hf.mono fun _ h => h.bound.mono le_rfl hε.le
  · rw [← Germ.coe_mul]
    refine mem_rect.mpr ?_
    filter_upwards [mem_rect.mp hr,hf] with n hg hf e he i
    obtain ⟨a,ha,b,hh,rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
    rw [show lo (p+q) i = lo p i + lo q i by simp [lo,neg_add_rev,add_comm],
      show hi (p+q) i = hi p i + hi q i from rfl,mul_add,mul_add,Finsupp.add_apply,Nat.cast_add]
    exact ⟨add_le_add (hg _ ha i).1 (hf.box _ hh i).1,
      add_lt_add_of_lt_of_le (hg _ ha i).2 (hf.box _ hh i).2⟩

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
