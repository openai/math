module

public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
import OAI.NumberTheory.Beal.Gauss.PriceAt

noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith Filter

namespace OAI.NumberTheory.Beal.ScaledModel

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}

namespace CPLift

variable {p : ℕ} [Fact p.Prime] {F : Type}

section

variable [NormedField F] [IsAlgClosed F] [CompleteSpace F]
variable (w : PPlace K p) (e : K →+* F) (he : ∀ x, ‖e x‖ = w.place.abv x)
include he

lemma algCl :
    ∃ f : PadicAlgCl p →+* F, (∀ x, ‖f x‖ = ‖x‖) ∧ ∀ x, f (w.embedding x) = e x := by
  let i := w.extension w.embedding w.ofHom_embedding
  let := i.toRingHom.toAlgebra
  let g := w.place.extend e he
  let := g.toAlgebra
  have : IsScalarTower ℚ_[p] w.place.Completion (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  have : Algebra.IsAlgebraic w.place.Completion (PadicAlgCl p) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _
  let f : PadicAlgCl p →ₐ[w.place.Completion] F := IsAlgClosed.lift
  have heq (x) : f (i x) = g x := f.commutes x
  refine ⟨f.toRingHom, fun x => ?_, fun x => ?_⟩
  · change NumberField.place f.toRingHom x = spectralNorm ℚ_[p] _ x
    refine spectralNorm_unique_field_norm_ext (fun y => ?_) x
    change ‖f _‖ = _
    rw [← i.commutes, heq]
    exact (w.place.norm_extend ..).trans (norm_algebraMap' ..)
  · change f _ = _
    have h : i (algebraMap _ _ x) = w.embedding x := w.extension_apply ..
    rw [← h, heq]
    exact w.place.extend_apply ..

open UniformSpace.Completion in
lemma complex :
    ∃ f : ℂ_[p] →+* F, (∀ x, ‖f x‖ = ‖x‖) ∧ ∀ x, f (w.embedding x) = e x := by
  obtain ⟨g, hg, h⟩ := algCl w e he
  have hi : Isometry g := .of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hg]
  let f := extensionHom g hi.continuous
  refine ⟨f, fun x => ?_, fun x => (extensionHom_coe ..).trans (h _)⟩
  have cf : Continuous f := continuous_extension
  refine induction_on x ?_ ?_
  · exact isClosed_eq cf.norm continuous_norm
  · intro y
    rw [show f _ = g y from extensionHom_coe .., hg]
    exact (PadicComplex.norm_extends p _).symm
end

section

variable {A B : Type} [Field A] [CharZero A] [Field B] [CharZero B]

lemma mem_range [IsAlgClosed A] (g : A →+* B) {x} (hx : IsAlgebraic ℚ x) :
    x ∈ g.range := by
  let := g.toAlgebra
  have h : x ∈ algebraicClosure A B := mem_algebraicClosure_iff.mpr (hx.tower_top A)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure A B),
    IntermediateField.mem_bot] at h
  exact h

lemma map_alg (g : A →+* B) [Algebra.IsAlgebraic ℚ A] (x : A) :
    IsAlgebraic ℚ (g x) :=
  (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom g.toRatAlgHom

lemma factor [IsAlgClosed A] (g : A →+* B) (f : K →+* B) :
    ∃ e : K →+* A, ∀ x, g (e x) = f x := by
  let f₁ := f.codRestrict g.range fun x => mem_range _ (map_alg f x)
  let h := RingEquiv.ofLeftInverse (Function.leftInverse_invFun g.injective)
  exact ⟨h.symm.toRingHom.comp f₁, fun x => congrArg Subtype.val
    (h.apply_symm_apply (f₁ x))⟩

end

section

open IsUltrametricDist

variable [NormedField F] [IsUltrametricDist F]

lemma add_error {r : ℝ} {x y x' y' z : F}
    (hx : ‖x - x'‖ ≤ r) (hy : ‖y - y'‖ ≤ r)
    (hz : ‖x + y - z‖ ≤ r) :
    ‖z - (x' + y')‖ ≤ r := by
  rw [show z - (x' + y') = -(x + y - z) + ((x - x') + (y - y')) by abel]
  exact (norm_add_le_max ..).trans (max_le ((norm_neg _).le.trans hz) ((norm_add_le_max ..).trans (max_le hx hy)))

lemma mul_error {r : ℝ} {x y x' y' z : F}
    (hx : ‖x - x'‖ ≤ r) (hy : ‖y - y'‖ ≤ r)
    (hz : ‖x * y - z‖ ≤ r) (hx' : ‖x'‖ ≤ 1) (hy' : ‖y‖ ≤ 1) :
    ‖z - x' * y'‖ ≤ r := by
  rw [show z - x' * y' = -(x * y - z) + ((x - x') * y + x' * (y - y')) by ring]
  refine (norm_add_le_max ..).trans (max_le ((norm_neg _).le.trans hz) ((norm_add_le_max ..).trans
    (max_le ?_ ?_)))
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy').trans hx
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx').trans hy

lemma approx {A : Type} [Field A] (g : A →+* F)
    (hg : DenseRange g) {ε : ℝ} (he : 0 < ε) (x : F) :
    ∃ y, ‖x - g y‖ ≤ ε ∧ ‖g y‖ = ‖x‖ ∧ (∀ z, x = g z → y = z) := by
  by_cases hx : x ∈ Set.range g
  · obtain ⟨y, rfl⟩ := hx
    exact ⟨y, by simpa using he.le, rfl, fun _ h => g.injective h⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; exact hx ⟨0, map_zero _⟩)
  obtain ⟨y, hy⟩ := hg.exists_dist_lt x (lt_min he hn)
  rw [dist_eq_norm, lt_min_iff] at hy
  refine ⟨y, hy.1.le, ?_, fun z e => (hx ⟨z,e.symm⟩).elim⟩
  have : ‖x‖ = ‖-g y‖ :=
    norm_eq_of_add_norm_lt_max (by rw [← sub_eq_add_neg]; exact hy.2.trans_le (le_max_left ..))
  simpa using this.symm

end

section

variable {A : Type} [NormedField A] [IsUltrametricDist A]
  [IsAlgClosed A] [CharZero A]

open UniformSpace
lemma approx_complex (w : PPlace K p) (e : K →+* A)
    (he : ∀ x, ‖e x‖ = w.place.abv x) {r : ℝ} (hr : 0 < r) :
    ∃ f : ℂ_[p] → A, (∀ x, f (w.embedding x) = e x) ∧
      (∀ x, ‖f x‖ = ‖x‖) ∧
      (∀ x y, ‖f (x+y) - (f x + f y)‖ ≤ r) ∧
      (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖f (x*y) - f x * f y‖ ≤ r) := by
  let g := algebraMap A (Completion A)
  obtain ⟨x0,hx0⟩ : ∃ x, 1 < w.place.abv x := w.place.isNontrivial.exists_abv_gt_one
  let : NontriviallyNormedField (Completion A) := .mk ⟨(e x0 : A), by
    rwa [Completion.norm_coe, he]⟩
  have : CharZero (Completion A) := (RingHom.charZero_iff g.injective).mp inferInstance
  have : IsUltrametricDist (Completion A) := IsUltrametricDist.of_normedAlgebra A
  have : IsAlgClosed (Completion A) := IsAlgClosed.of_denseRange (K:=A) (L:=Completion A) Completion.denseRange_coe
  have norm (x) : ‖g x‖ = ‖x‖ := Completion.norm_coe _
  obtain ⟨ι, hi, hi'⟩ := complex w (g.comp e) fun x => (norm _).trans (he x)
  choose f err val exact_ using fun x => approx g Completion.denseRange_coe hr (ι x)
  refine ⟨f, fun x => exact_ _ _ (hi' x), fun x => ?_, fun x y => ?_, fun x y hx hy => ?_⟩
  · rw [← norm, val, hi]
  · rw [← norm, map_sub, map_add]
    exact add_error (err x) (err y) (by rw [← map_add]; exact err _)

  · rw [← norm, map_sub, map_mul]
    apply mul_error (err x) (err y)
    · rw [← map_mul]; exact err _
    · rw [val, hi]; exact hx
    · rw [hi]; exact hy

end

variable {κ : ℝ}

structure Spec (L : ScaledModel v κ) (i : L.I) (n : ℕ)
    (c : ℂ_[v.resPrime] → L.B) : Prop where
  alg (x) : IsAlgebraic ℚ (c x)
  emb (x : K) : c (v.embedding x) = L.emb x
  val (x) : (L.lab i).av (c x) = ‖x‖ ^ L.t i
  add (x y) :
    (L.lab i).av (c (x+y) - (c x + c y)) ≤ (L.lab i).av v.resPrime.val ^ n
  mul {x y} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (L.lab i).av (c (x*y) - c x * c y) ≤ (L.lab i).av v.resPrime.val ^ n

lemma exists_spec (L : ScaledModel v κ) (i : L.I) (n : ℕ) :
    ∃ c, Spec L i n c := by
  obtain ⟨g⟩ := (L.lab i).hasQbar
  obtain ⟨e, he⟩ := factor g L.emb
  have ht := inv_pos.mpr (L.t_pos i)
  let a := powAbs _ (L.lab i).ultra ht
  let := (a.comp g.injective).toNormedField
  have : IsUltrametricDist (AlgebraicClosure ℚ) := by
    rw [IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm]
    intro x y
    change a (g (x+y)) ≤ _
    rw [map_add]
    exact powAbs_ultra _ _ _ _ _

  have gn (x) : ‖x‖ = (L.lab i).av (g x) ^ (L.t i)⁻¹ :=
    powAbs_apply ..
  let w : PPlace K v.resPrime := ⟨v,rfl⟩
  have he' (x) : ‖e x‖ = w.place.abv x := by
    rw [gn, he, L.av_emb, ← Real.rpow_mul (v.abv.nonneg _),
      mul_inv_cancel₀ (L.t_pos i).ne', Real.rpow_one]
    rfl
  have hp := pow_pos (L.lab i).av_p_pos n
  obtain ⟨f, hfe, hf, ha, hm⟩ := approx_complex w e he'
    (Real.rpow_pos_of_pos hp (L.t i)⁻¹)
  refine ⟨g ∘ f, fun x => @map_alg _ _ _ _ _ _ g
    (AlgebraicClosure.isAlgebraic ℚ) (f x), fun x =>
    (congrArg g (hfe x)).trans (he _), fun x => ?_, fun x y => ?_, fun {x y} hx hy => ?_⟩
  · rw [← hf, gn, ← Real.rpow_mul ((L.lab i).av.nonneg _),
      inv_mul_cancel₀ (L.t_pos i).ne', Real.rpow_one]
    rfl
  · apply (Real.rpow_le_rpow_iff ((L.lab i).av.nonneg _) hp.le ht).mp
    simpa only [gn, map_add, map_sub] using! ha x y
  · apply (Real.rpow_le_rpow_iff ((L.lab i).av.nonneg _) hp.le ht).mp
    simpa only [gn, map_mul, map_sub] using! hm x y hx hy

end CPLift

variable {κ : ℝ} (L : ScaledModel v κ)

section
variable (i : L.I) (n : ℕ)

/-- A copy of `ℂ_[p]` in the lab, accurate to precision `n`. -/
public def cp : ℂ_[v.resPrime] → L.B := (CPLift.exists_spec L i n).choose

theorem cp_spec : CPLift.Spec L i n (L.cp i n) := (CPLift.exists_spec L i n).choose_spec

public theorem cp_alg (x) : IsAlgebraic ℚ (L.cp i n x) := (L.cp_spec ..).alg x

@[simp] public theorem cp_embedding (x : K) :
    L.cp i n (v.embedding x) = L.emb x := (L.cp_spec ..).emb x

@[simp] public theorem av_cp (x) :
    (L.lab i).av (L.cp i n x) = ‖x‖ ^ L.t i := (L.cp_spec ..).val x

@[simp] public theorem cp_zero : L.cp i n 0 = 0 := by
  simpa using L.cp_embedding i n 0

@[simp] public theorem cp_one : L.cp i n 1 = 1 := by
  simpa [PadicComplex.coe_eq] using L.cp_embedding i n 1

public theorem cp_mem_O {x} (hx : ‖x‖ ≤ 1) : L.cp i n x ∈ (L.lab i).O := by
  apply (L.lab i).mem_O_of_alg _ ((L.cp_spec ..).alg _)
  rw [av_cp]
  exact Real.rpow_le_one (norm_nonneg _) hx (L.t_pos i).le

end

@[expose] public section

/-- p-adic shadows in the stage rings. Used within the closed unit ball.
Eventually compatible with ring operations there. -/
def sec (x : ℂ_[v.resPrime]) (j : L.ι) : L.R j :=
  L.red j (L.cp j.1 (LocalModel.prec j.2) x)

variable {x y : ℂ_[v.resPrime]}

theorem eventually_cp_mem (hx : ‖x‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, L.cp j.1 (LocalModel.prec j.2) x ∈ (L.lab j.1).S j.2 := by
  apply L.eventually_iff.mpr
  refine Eventually.of_forall fun i => ?_
  exact (L.lab i).eventually_mem_S_seq (L.cp i · x) (fun n => L.cp_mem_O i n hx)

@[simp] theorem sec_zero (j : L.ι) : L.sec 0 j = 0 := by simp [sec]
@[simp] theorem sec_one (j : L.ι) : L.sec 1 j = 1 := by simp [sec]

@[simp] theorem sec_embedding (x : 𝓞 K) (j : L.ι) :
    L.sec (v.embedding x) j = L.glob j x := by simp [sec]

@[simp] theorem sec_natCast (n : ℕ) (j : L.ι) : L.sec n j = n := by
  simpa [PadicComplex.coe_eq] using L.sec_embedding n j

@[simp] theorem sec_intCast (n : ℤ) (j : L.ι) : L.sec n j = n := by
  simpa [PadicComplex.coe_eq] using L.sec_embedding n j

theorem sec_add (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, L.sec (x+y) j = L.sec x j + L.sec y j := by
  have hz := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  filter_upwards [L.eventually_cp_mem hx, L.eventually_cp_mem hy,
    L.eventually_cp_mem hz] with j hx hy hz
  unfold sec red
  rw [← LocalModel.red_add _ hx hy, LocalModel.red_eq_iff _ hz (Subring.add_mem _ hx hy)]
  exact (L.cp_spec ..).add x y

theorem sec_mul (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, L.sec (x*y) j = L.sec x j * L.sec y j := by
  have hz : ‖x*y‖ ≤ 1 := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  filter_upwards [L.eventually_cp_mem hx, L.eventually_cp_mem hy,
    L.eventually_cp_mem hz] with j hx' hy' hz'
  unfold sec red
  rw [← LocalModel.red_mul _ hx' hy', LocalModel.red_eq_iff _ hz' (Subring.mul_mem _ hx' hy')]
  exact (L.cp_spec ..).mul hx hy

theorem sec_neg (hx : ‖x‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, L.sec (-x) j = -L.sec x j := by
  filter_upwards [L.sec_add (x := -x) (by simpa) hx] with j hj
  apply eq_neg_of_add_eq_zero_left
  simp [← hj]

theorem sec_sub (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∀ᶠ j in L.U.toFilter, L.sec (x-y) j = L.sec x j - L.sec y j := by
  filter_upwards [L.sec_add (y := -y) hx (by simpa), L.sec_neg hy] with j ha hn
  rw [sub_eq_add_neg, ha, hn, sub_eq_add_neg]

theorem sec_pow (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ∀ᶠ j in L.U.toFilter, L.sec (x^n) j = L.sec x j ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : ‖x^n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
    filter_upwards [L.sec_mul this hx, ih] with j hm ih
    rw [pow_succ, hm, ih, pow_succ]

end
end OAI.NumberTheory.Beal.ScaledModel
