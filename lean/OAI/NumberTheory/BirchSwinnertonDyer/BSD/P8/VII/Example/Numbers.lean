module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Digits
public import OAI.NumberTheory.BirchSwinnertonDyer.CoefficientPrior
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Regulator

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec.Abelian

namespace BSD.P8.VII

open Common BSDSpec.P8.VII CategoryTheory

namespace Example

variable {F : Type} [Field F] [NumberField F] {Q : BiLine J.spec J.spec}
local notation "G" => Gal(F/ℚ)
local notation "i" => algebraMap ℚ F

private theorem lift_sweep (r : Layer J.spec Q F) (b : Binary G)
    {x : J.pts F} (bij : Function.Bijective (spin ℤ (conjug J) x))
    {χ} (t : Twist J.spec F χ) :
    ∃ y, Generates y ∧ t.embed y = sweep (conjug J) χ x := by
  obtain ⟨_,stripe,-⟩ := r.stripe t
  obtain ⟨z,hz⟩ := stripe.generator
  have hx := (conjugActs J b).sweep_mem χ x
  have h : project (sweep (conjug J) χ x) ∈ (ModTorsion.map t.embed).range := by
    rw [(r.twists t).2.2.2]
    intro g
    erw [← map_zsmul, ← hx g]; rfl
  obtain ⟨y,hy⟩ := h
  obtain ⟨y,rfl⟩ := onto_project y
  have : IsAddTorsionFree (J.pts F) := r.clean.torsion
  have eq : t.embed y = sweep (conjug J) χ x := inj_project hy
  refine ⟨y, ?_, eq⟩
  obtain ⟨n,rfl⟩ : y ∈ AddSubgroup.zmultiples z := hz.symm ▸ AddSubgroup.mem_top y
  obtain ⟨w,hw⟩ := bij.surjective (t.embed z)
  erw [map_zsmul, ← hw, ← map_zsmul] at eq
  have e : n • w = fun g => (χ g : ℤ) :=
    bij.injective (eq.trans (by rw [sweep_apply, spin_apply]))
  have e' : w 1 * n = 1 := by rw [mul_comm]; simpa using congrFun e 1
  rw [Generates, ← hz]
  exact le_antisymm
    (AddSubgroup.zmultiples_le.mpr ⟨n,rfl⟩)
    (AddSubgroup.zmultiples_le.mpr ⟨w 1, by dsimp; rw [smul_smul,e',one_smul]⟩)

open Parabola

variable [IsGalois ℚ F]

/-- Gram matrix on P and U (= sum and difference of the orbit basis).
Thus in the orbit basis entries (h1 ± h41)/2. -/
theorem matrix (hf : InTower F) (d : Module.finrank ℚ F = 2)
    {t : F} (ht : t^2 = 41) (r : Layer J.spec Q F) (T : Twists J.spec F)
    {χ : Chars F ℚ} (ne : χ ≠ 1) :
    let q := (Q.bc i).height
    let U := R t - R (-t)
    q P P = 2 * J.spec.regulator ∧ q U U = 2 * (T χ).B.regulator ∧
    q P U = 0 ∧ q U P = 0 := by
  obtain ⟨τ,tn,e⟩ := exists_flip ht
  have eχ : χ τ = -1 := by
    refine (Int.units_eq_one_or _).resolve_left (fun c => ne (DFunLike.ext _ _ fun g => ?_))
    by_cases h : g = 1
    · simp [h]
    have unique := (Nat.card_eq_two_iff' (1 : G)).mp ((IsGalois.card_aut_eq_finrank ℚ F).trans d)
    rwa [unique.unique h tn]
  have b : Binary G := (first.story.galois hf).2
  have bij := orbit_basis hf d ht
  obtain ⟨x,hx,e1⟩ := lift_sweep r b bij (T 1)
  obtain ⟨y,hy,e41⟩ := lift_sweep r b bij (T χ)
  rw [sweep_R d tn e] at e1 e41
  simp [R_add ht] at e1
  rw [eχ] at e41
  simp [← sub_eq_add_neg] at e41
  dsimp
  rw [← e1, ← e41]
  refine ⟨?_, ?_, r.orthogonal _ (Ne.symm ne) x y, r.orthogonal _ ne y x⟩
  · rw [r.diagonal _ _ hx, d, r.trivial, Nat.cast_ofNat]
  · rw [r.diagonal _ _ hy, d, Nat.cast_ofNat]

private theorem arithmetic (a b : ℝ)
    (ha : a ∈ Set.Icc 0.54843322 0.54896691)
    (hb : b ∈ Set.Icc 25.17721667 25.17775037) :
    a ∈ Set.Icc 0.5484 0.5490 ∧
    b ∈ Set.Icc 25.1772 25.1778 ∧
    a*b ∈ Set.Icc 13.8080 13.8218 ∧
    b / (41 * a) ∈ Set.Icc 1.1186 1.1198 ∧
    ∀ Ω : ℝ, Ω ∈ Set.Ioo 9.178133360515 9.178133360516 →
      Ω^2 * (a*b)/41 ∈ Set.Icc 28.3698 28.3981 := by
  obtain ⟨a0,a1⟩ := ha
  obtain ⟨b0,b1⟩ := hb
  have ap : 0 < a := by linarith
  have bp : 0 < b := by linarith
  have c0 := mul_le_mul a0 b0 (by norm_num) ap.le
  have c1 := mul_le_mul a1 b1 bp.le (by norm_num)
  simp only [Set.mem_Icc]
  rw [le_div_iff₀ (mul_pos (by norm_num) ap), div_le_iff₀ (mul_pos (by norm_num) ap)]
  constructor
  · exact ⟨le_trans (by norm_num) a0, a1.trans (by norm_num)⟩
  constructor
  · exact ⟨le_trans (by norm_num) b0, b1.trans (by norm_num)⟩
  constructor
  · exact ⟨le_trans (by norm_num) c0, c1.trans (by norm_num)⟩
  constructor
  · exact ⟨by linarith only [a1,b0], by linarith only [a0,b1]⟩
  · rintro Ω ⟨o0,o1⟩
    have op : 0 < Ω := by linarith
    have xl := mul_le_mul (pow_le_pow_left₀ (by norm_num) o0.le 2) c0 (by positivity) (by positivity)
    have xu := mul_le_mul (pow_le_pow_left₀ op.le o1.le 2) c1 (by positivity) (by positivity)
    exact ⟨by linarith only [xl], by linarith only [xu]⟩

private theorem enclose (hf : InTower F) (d : Module.finrank ℚ F = 2)
    {t : F} (ht : t^2 = 41) (base : Stripe Q) (r : Layer J.spec Q F)
    (omega : J.spec.period ∈ Set.Ioo 9.178133360515 9.178133360516)
    (H : Twice.Canonical F) (height : ∀ x, H.h x = (Q.bc i).height x x / 2) :
    Numbers J.spec F := by
  classical
  obtain ⟨τ,tn,e⟩ := exists_flip ht
  have disc := Twice.discr41 d ht tn e
  have card : Nat.card (Chars F ℚ) = 2 :=
    ((show Binary G from (first.story.galois hf).2).card_char.trans
      (IsGalois.card_aut_eq_finrank ℚ F)).trans d
  obtain ⟨χ,c⟩ := (Nat.card_eq_two_iff' (1 : Chars F ℚ)).mp card |>.exists
  let T : Twists J.spec F := fun ψ => (r.twist ψ).some
  let a := J.spec.regulator
  let b := H.h (R t - R (-t))
  have eb {ψ} (ne : ψ ≠ 1) (t : Twist J.spec F ψ) : t.B.regulator = b := by
    unfold b
    rw [height, (matrix hf d ht r (Function.update T ψ t) ne).2.1,
      Function.update_self, mul_div_cancel_left₀ _ (by norm_num)]
  have ea : a = H.h P := by
    rw [height, (matrix hf d ht r T c).1, mul_div_cancel_left₀ _ (by norm_num)]
  let w : Twice.Layer F := ⟨hf,d,t,ht,τ,e⟩
  obtain ⟨ha,hb,hprod,hr,hab⟩ := arithmetic a b
    (ea.symm ▸ Twice.hP H w.stable) (Twice.hU H w.stable ht)

  have pair : ({1,χ} : Finset _) = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by simp [c.symm, ← Nat.card_eq_fintype_card,card])
  have prod : (∏ ψ, (T ψ).B.regulator) = a*b := by
    rw [← pair, Finset.prod_insert (by simpa using c.symm),
      Finset.prod_singleton, eb c, r.trivial]
  have a0 := base.positive.2.1
  have ratio : ell (J.spec.over F) / ell J.spec ^ 2 = b / (41 * a) := by
    have eq := r.ratio T
    rw [d, disc, prod, Int.cast_ofNat] at eq
    rw [eq]
    unfold a
    field_simp
  refine ⟨ha, fun ne ψ => (eb ne ψ).symm ▸ hb,
    by rwa [r.regulator T, prod], by rwa [ratio], fun ex => ?_⟩
  have sha : J.spec.shaOrder ≠ 0 := by
    obtain ⟨_,h,h'⟩ := base.square
    rw [h']
    exact pow_ne_zero _ (by rintro rfl; simp at h)
  have e : ell J.spec = J.spec.period * J.spec.regulator :=
    (div_eq_iff (Nat.cast_ne_zero.mpr sha)).mpr ex
  have p0 := base.positive.1
  rw [e, div_eq_iff (by positivity)] at ratio
  have eq : ell (J.spec.over F) = J.spec.period^2 * (a*b) / 41 := by
    rw [ratio]
    unfold a
    field_simp
  rw [eq]
  exact hab _ omega

theorem numbers (s : GramPol J) (eq : s.L = J.pol.L)
    (omega : J.spec.period ∈ Set.Ioo 9.178133360515 9.178133360516)
    (base : Stripe s.P.spec) (r : Layer J.spec s.P.spec F)
    (hf : InTower F) (d : Module.finrank ℚ F = 2) (t : F) (ht : t^2 = 41) :
    Numbers J.spec F := by
  let := Places.canonical F
  obtain ⟨H,hH⟩ := Twice.canonical_eq F s.P (eq ▸ s.cross)
  apply enclose hf d ht base r omega H
  intro x
  rw [hH, d, Nat.cast_ofNat]
  exact congrArg (· / 2) ((s.bc i).P.spec_height x x).symm

end Example
end BSD.P8.VII

end OAI.NumberTheory.BirchSwinnertonDyer
