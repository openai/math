module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.NoncommRing
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateBasic

/-!
# Jordan bound for tame quotients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage

section

open Function Subgroup

variable {p : ℕ} [Fact p.Prime]

/-- A finite prime-to-p quotient is covered by a prime-to-p subgroup. -/
theorem tameCover {G Q : Type} [Group G] [Group Q] [Finite G]
    (φ : G →* Q) (hφ : Surjective φ) (hq : ¬ p ∣ Nat.card Q) :
    ∃ (T : Type) (_ : Group T) (i : T →* G),
      ¬ p ∣ Nat.card T ∧ Injective i ∧ Surjective (φ.comp i) := by
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  have hp : Nat.Prime p := Fact.out
  have hle : P.1 ≤ φ.ker := by
    intro x hx
    obtain ⟨k, hk⟩ := P.2 (⟨x, hx⟩ : P.1)
    apply orderOf_eq_one_iff.mp
    refine Nat.eq_one_of_dvd_coprimes ((hp.coprime_iff_not_dvd.mpr hq).pow_left k)
      (orderOf_dvd_of_pow_eq_one ?_) (orderOf_dvd_natCard _)
    rw [← map_pow, show x ^ _ = 1 from congrArg Subtype.val hk, map_one]
  let N := normalizer (P : Set G)
  let P' : Sylow p N := P.subtype le_normalizer
  have : P'.1.Normal := normal_in_normalizer
  have hcop : Nat.Coprime (Nat.card P'.1) P'.1.index := by
    obtain ⟨k, hk⟩ := P'.2.exists_card_eq
    rw [hk]
    exact (hp.coprime_iff_not_dvd.mpr P'.not_dvd_index).pow_left k
  obtain ⟨T, hT⟩ := exists_left_complement'_of_coprime hcop
  refine ⟨T, inferInstance, N.subtype.comp T.subtype, ?_,
    N.subtype_injective.comp T.subtype_injective, ?_⟩
  · rw [← hT.index_eq_card]; exact P'.not_dvd_index
  rintro q
  obtain ⟨g, rfl⟩ := hφ q
  have hg : g ∈ N ⊔ φ.ker := (P.normalizer_sup_eq_top' hle).ge (mem_top g)
  obtain ⟨n, hn, k, hk, rfl⟩ := mem_sup_of_normal_right.mp hg
  rw [map_mul, φ.mem_ker.mp hk, mul_one]
  obtain ⟨⟨t, x⟩, e⟩ := hT.2 ⟨n, hn⟩
  refine ⟨t, ?_⟩
  have en : t.1.1 * x.1.1 = n := congrArg Subtype.val e
  rw [← en, map_mul, show φ x.1.1 = 1 from φ.mem_ker.mp (hle x.2), mul_one]
  rfl

private lemma liftRing {T A B : Type} [Group T] [Finite T] [Ring A] [Ring B] [Finite B]
    (ht : ¬ p ∣ Nat.card T)
    (ha : ∀ n : ℕ, (¬ p ∣ n) → IsUnit (n : A))
    (π : B →+* A) (hu : ∀ b, IsUnit (π b) → IsUnit b) (hs : Surjective π)
    (ρ : T →* A) : ∃ f : T →* B, ∀ x, π (f x) = ρ x := by
  let b := (Units.coeHom B).comp (MonoidHom.snd T Bˣ)
  let H := (π.toMonoidHom.comp b).eqLocus (ρ.comp (MonoidHom.fst T Bˣ))
  let t := (MonoidHom.fst T Bˣ).comp H.subtype
  have ht' : Surjective t := by
    intro x
    obtain ⟨y, hy⟩ := hs (ρ x)
    have hyu : IsUnit y := hu y (hy.symm ▸ (Group.isUnit x).map ρ)
    exact ⟨⟨(x, hyu.unit), hy⟩, rfl⟩
  obtain ⟨S, _, j, hS, hj, hsurj⟩ := tameCover t ht' ht
  let g := b.comp (H.subtype.comp j)
  let φ := t.comp j
  have hg (s) : π (g s) = ρ (φ s) := (j s).prop
  have hinj : Injective φ := by
    refine (injective_iff_map_eq_one φ).mpr ?_
    intro s hs
    have hu' : IsUnit (∑ i ∈ Finset.range (Nat.card S), g s ^ i) := by
      apply hu
      simpa [map_sum, hg, hs] using ha _ hS
    have he : g s = 1 := by
      apply sub_eq_zero.mp
      apply hu'.mul_left_cancel
      rw [geom_sum_mul, ← map_pow, pow_card_eq_one', map_one, sub_self, mul_zero]
    apply hj
    rw [map_one]
    exact Subtype.ext (Prod.ext hs (Units.ext he))
  let e := MulEquiv.ofBijective φ ⟨hinj, hsurj⟩
  refine ⟨g.comp e.symm.toMonoidHom, fun x => (hg (e.symm x)).trans ?_⟩
  exact congrArg ρ (e.apply_symm_apply x)

variable {T I : Type} [Group T] [Finite T] [Fintype I] [DecidableEq I]

private lemma surj_matrix {R S : Type} [Ring R] [Ring S] (π : R →+* S)
    (hs : Surjective π) : Surjective (π.mapMatrix (m := I)) := by
  intro M
  choose b hb using fun i j => hs (M i j)
  refine ⟨Matrix.of b, ?_⟩
  ext i j; exact hb i j

private lemma liftFinite (ht : ¬ p ∣ Nat.card T)
    (ρ : T →* Matrix I I (ZMod p)) (k : ℕ) :
    ∃ f : T →* Matrix I I (ZMod (p ^ (k+1))), ∀ x,
      (ZMod.castHom (dvd_pow_self p (by simp)) (ZMod p)).mapMatrix (f x) = ρ x := by
  refine liftRing ht ?_ _ ?_ (surj_matrix _ (ZMod.castHom_surjective _)) ρ
  · intro n hn
    have u : IsUnit (n : ZMod p) := (ZMod.isUnit_iff_coprime ..).mpr
      (((Fact.out : p.Prime).coprime_iff_not_dvd).mpr hn).symm
    simpa using u.map (algebraMap (ZMod p) (Matrix I I (ZMod p)))
  · intro M h
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det] at h
    rw [Matrix.isUnit_iff_isUnit_det]
    rw [← ZMod.natCast_zmod_val M.det] at h ⊢
    rw [map_natCast, ZMod.isUnit_iff_coprime] at h
    exact (ZMod.isUnit_iff_coprime ..).mpr (h.pow_right _)

private abbrev modM (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Matrix I I ℤ_[p] →+* Matrix I I (ZMod (p ^ n)) :=
  (PadicInt.toZModPow n).mapMatrix

open Filter Topology

private lemma liftLimit (ht : ¬ p ∣ Nat.card T) (ρ : T →* Matrix I I (ZMod p)) :
    ∃ f : T → Matrix I I ℤ_[p], ∀ n,
      ∃ g : T →* Matrix I I (ZMod (p ^ n)),
        (∀ x, modM p n (f x) = g x) ∧
        (∀ h : p ∣ p ^ n, ∀ x, (ZMod.castHom h (ZMod p)).mapMatrix (g x) = ρ x) := by
  choose g hg using liftFinite ht ρ
  let z (k : ℕ) (x : T) (i j : I) : ℤ_[p] := (g k x i j).val
  have hz k x i j : PadicInt.toZModPow (k+1) (z k x i j) = g k x i j := by
    unfold z; rw [map_natCast, ZMod.natCast_zmod_val]
  obtain ⟨y, φ, hm, ht⟩ := CompactSpace.tendsto_subseq z
  refine ⟨fun x => Matrix.of (y x), fun n => ?_⟩
  have stable : ∀ᶠ k in atTop, ∀ x i j,
      PadicInt.toZModPow n (y x i j) = PadicInt.toZModPow n (z (φ k) x i j) := by
    simp only [eventually_all]
    intro x i j
    have ht' : Tendsto (fun k => z (φ k) x i j) atTop (𝓝 (y x i j)) := by
      simp only [tendsto_pi_nhds] at ht
      exact ht x i j
    have hc : Continuous (fun t : ℤ_[p] => (PadicInt.toZModPow n t).val) :=
      Common.Tate.continuous_val_toZModPow (p := ⟨p, Fact.out⟩) n
    have he : ∀ᶠ k in atTop, (PadicInt.toZModPow n (z (φ k) x i j)).val =
        (PadicInt.toZModPow n (y x i j)).val :=
      (hc.continuousAt.tendsto.comp ht').eventually
        (show ∀ᶠ a in 𝓝 _, a = (PadicInt.toZModPow n (y x i j)).val by simp)
    filter_upwards [he] with k hk
    exact ZMod.val_injective _ hk.symm
  obtain ⟨k, hk, hstable⟩ := ((eventually_ge_atTop n).and stable).exists
  have hn : n ≤ φ k + 1 := (hk.trans (hm.id_le k)).trans (Nat.le_succ _)
  let π := ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ n))
  refine ⟨π.mapMatrix.toMonoidHom.comp (g (φ k)), fun x => ?_, fun h x => ?_⟩
  · ext i j
    change PadicInt.toZModPow n (y x i j) = π (g (φ k) x i j)
    rw [hstable, ← PadicInt.zmod_cast_comp_toZModPow _ _ hn, RingHom.comp_apply, hz]
  · rw [← hg (φ k)]
    ext i j
    have e : (ZMod.castHom h (ZMod p)).comp π =
        ZMod.castHom (dvd_pow_self p (by simp)) (ZMod p) := Subsingleton.elim _ _
    exact DFunLike.congr_fun e (g (φ k) x i j)

/-- Lifting implies the same faithful dimension is available over ℂ. -/
theorem tameComplex (ht : ¬ p ∣ Nat.card T) (ρ : T →* Matrix I I (ZMod p))
    (hi : Injective ρ) : ∃ f : T →* Matrix I I ℂ, Injective f := by
  obtain ⟨f, hf⟩ := liftLimit ht ρ
  choose g hg hg' using hf
  have he {M N : Matrix I I ℤ_[p]} (h : ∀ n, modM p n M = modM p n N) : M = N := by
    ext i j
    exact PadicInt.ext_of_toZModPow.mp fun n => Matrix.ext_iff.mpr (h n) i j
  let F : T →* Matrix I I ℤ_[p] :=
    ⟨⟨f, he (fun n => by rw [hg, map_one, map_one])⟩, fun x y => by
      change f _ = f _ * f _
      exact he (fun n => by rw [map_mul, hg, hg, hg, map_mul])⟩
  let : Algebra ℚ_[p] ℂ := Common.padicComplex ⟨p, Fact.out⟩
  let ι := (algebraMap ℚ_[p] ℂ).comp (algebraMap ℤ_[p] ℚ_[p])
  have hi' : Injective ι := (algebraMap ℚ_[p] ℂ).injective.comp Subtype.val_injective
  refine ⟨ι.mapMatrix.toMonoidHom.comp F, fun x y h => hi ?_⟩
  have h' : f x = f y := Matrix.ext (fun i j => hi' (Matrix.ext_iff.mpr h i j))
  rw [← hg' 1 (by simp), ← hg' 1 (by simp), ← hg, ← hg, h']

end

open Function CStarRing

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

private lemma unitarize {T I : Type} [Group T] [Finite T] [DecidableEq I] [Fintype I]
    (ρ : T →* Matrix I I ℂ) (hi : Injective ρ) :
    ∃ f : T →* Matrix I I ℂ, Injective f ∧ ∀ x, f x ∈ unitary (Matrix I I ℂ) := by
  have := Fintype.ofFinite T
  let A := ∑ x : T, star (ρ x) * ρ x
  have h : 1 ≤ A := by
    simpa using Finset.single_le_sum (f := fun x => star (ρ x) * ρ x)
      (fun _ _ => star_mul_self_nonneg _) (Finset.mem_univ 1)
  have hu : IsUnit A := by
    rw [← add_sub_cancel 1 A]
    exact (Matrix.PosDef.one.add_posSemidef
      (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))).isUnit
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (zero_le_one.trans h)
  rw [hb, IsUnit.mul_iff] at hu
  have hconj x : star (ρ x) * A * ρ x = A := by
    dsimp [A]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_equiv (Equiv.mulRight x) (by simp) (fun i _ => ?_)
    simp [mul_assoc]
  let f x := (b * ρ x) * (↑(hu.2.unit⁻¹) : Matrix I I ℂ)
  have e x : f x * b = b * ρ x := by
    have : (↑(hu.2.unit⁻¹) : Matrix I I ℂ) * b = 1 := hu.2.unit.inv_val
    unfold f; rw [mul_assoc, this, mul_one]
  let F : T →* Matrix I I ℂ :=
    { toFun := f
      map_one' := hu.2.mul_right_cancel (by rw [e, map_one, mul_one, one_mul])
      map_mul' x y := hu.2.mul_right_cancel (by
        rw [e, map_mul, mul_assoc (f x), e, ← mul_assoc (f x), e, mul_assoc]) }
  refine ⟨F, fun x y hx => hi <| hu.2.mul_left_cancel ?_, fun x => ?_⟩
  · change f x = f y at hx
    rw [← e, ← e, hx]
  have hI : star (f x) * f x = 1 := by
    apply hu.1.mul_left_cancel
    apply hu.2.mul_right_cancel
    calc
      _ = star (f x * b) * (f x * b) := by rw [star_mul (f x) b]; simp only [mul_assoc]
      _ = star (ρ x) * A * ρ x := by rw [e, star_mul, hb]; simp only [mul_assoc]
      _ = _ := by rw [hconj, mul_one, hb]
  exact Unitary.mem_iff.mpr ⟨hI, mul_eq_one_comm.mp hI⟩

section
variable {R T : Type} [CStarAlgebra R] [Group T] [Finite T]

private lemma norm_increase (x : R) (hx : 0 < ‖x - 1‖) (h : ‖x - 1‖ < 1) :
    ‖x - 1‖ < ‖x * x - 1‖ := by
  have hsq := norm_mul_le (x - 1) (x - 1)
  have hsub := norm_sub_le (x * x - 1) ((x - 1) * (x - 1))
  have e : x * x - 1 - (x - 1) * (x - 1) = (2 : ℂ) • (x - 1) := by
    rw [two_smul]; noncomm_ring
  rw [e, norm_smul, Complex.norm_ofNat] at hsub
  linarith [mul_lt_mul_of_pos_right h hx]

private lemma commute_small (f : T →* R) (hi : Injective f)
    (hu : ∀ x, f x ∈ unitary R) :
    ∀ x, ‖f x - 1‖ < 1 / 3 → ∀ y, ‖f y - 1‖ < 1 / 3 → x * y = y * x := by
  let d x := ‖f x - 1‖
  have corr {x y z : T} (e : x * y = z * (y * x)) :
      d z = ‖f x * f y - f y * f x‖ := by
    unfold d
    rw [← norm_mul_mem_unitary _ (hu (y * x)), sub_mul, ← map_mul, ← e,
      one_mul, map_mul, map_mul]
  have pos {x : T} (h : x ≠ 1) : 0 < d x :=
    norm_pos_iff.mpr (sub_ne_zero.mpr ((map_one f) ▸ hi.ne h))
  by_contra! h
  obtain ⟨x, ⟨hx, y, hy, hne⟩, hmin⟩ := Set.exists_min_image
    {x | d x < 1 / 3 ∧ ∃ y, d y < 1 / 3 ∧ x * y ≠ y * x} d (Set.toFinite _) h
  have hxp : 0 < d x := pos (by rintro rfl; simp at hne)
  let z := x * y / (y * x)
  have ez : x * y = z * (y * x) := (div_mul_cancel ..).symm
  have hz : d z < d x := by
    rw [corr ez, show f x * f y - f y * f x =
      (f x - 1) * (f y - 1) - (f y - 1) * (f x - 1) by noncomm_ring]
    refine (norm_sub_le ..).trans_lt ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans_lt ?_)
    change d x * d y + d y * d x < d x
    linarith [mul_lt_mul_of_pos_left hy hxp]
  have hzx : Commute x z := by
    by_contra h
    exact hz.not_ge (hmin z ⟨hz.trans hx, x, hx, Ne.symm h⟩)
  have ez' (k : ℕ) : x ^ k * y = z ^ k * (y * x ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, (hzx.pow_right _).eq, mul_assoc,
        ← mul_assoc x y, ez, pow_succ z]
      simp only [mul_assoc]
  have dz (k : ℕ) : d (z ^ k) < 1 := by
    rw [corr (ez' k)]
    let X := f (x ^ k)
    rw [show X * f y - f y * X = X * (f y - 1) - (f y - 1) * X by noncomm_ring]
    apply (norm_sub_le ..).trans_lt
    rw [norm_mem_unitary_mul _ (hu _), norm_mul_mem_unitary _ (hu _)]
    change d y + d y < 1
    linarith
  obtain ⟨_, ⟨k, rfl⟩, hmax⟩ := Set.exists_max_image (Set.range (fun k : ℕ => z ^ k)) d
    (Set.toFinite _) (Set.range_nonempty _)
  have hp : 0 < d (z ^ k) :=
    (pos (show z ≠ 1 from div_ne_one.mpr hne)).trans_le (hmax z ⟨1, pow_one z⟩)
  apply (norm_increase _ hp (dz k)).not_ge
  rw [← map_mul, ← pow_add]
  exact hmax _ (Set.mem_range_self _)

end

private lemma jordanCompact (R : Type) [CStarAlgebra R] [ProperSpace R] :
    ∃ B : ℕ, ∀ (T : Type) [Group T] [Finite T] (f : T →* R),
      Injective f → (∀ x, f x ∈ unitary R) →
      ∃ H : Subgroup T, IsMulCommutative H ∧ H.index ≤ B := by
  obtain ⟨S, -, hfin, hcov⟩ := (isCompact_closedBall (0 : R) ‖(1 : R)‖).finite_cover_balls
    (show (0 : ℝ) < 1 / 6 by norm_num)
  refine ⟨Nat.card S, fun T _ _ f hi hu => ?_⟩
  have := hfin.to_subtype
  have hclose x : ∃ s : S, dist (f x) s < 1 / 6 := by
    have hx : f x ∈ Metric.closedBall 0 ‖(1 : R)‖ := by
      simpa using (norm_mem_unitary_mul (1 : R) (hu x)).le
    obtain ⟨s, hs, he⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact ⟨⟨s, hs⟩, he⟩
  choose c hc using hclose
  let H := Subgroup.closure {x | ‖f x - 1‖ < 1 / 3}
  refine ⟨H, Subgroup.isMulCommutative_closure ?_, ?_⟩
  · intro x hx y hy _
    exact commute_small f hi hu x hx y hy
  apply Nat.card_le_card_of_injective (fun x : T ⧸ H => c (Quotient.out x))
  intro x y hxy
  rw [← Quotient.out_eq x, ← Quotient.out_eq y]
  apply QuotientGroup.eq.mpr
  set a := Quotient.out x
  set b := Quotient.out y
  apply Subgroup.subset_closure
  change ‖f _ - 1‖ < 1 / 3
  rw [← norm_mem_unitary_mul _ (hu a), mul_sub, ← map_mul, mul_one, mul_inv_cancel_left,
    ← dist_eq_norm]
  apply (dist_triangle _ (c b).val _).trans_lt
  change c a = c b at hxy
  have ha := hc a
  rw [hxy, dist_comm] at ha
  linarith [hc b]

/-- Uniform Jordan bound on tame quotients in residual characteristic. -/
theorem jordan (n : ℕ) :
    ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V]
      [Module (ZMod p) V] [FiniteDimensional (ZMod p) V], Module.finrank (ZMod p) V = n →
      ∀ (Γ : Subgroup (V ≃ₗ[ZMod p] V)) (Q : Type) [Group Q] (φ : Γ →* Q),
        Surjective φ → (¬ p ∣ Nat.card Q) →
        ∃ H : Subgroup Q, IsMulCommutative H ∧ H.index ≤ B := by
  let : CStarAlgebra (Matrix (Fin n) (Fin n) ℂ) := { }
  obtain ⟨B, hB⟩ := jordanCompact (Matrix (Fin n) (Fin n) ℂ)
  refine ⟨B, fun p _ V _ _ _ hn Γ Q _ φ hφ hq => ?_⟩
  have : Finite V := Module.finite_of_finite (ZMod p)
  have : Finite (V ≃ₗ[ZMod p] V) := Finite.of_injective _ DFunLike.coe_injective
  obtain ⟨T, _, i, ht, hi, hsurj⟩ := tameCover φ hφ hq
  have : Finite T := Finite.of_injective _ hi
  let b := Module.finBasisOfFinrankEq _ _ hn
  let ρ : T →* Matrix (Fin n) (Fin n) (ZMod p) :=
    { toFun := fun x => LinearMap.toMatrix b b (i x).val.toLinearMap
      map_one' := by rw [map_one]; exact LinearMap.toMatrix_one ..
      map_mul' x y := by rw [map_mul]; exact LinearMap.toMatrix_mul .. }
  have hi' : Injective ρ :=
    (LinearMap.toMatrix b b).injective.comp (LinearEquiv.toLinearMap_injective.comp
      (Subtype.val_injective.comp hi))
  obtain ⟨f, hf⟩ := tameComplex ht ρ hi'
  obtain ⟨g, hg, hu⟩ := unitarize f hf
  obtain ⟨H, hc, hb⟩ := hB T g hg hu
  refine ⟨H.map (φ.comp i), ?_,
    (Nat.le_of_dvd (by unfold Subgroup.index; exact Nat.card_pos)
      (H.index_map_dvd hsurj)).trans hb⟩
  infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage
