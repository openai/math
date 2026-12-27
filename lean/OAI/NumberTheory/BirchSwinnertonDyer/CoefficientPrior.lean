module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Parabola.Parabola
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Saturation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.TowerAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.J.ArithmeticAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.J.DescentAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Lie
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complement

/-!
# The first quadratic layer, prior to finiteness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.VII

open CategoryTheory Common Parabola
open BSDSpec.Abelian BSDSpec.P8.VII

/-! ## Geometric simplicity -/

local notation "L" => AlgebraicClosure ℚ
local notation "JL" => J.bc (algebraMap ℚ L)

private lemma id_ne_zero : 𝟙 (JL).toGS ≠ 0 := by
  have d : 0 < Module.finrank L (JL).Lie := by
    rw [GS.finrank_lie]
    rw [AV.dim_bc, J.dim_eq]
    decide
  have : Nontrivial (JL).Lie := Module.nontrivial_of_finrank_pos d
  obtain ⟨x,hx⟩ := exists_ne (0 : (JL).Lie)
  intro e
  apply hx
  ext1
  exact congr($(e).app (algebraMap L _) x.val)

private lemma endos (u : J.spec.over L ⟶ J.spec.over L) :
    ∃! n : ℤ, u = n • 𝟙 _ := by
  obtain ⟨u, rfl⟩ := GS.spec_surjective (X := (JL).toGS) (Y := (JL).toGS) u
  obtain ⟨n,hn⟩ := J.end_integer u
  have := GS.hom_isAddTorsionFree (JL).toGS (JL).toGS
  refine ⟨n, congrArg GS.NatHom.spec hn, fun m hm => ?_⟩
  exact (smul_left_inj id_ne_zero).mp ((GS.spec_injective hm).symm.trans hn)

private lemma simple_av (A : AV L) (f : A.Hom (JL)) (hf : f ≠ 0) :
    Function.Surjective (f.app (.id _)) := by
  obtain ⟨n,hn,g,h⟩ := AV.exists_quasinverse f
  obtain ⟨m,e⟩ : ∃ m : ℤ, g ≫ f = m • 𝟙 (JL).toGS := J.end_integer (g ≫ f)
  have := GS.hom_isAddTorsionFree A.toGS (JL).toGS
  have : m = ↑n := (smul_left_inj hf).mp (by
    rw [e, Preadditive.comp_zsmul, Category.comp_id f] at h
    rwa [natCast_zsmul])
  rw [this, natCast_zsmul] at e
  intro x
  have : NeZero (n : L) := ⟨by exact_mod_cast hn.ne'⟩
  obtain ⟨y, rfl⟩ := (JL).surjective_nsmul (.id L) n x
  exact ⟨_, congr($(e).app (.id L) y)⟩

private lemma simple (A : Points L) (f : A ⟶ J.spec.over L) (a : A.IsAV) (hf : f ≠ 0) :
    Function.Surjective (f.app (.id _)) := by
  obtain ⟨g, rfl⟩ := GS.spec_surjective (X := a.av.toGS) (Y := (JL).toGS) f
  exact simple_av _ g (fun e => hf (congrArg _ e))

/-! ## First layer -/

variable {F : Type} [Field F] [NumberField F]

lemma no_torsion (h : InTower F) : IsAddTorsionFree (J.pts F) :=
  J.torsionFree (story.galois h)

lemma embeds (h : InTower F) : Nonempty (F →ₐ[ℚ] ℚ_[2]) := by
  let := Places.canonical F
  rcases (room h).doors (show FPlace ℚ from (⟨2, by decide⟩ : Nat.Primes)) with e|d
  · exact e
  · exact (d.2.1 rfl).elim

lemma exists_flip {t : F} [IsGalois ℚ F] (ht : t ^ 2 = 41) :
    ∃ τ : Gal(F/ℚ), τ ≠ 1 ∧ τ t = -t := by
  have : ¬ ∀ τ : Gal(F/ℚ), τ t = t := by
    intro h
    obtain ⟨x,rfl⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed t).mpr h)
    have e : IsSquare (41 : ℕ) := Rat.isSquare_natCast_iff.mp ⟨x, (algebraMap ℚ F).injective (by
      rwa [map_natCast, map_mul, ← sq, eq_comm])⟩
    obtain ⟨n,hn⟩ := e
    rcases le_or_gt n 6 with a|a
    · have := Nat.mul_le_mul a a
      omega
    · have := Nat.mul_le_mul a a
      omega
  obtain ⟨τ,h⟩ := not_forall.mp this
  exact ⟨τ, by rintro rfl; exact h rfl,
    (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, ht, map_ofNat])).resolve_left h⟩

open scoped Analytic in
private lemma dyad : ∃ l : J.pts ℚ_[2] →+ ℤ_[2], ContinuousDyadic J.spec l ∧ l P = 1 := by
  obtain ⟨l,h,e⟩ := J.dyadic
  refine ⟨l, ?_, e⟩
  intro S _ f x Z _ i hi hc
  exact h.comp (Sch.continuous_family (X := J.space) x i hi hc)

lemma ray [Places F] (h : InTower F) : Ray J F := by
  have := (story.galois h).1
  have := J.torsionFree (F := ℚ) (story.galois ⟨algebraMap ℚ tower⟩)
  have := J.principal
  exact (room h).ray (story.galois h).2 (fun x hx => smul_eq_zero.mp hx |>.resolve_left (by decide))
    J.card_sel J.pol (J.pol.degree_one.symm ▸ odd_one)

lemma odd_P (h : InTower F) : ¬ ∃ x : J.pts F, (2 : ℕ) • x = P := by
  obtain ⟨i⟩ := embeds h
  obtain ⟨l,-,hl⟩ := dyad
  rintro ⟨x,hx⟩
  rw [← P_map i, ← hx, map_nsmul, map_nsmul] at hl
  exact zero_ne_one' (ZMod 2) (by
    simpa [map_ofNat, show (2 : ZMod 2) = 0 by decide] using congrArg PadicInt.toZMod hl)

lemma sweep_R [IsGalois ℚ F] (d : Module.finrank ℚ F = 2)
    {τ : Gal(F/ℚ)} (ne : τ ≠ 1) {t : F} (e : τ t = -t) (χ : Chars F ℚ) :
    sweep (conjug J) χ (R t) = R t + (χ τ : ℤ) • R (-t) := by
  classical
  have he : ({1, τ} : Finset Gal(F/ℚ)) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      simp [ne.symm, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, d])
  rw [sweep_apply, ← he, Finset.sum_insert (by simpa using ne.symm), Finset.sum_singleton]
  have eq (g : Gal(F/ℚ)) : conjug J g (R t) = R (g t) := R_map t g.toAlgHom
  simp [eq, e]

lemma signal [Places F] [IsGalois ℚ F] (h : InTower F) (d : Module.finrank ℚ F = 2)
    {t : F} (ht : t ^ 2 = 41) : (ray h).Signal (project (R t)) := by
  obtain ⟨τ,ne,e⟩ := exists_flip ht
  apply (ray h).signal_if
  simpa [sweep_R d ne e, R_add ht] using! odd_P h

/-- To upgrade an orbit basis at two to an integral basis, in the
rank-one character situation, it suffices to exclude ≥3-divisibility
of each character sweep. -/
private lemma integral_basis
    {G M : Type} [Group G] [Fintype G] [AddCommGroup M]
    {u : G → M →+ M} (a : Acts u)
    {Q} (hQ : Axes u Q) {x} (hx : NormalAt u 2 x)
    (h : ∀ χ (n : ℕ), 3 ≤ n → ∀ y, n • y ≠ sweep u χ x) :
    Function.Bijective (spin ℤ u x) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun d hd =>
    funext ((Fintype.linearIndependent_iff.mp hx.1) d hd), ?_⟩
  let H := spun u x
  have e (χ) (z : M) : ∃ b : ℤ, b • Q χ = sweep u χ z :=
    show _ ∈ AddSubgroup.zmultiples (Q χ) from (hQ χ).1.symm ▸ a.sweep_mem χ z
  -- Our span contains twice each axis
  have ha (χ) : (2 : ℕ) • Q χ ∈ H := by
    obtain ⟨b,hb⟩ := e χ x
    have lo : -2 ≤ b := by
      by_contra! hn
      apply h χ (-b).toNat (by omega) (-(Q χ))
      rw [← hb, ← natCast_zsmul, Int.toNat_of_nonneg (by omega), neg_smul_neg]
    have hi : b ≤ 2 := by
      by_contra! hn
      apply h χ b.toNat (by omega) (Q χ)
      rw [← hb, ← natCast_zsmul, Int.toNat_of_nonneg (by omega)]
    have ne : b ≠ 0 := by
      rintro rfl
      exact h χ 3 le_rfl 0 (by rw [← hb, zero_smul, smul_zero])
    obtain ⟨t,ht⟩ : b ∣ 2 := by interval_cases b <;> first | contradiction | decide
    rw [← natCast_zsmul, Nat.cast_ofNat, ht, mul_comm, mul_smul, hb]
    exact H.zsmul_mem (sweep_mem_spun u x χ) _
  -- Quotient killed by power of two; odd index
  have hall (y) : (2 * Nat.card G) • y ∈ H := by
    rw [mul_smul, ← a.sum_sweep y, Finset.smul_sum]
    apply H.sum_mem
    intro χ _
    obtain ⟨b,hb⟩ := e χ y
    rw [← hb, smul_comm]
    exact H.zsmul_mem (ha χ) _
  have co : (2 * Nat.card G).Coprime H.index := by
    have ho : Odd H.index := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hx.2)
    obtain ⟨m,hm⟩ := a.binary.card
    rw [hm, ← pow_succ']
    exact ho.coprime_two_left.pow_left _
  obtain ⟨r,s,eq⟩ := co.isCoprime
  intro y
  change y ∈ (spin ℤ u x).range
  rw [← spun_eq, ← one_smul ℤ y, ← eq, add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
  exact H.add_mem (H.zsmul_mem (hall y) _) (H.zsmul_mem (H.nsmul_index_mem y) _)

lemma orbit_basis [IsGalois ℚ F] (h : InTower F) (d : Module.finrank ℚ F = 2)
    {t : F} (ht : t ^ 2 = 41) :
    Function.Bijective (spin ℤ (conjug J (F := F)) (R t)) := by
  obtain ⟨τ,ne,e⟩ := exists_flip ht
  let := Places.canonical F
  have s := signal h d ht
  have := no_torsion h
  have bij : Function.Bijective (project (M := J.pts F)) := by
    obtain ⟨l,hl⟩ := through_project (AddMonoidHom.id (J.pts F))
    exact ⟨Function.LeftInverse.injective (g := l) (DFunLike.congr_fun hl), onto_project⟩
  have i : Intertwines (conjug J (F := F)) (move J) project := fun _ _ => rfl
  apply (bij.of_comp_iff' _).mp
  erw [show project ∘ spin ℤ (conjug J (F := F)) (R t) =
      spin ℤ (move J (F := F)) (project (R t)) from funext fun c => by
        rw [Function.comp_apply, spin_apply, map_sum, spin_apply]
        simp_rw [map_zsmul]; rfl]
  obtain ⟨Q,hQ⟩ := s.woven.axes
  apply integral_basis s.full.lattice hQ s.normal
  intro χ n hn y
  obtain ⟨y,rfl⟩ := onto_project y
  rw [← i.sweep, ← map_nsmul, Ne]
  erw [bij.injective.eq_iff, sweep_R d ne e]
  have H := Twice.primitive h d ht e hn y
  rcases Int.units_eq_one_or (χ τ) with hχ|hχ
  · simpa [hχ, R_add ht] using! H.left
  · simpa [hχ, sub_eq_add_neg] using! H.right

lemma demo (h : InTower F) (d : Module.finrank ℚ F = 2) (t : F) (ht : t ^ 2 = 41) :
    Demo J.spec J.α t := by
  have := (story.galois h).1
  let := Places.canonical F
  obtain ⟨τ,-,e⟩ := exists_flip ht
  have a := signal h d ht
  have b := a.woven.regular
  have g := (IsGalois.card_aut_eq_finrank ℚ F).trans d
  refine ⟨b, ?_, τ, R t, e, R_cutPoint t, ?_, a.outside (by rw [g]; decide), a.normal, orbit_basis h d ht⟩
  · have eq := b.lattice.index
    rw [g] at eq
    nlinarith
  · exact (congrArg (R t + ·) ((R_map t τ.toAlgHom).trans (congrArg R e))).trans
      ((R_add ht).trans (P_map (Algebra.ofId ℚ F)).symm)

theorem first : First J.spec J.α where
  story := story
  av := J.spec_isAV
  dim := (lieBasis_iff _ _).mpr J.dim_eq
  jac := J.isJac
  endos := endos
  simple := simple
  sel C := (Nat.card_congr (J.specSelLev C 2).toEquiv).trans J.card_sel
  dyad := by
    obtain ⟨l,h,e⟩ := dyad
    exact ⟨l,h,(congrArg l (P_map (Algebra.ofId ℚ ℚ_[2]))).trans e⟩
  points h := ⟨no_torsion h, embeds h⟩
  demo := demo

end BSD.P8.VII

open BSD.P8.VII

theorem BSDSpec.P8.VII.prior : Prior := ⟨_, _, first⟩

end OAI.NumberTheory.BirchSwinnertonDyer
