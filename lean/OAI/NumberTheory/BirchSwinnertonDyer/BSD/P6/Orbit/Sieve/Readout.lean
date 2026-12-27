module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Tally
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Mass

/-!
# The zeta quotient
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve

open NumberField Function Filter

variable {K L : Type} [Field K] [Field L]
variable {G : Type} [CommGroup G]
variable [Algebra K L] [Fintype G]
open scoped Classical

open InfinitePlace

section Characters

@[expose] def shutter (f : Ch G → ℝ) (J : Subgroup G) : ℝ :=
  ∏ ξ : Away (Ch G), if J ≤ ξ.val.ker then f ξ.val else 1

lemma ie_shutter (f : Ch G → ℝ) (hne : ∀ ξ, ξ ≠ 1 → f ξ ≠ 0)
    (a b : G) :
    ie a b (shutter f) = part (Pick a b) f := by
  unfold shutter
  rw [ie_prod a b (fun ξ : Away (Ch G) => fun J => if J ≤ ξ.val.ker then f ξ.val else 1)]
  symm
  refine Fintype.prod_of_injective
    (fun ξ => ⟨_, ξ.property.ne⟩) ?_ _ _ ?_ ?_
  · intro ξ η e
    have h := congrArg Subtype.val e
    exact Subtype.ext h
  · rintro ⟨ξ, hξ⟩ hx
    simp only [ie, bot_le, ↓reduceIte, sup_le_iff, Subgroup.zpowers_le, MonoidHom.mem_ker]
    by_cases ha : ξ a = 1
    · by_cases hb : ξ b = 1 <;> simp [ha, hb, hne ξ hξ]
    by_cases hb : ξ b = 1
    · simp [ha, hb, hne ξ hξ]
    exact (hx ⟨⟨_, ha, hb⟩, rfl⟩).elim
  · rintro ⟨ξ, ha, hb⟩
    simp [ie, Subgroup.zpowers_le, ha, hb]

variable (J : Subgroup G)

@[expose] def inflate (ξ : Ch (G ⧸ J)) : Ch G := ξ.comp (QuotientGroup.mk' J)

omit [Fintype G] in
lemma inflate_inj : Injective (inflate J) := by
  intro ξ η e
  apply MonoidHom.ext
  intro g
  induction g using QuotientGroup.induction_on with
  | _ g => exact DFunLike.congr_fun e g

omit [Fintype G] in
lemma inflate_ne (ξ : Ch (G ⧸ J)) : inflate J ξ ≠ 1 ↔ ξ ≠ 1 :=
  not_congr ((inflate_inj J).eq_iff (a := ξ) (b := 1))

lemma shutter_eq (f : Ch G → ℝ) :
    shutter f J = ∏ ξ : Away (Ch (G ⧸ J)), f (inflate J ξ) := by
  symm
  refine Fintype.prod_of_injective
    (fun ξ => ⟨inflate J ξ, (inflate_ne J _).mpr ξ.property⟩) ?_ _ _ ?_ ?_
  · intro ξ η e
    exact Subtype.ext (inflate_inj J (congrArg Subtype.val e))
  · rintro ⟨ξ, hξ⟩ hx
    refine _root_.ite_eq_right (fun h => hx ?_)
    let η := QuotientGroup.lift J ξ h
    have e : inflate J η = ξ := MonoidHom.ext fun _ => rfl
    exact ⟨⟨η, (inflate_ne J _).mp (e.symm ▸ hξ)⟩, Subtype.ext e⟩
  · intro ξ
    refine (_root_.ite_eq_left (fun g hg => ?_)).symm
    change ξ.val (g : G ⧸ J) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr hg, map_one]

omit [Fintype G] in
private def comb (g : G) : J ≃ {x : G // (x : G ⧸ J) = (g : G ⧸ J)} where
  toFun x := ⟨g * x, (QuotientGroup.eq.mpr (by simp)).symm⟩
  invFun y := ⟨g⁻¹ * y.val, QuotientGroup.eq.mp y.property.symm⟩
  left_inv _ := Subtype.ext (inv_mul_cancel_left _ _)
  right_inv _ := Subtype.ext (mul_inv_cancel_left _ _)

end Characters

namespace Ledge

variable {σ : G ≃* Gal(L/K)} {J : Subgroup G} {F : IntermediateField K L}
  {τ : G ⧸ J ≃* Gal(F/K)} (h : Ledge σ J F τ)
include h

variable (w : InfinitePlace L) (y : Lˣ)

lemma logVec_norm (hw : w.IsUnramified K) (g : G) :
    logVec τ (w.comap (algebraMap F L)) (normU F y) g =
      ∑ x : J, logVec σ w y (g * x.val) := by
  unfold logVec
  rw [comap_apply, (hw.of_restrictScalars F).eq]
  change _ * Real.log (w (τ (g : G ⧸ J) (Algebra.norm F (y : L)))) = _
  rw [h.aligns, h.norm, map_prod, map_prod, Real.log_prod, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul σ, AlgEquiv.mul_apply]
  · intro x _
    simp

lemma tone_norm (hw : w.IsUnramified K) (ξ : Ch (G ⧸ J)) :
    tone τ (w.comap (algebraMap F L)) ξ (normU F y) = tone σ w (inflate J ξ) y := by
  unfold tone coeff
  conv_rhs => rw [← Fintype.sum_fiberwise (fun x : G => (x : G ⧸ J))]
  refine Finset.sum_congr rfl fun g _ => ?_
  induction g using QuotientGroup.induction_on with
  | _ g =>
    rw [h.logVec_norm w y hw, Complex.ofReal_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (comb J g) _ _ fun x => ?_
    have e : inflate J ξ (comb J g x) = ξ g := congrArg ξ (comb J g x).property
    rw [e]
    rfl

variable [IsGalois K L] [IsGalois K F] (j : L →ₐ[K] AlgebraicClosure K)

lemma project_down (g : GalAbs K) :
    project τ (j.comp F.val) g = (project σ j g : G ⧸ J) := by
  apply τ.injective
  change τ (τ.symm _) = _
  rw [MulEquiv.apply_symm_apply]
  apply AlgEquiv.ext
  intro x
  apply (j.comp F.val).injective
  refine (GalAbs.quotient_apply (j.comp F.val) g x).trans ?_
  change g (j x) = j (τ (project σ j g : G ⧸ J) x)
  rw [h.aligns]
  change _ = j (σ (σ.symm (GalAbs.quotient j g)) x)
  rw [MulEquiv.apply_symm_apply, GalAbs.quotient_apply]

variable [NumberField K] [NumberField L] [Subsingleton (InfinitePlace K)]
variable (p : Nat.Primes) (hp : p.val.Coprime (Nat.card G)) (hw : w.IsUnramified K)
include hp hw

lemma fixed_volume (ξ : Ch (G ⧸ J)) (hne : ξ ≠ 1) :
    volume σ w p (Rill.rise L).range (inflate J ξ) =
      volume τ (w.comap (algebraMap F L)) p (Rill.rise (↥F)).range ξ := by
  have s := all_roll σ w p hp hw
  have t := all_roll τ _ p (hp.of_dvd_right J.card_quotient_dvd_card) (hw.comap F)
  have hη := (inflate_ne J ξ).mpr hne
  unfold volume
  congr 1
  apply le_antisymm
  · obtain ⟨x, hx, e⟩ := s.get _ hη
    rw [← e, ← h.tone_norm w x hw]
    exact t.le _ hne (rise_norm hx)
  · obtain ⟨x, hx, e⟩ := t.get _ hne
    have hu : normU F (un (algebraMap F L) x) = x ^ Nat.card J :=
      Units.ext (h.norm_algebraMap _)
    have hf := s.le _ hη (rise_un (algebraMap F L) hx)
    rwa [← h.tone_norm w _ hw, hu, tone_pow, map_mul,
      tint_nat p (hp.of_dvd_right J.card_subgroup_dvd_card), one_mul, e] at hf

end Ledge

variable [NumberField K] [NumberField L] [Subsingleton (InfinitePlace K)] [IsGalois K L]

/-- Magnitude of zeta lead, in cleared completion normalization with factor
2 removed per archimedean place. -/
@[expose] def lead (L : Type) [Field L] [NumberField L] : ℝ :=
  token L 1 / 2 ^ Fintype.card (InfinitePlace L)

lemma lead_eval :
    lead L = Units.regulator L * classNumber L / Units.torsionOrder L := by
  rw [lead, token_one]
  field_simp

section

variable (σ : G ≃* Gal(L/K)) (j : L →ₐ[K] AlgebraicClosure K)
variable (w : InfinitePlace L)

/-- Magnitude of one-dimensional zeta factor. -/
@[expose] def half (ξ : Ch G) := token K (ξ.comp (project σ j)) / 2

omit [Fintype G] [NumberField L] [Subsingleton (InfinitePlace K)] in
lemma half_ne (ξ : Ch G) : half σ j ξ ≠ 0 :=
  (div_pos (token_pos _ _) (by norm_num)).ne'

lemma half_prod (hw : w.IsUnramified K) :
    ∏ ξ, half σ j ξ = lead L := by
  rw [lead]
  unfold half
  rw [Finset.prod_div_distrib, prod_token, Finset.prod_const, Finset.card_univ,
    card_Ch, Fintype.card_congr (places σ w hw), token_one]

end

namespace Book

variable {σ : G ≃* Gal(L/K)} (B : Book σ)
variable (a b : G) (j : L →ₐ[K] AlgebraicClosure K)
variable (w : InfinitePlace L) (hw : w.IsUnramified K)
include hw

/-- Exact zeta quotient for selected factors. -/
lemma half_quotient :
    part (Pick a b) (half σ j) = ie a b (fun J => lead (B.field J)) := by
  have E (J : Subgroup G) :
      lead (B.field J) = half σ j 1 * shutter (half σ j) J := by
    have e (ξ : Ch (G ⧸ J)) :
        half (B.action J) (j.comp (B.field J).val) ξ = half σ j (inflate J ξ) := by
      unfold half
      congr 2
      exact MonoidHom.ext fun g => congrArg ξ ((B.ledge J).project_down j g)
    rw [← half_prod (B.action J) (j.comp (B.field J).val) _ (hw.comap (B.field J)),
      Fintype.prod_eq_mul_prod_subtype_ne _ 1, shutter_eq]
    simp only [e]; rfl
  rw [funext E, ie_mul, ie_const _ _ (half_ne σ j 1),
    ie_shutter _ (fun _ _ => half_ne σ j _), one_mul]

variable (p : Nat.Primes) (hp : p.val.Coprime (Nat.card G))
include hp

/-- Matching quotient for regulator determinants (in p-cost). -/
lemma register_quotient :
    register σ w a b p = ie a b (fun J => cost p (Units.regulator (B.field J))) := by
  rw [register, ← ie_shutter _ (all_roll σ w p hp hw).ne]
  apply congrArg (ie a b)
  funext J
  have t := all_roll (B.action J) _ p (hp.of_dvd_right J.card_quotient_dvd_card)
    (hw.comap (B.field J))
  rw [← t.product, shutter_eq]
  exact Finset.prod_congr rfl fun ξ _ =>
    (B.ledge J).fixed_volume w p hp hw ξ ξ.property

lemma lead_cost (ht : ∀ n : ℕ, ∀ x ∈ T L (p.val^n), mask (ride (p.val^n) σ) a b x = 0) :
    cost p (ie a b (fun J => lead (B.field J))) / register σ w a b p =
      ie a b (fun J => cost p (classNumber (B.field J))) := by
  have e (f : Subgroup G → ℝ) : cost p (ie a b f) = ie a b (fun J => cost p (f J)) := by
    simp only [ie, map_div₀]
  have nr : register σ w a b p ≠ 0 :=
    part_ne (Pick a b) _ (fun _ hk => (all_roll σ w p hp hw).ne _ hk.ne)
  rw [e]
  simp only [lead_eval, map_div₀, map_mul]
  rw [ie_div, B.torsion_cancel hp a b ht, div_one, ie_mul,
    ← B.register_quotient a b w hw p hp, mul_comm, mul_div_cancel_right₀ _ nr]

end Book

lemma lead_ne : lead L ≠ 0 := div_ne_zero (token_pos _ _).ne' (by positivity)

/-- The exact log determinant (in magnitude) up to a possible explicit
unit-cost correction gives the equality of projected indices. -/
theorem balance_of_quotient (σ : G ≃* Gal(L/K)) (w : InfinitePlace L)
    (hw : w.IsUnramified K)
    (p : Nat.Primes) (hp : p.val.Coprime (Nat.card G))
    (a b : G)
    (ht : ∀ n : ℕ, ∀ x ∈ T L (p.val^n), mask (ride (p.val^n) σ) a b x = 0)
    {y} (hy : y ∈ (Rill.rise L).range)
    {k} (hk : p.val.Coprime k)
    {localFactor : ℝ} (hu : cost p localFactor = 1)
    (hd : ∀ B : Book σ, ‖(drum σ w (Pick a b) y k).det‖ =
      ie a b (fun J => lead (B.field J)) * localFactor) :
    Balances p σ a b y := by
  obtain ⟨B⟩ := book_nonempty σ
  have nz : (drum σ w (Pick a b) y k).det ≠ 0 := by
    rw [← norm_ne_zero_iff, hd B]
    exact mul_ne_zero (div_ne_zero (div_ne_zero lead_ne lead_ne)
      (div_ne_zero lead_ne lead_ne)) ((map_ne_zero _).mp (hu.symm ▸ one_ne_zero))
  have d := drum_index σ w a b p hp hw ht hy hk nz
  rw [hd B, map_mul, hu, mul_one, B.lead_cost a b w hw p hp ht] at d
  obtain ⟨m, e⟩ := d.exists
  dsimp only at e
  let P := mask (ride (p.val^m) σ) a b
  refine ⟨((orbitY _ σ y).map P).relIndex ((U L _).map P), ?_⟩
  filter_upwards [d, B.tally hp a b] with n dy dc
  exact ⟨Nat.cast_injective (dy.trans e.symm), Nat.cast_injective (dc.trans e.symm)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve
