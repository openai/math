module
public import OAI.NumberTheory.BirchSwinnertonDyer.CoefficientPrior
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Places
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Taylor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.J.ArithmeticAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.TowerAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Example.Numbers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Area



public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.VII

open CategoryTheory Common BSDSpec.Abelian BSDSpec.P8.VII NumberField

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {χ : Chars F ℚ}

local notation "G" => Gal(F/ℚ)
local notation "U" => upper J F
local notation "d₀" => Module.finrank ℚ F


attribute [local instance] J.principal

lemma firm (h : InTower F) : Firm J F where
  toRoom := room h
  free := no_torsion h
  tame := J.tamagawa_eq_one
  toWoven := by
    have := (story.galois h).1
    exact (ray h).weave J.pol (J.pol.degree_one.symm ▸ odd_one)

def gramJ : GramPol J := J.pol.toGramPol.choose

namespace Compare

private lemma base : Firm J ℚ := firm ⟨algebraMap ℚ tower⟩

private lemma ell_base :
    ell J.spec = J.period * J.regulator * defect J :=
  gramJ.ell_formula base.tf base.tame

section
variable [IsGalois ℚ F]

private lemma period (h : InTower F) : (U).period = J.period ^ d₀ / discr F := by
  have := totallyReal h
  exact (firm h).period J.dim_eq

-- The relative result.
private lemma ratio (h : InTower F) (T : Family J F) :
    ell (U).spec / ell J.spec ^ d₀ =
      (∏ χ, (T χ).B.regulator) / (discr F * J.regulator ^ d₀) := by
  have r := firm h
  rw [(gramJ.bc (algebraMap ℚ F)).ell_formula r.free r.tame_upper, ell_base,
    period h, defect_upper, r.regulator gramJ T, mul_pow, mul_pow]
  have := J.period_ne_zero
  have := (defect_pos J).ne'
  field_simp

private def mark (A : AV ℚ) : ℝ :=
  (ell A.spec / ell J.spec) * (J.regulator / A.regulator)

-- Together with Euler factorization.
private lemma marks (h : InTower F) (T : Family J F) :
    ∏ χ, mark (T χ).B = (discr F : ℝ)⁻¹ := by
  have r := firm h
  unfold mark
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_div_distrib,
    ← r.ell_factor, Finset.prod_const, Finset.prod_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, r.b.card_char, IsGalois.card_aut_eq_finrank,
    ratio h T, ← r.regulator gramJ T]
  have := J.regulator_pos.ne'
  have := (U).regulator_pos.ne'
  field_simp

omit [Places F] [NumberField F] [IsGalois ℚ F] in
private lemma distinct {I : Type} [Group I] (φ ψ : I →* ℤˣ)
    (hφ : Function.Injective φ) (h : ψ ≠ φ) : ψ = 1 := by
  have neg (g : I) (hg : g ≠ 1) : φ g = -1 :=
    (Int.units_eq_one_or _).resolve_left (fun e => hg (hφ (e.trans (map_one φ).symm)))
  ext1 g
  change ψ g = 1
  by_contra hn
  have ng := neg g (by rintro rfl; exact hn (map_one _))
  apply h
  ext1 s
  by_cases e : s = 1
  · simp [e]
  rw [hφ ((neg s e).trans ng.symm), ng]
  exact (Int.units_eq_one_or _).resolve_left hn

private lemma isolate (h : InTower F) (t : Form J χ) (hi : Function.Injective χ) :
    mark t.B = (discr F : ℝ)⁻¹ := by
  have mJ : mark J = 1 := by
    rw [mark, div_self (ell_pos J).ne', div_self J.regulator_pos.ne', one_mul]
  have e (ψ : Chars F ℚ) :
      ∃ u : Form J ψ, (ψ = χ → u.B = t.B) ∧ (ψ ≠ χ → u.B = J) := by
    by_cases a : ψ = χ
    · subst ψ; exact ⟨t, fun _ => rfl, fun h => (h rfl).elim⟩
    obtain rfl := distinct χ ψ hi a
    exact ⟨trivialForm J, fun e => (a e).elim, fun _ => rfl⟩
  choose T hT hT' using e
  rw [← marks h T, Fintype.prod_eq_single χ, hT χ rfl]
  intro ψ h
  rw [hT' ψ h, mJ]
end

variable [IsGalois ℚ F]

private def Faithful (P : AV ℚ → ℤ → Prop) : Prop :=
  ∀ {L : Type} [Field L] [NumberField L] [Places L] [IsGalois ℚ L] {ψ : Chars L ℚ},
    InTower L → ∀ u : Form J ψ, Function.Injective ψ → P u.B (discr L)

omit [Places F] in
private lemma lower (h : InTower F) (t : Form J χ)
    (P : AV ℚ → ℤ → Prop) (hp : Faithful P)
    (L : Type) [Field L] [NumberField L] [Algebra L F]
    (ker : ∀ g : G, g ∈ χ.ker ↔ ∀ x, g (algebraMap L F x) = algebraMap L F x) :
    P t.B (discr L) := by
  have hl : InTower L := ⟨h.some.comp (algebraMap L F)⟩
  have := (story.galois hl).1
  let π : G →* Gal(L/ℚ) := AlgEquiv.restrictNormalHom L
  have onto : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective F
  have eq : π.ker = χ.ker := by
    ext g
    rw [ker]
    simp_rw [← g.restrictNormal_commutes, (algebraMap L F).injective.eq_iff]
    exact DFunLike.ext_iff
  obtain ⟨ψ, hψ⟩ := (π.liftOfSurjective onto).symm.surjective ⟨χ, eq.le⟩
  have e : ψ.comp π = χ := congrArg Subtype.val hψ
  have hi : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro g hg
    obtain ⟨g, rfl⟩ := onto g
    change g ∈ π.ker
    rwa [eq, ← e]
  obtain ⟨f, -, gal⟩ := t.descend ψ (DFunLike.congr_fun e)
  let := Places.canonical L
  exact hp hl ⟨t.B, f, gal⟩ hi

omit [Places F] in
private lemma test_faithful (h : InTower F) (t : Form J χ)
    (P : AV ℚ → ℤ → Prop) (hp : Faithful P) :
    P t.B (disc χ) := by
  let D := IntermediateField.fixedField χ.ker
  apply lower h t P hp D
  intro g
  rw [← show D.fixingSubgroup = χ.ker from IntermediateField.fixingSubgroup_fixedField _,
    D.mem_fixingSubgroup_iff]
  exact ⟨fun a x => a _ x.prop, fun a x hx => a ⟨x,hx⟩⟩

omit [Places F] in
private lemma tame (h : InTower F) (t : Form J χ) :
    ∀ v, t.B.tamagawa v = 1 :=
  test_faithful h t (fun B _ => ∀ v, B.tamagawa v = 1)
    (fun hl u hi => (firm hl).tame_form u hi)

omit [Places F] in
private lemma individual (h : InTower F) (t : Form J χ) :
    ell t.B.spec / ell J.spec = t.B.regulator / (disc χ * J.regulator) := by
  have m : mark t.B = (disc χ : ℝ)⁻¹ :=
    test_faithful h t (fun B d => mark B = (d : ℝ)⁻¹) isolate
  rw [mark, mul_div_assoc', div_eq_iff t.B.regulator_pos.ne'] at m
  rw [div_mul_eq_div_div, eq_div_iff J.regulator_pos.ne', m, inv_mul_eq_div]

private lemma twist_period (h : InTower F) (t : Form J χ) :
    t.B.period = J.period / disc χ := by
  have r := firm h
  obtain ⟨s, -⟩ := gramJ.twist t
  have i := individual h t
  rw [div_eq_iff (ell_pos J).ne', s.ell_formula (r.tfForm _) (tame h _), ell_base,
    defect_form t] at i
  have := J.regulator_pos.ne'
  have := t.B.regulator_pos.ne'
  have := (defect_pos J).ne'
  field_simp at i ⊢
  exact i

-- Transfer from absolute at the base. Does not need twist periods.
private lemma transfer (h : InTower F) (ex : Exact J.spec) (T : Family J F) :
    coeff (U).spec = (J.period ^ d₀ / discr F) *
      (∏ χ, ((T χ).B.regulator * (T χ).B.spec.shaOrder)) ∧
    ∀ χ, coeff (T χ).B.spec =
      (J.period / disc χ) * (T χ).B.regulator * (T χ).B.spec.shaOrder := by
  have e : ell J.spec = J.period * J.regulator := by
    rw [ell, div_eq_iff (sha_pos J).ne', ex, J.spec_period, J.spec_regulator]
  have := J.regulator_pos.ne'
  constructor
  · have a := ratio h T
    rw [div_eq_iff (pow_ne_zero _ (ell_pos J).ne'), e, mul_pow, ell,
      div_eq_iff (sha_pos U).ne'] at a
    rw [a, (firm h).order T, Nat.cast_prod, Finset.prod_mul_distrib]
    field_simp
  intro χ
  have a := individual h (T χ)
  rw [div_eq_iff (ell_pos J).ne', e, ell, div_eq_iff (sha_pos _).ne'] at a
  rw [a]
  field_simp

/-! ### Assembly -/

private def ts (T : Twists J.spec F) : Family J F := fun χ => model J (T χ)

omit [Places F] [IsGalois ℚ F] in
private lemma reg (t : Twist J.spec F χ) : t.B.regulator = (model J t).B.regulator :=
  (model J t).B.spec_regulator

private lemma layer (h : InTower F) : Layer J.spec gramJ.P.spec F := by
  have r := firm h
  let s := gramJ.bc (algebraMap ℚ F)
  have height x y :
      (gramJ.P.spec.bc (algebraMap ℚ F)).height x y = s.pairing x y :=
    s.P.spec_height x y
  exact {
    toRegular := r.regular
    clean := s.clean r.free r.tame_upper r.upperSharp
    splitting := r.splitting
    principal := s.principal
    stripe t := by
      obtain ⟨v, ⟨m⟩⟩ := gramJ.twist (model J t)
      exact ⟨v.P.spec, v.stripe (r.tfForm _) (tame h _) (r.formSharp _) (r.formRank _),
        ⟨m.spec⟩⟩
    orthogonal := by
      intro T χ ψ ne x y
      rw [height, ← model_point, ← model_point]
      exact gramJ.orthogonal (model J (T χ)) (model J (T ψ)) ne x y
    diagonal t x hx := by
      rw [height, reg, ← model_point]
      exact r.diag gramJ (model J t) (x := x) hx
    period := by
      rw [J.spec_period]
      exact (U).spec_period.trans (period h)
    twist_period t := by
      rw [J.spec_period]
      exact (model J t).B.spec_period.trans (twist_period h _)
    regulator T := by
      simp only [reg]
      exact (U).spec_regulator.trans (r.regulator gramJ (ts T))
    trivial t := by
      rw [reg, J.spec_regulator]
      exact r.regulator_trivial gramJ _
    product T := coeff_factor (ts T) r.b
    ratio T := by
      simp only [reg, J.spec_regulator]
      exact ratio h (ts T)
    ratio_twist t := by
      rw [reg, J.spec_regulator]
      exact individual h (model J t)
    shaOrder T := r.order (ts T)
    transfer ex T := by
      simp only [J.spec_period, reg]
      exact transfer h ex (ts T)
  }

end Compare

open Compare

theorem results : Results J.spec J.α gramJ.P.spec := by
  have hb := gramJ.stripe base.tf base.tame base.sharp base.rank_one
  have ho := area
  rw [← J.spec_period] at ho
  refine ⟨first,hb,?_,ho,?_⟩
  · intro L _ _ h
    let := Places.canonical L
    have := (story.galois h).1
    exact Compare.layer h
  · intro L _ _ h
    let := Places.canonical L
    have := (story.galois h).1
    exact Example.numbers gramJ J.pol.toGramPol.choose_spec ho hb (Compare.layer h) h

lemma exact_from_base (a : HasLead J.euler.L J.rank J.B) :
    BSDSpec.P8.VII.Exact J.spec :=
  gramJ.exact base.tf base.tame (of_absolute J a)

end BSD.P8.VII

/-- The regular lattice on every layer, and relative leading coefficient. -/
theorem BSDSpec.P8.VII.relative : Relative :=
  ⟨_, _, _, BSD.P8.VII.results⟩

end OAI.NumberTheory.BirchSwinnertonDyer
