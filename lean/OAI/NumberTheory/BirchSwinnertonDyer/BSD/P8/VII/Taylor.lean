module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.Independence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel.Sel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HasLead
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Leading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ComparatorTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.EulerAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open CategoryTheory Common BSDSpec.Abelian BSDSpec.P8.VII

variable {K F : Type} [Field K] [Field F] [NumberField K] [Places K]

variable (A : AV K)

def defect : ℝ := coeff A.spec / A.B

open P4

local notation "Ω" => AlgebraicClosure ℚ

private lemma from_lead {c : ℝ} (hc : HasLead A.euler.L A.rank c) :
    HasLead A.euler.L A.rank (coeff A.spec) := by
  rw [← BSDSpec.P8.leading_iff, ← A.spec_euler] at hc ⊢
  exact Classical.epsilon_spec (p := fun t : ℝ => A.spec.euler.HasLeading A.rank t) ⟨c, hc⟩

lemma lead : HasLead A.euler.L A.rank (coeff A.spec) :=
  let i : K →ₐ[ℚ] Ω := IsAlgClosed.lift
  from_lead A (P7.leading_rel Basin.chosen A i.toRingHom)

private lemma defect_geom (i : K →+* Ω) :
    defect A = Real.exp (Module.finrank ℚ K * Basin.chosen.δ (A.bc i)) := by
  rw [defect, Complex.ofReal_injective ((lead A).unique (P7.leading_rel Basin.chosen A i)).2,
    mul_div_cancel_left₀ _ A.B_ne_zero]

lemma defect_pos : 0 < defect A := by
  let i : K →ₐ[ℚ] Ω := IsAlgClosed.lift
  rw [defect_geom A i.toRingHom]
  positivity

lemma coeff_eq : coeff A.spec = A.B * defect A :=
  (mul_div_cancel₀ _ A.B_ne_zero).symm

lemma coeff_pos : 0 < coeff A.spec := by
  rw [coeff_eq]
  exact mul_pos A.B_pos (defect_pos _)

lemma sha_pos : 0 < (A.spec.shaOrder : ℝ) := by
  rw [A.spec_shaOrder]
  exact Nat.cast_pos.mpr Nat.card_pos

lemma ell_pos : 0 < ell A.spec :=
  div_pos (coeff_pos A) (sha_pos A)

lemma of_absolute (h : HasLead A.euler.L A.rank A.B) :
    coeff A.spec = A.B := Complex.ofReal_injective ((lead A).unique h).2

variable {A}

namespace GramPol

variable (s : GramPol A) (free : IsAddTorsionFree (A.pts K)) (tame : ∀ v, A.tamagawa v = 1)

omit [NumberField K] [Places K] in
private lemma tor [IsAddTorsionFree (A.pts K)] : A.torsCount = 1 := by
  rw [AV.torsCount, Submodule.isTorsionFree_iff_torsion_eq_bot.mp (by infer_instance)]
  simp

include s free

omit [NumberField K] [Places K] in
private lemma tor_dual : A.dual.torsCount = 1 :=
  (A.torsCount_congr A.dual (GS.isoPt (asIso s.P.linear) _)).symm.trans tor

include tame

lemma B :
    A.B = A.period * A.regulator * A.spec.shaOrder := by
  rw [AV.B, tor, s.tor_dual free, A.spec_shaOrder]
  simp [tame]

lemma exact (h : coeff A.spec = A.B) : Exact A.spec := by
  rw [Exact, A.spec_period, A.spec_regulator, h, s.B free tame]

lemma ell_formula :
    ell A.spec = A.period * A.regulator * defect A := by
  rw [ell, coeff_eq, s.B free tame]
  have := (sha_pos A).ne'
  field_simp

lemma clean (sharp : Sharp A) : Clean A.spec where
  av := A.spec_isAV
  stable := A.spec_isAV.stable
  footing := footing A
  coefficient r c := by
    rw [A.spec_euler, rank_eq, BSDSpec.P8.leading_iff]
    constructor
    · intro h
      exact ⟨Int.ofNat_inj.mp (h.unique (lead A)).1, (h.unique (lead A)).2⟩
    · rintro ⟨rfl, rfl⟩
      exact lead A
  sha C := by
    rw [A.spec_shaOrder]
    exact Nat.card_congr (Sel.toSha _ C).toEquiv
  square := by rw [A.spec_shaOrder]; exact s.square_odd sharp
  tamagawa v := by
    obtain ⟨v, rfl⟩ := FPlace.equivPrime.surjective v
    exact (A.spec_tamagawa v).trans (tame v)
  torsion := free
  dual := by rw [A.spec_dualTorsion]; exact s.tor_dual free
  positive := by
    rw [A.spec_period, A.spec_regulator]
    exact ⟨A.period_pos, A.regulator_pos, coeff_pos A⟩

lemma stripe (sharp : Sharp A) (rank : A.rank = 1) : Stripe s.P.spec where
  toClean := s.clean free tame sharp
  principal := s.principal
  rank := rank
  generator := exists_leader rank
  height x hx := by
    rw [s.P.spec_height, A.spec_regulator]
    exact s.reg_one rank hx

end GramPol

variable [Algebra K F] [NumberField F] [Places F] [IsGalois K F]
variable {χ : BSDSpec.P8.VII.Char Gal(F/K)}

local notation "G" => Gal(F/K)
local notation "U" => upper A F
local notation "d₀" => Module.finrank K F
local notation "i₀" => algebraMap K F

omit [IsGalois K F] in
lemma defect_upper : defect U = defect A ^ d₀ := by
  let i := (IsAlgClosed.lift : F →ₐ[ℚ] Ω).toRingHom
  rw [defect_geom U i, defect_geom A (i.comp i₀), ← Real.exp_nat_mul,
    ← mul_assoc, mul_comm (↑d₀ : ℝ), ← Nat.cast_mul, Module.finrank_mul_finrank]
  rfl

omit [IsGalois K F] [Places F] in
lemma defect_form (t : Form A χ) : defect t.B = defect A := by
  let i := (IsAlgClosed.lift : F →ₐ[ℚ] Ω).toRingHom
  let j := i.comp i₀
  have h : (t.B.bc j).toGS.Isogenous (A.bc j).toGS := (GS.Isogenous.of_iso t.φ).bc i
  rw [defect_geom _ j, defect_geom _ j, Basin.chosen.δ_eq_of_isogenous h]

variable (T : Family A F)

omit [Places F] in
private lemma euler_weil (b : Binary G) :
    (Weil F A).euler = ∏ χ, (T χ).B.euler := by
  obtain ⟨f, g, h⟩ := isogeny_pair T b
  let P := AV.pi fun χ => (T χ).B
  have isog : P.toGS.Isogenous (Weil F A).toGS :=
    ⟨f, Nat.card G, Nat.card_pos, g, h⟩
  rw [← isog.euler_eq]
  exact GS.euler_pi fun χ => (T χ).B.toGS

private lemma L_pi {ι : Type} (A : ι → AV K) (s : Finset ι) {z : ℂ} (hz : 1/2 < z.re) :
    (∏ i ∈ s, (A i).euler).Good (-1/2) ∧
    (∏ i ∈ s, (A i).euler).L z = ∏ i ∈ s, (A i).euler.L z := by
  classical
  induction s using Finset.induction with
  | empty => simp [Euler.Good.one, Euler.L_one]
  | insert i s h ih =>
    have g := (A i).eulerCompatible.good
    rw [Finset.prod_insert h, Finset.prod_insert h]
    exact ⟨g.mul ih.1, by rw [g.L_mul ih.1 (by linarith), ih.2]⟩

private lemma L_factor (b : Binary G) (z : ℂ) (hz : 1/2 < z.re) :
    (U).euler.L z = ∏ χ, (T χ).B.euler.L z := by
  have h : (Weil F A).euler.L z = (U).euler.L z := by
    change ((U).res K).euler.L z = _
    rw [(U).res_euler K]
    exact (U).eulerCompatible.good.L_induce K (by linarith)
  rw [← h, euler_weil T b]
  exact (L_pi _ _ hz).2

lemma coeff_factor (b : Binary G) :
    coeff (U).spec = ∏ χ, coeff (T χ).B.spec := by
  have g := HasLead.prod Finset.univ (fun χ (_ : χ ∈ Finset.univ) => lead (T χ).B)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod]
  exact ((lead U).unique (g.congr fun z hz => (L_factor T b z hz).symm)).2

lemma Firm.order (r : Firm A F) :
    (U).spec.shaOrder = ∏ χ, (T χ).B.spec.shaOrder := by
  simp only [AV.spec_shaOrder]
  exact Split.card_sha T r

lemma Firm.ell_factor (r : Firm A F) :
    ell (U).spec = ∏ χ, ell (T χ).B.spec := by
  simp only [ell]
  rw [r.order T, Nat.cast_prod, coeff_factor T r.b, Finset.prod_div_distrib]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
