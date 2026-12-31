module

public import OAI.NumberTheory.Langlands.FRep.Dichotomy
public import OAI.NumberTheory.Langlands.FRep.GeomBasic
public import OAI.NumberTheory.Langlands.FRep.FrequencyCharacter
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.TranslatesCoefficient
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Character expansion from weight filtration

P9, pos:thm:characters. As in the paper, character expansion is used
as a step towards pos:determinant. However here it is *deduced from*
the splitting theorem (which we prove by single-width) via the mixed weight
filtration, rather than used as an input to the splitting theorem. The
algebraic proof that class functions with separated translation
representation are linear combinations of characters is shared with P7
(`Separated.chars`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open FRep

variable [PeriodRings] [GeoAPI] [WeightFiltrationTheory]
  {p : ℕ} [Fact p.Prime]
  {F : Type} [Field F] [NumberField F]

theorem FRep.Geometric.separated
    {X : FRep (QpBar p) (AbsGal F)} (h : X.Geometric) :
    X.Separated := by
  obtain ⟨ι⟩ := exists_padic_complex_equiv p
  induction X using (measure FRep.dim).wf.induction with
  | h X ih =>
    rcases h.dichotomy ι with ss | ⟨U, V, e, u, v, d⟩
    · exact .pure ss
    obtain ⟨a, b⟩ := e.geometric h
    have du : U.dim < X.dim := by rw [e.dim]; exact lt_add_of_pos_right _ v
    have dv : V.dim < X.dim := by rw [e.dim]; exact lt_add_of_pos_left _ u
    exact .cut e d (ih U du a) (ih V dv b)

namespace BlochKato.Positive

section

omit [PeriodRings] [GeoAPI] [WeightFiltrationTheory]

variable {k G : Type} [Field k] [Group G]

/-- Single matrix coefficients of representations with a given property. -/
def coefficients (P : FRep k G → Prop) : Set (G → k) :=
  {f | ∃ X, P X ∧ ∃ (x : X) (L : Module.Dual k X), ∀ g, f g = L (X.ρ g x)}

theorem span_coefficients {P : FRep k G → Prop} (hne : ∃ X, P X)
    (hprod : ∀ {X Y}, P X → P Y → P (X.prod Y))
    {f : G → k} (hf : f ∈ Submodule.span k (coefficients P)) : f ∈ coefficients P := by
  induction hf using Submodule.span_induction with
  | mem _ h => exact h
  | zero =>
    obtain ⟨X, h⟩ := hne
    exact ⟨X, h, 0, 0, fun _ => rfl⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨X, p, x, L, h⟩ := ih
    obtain ⟨Y, q, y, M, i⟩ := jh
    exact ⟨_, hprod p q, (x, y), L.coprod M,
      fun g => congrArg₂ (· + ·) (h g) (i g)⟩
  | smul a _ _ ih =>
    obtain ⟨X, p, x, L, h⟩ := ih
    exact ⟨X, p, x, a • L, fun g => congrArg (a • ·) (h g)⟩

theorem semisimple_translates_of_chars {f : G → k} (h : FiniteTranslates f)
    (s : Finset (Irr k G)) (C : Irr k G → k)
    (eq : ∀ g, f g = ∑ i ∈ s, C i * i.out.char g) :
    (translateRep h).Semisimple := by
  have hf : f ∈ Submodule.span k (coefficients FRep.Semisimple) := by
    have E : f = ∑ i ∈ s, C i • i.out.char := by
      funext g
      rw [eq, Finset.sum_apply]
      rfl
    rw [E]
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    obtain ⟨x, L, hL⟩ := i.out.copies_has_coeff (LinearMap.trace k i.out)
    exact ⟨_, i.simple_out.semisimple.copies _, x, L, fun g => (hL g).symm⟩
  obtain ⟨X, ss, x, L, e⟩ := span_coefficients ⟨0, semisimple_zero⟩ Semisimple.prod hf
  obtain ⟨S, t, ht⟩ := translateRep_subquotient X x L (fun g => (e g).symm) h
  exact (ss.sub S).of_surjective t ht

end

/-- Geometric class function: conjugation invariant, finite linear combination of
matrix coefficients of geometric representations. -/
def GeoClass (f : AbsGal F → QpBar p) : Prop :=
  (∀ g x, f (g * x * g⁻¹) = f x) ∧ f ∈ Submodule.span (QpBar p) (coefficients Geometric)

/-- pos:thm:characters (slightly stronger: any number field; no need for
`ℚ_[p]`-valuedness). See final statement discharging the class inputs. -/
theorem characters {f : AbsGal F → QpBar p} (hf : GeoClass f) :
    ∃ h : FiniteTranslates f,
      (translateRep h).Geometric ∧ (translateRep h).Semisimple ∧
        ∃ (s : Finset (Irr (QpBar p) (AbsGal F))) (C : Irr (QpBar p) (AbsGal F) → QpBar p),
          (∀ i ∈ s, i ∈ (translateRep h).factors ∧ i.out.Geometric) ∧
          ∀ g, f g = ∑ i ∈ s, C i * i.out.char g := by
  obtain ⟨X, hX, x, L, e⟩ := span_coefficients ⟨1, geometric_one⟩ Geometric.prod hf.2
  have h : FiniteTranslates f := .of_coeff X x L (fun g => (e g).symm)
  have geo := hX.of_subquotient (translateRep_subquotient X x L (fun g => (e g).symm) h)
  have tr (g y) : f (g * y) = f (y * g) := by simpa [mul_assoc] using hf.1 g (y * g)
  obtain ⟨s, C, hs, eq⟩ := geo.separated.chars tr
  refine ⟨h, geo, semisimple_translates_of_chars h s C eq, s, C, ?_, eq⟩
  intro i hi
  have hi' := (hs i hi).1
  exact ⟨hi', geo.of_subquotient ((mem_factors _ _).mp hi')⟩

end BlochKato.Positive
end OAI.NumberTheory.Langlands
