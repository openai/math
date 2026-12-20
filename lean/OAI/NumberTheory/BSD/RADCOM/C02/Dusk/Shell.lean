module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.DigitAPI
public import OAI.NumberTheory.BSD.RADCOM.C02.Fan.Shell

/-! # Axial shells -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk


open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An axial shell for p; uses Ioo (for formulas requiring profiles on shell,
a.e. support suffices). -/
def Shell (p : Nat.Primes) (Ω : Set E) : Prop :=
  ∃ r ≠ (0:E), ∃ a > (0:ℝ), Ω = {u | |⟪r,u⟫| ∈ Set.Ioo a (p.val * a)}


/-- Linear depth on a shell. -/
def arrow (Ω : Set E) (v : E) : E → ℝ := Ω.indicator (fun u => ⟪v,u⟫)

variable [MeasurableSpace E] [FiniteDimensional ℝ E]

/-- Profile supported within Ω, i.e. positive depths only there (a.e.). -/
def Within (Ω : Set E) (h : E → ℝ) : Prop :=
  ∀ᵐ u ∂Λ E, u ∉ Ω → h u ≤ 0

@[simp] lemma Within.zero (Ω : Set E) : Within Ω (0 : E → ℝ) :=
  .of_forall (fun _ _ => le_rfl)

@[simp] lemma Within.arrow (Ω : Set E) (v : E) : Within Ω (arrow Ω v) :=
  .of_forall (fun _ hu => (Set.indicator_of_notMem hu _).le)

variable {p : Nat.Primes} {Ω : Set E} [BorelSpace E]

omit [FiniteDimensional ℝ E] in
lemma Shell.meas (h : Shell p Ω) : MeasurableSet Ω := by
  obtain ⟨r,_,a,_,rfl⟩ := h
  exact measurableSet_Ioo.preimage (by fun_prop)


private lemma Shell.aux (h : Shell p Ω) (v : E) :
    IntegrableOn (fun u => ⟪v,u⟫⁺) Ω (Λ E) ∧
    (∫ u in Ω, ⟪v,u⟫⁺ ∂Λ _) = Real.log p.val * ‖v‖ := by
  obtain ⟨r,hr,a,ha,e⟩ := h
  have b := Fan.shell_posPart_inner ha
    (le_mul_of_one_le_left ha.le (by exact_mod_cast p.property.one_lt.le)) hr e v
  rwa [mul_div_cancel_right₀ _ ha.ne'] at b

lemma Shell.inner_pos (h : Shell p Ω) (v : E) :
    (∫ u in Ω, ⟪v,u⟫⁺ ∂Λ _) = Real.log p.val * ‖v‖ := (h.aux v).2

lemma Shell.inner_int (h : Shell p Ω) (v : E) :
    IntegrableOn (fun u => ⟪v,u⟫) Ω (Λ E) := by
  have e : (fun u => ⟪v,u⟫) = (fun u => ⟪v,u⟫⁺) - (fun u => ⟪-v,u⟫⁺) := by
    ext
    simp [posPart_sub_negPart]
  rw [e]
  exact (h.aux v).1.sub (h.aux (-v)).1

lemma Shell.arrow_int (h : Shell p Ω) (v : E) :
    Integrable (arrow Ω v) (Λ E) := (integrable_indicator_iff h.meas).mpr (h.inner_int v)


lemma Shell.arrow_ok (h : Shell p Ω) (v : E) :
    Licit (arrow Ω v) := .of_int (h.arrow_int v)

lemma Shell.inner_zero (h : Shell p Ω) (v : E) :
    (∫ u in Ω, ⟪v,u⟫ ∂Λ _) = 0 := by
  have e : (fun u => ⟪v,u⟫) = (fun u => ⟪v,u⟫⁺) - (fun u => ⟪-v,u⟫⁺) := by
    ext
    simp [posPart_sub_negPart]
  rw [e, integral_sub' (h.aux v).1 (h.aux (-v)).1, h.inner_pos, h.inner_pos, norm_neg, sub_self]
