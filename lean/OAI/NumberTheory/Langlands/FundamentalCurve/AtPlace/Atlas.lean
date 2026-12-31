module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Moves
public import OAI.NumberTheory.Langlands.ProlongExists
public import OAI.NumberTheory.Langlands.Ram.ExtensionLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Pull

/-!
# A coherent system at finite places
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open WeilDegree _root_.MeasureTheory Set _root_.Topology Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

  [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (K) in
def rat (v : FinPlace ℚ) : Prolong K (.id ℚ) v := Prolong.std K ..

variable (K) in
structure FiniteAtlas where
  data {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : FinPlace F} (P : Prolong K ι v) : Data P
  anchor (v) : (data (rat K v)).Formula
  moves {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
    {v : FinPlace F} {P : Prolong K ι v}
    {w : FinPlace E} {Q : Prolong K ι' w}
    (b : LocalArc P Q) : Moves b (data P) (data Q)

omit [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K] in
lemma rat_arc {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : FinPlace F} (P : Prolong K ι v) :
    ∃ r, Nonempty (LocalArc (rat K r) P) := by
  let r := v.restrict (algebraMap ℚ F)
  obtain ⟨b,-⟩ := LocalArc.exists_mapBar (rat K r) P (algebraMap ℚ F) rfl
  exact ⟨_,⟨b⟩⟩

variable (x : ∀ r, Data (rat K r))
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} {P : Prolong K ι v}

private def Fit (Y : Data P) : Prop :=
  ∀ r (b : LocalArc (rat K r) P), Moves b (x r) Y

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] in
private lemma fit_one {Y : Data P} {r} {b : LocalArc (rat K r) P}
    (h : Moves b (x r) Y) : Fit x Y := by
  intro s c
  have he := c.restrict
  rw [show c.a.f.base = b.a.f.base from Subsingleton.elim _ _,b.restrict] at he
  obtain rfl := Place.finite.inj he
  exact h.change_arc c

variable [Ram.ExtensionLaws]

/-- Choose compatible data, preferring the formula if available.
This permits retaining the contact formulas at the base without
an override requiring heterogeneous equality. -/
private lemma exists_fit (P : Prolong K ι v) :
    ∃ Y : Data P, Fit x Y ∧
      ((∃ Z : Data P, Fit x Z ∧ Z.Formula) → Y.Formula) := by
  by_cases h : ∃ Z : Data P, Fit x Z ∧ Z.Formula
  · obtain ⟨Z,hz,hz'⟩ := h
    exact ⟨Z,hz,fun _ => hz'⟩
  obtain ⟨r,⟨b⟩⟩ := rat_arc P
  obtain ⟨Y,hy⟩ := pull b (x r)
  exact ⟨Y,fit_one x hy,fun e => (h e).elim⟩

theorem atlas (h : ∀ r, ∃ X : Data (rat K r), X.Formula) :
    Nonempty (FiniteAtlas K) := by
  choose x hx using h
  refine ⟨⟨fun P => (exists_fit x P).choose,?_,?_⟩⟩
  · intro r
    exact (exists_fit x _).choose_spec.2 ⟨x r,fit_one x (moves_id _),hx r⟩
  · intro _ _ _ _ _ _ _ _ _ P _ Q c
    obtain ⟨r,⟨b⟩⟩ := rat_arc P
    exact ((exists_fit x P).choose_spec.1 r b).cancel
      ((exists_fit x Q).choose_spec.1 r (c.comp b))

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
