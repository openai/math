module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Swatch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bureau

/-!
# Stationary palettes for payroll
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Swatch


open LatticeModifications Filter

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {I J : Type} {U : UFrame I} {p : AbsPlan g K}
    {x y : Swatch g} {n : ℕ}

abbrev Canvas (x : Swatch g) (p : AbsPlan g K) (U : UFrame I) :=
  (County.absolute p).district.Eligible U (x.ramp I)

abbrev Glow (x : Swatch g) (p : AbsPlan g K) (U : UFrame I) (n : ℕ) :=
  (County.absolute p).district.Pal n (x.palette U)

lemma flat_le (h : x.palette U ≤ y.palette U) : x ≤ y := by
  obtain ⟨s,t⟩ := h
  exact ⟨s,t.exists.choose_spec⟩

lemma flat_all (U : UFrame I) :
    (x.ramp I).All ((County.absolute p).Color U) ↔ x.All p.Fits := by
  constructor
  · intro h i hi
    obtain ⟨_,fit,t⟩ := h i hi
    obtain ⟨_,e⟩ := t.exists
    rw [← e] at fit
    exact fit
  · exact fun h i hi => ⟨_,h i hi,.of_forall fun _ => rfl⟩

lemma Canvas.static (h : x.Canvas p U) (V : UFrame J) : x.Canvas p V :=
  ⟨h.nonempty,(flat_all _).mpr ((flat_all _).mp h.all)⟩

lemma static_spark (h : (x.palette U).Stars n) :
    ∃ b : Spark g, b.slot = n ∧ b.swatch ≤ x := by
  obtain ⟨s,c,i,e⟩ := h
  obtain ⟨j,e⟩ := e.exists
  exact ⟨⟨n,c j,s⟩,rfl,i,e⟩

lemma Glow.static (h : x.Glow p U n) (V : UFrame J) : x.Glow p V n := by
  obtain ⟨b,rfl,i⟩ := static_spark h.stars
  exact ⟨h.slots,Swatch.stars i V,(flat_all _).mpr ((flat_all _).mp h.all)⟩

lemma Glow.span (h : x.Glow p U n) (i : x ≤ y) :
    Function.Surjective (y.polar.comp (x.shape.route y.shape).vec) := by
  obtain ⟨b,_,e⟩ := static_spark h.stars
  intro v
  obtain ⟨z,rfl⟩ := Swatch.spans e v
  exact ⟨(b.face.route x.shape).vec z, Swatch.route i _⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Swatch
