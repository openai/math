module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Markings
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Away

/-!
# An alternative trust hypothesis

For pinching in unary harmonic recovery we may use the following rule
instead of approval: trust masks of clocks whose component **locally**
comes from the list. Not a change to any existing decoration.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory Sites

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}

/-- Component agreeing Zariski locally with images from a given list of components. -/
def LocallyFrom (C : Set (Component R)) (f : R ⟶ S) (z : Component S) : Prop :=
  ∀ x : PrimeSpectrum S, ∃ s : S, s ∉ x.asIdeal ∧
    ∃ c ∈ C, z.map (toAway S s) = c.map (f ≫ toAway S s)

/-- Trust given by local agreement. -/
def Deco.LocalApproval (d : Deco R) (C : Set (Component R)) : Prop :=
  ∀ {S} (f : R ⟶ S) m, d.trust f m ↔
    ∃ b : Clock S, b.mask = m ∧ LocallyFrom C f b.component

/-- Global or local form of approval. -/
def Deco.RootApproval (d : Deco R) (C : Set (Component R)) : Prop :=
  d.ApprovedBy C ∨ d.LocalApproval C

namespace LocallyFrom

variable {C : Set (Component R)} {f : R ⟶ S} {z : Component S}

theorem finset (h : LocallyFrom C f z) :
    ∃ U : Finset S, Ideal.span (U : Set S) = ⊤ ∧
      ∀ s ∈ U, ∃ c ∈ C, z.map (toAway S s) = c.map (f ≫ toAway S s) := by
  let W : Set S := {s | ∃ c ∈ C, z.map (toAway S s) = c.map (f ≫ toAway S s)}
  suffices Ideal.span W = ⊤ by
    obtain ⟨U, hU, eq⟩ := (Ideal.span_eq_top_iff_finite _).mp this
    exact ⟨U, eq, fun _ hs => hU hs⟩
  by_contra! hW
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ hW
  obtain ⟨s, hs, hw⟩ := h ⟨I, hI.isPrime⟩
  exact hs (hle (Ideal.subset_span hw))

theorem of_cover {ι : Type} {u : ι → S} (hu : Ideal.span (Set.range u) = ⊤)
    (e : ∀ i, ∃ c ∈ C, z.map (toAway S (u i)) = c.map (f ≫ toAway S (u i))) :
    LocallyFrom C f z := by
  intro x
  obtain ⟨i, hi⟩ : ∃ i, u i ∉ x.asIdeal := by
    by_contra! g
    exact x.isPrime.ne_top (top_unique
      (hu.ge.trans (Ideal.span_le.mpr (Set.range_subset_iff.mpr g))))
  exact ⟨_, hi, e i⟩

end LocallyFrom

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
