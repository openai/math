module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Ops

/-!
# Canonical interpolation pieces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker

variable {K S T : Type*} [Ring S] [Ring T]

namespace Palette

variable {ι : Type*} [Fintype ι]

open Classical in
/-- The operator interpolating one center; zero if interpolation is unavailable. -/
def term (P : Palette K ι) (O : Ops K S) (u : Ori) : ι → S :=
  if h : ∃ e, P.Interpolates O u e then h.choose else 0

namespace Interpolates

variable {P : Palette K ι} {O : Ops K S} {u : Ori} {e : ι → S}
  (he : P.Interpolates O u e)
include he

lemma unique {e'} (he' : P.Interpolates O u e') : e = e' := by
  funext i
  apply he.ext (he.proj_mul _) (he'.proj_mul _)
  intro j
  by_cases h : j = i
  · rw [h, he.tay_mul, he'.tay_mul]
  · rw [he.tay_mul_ne h, he'.tay_mul_ne h]

lemma eq_term : e = P.term O u := by
  unfold term
  rw [_root_.dite_eq_left (show ∃ _, _ from ⟨_,he⟩)]
  exact he.unique (Exists.choose_spec _)

lemma interp_term : P.Interpolates O u (P.term O u) := by
  rwa [← he.eq_term]

lemma map_term (f : S →+* T) (i : ι) :
    f (P.term O u i) = P.term (O.map f) u i :=
  congrFun (he.interp_term.map f).eq_term i

end Interpolates

lemma commute_term {P : Palette K ι} {O : Ops K S} {u : Ori} {f : S}
    (hp : Commute f (O.proj u P.band))
    (ht : ∀ i, Commute f (P.tay O u i))
    (i : ι) : Commute f (P.term O u i) := by
  unfold term
  split
  · next h => exact h.choose_spec.commute hp ht i
  · exact Commute.zero_right _

end Palette

namespace Ops

variable [Zero K] {O : Ops K S} {u : Ori}

/-- All valid interpolation tables admit operators. -/
def Full (O : Ops K S) : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] {P : Palette K ι} {u : Ori}, P.Valid u →
    ∃ e, P.Interpolates O u e

lemma Full.map (h : O.Full) (f : S →+* T) : (O.map f).Full := by
  intro _ _ _ _ hv
  obtain ⟨_,he⟩ := h hv
  exact ⟨_, he.map f⟩

variable {ι : Type} [Fintype ι] {P : Palette K ι}

lemma Full.interp (h : O.Full) (hv : P.Valid u) : P.Interpolates O u (P.term O u) :=
  (h hv).choose_spec.interp_term

lemma Full.map_term (h : O.Full) (hv : P.Valid u) (f : S →+* T) (i : ι) :
    f (P.term O u i) = P.term (O.map f) u i :=
  (h hv).choose_spec.map_term f i

end Ops
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker
