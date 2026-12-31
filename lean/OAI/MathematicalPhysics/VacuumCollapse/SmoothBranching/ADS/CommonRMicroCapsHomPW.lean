module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptySlab

/-!
# Piecewise-smooth fields

For the retarded homotopy and slab estimates (ADS `xlocal`).

`PW I f` on the slab with time interval I: on **each strict side**
f agrees with a field smooth on a neighborhood of that side including the wall.
This may relate f to smooth fields just on the given slab, without requiring f itself
extend smoothly across the top or bottom times. No conditions on f at the wall.
In `Twin I f a b` the two extensions are made explicit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology Set
open scoped ContDiff

/-- Slab off the wall. -/
def splitSlab (I : Set ℝ) : Set ESU :=
  Slab I ∩ {p | ESU.z p ≠ 0}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Piecewise smoothness with two explicit extensions. `a` is on
the physical side, `b` on the other. -/
structure Twin (I : Set ℝ) (f a b : ESU → F) : Prop where
  plus : EqOn f a (Slab I ∩ {p | 0 < ESU.z p})
  minus : EqOn f b (Slab I ∩ {p | ESU.z p < 0})
  plus_smooth : ∀ p ∈ iSlab I, ∀ᶠ x in 𝓝 p, CmAt ESU ∞ a x
  minus_smooth : ∀ p ∈ iSlabD I, ∀ᶠ x in 𝓝 p, CmAt ESU ∞ b x

def PW (I : Set ℝ) (f : ESU → F) : Prop :=
  ∃ a b, Twin I f a b

variable {I J : Set ℝ} {f g a b : ESU → F}

lemma Twin.pw (h : Twin I f a b) : PW I f :=
  ⟨a, b, h⟩

lemma Twin.plus_cm (h : Twin I f a b) (p) (hp : p ∈ iSlab I) : CmAt ESU ∞ a p :=
  (h.plus_smooth p hp).self_of_nhds

lemma Twin.minus_cm (h : Twin I f a b) (p) (hp : p ∈ iSlabD I) : CmAt ESU ∞ b p :=
  (h.minus_smooth p hp).self_of_nhds

lemma Twin.mono (h : Twin J f a b) (hs : I ⊆ J) : Twin I f a b where
  plus _ hp := h.plus ⟨hs hp.1, hp.2⟩
  minus _ hp := h.minus ⟨hs hp.1, hp.2⟩
  plus_smooth _ hp := h.plus_smooth _ ⟨hs hp.1, hp.2⟩
  minus_smooth _ hp := h.minus_smooth _ ⟨hs hp.1, hp.2⟩

lemma PW.mono (h : PW J f) (hs : I ⊆ J) : PW I f := by
  obtain ⟨_, _, t⟩ := h
  exact (t.mono hs).pw

lemma Twin.congr (h : Twin I f a b) (he : EqOn g f (splitSlab I)) : Twin I g a b where
  plus _ hp := (he ⟨hp.1, ne_of_gt hp.2⟩).trans (h.plus hp)
  minus _ hp := (he ⟨hp.1, ne_of_lt hp.2⟩).trans (h.minus hp)
  plus_smooth := h.plus_smooth
  minus_smooth := h.minus_smooth

lemma PW.congr (h : PW I f) (he : EqOn g f (splitSlab I)) : PW I g := by
  obtain ⟨_, _, t⟩ := h
  exact (t.congr he).pw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
