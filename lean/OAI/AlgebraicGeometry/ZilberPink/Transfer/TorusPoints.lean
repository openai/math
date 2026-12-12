module

public import OAI.AlgebraicGeometry.ZilberPink.Canonical
import OAI.AlgebraicGeometry.ZilberPink.AG.QBasics

/-!
# The torus-point condition for the canonical model
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

namespace Pink
open OAI.NumberTheory.Transcendence.Groups

/-- The input from the double quotient. -/
def TorusCountable : Prop :=
  ∀ (s : System) (D : Datum) (K : D.Level), IsTorus D.P.sub → Countable (s.S D K)

lemma Canonical.qpt (h : TorusCountable) {s : System} {D : Datum} (C : Canonical s D)
    {L : D.Level} {x : s.S D L} (hx : x ∈ s.cm D L) :
    letI := C.form L
    QPt x := by
  let := C.form L
  obtain ⟨e, tor, y, rfl⟩ := hx
  let := C.form e.K'
  obtain ⟨_, q⟩ := C.torus _ _ _ _ e.hf tor e.emb
  have := h s _ e.K tor
  exact (C.hecke _ _ _ e.hr).map_qpt (q.map_qpt (qpt_countable y))

lemma IsCanonical.isMixed {S : Type} [Var S] [QForm S] {special : Set S → Prop}
    (k : IsCanonical S special) (h : TorusCountable) :
    ∃ cm, IsMixed S special cm ∧ ∀ x ∈ cm, QPt x := by
  obtain ⟨s,D,C,L,i, hi,qi,closed,isOpen,z⟩ := k
  refine ⟨i ⁻¹' (s.cm D L), ⟨s,D,L,i,hi,closed,isOpen,z,rfl⟩, ?_⟩
  let := C.form L
  intro x hx σ
  apply hi.injective
  rw [← qi.qconj_apply]
  exact C.qpt h hx σ
