module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

/-!
# Augmented equations: lab without time restriction

`p.lab univ` re-expressed as `p.domain`. Convenience accessors for
regularity / temporality on this set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false

public section

open Set

lemma Stage.slab_univ (s : Stage) : s.slab univ = s.D :=
  Set.ext fun _ => and_iff_left (mem_univ _)

namespace Play

variable {c : Source.Config} {p : Play c}

lemma lab_univ (p : Play c) : p.lab univ = p.domain := by
  rw [lab, Stage.slab_univ, domain]

lemma Reg.g_domain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {x : Run c E} (h : p.Reg univ k x) :
    COn k x.g p.domain :=
  lab_univ p ▸ h.g

lemma Ok.temporal_domain (h : p.Ok univ) {y} (hy : y ∈ p.domain) :
    Temporal (ER.tensor p.g y) :=
  h.temporal _ (p.lab_univ.ge hy)

end Play

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
