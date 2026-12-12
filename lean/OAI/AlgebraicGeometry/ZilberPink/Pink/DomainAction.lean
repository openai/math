module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PointedDomain

/-!
# Basic action API.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PointedDomain
variable {m n : PointedDomain}

lemma act_val {g : m.P} (hg : g ∈ m.moves) (x : m.dom) :
    (m.act g x).val = (⟨g,m.moves_le hg⟩ : m.D.plus) • x.val := by
  rw [act, dite_eq_left hg]

lemma act_one (x : m.dom) : m.act 1 x = x :=
  Subtype.ext ((act_val (one_mem _) _).trans (one_smul m.D.plus _))

lemma act_mul {g h : m.P} (hg : g ∈ m.moves) (hh : h ∈ m.moves) (x : m.dom) :
    m.act (g * h) x = m.act g (m.act h x) := by
  apply Subtype.ext
  rw [act_val (mul_mem hg hh), act_val hg, act_val hh, ← mul_smul]
  rfl

lemma h_act {g : m.P} (hg : g ∈ m.moves) (x : m.dom) (s) :
    m.h (m.act g x) s = g * m.h x s * g⁻¹ := by
  unfold h
  rw [act_val hg, m.D.equivariant]

lemma Gamma_moves (m : PointedDomain) (K : m.Level) : m.Gamma K ≤ m.moves := inf_le_left

lemma mem_Gamma {K : m.Level} (g : m.P) :
    g ∈ m.Gamma K ↔ g ∈ m.moves ∧ ∃ hg, m.P.diag ⟨g,hg⟩ ∈ K.val := by
  constructor
  · rintro ⟨h, ⟨g,hg⟩, he, rfl⟩
    exact ⟨h,hg,he⟩
  · rintro ⟨h,hg,he⟩
    exact ⟨h,⟨g,hg⟩,he,rfl⟩

lemma Gamma_rat (m : PointedDomain) (K : m.Level) : m.Gamma K ≤ m.P.pts ℚ :=
  fun g hg => ((mem_Gamma g).mp hg).2.choose

variable (m) in
/-- Restricted action. -/
@[implicit_reducible]
def moveAct : MulAction m.moves m.dom where
  smul g := m.act g
  one_smul := act_one
  mul_smul g h := act_mul g.property h.property

attribute [scoped instance] moveAct

/-- PureDomain rational subgroup. -/
abbrev rats (m : PointedDomain) := (m.P.pts ℚ).subgroupOf m.moves

/-- PeriodQuotient deck group. -/
abbrev deck (m : PointedDomain) (K : m.Level) := (m.Gamma K).subgroupOf m.moves

end PointedDomain
