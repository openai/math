module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RealTwist
import OAI.NumberTheory.Transcendence.Groups.Structure.Levi
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean

/-!
# Reductivity for subgroups inheriting a cool twist.
Compactness of fixed points on derived. A compact subgroup
has no unipotents, by taking logarithms.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

variable {G H : QGrp} {j : G}
open scoped Matrix.Norms.Elementwise

lemma Hom.unip (f : G.Hom H) {x : G} (hx : IsUnip x.val) : IsUnip (f x).val :=
  G.theory.map_isUnip _ f.regular_rep hx

lemma unip_compact {S : Subgroup G} (k : IsCompact (SetLike.coe S))
    {x} (hx : x ∈ S) (hu : IsUnip x.val) : x = 1 := by
  have c : Regular (fun y : G => nilLog y.val) := regular_subtype_val.toNilLog
  obtain ⟨C, b⟩ := k.exists_bound_of_continuousOn c.continuous_euclidean.continuousOn
  have ni := isNilpotent_nilLog hu
  suffices e : nilLog x.val = 0 by
    exact Subtype.ext ((nilExp_nilLog hu).symm.trans (by rw [e,nilExp_zero]; rfl))
  by_contra n
  obtain ⟨m,hm⟩ := exists_nat_gt (C / ‖nilLog x.val‖)
  have h := b _ (pow_mem hx m)
  change ‖nilLog (x.val ^ m)‖ ≤ C at h
  nth_rw 1 [← nilExp_nilLog hu] at h
  rw [← nilExp_natCast_smul ni,nilLog_nilExp (ni.smul _),norm_smul,Complex.norm_natCast] at h
  exact not_lt_of_ge h ((div_lt_iff₀ (norm_pos_iff.mpr n)).mp hm)

attribute [local instance] LieTheory.assemblyStep

lemma CompactTwist.unip {hc : G.Conn} (h : CompactTwist hc j) (c : RealTwist j) (hr : G.Red)
    {x} (hx : x ∈ chill j) (hu : IsUnip x.val) : x = 1 := by
  obtain ⟨A,a,ha⟩ := G.exists_adjoint
  have k := (c.cartan hc hr ha).mpr h
  have hz : x ∈ G.core.inside := ((a.adjoint_iff.mp ha).2 _).mp
    (unip_compact (S := chill (a j)) k.2 (a.chill_mem hx) (a.unip hu))
  exact Subtype.ext (hu.eq_one_of_isSS (G.closed.lieMore.isSS_of_mem_center hr hz))

lemma RealTwist.red (c : RealTwist j) (hg : G.Conn) {hh : H.Conn} (hr : H.Red)
    (f : G.Hom H) (hf : Function.Injective f)
    (d : RealTwist (f j)) (k : CompactTwist hh (f j)) : G.Red := by
  rw [G.red_iff]
  have z := c.dense hg G.rind_drop.conn G.rind_drop.normal
  have e : (univ : Set G.unipRad.group) ⊆ {1} := by
    rw [← z]
    refine zClosure_minimal ?_ zClosed_singleton
    intro x hx
    apply G.unipRad.injective
    apply hf
    rw [map_one,map_one]
    exact k.unip d hr (f.chill_mem hx) (f.unip (G.rind_drop.unip x.property))
  apply bot_unique
  intro x hx
  obtain ⟨y,rfl⟩ := (G.unipRad.mem_iff x).mp hx
  rw [QSub.mem_bot, show y = 1 from e (mem_univ y), map_one]
