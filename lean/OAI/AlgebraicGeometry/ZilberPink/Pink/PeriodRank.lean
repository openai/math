module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.SpecialDimension
public import OAI.AlgebraicGeometry.ZilberPink.Pink.SpecialSingleton
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalFiltration
public import OAI.AlgebraicGeometry.ZilberPink.Period.OrbitRank

/-!
# Period rank agrees with singleton amplitude
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Period QGrp Module AG

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Hodge
variable {G H : QGrp} (h : Hodge G)

lemma orbit_eq :
    orbitRank (tangent G.sub) h.F = finrank ℂ h.night := by
  let f := (parabolic h.F).mkQ.comp (tangent G.sub).subtype
  have ker : LinearMap.ker f = h.day := by
    ext x
    rw [day_stab]
    exact Submodule.Quotient.mk_eq_zero _
  have l := f.finrank_range_add_finrank_ker
  rw [ker] at l
  have e : f.range = (tangent G.sub).map (parabolic h.F).mkQ := by
    unfold f; rw [LinearMap.range_comp,Submodule.range_subtype]
  rw [orbitRank,← e]
  exact Nat.add_right_cancel (l.trans (Submodule.finrank_add_eq_of_isCompl h.horizon).symm)

lemma Realizes.rank {h : Hodge G} {M} (m : h.Realizes M) :
    mtRank M = finrank ℂ h.tone := by
  rw [mtRank,m.mt,m.flag]
  rw [← h.tone_localize]
  exact h.localize.orbit_eq.trans
    (Submodule.equivMapOfInjective _ (h.mumfordTate.inc.inj_d h.mumfordTate.injective) _).finrank_eq

lemma tone_bot (c : IsMulCommutative h.mt) : h.tone = ⊥ := by
  have e : h.localize.night = ⊥ := by
    refine bot_unique fun X hx =>
      Submodule.disjoint_def.mp h.localize.horizon.disjoint X hx
        (h.localize.still_day ((h.localize.mem_still _).mpr (fun t => ?_)))
    exact (center_iff h.conn_pigment _).mp
      (Subgroup.mem_center_iff.mpr (fun _ => isMulCommutative_iff.mp c _ _)) X
  rw [← h.tone_localize,e,Submodule.map_bot]

lemma tone_dim (f : G.Hom H) (i : Function.Injective f) :
    finrank ℂ h.tone = finrank ℂ (h.map f).tone := by
  rw [← h.tone_map f _ (fun _ => rfl)]
  exact (Submodule.equivMapOfInjective _ (f.inj_d i) _).finrank_eq

end Hodge

namespace QuotientComponent

variable {s : System} {Y : Type} [Var Y] (p : QuotientComponent s Y) (x : p.m.dom)

lemma tone_match {H : QGrp} (f : p.m.P.Hom H) (i : Function.Injective f)
    {M} (r : ((p.m.h x).map f).Realizes M) :
    mtRank M = p.amp {p.π x} ∧ (p.Special {p.π x} ↔ IsMulCommutative M.mt) := by
  rw [r.rank,p.amp_singleton,(p.m.h x).tone_dim f i,r.mt]
  refine ⟨rfl,fun h => ?_,fun c => ?_⟩
  · have t := ((p.cm x).mp h).push f ((p.m.h x).map f) (fun _ => rfl)
    exact isMulCommutative_iff.mpr (fun a b => (Torus.comm (G := ((p.m.h x).map f).mumfordTate.group) t a b).eq)
  · have d := p.special_dot x
    obtain ⟨y,e⟩ := d.zi.exists_singleton (by
      rw [dim_dot,(p.m.h x).tone_dim f i,Hodge.tone_bot _ c]; exact finrank_bot ..)
    have z : p.π x = y := e.le (p.mem_dot x)
    rwa [z,← e]
