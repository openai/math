module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AnalyticSubgroups

/-!
# Real forms and Zariski density
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RealApproximation

variable {V : Type} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  (c : V →ₗ⋆[ℂ] V)

lemma complex_smul (t : ℝ) (x : V) : (t : ℂ) • x = t • x :=
  IsScalarTower.algebraMap_smul ℂ t x

def linear : V →ₗ[ℝ] V where
  toFun := c
  map_add' := map_add c
  map_smul' t x := by
    change c (t • x) = t • c x
    rw [← complex_smul, map_smulₛₗ, Complex.conj_ofReal, complex_smul]

def fix := LinearMap.eqLocus (linear c) LinearMap.id

lemma mem_fix (x) : x ∈ fix c ↔ c x = x := Iff.rfl

def re := (2⁻¹ : ℝ) • (LinearMap.id + linear c)

lemma re_eq (x) : re c x = (2⁻¹ : ℂ) • (x + c x) := by
  change (2⁻¹ : ℝ) • (x + c x) = _
  rw [← complex_smul]; push_cast; rfl

lemma re_mem (h : Function.Involutive c) (x) : re c x ∈ fix c := by
  rw [mem_fix, re_eq, map_smulₛₗ,map_add,h]
  simp [add_comm,map_ofNat]

lemma re_of_mem (x) (hx : x ∈ fix c) : re c x = x := by
  rw [re_eq,(mem_fix _ _).mp hx]
  module

lemma re_split (x) : re c x + Complex.I • re c (-Complex.I • x) = x := by
  rw [re_eq,re_eq,map_smulₛₗ,map_neg,Complex.conj_I,neg_neg]
  rw [smul_comm,smul_add Complex.I,smul_smul Complex.I,smul_smul Complex.I,mul_neg,Complex.I_mul_I]
  module

lemma span_fix (h : Function.Involutive c) :
    Submodule.span ℂ (SetLike.coe (fix c)) = ⊤ :=
  eq_top_iff.mpr fun x _ => re_split c x ▸
    Submodule.add_mem _ (Submodule.subset_span (re_mem _ h _))
      (Submodule.smul_mem _ _ (Submodule.subset_span (re_mem _ h _)))

end RealApproximation

namespace QGrp

open scoped RealApproximation Matrix.Norms.Operator

variable {G : QGrp} {S : Subgroup G} {V : Submodule ℝ G.lie}

lemma AnalyticSubgroup.dense (h : AnalyticSubgroup S V) (hc : G.Conn)
    (hs : Submodule.span ℂ (SetLike.coe V) = ⊤) :
    zClosure (SetLike.coe S) = univ := by
  let R := S.map G.sub.subtype
  let T := zSubgroupClosure (SetLike.coe R)
  have tc : ZClosed (SetLike.coe T) := zClosed_zSubgroupClosure _
  have le : V ≤ (G.slice T).restrictScalars ℝ :=
    (h.warm_le_iff (steam_slice tc)).mp <| (warm_le S).trans <|
      Subgroup.map_le_iff_le_comap.mp (subset_zSubgroupClosure _)
  have sl : ⊤ ≤ G.slice T := hs ▸ Submodule.span_le.mpr le
  have st : G.sub ≤ T := by
    rw [← hc.zIdentityComponent_eq, ← G.api.lieOf_le_iff tc]
    exact fun x hx => sl (show (⟨x,hx⟩ : G.lie) ∈ (⊤ : Submodule ℂ _) from trivial)
  exact zClosure_eq_univ_subtype_iff.mpr
    (show SetLike.coe G.sub ⊆ zClosure (SetLike.coe R) from by
      rw [← coe_zSubgroupClosure]; exact st)

lemma AnalyticSubgroup.fix (c : G.lie →ₗ⋆[ℂ] G.lie)
    (h : ∀ X, G.ex X ∈ S ↔ G.ex (c X) = G.ex X) : AnalyticSubgroup S (RealApproximation.fix c) where
  ex hx := (h _).mpr (congrArg G.ex hx)
  near := by
    have t : Tendsto c (𝓝 0) (𝓝 0) :=
      by simpa only [map_zero] using! (RealApproximation.linear c).continuous_of_finiteDimensional.tendsto 0
    filter_upwards [G.ln_ex,t.eventually G.ln_ex] with X e e' hx
    rw [RealApproximation.mem_fix]
    exact e'.symm.trans ((congrArg G.ln ((h X).mp hx)).trans e)

def clear (G : QGrp) := RealApproximation.fix G.lieCc

lemma steam_clear (G : QGrp) : AnalyticSubgroup (G.pts ℝ) G.clear :=
  AnalyticSubgroup.fix _ fun X => by rw [G.real_iff,cc_ex]

lemma span_clear (G : QGrp) : Submodule.span ℂ (SetLike.coe G.clear) = ⊤ :=
  RealApproximation.span_fix _ G.lieCc_invol

lemma dense_real (hc : G.Conn) : zClosure (SetLike.coe (G.pts ℝ)) = univ :=
  G.steam_clear.dense hc G.span_clear
