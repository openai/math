module

public import OAI.NumberTheory.Langlands.BUP.UltraDef
public import OAI.NumberTheory.Langlands.IsCharge
import OAI.NumberTheory.Langlands.Fractions.ChargeFractions
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Ultralimits of charges
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BUP
open DG Filter Topology

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  (K : BUP U C)
  {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- Charge obtained by passing to the limit, when it exists. -/
def take (q : ∀ i, (C i).Obj → G) : K.cat.Obj → G :=
  Classical.epsilon fun p =>
    IsCharge (C := K.cat.triCat) p ∧
      ∀ X : K.pre.Obj, Tendsto (fun i => q i (X.1 i)) U.f (𝓝 (p (K.ob X)))

/-- Componentwise charges converging on representatives, with zero cost
for negligible families. -/
structure Summable (q : ∀ i, (C i).Obj → G) : Prop where
  eventually : ∀ᶠ i in U.f, IsCharge (C := (C i).triCat) (q i)
  bulk (X : K.pre.Obj) : ∃ r, Tendsto (fun i => q i (X.1 i)) U.f (𝓝 r)
  neg (X : K.pre.Obj) : K.kernel X → Tendsto (fun i => q i (X.1 i)) U.f (𝓝 0)

namespace Summable

variable {K} [ContinuousAdd G] [T2Space G]
    {q : ∀ i, (C i).Obj → G} (h : K.Summable q) (v : K.Valid)
include h v

theorem take_spec :
    IsCharge (C := K.cat.triCat) (K.take q) ∧
    ∀ X : K.pre.Obj, Tendsto (fun i => q i (X.1 i)) U.f (𝓝 (K.take q (K.ob X))) := by
  choose p hp using h.bulk
  let := v.pre_stable
  have charge : IsCharge (C := K.pre.triCat) p := by
    intro X Y Z t
    apply tendsto_nhds_unique (hp Y)
    refine ((hp X).add (hp Z)).congr' ?_
    filter_upwards [h.eventually] with i hi
    exact (hi (t.map (K.eval i).exact)).symm
  obtain ⟨p', c, r⟩ := v.verdier.toFractions.descends K.q.exact charge
    (fun X hx => tendsto_nhds_unique (hp X) (h.neg X hx))
  change ∀ X, p' (K.ob X) = p X at r
  exact Classical.epsilon_spec
    (p := fun z => IsCharge z ∧ ∀ X, Tendsto (fun i => q i (X.1 i)) U.f (𝓝 (z (K.ob X))))
    ⟨p', c, fun X => by rw [r]; exact hp X⟩

theorem isCharge : IsCharge (C := K.cat.triCat) (K.take q) := (h.take_spec v).1

theorem tendsto (X : K.pre.Obj) : Tendsto (fun i => q i (X.1 i)) U.f (𝓝 (K.take q (K.ob X))) :=
  (h.take_spec v).2 X

end Summable

end OAI.NumberTheory.Langlands.BUP
