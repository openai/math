module

public import OAI.NumberTheory.Langlands.AG.DimensionBasic
public import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic
public import OAI.NumberTheory.Langlands.StalkSmooth
public import OAI.NumberTheory.Langlands.AG.Noetherian

/-! # Normal curves are regular -/

public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X : Space k}

lemma NormalP.regular_of_dim_le_one [LocNoetherianScheme X] (hn : NormalP X)
    (hd : dim X ≤ 1) (p : X.Pt) : IsRegularLocalRing (stalk p) := by
  obtain ⟨A,x,hx,_,_,q,rfl⟩ := hn.exists_chart p
  have := LocNoetherianScheme.isNoetherianRing x hx
  have h : Ring.KrullDimLE 1 A := by
    rw [Ring.krullDimLE_iff, Nat.cast_one, ← dim_spec]
    exact (dim_le_of_inducing hx.pt.isInducing).trans hd
  have : IsDedekindDomain A := {
    maximalOfPrime := Ring.krullDimLE_one_iff_of_noZeroDivisors.mp h _
  }
  exact (hx.regular_iff q).mpr inferInstance

lemma NormalP.curve_smooth {K : Type} [Field K] [Algebra k K] [PerfectField K]
    {f : X ⟶ Spec (CommAlgCat.of k K)} (hn : NormalP X)
    (hf : LocallyFiniteType f) (hd : dim X ≤ 1) : Smooth f := by
  have : IsNoetherianRing (CommAlgCat.of k K) := inferInstanceAs (IsNoetherianRing K)
  have := hf.locNoetherian
  exact (smooth_iff_regular_spec hf).mpr (hn.regular_of_dim_le_one hd)

end OAI.NumberTheory.Langlands.AG
