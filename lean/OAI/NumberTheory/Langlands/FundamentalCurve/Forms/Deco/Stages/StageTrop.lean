module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages.StageRing
public import OAI.NumberTheory.Langlands.FundamentalCurve.TropBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Access
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Valuative

/-!
# Tropical terms at the meromorphic localization as direct limit

Common in FC §§70–71 and P3.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages

open CategoryTheory Sites Filter

variable {k : Type} [Field k] {R : CommAlgCat.{0} k} {d : Deco R}
    {U : Stages d} {s : U.S}

variable (U) in
public theorem trop_surj (D : Trop k d.Mer) :
    ∀ᶠ t in atTop, ∃ e, Trop.map (U.toMer t).hom e = D := by
  obtain ⟨A,hA,h⟩ := Trop.finite_supp D
  filter_upwards [(eventually_all_finite hA).mpr (fun x _ => U.toMer_surj x)] with t ht
  exact h _ (fun x hx => ht x hx)

public theorem trop_le {a b : Trop k (U.O s)}
    (h : Trop.map (U.toMer s).hom a ≤ Trop.map (U.toMer s).hom b) :
    ∀ᶠ t in atTop, ∃ p : s ≤ t, Trop.map (U.res p).hom a ≤ Trop.map (U.res p).hom b := by
  obtain ⟨A,hA,h⟩ := Trop.finite_comparison h
  filter_upwards [eventually_ge_atTop s, (eventually_all_finite A.finite_toSet).mpr
    (fun x hx => toMer_zero (hA x hx))] with t ht hb
  exact ⟨ht, h _ _ (fun x hx => (hb x hx).choose_spec)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages
