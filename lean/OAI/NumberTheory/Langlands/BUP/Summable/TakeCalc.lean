module

public import OAI.NumberTheory.Langlands.BUP
public import Mathlib.Analysis.Complex.Basic
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.BUP.UltraAPI

/-!
# Linearity of pooled charges
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BUP.Summable

open CategoryTheory DG Filter Topology

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} (v : K.Valid)
  {x y z : ∀ i, (C i).Obj → ℂ}
include v

theorem tendsto_at (h : K.Summable x) {X : K.cat.Obj} {a : K.pre.Obj}
    (e : K.ob a ≅ X) :
    Tendsto (fun i => x i (a.1 i)) U.f (𝓝 (K.take x X)) := by
  rw [← (h.isCharge v).iso e]
  exact h.tendsto v a

theorem take_add (hz : K.Summable z) (hx : K.Summable x) (hy : K.Summable y)
    (f : ∀ᶠ i in U.f, z i = x i + y i) :
    K.take z = K.take x + K.take y := by
  funext X
  obtain ⟨a,⟨e⟩⟩ := v.exists_rep X
  exact tendsto_nhds_unique (hz.tendsto_at v e)
    (((hx.tendsto_at v e).add (hy.tendsto_at v e)).congr'
      (f.mono fun _ h => congrFun h.symm _))

theorem take_smul (hz : K.Summable z) (hx : K.Summable x)
    {r} {s : ℂ} (l : Tendsto r U.f (𝓝 s))
    (f : ∀ᶠ i in U.f, z i = r i • x i) :
    K.take z = s • K.take x := by
  funext X
  obtain ⟨a,⟨e⟩⟩ := v.exists_rep X
  exact tendsto_nhds_unique (hz.tendsto_at v e)
    ((l.smul (hx.tendsto_at v e)).congr' (f.mono fun _ h => congrFun h.symm _))

theorem take_zero (hz : K.Summable z) (f : ∀ᶠ i in U.f, z i = 0) :
    K.take z = 0 := by
  funext X
  obtain ⟨a,⟨e⟩⟩ := v.exists_rep X
  exact tendsto_nhds_unique (hz.tendsto_at v e)
    (tendsto_const_nhds.congr' (f.mono fun _ h => congrFun h.symm _))

end OAI.NumberTheory.Langlands.BUP.Summable
