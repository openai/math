module
public import Mathlib.Topology.Instances.Real.Lemmas

public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.HeightBasic
public import OAI.NumberTheory.Langlands.AG.Rows
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Anchored tests for vertical heights

We may fix the valued field and parameter value for testing closed
conditions on tuples of normalized heights.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open VHeight

variable {k : Type} [Field k]
  {X : Space k} {G : GD X} {t : Parameter G}

def VHeight.Visible (h : VHeight t) : Prop :=
  h.Verdant ∨ ∃ d, ofDivR t.bare d = h

lemma VHeight.visible_ofDivR (d : VDivR t) : (ofDivR t d).Visible :=
  .inr ⟨_, ofDivR_bare d⟩

class AnchorAPI (k : Type) [Field k] : Prop where
  test {X : Space k} {G : GD X} {t : Parameter G}
    (Xok : Charted X)
    (K : ValEnv k) [IsAlgClosed K.K] (τ : K.R) (τne : τ ≠ 0) (τpos : 0 < K.val (K.ι τ))
    {C : Set X.Pt} (hc : IsLocallyClosed C)
    {S : Set ({h : VHeight t // h.Visible} → ℝ)} (hs : IsClosed S)
    (test : ∀ (y : X K.R) hy, t.val y = τ → K.center y ∈ C →
      (fun h => h.val K ⟨y, hy⟩ / K.val (K.ι τ)) ∈ S)
    (A : ValEnv k) (x : X A.R) (hx) (hp : 0 < scalar t A ⟨x, hx⟩) (he : A.center x ∈ C) :
    (fun h => h.val A ⟨x, hx⟩ / scalar t A ⟨x, hx⟩) ∈ S

namespace VHeight

variable [AnchorAPI k]
    (Xok : Charted X)
    (K : ValEnv k) [IsAlgClosed K.K] (τ : K.R) (τne : τ ≠ 0) (τpos : 0 < K.val (K.ι τ))

include Xok τne τpos

lemma anchor {C : Set X.Pt} (hc : IsLocallyClosed C)
    {ι : Type*} (h : ι → VHeight t) (hh : ∀ i, (h i).Visible)
    {S : Set (ι → ℝ)} (hs : IsClosed S)
    (test : ∀ (y : X K.R) hy, t.val y = τ → K.center y ∈ C →
      (fun i => h i K ⟨y, hy⟩ / K.val (K.ι τ)) ∈ S)
    (A : ValEnv k) (x : X A.R) (hx) (hp : 0 < scalar t A ⟨x, hx⟩) (he : A.center x ∈ C) :
    (fun i => h i A ⟨x, hx⟩ / scalar t A ⟨x, hx⟩) ∈ S :=
  AnchorAPI.test (t := t) Xok K τ τne τpos hc
    (hs.preimage (show Continuous (fun z : {h : VHeight t // h.Visible} → ℝ =>
      fun i => z ⟨h i, hh i⟩) from continuous_pi fun _ => continuous_apply _)) test A x hx hp he

lemma Verdant.anchor_le {h g : VHeight t} (hh : h.Verdant) (hg : g.Verdant)
    (test : ∀ (y : X K.R) hy, t.val y = τ → h K ⟨y, hy⟩ ≤ g K ⟨y, hy⟩) :
    h ≤ g := by
  rintro A ⟨x, hx⟩
  by_cases u : IsUnit (t.val x)
  · rw [hh.regular.unit x hx u, hg.regular.unit x hx u]
  have hp : 0 < scalar t A ⟨x, hx⟩ := by
    have hn : A.ι (t.val x) ≠ 0 := by simpa
    exact lt_of_le_of_ne (A.val_nonneg hn) (fun e => u ((A.val_eq_zero_iff hn).mp e.symm))
  apply (div_le_div_iff_of_pos_right hp).mp
  exact AnchorAPI.test (t := t) Xok K τ τne τpos isClosed_univ.isLocallyClosed
    (isClosed_le (continuous_apply ⟨h, .inl hh⟩) (continuous_apply ⟨g, .inl hg⟩))
    (fun y hy e _ => (div_le_div_iff_of_pos_right τpos).mpr (test y hy e))
    A x hx hp trivial

end VHeight
end OAI.NumberTheory.Langlands.AG
