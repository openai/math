module
public import OAI.NumberTheory.BSD.C03.Form.Basic
public import OAI.NumberTheory.BSD.C03.Maps
import OAI.NumberTheory.BSD.C03.Form.Maps

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

class ChainComplete (A : AC) : Prop where
  rising {X : A.G.Obj} (L : ℕ → A.Form X) (hL : Monotone L)
      (hb : BddAbove (Set.range (fun n => (L n).mass))) :
    ∃ M : A.Form X, (∀ n, L n ≤ M) ∧ Tendsto (fun n => (L n).mass) atTop (𝓝 M.mass)

namespace ChainComplete

variable {A : AC}

/-- Compose the given generic isomorphisms back to the initial index. -/
private def seqIso {X : ℕ → A.G.Obj} (e : ∀ n, X n ≅ₒ X (n+1)) :
    ∀ n, X n ≅ₒ X 0
  | 0 => .refl _
  | (n+1) => (e n).symm.trans (seqIso e n)

/-- Limit of a sequence linked by isogenies. -/
theorem bundle [A.ChainComplete] (B : ℕ → A.Bundle)
    (f : ∀ n, B n ⟶ᵦ B (n+1))
    (hf : ∀ n, Bijective (f n).fiber)
    (hb : BddAbove (Set.range (fun n => (B n).mass))) :
    ∃ (D : A.Bundle) (g : ∀ n, B n ⟶ᵦ D),
      (∀ n, Bijective (g n).fiber) ∧ (∀ n, g (n+1) ∘ᵦ f n = g n) ∧
      Tendsto (fun n => (B n).mass) atTop (𝓝 D.mass) := by
  let X (n : ℕ) := (B n).fiber
  let e (n : ℕ) : X n ≅ₒ X (n+1) := ⟨(f n).fiber, hf n⟩
  let d := seqIso (X := X) e
  have step (n : ℕ) : (d (n+1)).hom.comp (f n).fiber = (d n).hom := by
    change (seqIso e (n+1)).hom.comp _ = _
    rw [seqIso]
    exact Hom.ext fun x => congrArg (d n) ((e n).symm_apply_apply x)
  let L (n : ℕ) := (B n).form.transport (d n)
  have hL : Monotone L := by
    refine monotone_nat_of_le_succ fun n => Form.transport_le_iff.mpr ?_
    rw [← step]
    exact (Form.integral_transport _ _).comp (f n).formIntegral

  have hmass : (fun n => (L n).mass) = (fun n => (B n).mass) := by
    funext n
    exact (Form.mass_transport ..).trans (B n).form_mass
  obtain ⟨M, hm, ht⟩ := ChainComplete.rising L hL (hmass.symm ▸ hb)
  have h (n : ℕ) : (B n).Integral M.bundle (d n).hom := by
    rw [← Bundle.form_integral, Form.bundle_form]
    exact Form.transport_le_iff.mp (hm n)
  refine ⟨M.bundle, fun n => (h n).lift, fun n => (d n).bijective,
    fun n => Bundle.Hom.ext_fiber (step n), ?_⟩
  exact hmass ▸ ht

end ChainComplete
end OAI.NumberTheory.BSD.AC
