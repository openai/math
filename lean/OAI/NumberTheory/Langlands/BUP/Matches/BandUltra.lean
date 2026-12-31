module

public import OAI.NumberTheory.Langlands.BandDef
public import OAI.NumberTheory.Langlands.UltraCut
import OAI.NumberTheory.Langlands.Price.BandLimit
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Continuity of integrated high charge through bounded ultraproducts
-/

public section

namespace OAI.NumberTheory.Langlands.BUP.Matches

open DG Filter Topology

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {s : Series U C} {P : Prices C} [Law] [U.CI] (m : K.Matches s)

lemma tendsto_bandHigh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Z : ∀ i, (C i).Obj → E} {W : K.cat.Obj → E} {k : ℝ}
    (c : (K.price s m.priced).Capped W k)
    (g : ∀ᶠ i in U.f, (P i).Capped (Z i) k)
    (t : ∀ y (hy : s.Aligned P y),
      Tendsto (fun i => Z i (y i)) U.f (𝓝 (W (K.ob (m.run hy)))))
    {x : ∀ i, (C i).Obj} (h : s.Aligned P x) (a b : ℝ) :
    Tendsto (fun i => (P i).bandHigh (Z i) a b (x i)) U.f
      (𝓝 ((K.price s m.priced).bandHigh W a b (K.ob (m.run h)))) := by
  refine Price.tendsto_bandHigh c g ((m.mass_limit h).eventually
    (ge_mem_nhds (lt_add_one _))) ?_ a b
  intro p
  obtain ⟨v,hv,H⟩ := m.exists_cut h p
  rw [c.charge.iso H.upper.some]
  exact ⟨v,hv,t _ _⟩

end OAI.NumberTheory.Langlands.BUP.Matches
