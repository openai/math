module
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.LimitDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Compare
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Core
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Flow

/-! # Transfer of bounded energy along stagewise comparisons -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {ι : Type*} {l : Filter ι} {L : ι → Type*} [∀ i, RankLat (L i)]
  {d h : ∀ i, Deg (L i) ℝ} {s : ∀ i, Set (L i)} {c : ι → ℝ} {β c₀ : ℝ}

theorem ENet.compare (hd : ENet l d) (hh : ∀ᶠ i in l, (h i).EBase)
    (hb : 0 < β) (hc : Tendsto c l (𝓝 c₀))
    (hs : ∀ᶠ i in l, ⊥ ∈ s i ∧ ⊤ ∈ s i)
    (q : ∀ᶠ i in l, (d i).Compare (h i) (s i) β (c i)) :
    ENet l h := by
  obtain ⟨b, hd⟩ := eNet_iff.mp hd
  refine eNet_iff.mpr ⟨(2*b-(c₀-1))/(2*β), ?_⟩
  filter_upwards [hd, hh, hs, q, hc.eventually (le_mem_nhds (sub_one_lt c₀))]
    with i ⟨hd, hb'⟩ hh hs q hc
  exact ⟨q.eFin hb hs.1 hs.2 hd hh, (le_div_iff₀' (by positivity)).mpr (by
    linarith only [q.s_le hb hs.1 hs.2 hd hh, hb', hc])⟩

end OAI.NumberTheory.BSD.RADCOM.Deg
