module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bpi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.FastPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.AImpl.AcyclicImpl

/-! # Torsion at acyclic fibers -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

noncomputable section

namespace BSD.P3.Jensen

open Vol

open Potential Paired Paired.Blocks Dyad Filter
open scoped Topology

variable {P : Probe} [P.Saturated]
variable (F : Pair (Entire (Ban ℂ P)) (ZMod 2))

structure RapidSeries : Prop where
  nuc : ∀ t i, NSeries ((F.blocks - basic F.R).get t i)
  rapid : ∀ t i (r : ℝ), Rapid (fun z : {z : ℂ // ‖z‖ ≤ r} ↦
    (Entire.eval z.val).map ((F.blocks - basic F.R).get t i))

variable {X : ℤ → Entire (Ban ℂ P)} (f : ∀ i, X i ⟶ X i)

/-- The evaluated pivots of `F` are diagonal products by parity of the `f` family. -/
def Folded : Prop :=
  ∀ i : ZMod 2, ∃ e : (F.R i).base ≅
      Ban.bpi (fun n : {n : ℤ // (n : ZMod 2) = i} ↦ (X n).base),
    ∀ n (z : ℂ), (Entire.eval z).map (F.blocks.p i) ≫ e.hom ≫ Ban.bπ _ n =
      e.hom ≫ Ban.bπ _ n ≫ (Entire.eval z).map (f n)

variable {F f}

theorem RapidSeries.pivot (h : RapidSeries F) (i : ZMod 2) :
    NSeries (F.blocks.p i - 𝟙 _) := h.nuc .p i

theorem RapidSeries.fastPair (h : RapidSeries F) (z : ℂ) :
    FastPair (F.map (Entire.eval z)) := by
  intro t i
  have := (h.rapid t i ‖z‖).fast ⟨z, le_rfl⟩
  cases t <;> simpa

variable {z : ℂ}

theorem Folded.iso (hf : Folded F f) (hn : ∀ i, NSeries (F.blocks.p i - 𝟙 _))
    (hz : Regular f z) (i : ZMod 2) :
    IsIso ((F.map (Entire.eval z)).blocks.p i) := by
  exact AImpl.iso F f (fun z i => ⟨(hf i).choose, fun j => (hf i).choose_spec j z⟩) hn hz i

theorem Folded.pot_ap (hf : Folded F f) (hr : RapidSeries F) (hs : Sector f)
    {z : ℂ} (hz : Acyclic (F.map (Entire.eval z))) :
    Tendsto (pot f) (ap z) (𝓝 (τ (F.map (Entire.eval z)))) := by
  exact AImpl.pot_ap F f (fun z i => ⟨(hf i).choose, fun j => (hf i).choose_spec j z⟩) hr.nuc hr.rapid hs hz

end BSD.P3.Jensen

end
end OAI.NumberTheory.BirchSwinnertonDyer
