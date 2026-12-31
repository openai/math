module

public import OAI.NumberTheory.Langlands.DisplayAPI
public import OAI.NumberTheory.Langlands.UFrame.BrewWindow
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-! # Film closeness -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom

open scoped Ac
open Filter Topology Display

variable {I : Type} (U : UFrame I)

lemma uniform_small [U.CI] {Z : Type*} [Nonempty Z] (x : I → Z → ℝ)
    (h : ∀ z : I → Z, Tendsto (fun i => x i (z i)) U.f (𝓝 0)) :
    ∃ ε : I → ℝ, Tendsto ε U.f (𝓝 0) ∧ ∀ᶠ i in U.f, ∀ z, x i z ≤ ε i := by
  obtain ⟨δ, -, hδ, ht⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  have un (n) : ∀ᶠ i in U.f, ∀ z, x i z ≤ δ n := by
    exact U.eventually_forall.mpr (fun z => (h z).eventually (ge_mem_nhds (hδ n).1))
  obtain ⟨n,hn,h⟩ := U.diagonal un
  exact ⟨_,ht.comp hn,h.mono fun i hi => hi _ le_rfl⟩

variable [Serre.Available.{0}] [Brew] {d : ℝ}

lemma dist_bsub (P : I → Cloud) (X) (f g : U.RawCut P d X) :
    Tendsto (fun i => dist (f i) (g i)) U.f (𝓝 (dist (U.bsub P d X f) (U.bsub P d X g))) := by
  simp only [dist_eq_rdist, rdist_eq, ← U.bsub_sup, ← U.bsub_inf]
  exact (U.bsub_len ..).sub (U.bsub_len ..)

variable [Wires.ExtensionKit.{0,0}] [Blend] [U.CI]
  {M : Type} {B : Cloud} {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D} {L : Slide S a}

lemma represents_near {X} {p : Sb ((L.rig U).actor.W.eval d X)}
    {f g : Slide.Film D (B := B) (U := U) X d}
    (hf : L.Represents p f) {ε : I → ℝ} (hε : Tendsto ε U.f (𝓝 0))
    (h : ∀ᶠ i in U.f, ∀ z : a.End, dist (f i z) (g i z) ≤ ε i) :
    L.Represents p g where
  ep z := by
    rw [hf.ep]
    exact dist_le_zero.mp (le_of_tendsto_of_tendsto (dist_bsub ..) hε
      (h.mono fun i hi => hi (z i)))
  ambient := by
    rw [hf.ambient]
    apply dist_le_zero.mp
    refine le_of_tendsto_of_tendsto (dist_bsub ..) hε ?_
    filter_upwards [h] with i hi
    exact le_of_tendsto (dist_bsub ..) (a.ae.mono fun z hz => hi ⟨z,hz⟩)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
