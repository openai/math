module

public import OAI.NumberTheory.Langlands.BlochKato.Spines.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile

/-!
# Aperture pitch calculations

One-sided probe filter; slab endpoint convention agreement with panels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections Packet _root_.MeasureTheory Filter TimeGroup Set
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Approach the identity at slightly positive pitch. -/
def rightProbe : Filter (Strip G) :=
  (𝓝[>] (0:ℝ)).bind fun x => thin (Multiplicative.ofAdd x, 1)

instance [T2Space G] [SecondCountableTopology G] : (rightProbe (G := G)).NeBot := by
  refine ⟨fun h => ?_⟩
  have w : ∀ᶠ _ in rightProbe (G := G), False := by rw [h]; simp
  rw [rightProbe,eventually_bind] at w
  obtain ⟨_,hw⟩ := w.exists
  exact hw.exists.choose_spec

lemma rightProbe_le : rightProbe ≤ thin (1 : TimeGroup G) := by
  rw [Filter.le_def]
  intro s hs
  change ∀ᶠ t in thin _, t ∈ s at hs
  rw [eventually_thin,Cell.eventually_near] at hs
  obtain ⟨U,hU,w⟩ := hs
  change ∀ᶠ t in rightProbe, t ∈ s
  rw [rightProbe,eventually_bind]
  have lim : Tendsto (fun x => (Multiplicative.ofAdd x, (1:G))) (𝓝[>] (0:ℝ)) (𝓝 1) :=
    (by fun_prop : ContinuousAt _ _).mono_left nhdsWithin_le_nhds
  filter_upwards [lim.eventually (eventually_eventually_nhds.mpr hU)] with x hx
  exact eventually_thin.mpr (Cell.eventually_near.mpr ⟨U,hx,w⟩)

lemma rightProbe_deep (p : Nat.Primes) {L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    ∀ᶠ t : Strip G in rightProbe, ∃ B : Box L, t.profile ≤ B.profile ∧ d ≤ B.lowerDepth p d := by
  rw [rightProbe,eventually_bind]
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hL)]
    with x hx hx'
  change 0 < x at hx
  change x < L at hx'
  let I : FBand L := ⟨x/2,L, by linarith, by linarith⟩
  have lim : Tendsto (fun a => (d-a * logPrime p)*I.lower)
      (𝓝[>] 0) (𝓝 (d*I.lower)) := by
    simpa using ((by fun_prop : ContinuousAt (fun a => (d-a * logPrime p)*I.lower) 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
  have lo : 1 < I.lower := Real.one_lt_exp_iff.mpr (by dsimp [I]; linarith)
  let z : TimeGroup G := (Multiplicative.ofAdd x, 1)
  have u : {y : TimeGroup G | y.1.toAdd ∈ Ioo I.lo I.hi} ∈ 𝓝 z :=
    (by fun_prop : ContinuousAt (fun y : TimeGroup G => y.1.toAdd) z)
      (Ioo_mem_nhds (show x / 2 < x by linarith) hx')
  filter_upwards [(lim.comp (tendsto_age_thin z)).eventually
      (lt_mem_nhds ((lt_mul_iff_one_lt_right hd).mpr lo)),
      (tendsto_cell_thin z).eventually (Cell.eventually_closure_subset u)] with t ht c
  refine ⟨⟨I,t.age,t.pos⟩, fun y => ?_, le_trans (le_of_lt ht)
    (mul_le_mul_of_nonneg_right (le_max_left ..) (zero_lt_one.trans lo).le)⟩
  rw [Strip.profile_apply]
  by_cases hy : y ∈ t.cell.set
  · have h := c (subset_closure hy)
    rw [indicator_of_mem hy,Box.profile,Box.bar,Profile.bar_mem]
    · exact le_max_left ..
    · exact ⟨⟨h.1,h.2.le⟩, trivial⟩
  · rw [indicator_of_notMem hy]
    exact Profile.nonneg _ _

variable [T2Space G] {p : Nat.Primes}

lemma Panel.paint_const_ae (a : ℝ) :
    ∀ᵐ z : TimeGroup G ∂kappa G, paint (p := p) (Mask.const a) z =
      Profile.slab 0 (logPrime p) a z := by
  have h : MeasurePreserving (fun z : TimeGroup G => z.1.toAdd) (kappa G) volume :=
    preserving_toAdd.comp measurePreserving_fst
  have n (b : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ b := by simp [ae_iff]
  filter_upwards [h.quasiMeasurePreserving.ae (n 0),
    h.quasiMeasurePreserving.ae (n (logPrime p))] with z hz hz'
  by_cases m : z ∈ phaseSet G p
  · rw [Profile.bar_mem .univ _ ⟨⟨lt_of_le_of_ne m.1 hz.symm,m.2.le⟩, trivial⟩]
    exact paint_coe _ ⟨z,m⟩
  · rw [paint_off _ m, Profile.bar_notMem]
    exact fun k => m ⟨k.1.1.le,lt_of_le_of_ne k.1.2 hz'⟩

end OAI.NumberTheory.Langlands.BlochKato.Spines
