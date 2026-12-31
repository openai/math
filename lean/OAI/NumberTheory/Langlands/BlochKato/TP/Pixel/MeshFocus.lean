module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Focus

/-!
# Pixel: focus and legibility on fine meshes

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Light Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]


private def Detect (F : Profile K) (U O : Set (TimeGroup K)) : Prop :=
  ∀ {a b : Lace K}, a.Fine U → b.Fine U →
    ∀ {j k}, Spots (a.cell j) (b.cell k) F → a.tag j / b.tag k ∈ O

private lemma eventually_detect (F : Profile K) {O}
    (ho : IsOpen O) (s : tsupport F ⊆ O) :
    ∀ᶠ U in (𝓝 (1 : TimeGroup K)).smallSets, Detect F U O := by
  let p (z : TimeGroup K × TimeGroup K × TimeGroup K) := z.2.1⁻¹ * z.1 * z.2.2
  obtain ⟨_,V,_,hv,hs,hv1,h⟩ := generalized_tube_lemma F.hasCompactSupport
    (isCompact_singleton (x := (1,1))) (ho.preimage (show Continuous p by fun_prop)) (by
      rintro ⟨x,m⟩ ⟨hx,hm⟩
      obtain rfl := mem_singleton_iff.mp hm
      simpa [p] using s hx)
  obtain ⟨_,h1,_,h2,hy⟩ := mem_nhds_prod_iff.mp (hv.mem_nhds (hv1 rfl))
  filter_upwards [eventually_smallSets_subset.mpr (inter_mem h1 h2)] with U hu
  rintro a b ha hb j k ⟨x,hx,y,hy',hf⟩
  have m : p (x/y,x/a.tag j,y/b.tag k) ∈ O :=
    h ⟨hs hf, hy ⟨(hu (ha j x hx)).1,(hu (hb k y hy')).2⟩⟩
  convert m using 1
  dsimp [p]
  simp [div_eq_mul_inv, mul_assoc]


variable {R : Rates K} {c : Comb K}

lemma focus (g : c.OK R) :
    ∃ U ∈ 𝓝 (1 : TimeGroup K),
      ∀ a b : Lace K, a.Fine U → b.Fine U → Focused c a b := by
  have pair (i l : c.I) :
      ∀ᶠ U in (𝓝 (1 : TimeGroup K)).smallSets,
      ∀ a b : Lace K, a.Fine U → b.Fine U → ∀ j k,
        Spots (a.cell j) (b.cell k) (c.F i) →
        Spots (a.cell j) (b.cell k) (c.F l) → i = l := by
    by_cases h : i = l
    · simp [h]
    obtain ⟨_,_,ha,hb,sa,sb,d⟩ := normal_separation
      (isClosed_tsupport _) (isClosed_tsupport _) (g.sep h)
    filter_upwards [eventually_detect _ ha sa, eventually_detect _ hb sb] with U da db
    intro a b fa fb j k x y
    exact False.elim (disjoint_left.mp d (da fa fb x) (db fa fb y))
  obtain ⟨U,hu,h⟩ := eventually_smallSets.mp
    (eventually_all.mpr fun i => eventually_all.mpr (pair i))
  exact ⟨U,hu,fun a b fa fb j k i x l y => h U Subset.rfl i l a b fa fb j k x y⟩


lemma legible {β δ ε} (h : Continuous β) (s : c.Sampled β δ) (d : δ < ε) :
    ∃ U ∈ 𝓝 (1 : TimeGroup K),
      ∀ a b : Lace K, a.Fine U → b.Fine U → Legible c β ε a b := by
  have step (i) :
      ∀ᶠ U in (𝓝 (1 : TimeGroup K)).smallSets,
      Detect (c.F i) U {z | |β z - β (c.tag i)| < ε} := by
    apply eventually_detect _ (isOpen_lt (h.sub continuous_const).abs continuous_const)
    have m : tsupport (c.F i) ⊆ {z | |β z - β (c.tag i)| ≤ δ} :=
      closure_minimal (fun z hz => s i z (lt_of_le_of_ne' ((c.F i).nonneg z) hz))
        (isClosed_le (h.sub continuous_const).abs continuous_const)
    exact fun _ hz => lt_of_le_of_lt (m hz) d
  obtain ⟨U,hu,f⟩ := eventually_smallSets.mp (eventually_all.mpr step)
  exact ⟨U,hu,fun _ _ a b i _ _ w => le_of_lt (f U Subset.rfl i a b w)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
