module

public import OAI.NumberTheory.Langlands.Bose.Delta
public import OAI.NumberTheory.Langlands.Bose.Hidden
import OAI.NumberTheory.Langlands.Bose.Single.Reroot

/-!
# Single-fan insertion over peaked backup
-/

public section
namespace OAI.NumberTheory.Langlands.Bose

open _root_.MeasureTheory Tensor Roots

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {q : ℕ}

theorem integrable_delta {b} (hb : 0 < b) {f g : E → ℝ} (hf : IsPL f) (hg : IsPL g)
    (lt : q = 0 → f 0 < g 0) :
    Integrable (delta f g) (cutNu E b q) := by
  refine cutNu_pl hb ((hf.max hg).sub hg) fun hq => ?_
  filter_upwards [(isOpen_lt hf.continuous hg.continuous).mem_nhds (lt hq)] with z hz
  exact sub_eq_zero.mpr (max_eq_right hz.le)

theorem integrable_fan {b} (hb : 0 < b) {F : Fan E} {o} (pk : q = 0 → F.Peak o) :
    Integrable (fun z => F.prof z - aff o z) (cutNu E b q) := by
  refine cutNu_pl hb (F.pl.sub (.aff o)) fun hq => ?_
  filter_upwards [(pk hq).near] with z hz using sub_eq_zero.mpr hz

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A] {σ : Stage E K}

open Single in
theorem Fan.Peak.pays {G : Fan E} {o} (h : G.Peak o)
    (hok : CutOK K q) (hd : σ.Euclidean)
    {s : Back E K A} {x : Sheet E A} {u}
    (hid : Hidden q s u) (hg : Covers σ s x u G)
    {F : Fan E} (lt : q = 0 → F.prof 0 < G.prof 0) :
    Pays σ.p s x (F.sheet σ.b u) (∫ z, delta F.prof G.prof z ∂cutNu E σ.b q) := by
  rw [← Single.panel_sheet F _ (fun _ => u)]
  have hp : (Single.panel G).Available σ s x (fun _ => u) := avail.mpr hg
  refine (root q o).pays σ s hok _ (fun _ => hid)
    (hp.mono (root_le q h.mem)) hp (price_lt_top σ q o hok h) ?_
  have hm : o ∈ G ⊔ F := mem_max.mpr (.inl h.mem)
  have i : Integrable (delta G.prof (aff o)) (cutNu E σ.b q) := by
    rw [h.delta_eq]; exact integrable_fan σ.pos (fun _ => h)
  have eq (D : Fan E) (hm : o ∈ D) :
      (fun z => D.prof z - aff o z) = delta D.prof (aff o) := by
    ext z; rw [delta, max_eq_left (le_prof hm z)]
  rw [← show Single.panel (G ⊔ F) = Single.panel G + Single.panel F from panel_max ..,
    ← Single.price, ← Single.price, full σ hok hd hm (fun e => h.max (lt e)),
    full σ hok hd h.mem (fun _ => h), eq _ hm, eq _ h.mem,
    h.delta_max i (integrable_delta σ.pos F.pl G.pl lt), EReal.coe_add]

end OAI.NumberTheory.Langlands.Bose
