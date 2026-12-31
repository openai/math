module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Brush
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Buoy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Focus

/-!
# Pixel: hyper focus lemmas

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel



open Studio Scale Filter Light _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

theorem FocusAPI.lace_fine (h : FocusAPI K) {I : ℕ → Type}
    (x : Buoy I K) (u : Mesh K) (n i) :
    (x.lace u n i).Fine (u.nearby n) :=
  x.fine_lace u n i (h.lace (x.nonneg n i) (u.mem n))

variable {I : ℕ → Type} {R : Rates K} {b : Brush I K} {E : HS I K} {side : Bool} {fee : HP I K}

section
variable [∀ n, Finite (I n)]

private theorem zoom (h : FocusAPI K) (P : ∀ n, I n → Lace K → Lace K → Prop)
    (hP : ∀ᶠ n in uf.f, ∀ i, ∃ U ∈ 𝓝 (1 : TimeGroup K),
      ∀ x y : Lace K, x.Fine U → y.Fine U → P n i x y) :
    ∀ᶠ u in atTop, ∀ᶠ n in uf.f, ∀ i (x y : Buoy I K),
      P n i (x.lace u n i) (y.lace u n i) := by
  let Q n U := ∀ i, ∀ x y : Lace K, x.Fine U → y.Fine U → P n i x y
  let H n := ∃ U ∈ 𝓝 (1 : TimeGroup K), Q n U
  have v : ∀ᶠ n in uf.f, H n := by
    filter_upwards [hP] with n hn
    choose U mem fine using hn
    exact ⟨⋂ i, U i, iInter_mem.mpr mem, fun i x y hx hy =>
      fine i x y (hx.mono (Set.iInter_subset U i)) (hy.mono (Set.iInter_subset U i))⟩

  have e (n) : ∃ U ∈ 𝓝 (1 : TimeGroup K), H n → Q n U := by
    by_cases g : H n
    · obtain ⟨U,m,f⟩ := g; exact ⟨U,m,fun _ => f⟩
    · exact ⟨_,univ_mem,fun k => (g k).elim⟩
  choose U m f using e
  filter_upwards [eventually_ge_atTop (⟨U,m⟩ : Mesh K)] with u hu
  filter_upwards [v] with n hn i x y
  exact f n hn i _ _ ((h.lace_fine x u n i).mono (hu n)) ((h.lace_fine y u n i).mono (hu n))

theorem FocusAPI.eventually_focused (h : FocusAPI K) (g : b.Etches R E side fee) :
    ∀ᶠ u in atTop, ∀ᶠ n in uf.f, ∀ i (x y : Buoy I K),
      Focused (b.c n i) (x.lace u n i) (y.lace u n i) := by
  apply zoom h
  filter_upwards [g.ok] with n hn i
  exact h.focus (hn i).1

theorem FocusAPI.eventually_legible (h : FocusAPI K) (g : b.Etches R E side fee)
    {f : Hue I K} (r : b.Reads f) :
    ∀ᶠ u in atTop, ∀ᶠ n in uf.f, ∀ i (x y : Buoy I K),
      Legible (b.c n i) (f n i) (blur n) (x.lace u n i) (y.lace u n i) := by
  apply zoom h
  filter_upwards [g.ok,r] with n hn rh i
  exact h.legible (hn i).1 (rh i).1 (rh i).2 (half_lt_self (blur_pos n))

end


/-- Change the observable off the wall; readings and samples unchanged. -/
theorem Brush.Reads.change (g : b.Etches R E side fee) {f f' : Hue I K} (r : b.Reads f)
    (s : ∀ᶠ n in uf.f, ∀ i, Continuous (f' n i) ∧
      ∀ z, 0 < (reps E n i : Seam K) z → f n i z = f' n i z) :
    b.Reads f' ∧ (∀ᶠ n in uf.f, b.sample f n = b.sample f' n) := by
  constructor
  · filter_upwards [g.ok,r,s] with n h r s i
    refine ⟨(s i).1, ?_⟩
    intro j z hz
    obtain ⟨ok,p,-⟩ := h i
    have e (z) (hz : 0 < (b.c n i).P z) := (s i).2 z (by rwa [← p])
    rw [← e z (hz.trans_le (ok.le j z)), ← e _ (ok.pos j)]
    exact (r i).2 j z hz
  · filter_upwards [g.ok,s] with n h s
    funext ⟨i,j⟩
    exact (s i).2 _ (by rw [← (h i).2.1]; exact (h i).1.pos j)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

