module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sandwich
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Laws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FullBox
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial

/-!
# Cheap focusing

A single separating cap is a sharp-price focus **at every width** under
a scale-free narrow-error condition. Separation thus gives
`transfer:approx` (focusing part).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open MeasureTheory.Langlands

open Filter TimeGroup Multiplicative _root_.MeasureTheory
open scoped Topology
open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} (hl : l.Valid) (ht : t.Valid)
variable {f g : Profile G} {B C : Box L} {w : ℝ}

include hl ht in
lemma Interpolates.rankLaws [LengthComplete R.G] (i : l.Interpolates) :
    l.source.RankLaws where
  source := ht.toValid
  rk_ker hw f := i hw f
  ker_sup hw := (hl.kernel_laws ht hw).sup

variable {K U : Set G} {c δ : ℝ}

namespace IsSeparator

theorem le_ae (h : l.IsSeparator B K U c f) (m : MeasurableSet K) :
    (B.bar m).toFun ≤ᵐ[kappa G] f.toFun := by
  filter_upwards [Box.ae_time_ne (G := G) B.band.hi] with z ne
  by_cases b : z.1.toAdd ∈ B.band.region ∧ z.2 ∈ K
  · rw [Box.bar_mem _ _ b]
    exact h.ge_age ⟨b.1.1,b.1.2.lt_of_ne ne⟩ b.2
  rw [Box.bar_notMem _ _ b]
  exact f.nonneg _

theorem mass_lower (h : l.IsSeparator B K U c f) (m : MeasurableSet K) :
    B.mass * (haarProb G).real K ≤ f.mass := by
  rw [← Box.mass_bar B m]
  exact integral_mono_ae (integrable _) (integrable _) (h.le_ae m)

theorem le_age (h : l.IsSeparator B K U c f) (z) : f z ≤ B.age := by
  by_cases hz : f z = 0
  · exact hz.le.trans B.pos.le
  exact (h.bound_interior z hz).2.2

include hl ht in
theorem cheap [LengthComplete R.G] (i : l.Interpolates)
    (h : l.IsSeparator B K U c f)
    (m : MeasurableSet K) (hd : 0 ≤ δ)
    (pay : B.band.lower * c ≤ δ * B.band.len * (haarProb G).real K)
    (w : ℝ) :
    l.source.height w f ≤ ENNReal.ofReal (w * f.moment + δ * f.mass) := by
  rcases le_total w f.mass with le|le
  · rw [(i.rankLaws hl ht).height_eq_zero_of_le_mass le]
    exact zero_le
  have hw := f.mass_nonneg.trans le
  rw [← ENNReal.ofReal_toReal (h.regular.height_ne_top hl ht hw)]
  apply ENNReal.ofReal_le_ofReal
  refine (h.regular.height_le_qdeg hl ht hw h.fit (i.interp ht le)).trans
    ((h.qdeg_le hl ht w).trans ?_)
  rw [add_comm]
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left (h.mass_lower m) hd))
  unfold Box.mass
  linarith only [mul_le_mul_of_nonneg_left pay B.pos.le]

end IsSeparator

variable [LengthComplete R.G]
include hl ht

theorem Separation.exists_focus_rect [T2Space G]
    (sep : l.Separation) (i : l.Interpolates)
    {x : Multiplicative ℝ} {V} (hx : V ∈ 𝓝 x)
    (hK : IsCompact K) (pos : 0 < (haarProb G).real K)
    (hU : IsOpen U) (sub : K ⊆ U) (hd : 0 < δ) :
    ∃ f, (∀ w, l.source.Focus w (V ×ˢ U) δ f) ∧ ∃ B c, l.IsSeparator B K U c f := by
  obtain ⟨d,hb,step⟩ := sep K U hK hU sub
  obtain ⟨I,_,inc,le⟩ := FBand.exists_narrow ht.pos hb
    (show ofAdd ⁻¹' V ∈ 𝓝 x.toAdd from hx)
  obtain ⟨c,lim,k⟩ := step I.len I.len_pos le
  have bd : ∀ᶠ a in 𝓝[>] (0 : ℝ), I.lower * c a < δ * I.len * (haarProb G).real K :=
    (lim.const_mul I.lower).eventually
      (gt_mem_nhds (by rw [mul_zero]; exact mul_pos (mul_pos hd I.len_pos) pos))
  obtain ⟨a,hca,pa,la⟩ := (bd.and (Ioc_mem_nhdsGT hd)).exists
  let B : Box L := ⟨I,a,pa⟩
  obtain ⟨f,h⟩ := k B rfl
  exact ⟨f,fun w => {
    mass_pos := lt_of_lt_of_le (mul_pos B.mass_pos pos) (h.mass_lower hK.measurableSet)
    lsc := h.lsc
    support := by
      intro z hz
      obtain ⟨⟨lo,hi⟩,m,_⟩ := h.bound_interior z hz
      exact ⟨inc ⟨lo.le,hi.le⟩,m⟩
    le z := (h.le_age z).trans la
    cheap := h.cheap hl ht i hK.measurableSet hd.le hca.le w
  }, B,c _,h⟩

theorem Separation.exists_focus [T2Space G] (sep : l.Separation) (i : l.Interpolates)
    {z : TimeGroup G} {D} (hz : D ∈ 𝓝 z) (hd : 0 < δ) :
    ∃ f, l.Regular f ∧ ∀ w, l.source.Focus w D δ f := by
  obtain ⟨V,hx,U,hy,sub⟩ := mem_nhds_prod_iff.mp hz
  obtain ⟨K,hK,yk,ku⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hy)
  have pos := ENNReal.toReal_pos
    ((haarProb G).measure_pos_of_mem_nhds (mem_interior_iff_mem_nhds.mp yk)).ne'
    (measure_ne_top _ _)
  obtain ⟨f,F,B,c,H⟩ := sep.exists_focus_rect hl ht i hx hK pos isOpen_interior ku hd
  exact ⟨f,H.regular,fun w =>
    (F w).mono (fun _ m => sub ⟨m.1,interior_subset m.2⟩) le_rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
