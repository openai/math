module

public import OAI.AlgebraicGeometry.Langlands.Berk.Low
public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.AlgebraicGeometry.Langlands.DimDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Field
import OAI.AlgebraicGeometry.Langlands.Berk.CurveClosure

/-!
# From spectral comparison to classical comparison

For a Berkovich point `x` covered by a chart, `SpectralLow.low` converts a
spectral comparison at `x` into a classical comparison.
-/

@[expose] public section

open Topology Filter Set

namespace OAI.AlgebraicGeometry.Langlands.Berk

open NumberTheory.Langlands.LatticeModifications.Sampling

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid K A]

variable (K) in
/-- Lower comparison on the spectrum. For use on curve opens.
Harmonic minorants use only germs locally in the real span of constants
and log norms of analytic functions; test their actual values `a` on
the spectrum (given by limits on classical points).
-/
structure SpectralComparison (U : Set (Berk A)) (v : Berk A → EReal) : Prop where
  ne_bot : ∀ x ∈ U, v x ≠ ⊥
  lower : ∀ x ∈ U, LowerSemicontinuousAt v x
  compare : ∀ C ⊆ U, IsCompact C → ∀ g : (A →ₐ[K] K) → ℝ, HarmOn C g →
    ∀ a : Berk A → ℝ, (∀ x ∈ C, (x.cn K).NeBot ∧ Tendsto g (x.cn K) (𝓝 (a x))) →
      (∀ x ∈ frontier C, ↑(a x) ≤ v x) → ∀ x ∈ C, ↑(a x) ≤ v x

/-- Comes locally from a function with lower comparison on the spectrum. -/
def SpectralLow (x : Berk A) (u : (A →ₐ[K] K) → EReal) : Prop :=
  ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ v, SpectralComparison K U v ∧
    ∀ z, pt z ∈ U → u z = v (pt z)

private theorem harmonic_limit (c : Chart K A) {x : Berk A} (hx : x ∈ c.e.target)
    {g : (A →ₐ[K] K) → ℝ} (hg : HarmAt x g) :
    (x.cn K).NeBot ∧ Tendsto g (x.cn K) (𝓝 (extend g x)) := by
  rw [← c.map_point' hx, tendsto_map'_iff, c.extend_eq' hx]
  exact ⟨inferInstance, ((c.harm_iff' hx).mp hg).tendsto⟩

namespace SpectralComparison

open NumberTheory.Langlands

variable {U : Set (Berk A)} {v : Berk A → EReal} (h : SpectralComparison K U v)
include h

private theorem line_compare (c : Chart K A) (b : BLine.Box K)
    (hs : b.set ⊆ c.e.source ∩ c.e ⁻¹' U) {g : K → ℝ}
    (hg : BLine.HarmOn b.set g)
    (hb : ∀ y ∈ b.bd, ↑(BLine.extend g y) ≤ v (c.e y)) {y} (hy : y ∈ b.set) :
    ↑(BLine.extend g y) ≤ v (c.e y) := by
  -- Compare on the image of the line box under the chart.
  let C := c.e '' b.set
  have hC : IsCompact C :=
    b.isCompact.image_of_continuousOn
      (fun _ hp => (c.e.continuousAt (hs hp).1).continuousWithinAt)
  have hCU : C ⊆ U := image_subset_iff.mpr fun _ hp => (hs hp).2
  let G := g ∘ c.coord
  have hG p (hp : p ∈ b.set) : g =ᶠ[p.cn] G ∘ c.point := by
    filter_upwards [c.source_cn (hs hp).1] with z hz
    exact congrArg g (c.coord_point hz).symm
  have eq p (hp : p ∈ b.set) : extend G (c.e p) = BLine.extend g p :=
    (c.extend_eq (hs hp).1).trans (BLine.extend_congr (hG p hp)).symm
  rw [← eq y hy]
  have hG' : HarmOn C G := by
    rintro _ ⟨p, hp, rfl⟩
    exact (c.harm_iff (hs hp).1).mpr ((hg p hp).congr (hG p hp))
  refine h.compare C hCU hC G hG' (extend G) ?_ ?_ _ ⟨_, hy, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact harmonic_limit c (c.e.map_source (hs hp).1) (hG' _ ⟨_, hp, rfl⟩)
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := hC.isClosed.frontier_subset hx
    have hb' : p ∈ frontier b.set := by
      refine ⟨subset_closure hp, fun hi => hx.2 (mem_interior_iff_mem_nhds.mpr ?_)⟩
      rw [← c.e.map_nhds_eq (hs hp).1]
      exact image_mem_map (mem_interior_iff_mem_nhds.mp hi)
    rw [b.frontier_set] at hb'
    rw [eq p hp]
    exact hb p hb'

private theorem line_sh (hU : IsOpen U) (c : Chart K A) (m : ℝ)
    {y} (hs : y ∈ c.e.source) (hy : c.e y ∈ U) :
    BLine.SHPt (fun p => -clip m (v (c.e p))) y := by
  have hne p hp := h.ne_bot (c.e p) hp
  have hV : c.e ⁻¹' U ∈ 𝓝 y := c.e.continuousAt hs (hU.mem_nhds hy)
  constructor
  · intro r hr
    obtain ⟨hm, hr'⟩ := (lt_clip (hne y hy)).mp (neg_lt.mp hr)
    filter_upwards [(c.e.continuousAt hs).tendsto.eventually (h.lower _ hy _ hr'), hV]
      with p hp hp'
    exact neg_lt.mpr ((lt_clip (hne p hp')).mpr ⟨hm, hp⟩)
  · refine ⟨_, inter_mem (c.e.open_source.mem_nhds hs) hV, ?_⟩
    intro b hyb hb
    have hyb' := interior_subset hyb
    -- Mean inequality by harmonic interpolation of clipped boundary values.
    let f := fun p => clip m (v (c.e p))
    have hne' p (hp : p ∈ b.bd) := hne p (hb (b.bd_subset hp)).2
    have hav : b.avg (fun p => -f p) y = -b.avg f y := by
      simpa only [neg_one_mul] using b.avg_const_mul (-1) f y
    rw [hav, neg_le_neg_iff, le_clip (hne y hy)]
    refine ⟨b.avg_le_const hyb' (fun p hp => clip_le (hne' p hp)), ?_⟩
    have hav' : BLine.extend (b.interp f) y = b.avg f y := b.extend_interp _ hyb'
    rw [← hav']
    refine h.line_compare c b hb (b.harmOn_interp _) ?_ hyb'
    intro p hp
    rw [b.extend_interp_of_mem_bd _ hp]
    exact clip_le_self (hne' p hp)

/-- A bound on classical points near a covered point gives the bound
there (by trapping harmonic measure in a line chart). -/
theorem classical_ge (hU : IsOpen U) {x} (hx : x ∈ U) (cx : Covered K x) {m : ℝ}
    (hm : ∀ᶠ z in x.cn K, ↑m ≤ v (pt z)) :
    ↑m ≤ v x := by
  obtain ⟨c, hc⟩ := cx
  obtain ⟨y, hs, rfl⟩ : ∃ y ∈ c.e.source, c.e y = x :=
    ⟨_, c.e.map_target hc, c.e.right_inv hc⟩
  have hU' : c.e ⁻¹' U ∈ 𝓝 y := c.e.continuousAt hs (hU.mem_nhds hx)
  have hV : ∀ᶠ z in y.cn, c.e (BLine.pt z) ∈ U := BLine.tendsto_pt_cn y hU'
  suffices -clip m (v (c.e y)) ≤ -m from
    ((le_clip (h.ne_bot _ hx)).mp (neg_le_neg_iff.mp this)).2
  apply (h.line_sh hU c m hs hx).classical_le
  · filter_upwards [c.source_cn hs, hV] with z hz hz'
    exact (h.line_sh hU c m hz hz').upper
  · filter_upwards [c.source_cn hs, hV, (c.tendsto_point hs).eventually hm] with z hz hz' hz''
    rw [neg_le_neg_iff, le_clip (h.ne_bot _ hz'), c.map_pt hz]
    exact ⟨le_rfl, hz''⟩

end SpectralComparison

theorem SpectralLow.low {x : Berk A} {u : (A →ₐ[K] K) → EReal}
    (hu : SpectralLow x u) (cx : Covered K x) : Low x u := by
  obtain ⟨U, hU, hx, v, h, he⟩ := hu
  obtain ⟨c, hc⟩ := cx
  have hV y (hy : y ∈ U) : ∀ᶠ z in y.cn K, pt z ∈ U := tendsto_pt_cn K y (hU.mem_nhds hy)
  refine ⟨_, inter_mem (hU.mem_nhds hx) (c.e.open_target.mem_nhds hc), ?_, ?_⟩
  · intro z hz r hr
    rw [← cn_pt z]
    rw [he _ hz.1] at hr
    filter_upwards [hV _ hz.1, (tendsto_pt_cn K _).eventually (h.lower _ hz.1 r hr)]
      with z' hz' hr'
    rwa [he _ hz']
  · intro C hs hC g hg hf z hz
    rw [← ((hg _ hz).wpshAt ⟨c, (hs hz).2⟩).extend_pt, he _ (hs hz).1]
    have lim y (hy : y ∈ C) := harmonic_limit c (hs hy).2 (hg y hy)
    refine h.compare C (hs.trans inter_subset_left) hC g hg (extend g) lim ?_ _ hz
    intro y hy
    have hy' := hC.isClosed.frontier_subset hy
    have hyt := (hs hy').2
    -- Classical collar bounds lift to spectral frontier bounds.
    by_contra! hlt
    obtain ⟨m, hm, hm'⟩ := EReal.exists_between_coe_real hlt
    refine hm.not_ge (h.classical_ge hU (hs hy').1 ⟨c, hyt⟩ ?_)
    filter_upwards [hf y hy, hV _ (hs hy').1, (lim y hy').2.eventually
      (eventually_gt_nhds (EReal.coe_lt_coe_iff.mp hm'))] with z hz hz' hz''
    rw [← he _ hz']
    exact (EReal.coe_lt_coe_iff.mpr hz'').le.trans hz

end OAI.AlgebraicGeometry.Langlands.Berk
