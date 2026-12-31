module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.SobBundleFoundation
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.Closed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntApprox
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntChain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntComplete
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntMult
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains

/-!
# Sobolev estimates on closed manifolds

Comparison of norms, completeness, compactness and approximation.
We work in chart components, always with finite collections of tiles.
`compare` combines the chain rule estimate with multiplication by
smooth transition matrices, giving locality of membership. The same
calculation on intersections with a finite cover by tiles (interiors
must cover) gives equivalence of our norm to the one using that cover
(`cover_bound`, `tile_bound`). `localized` applies this to sections
supported in one chart.

Thus when studying embedding or compactness we can freely choose a
nice cover by cubes and exploit the Euclidean estimates on those.
Pointwise lower semicontinuity (`fatou`) above d/2 uses nice tiles
to get membership, then limits of tile norms along a subsequence
for the sharp estimate. For compactness we extract a subsequence
on nice tiles and identify limits by pointwise convergence. For density
we approximate on each nice tile and glue using a partition of unity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.Bundle

open scoped Accelerate FastAdditive

open Set Filter
open scoped Topology

set_option autoImplicit false
public section
noncomputable section

variable {d : ℕ} {M : Atlas d}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {a b c : Chart d M} {K : Set (X d)} {x : X d}
  {B : Bundle M V} {f : M → V} {n m : ℕ} {ts : Finset M.Tile}

/-! ### Locality and comparison -/

namespace Good

variable (V) in
private lemma multiplier {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] V →L[ℝ] V)
    (hK : IsCompact K) {g : X d → E} (hg : COn n g K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, HOn n u K →
      HOn n (fun x => L (g x) (u x)) K ∧
      StableAttractors.hNorm n (fun x => L (g x) (u x)) K ≤ C * StableAttractors.hNorm n u K := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    (f := fun x (w : ↥(hWords d n)) => pds w.val g x)
    (continuousOn_pi.mpr fun w => (hg.pds (l := 0) _
      (by rw [zero_add]; exact_mod_cast mem_hWords.mp w.property)).continuousOn)
  have hA' := le_max_left 0 A
  have hb (w : List (Fin d)) (hw : w.length ≤ n) (x) (hx : x ∈ interior K) :
      ‖pds w g x‖ ≤ max 0 A :=
    (norm_le_pi_norm _ ⟨w, mem_hWords.mpr hw⟩).trans
      ((hA x (interior_subset hx)).trans (le_max_right ..))
  have hc : COn n g (interior K) := fun _ hx => hg _ (interior_subset hx)
  exact ⟨_, by positivity, fun u hu =>
    ⟨⟨hu.mem.mult L hc hb,
      (L.continuous.comp_continuousOn hg.continuousOn).clm_apply hu.continuousOn⟩,
      hu.mem.norm_mult L hc hA' hb⟩⟩

private lemma inj (h : M.Closed) (ha : a ∈ M.charts) (hb : b ∈ M.charts)
    (hx : x ∈ a.box) (hx' : a.pt x ∈ b.dom) :
    Function.Injective (fderiv ℝ (b.coord ∘ a.pt) x) := by
  have ha' := h.good.valid ha
  have hb' := h.good.valid hb
  let g := b.coord ∘ a.pt
  let g' := a.coord ∘ b.pt
  have h1 := (h.compat_at ha hb hx hx').differentiableAt (by simp)
  have h2 := (h.compat_at hb ha (hb'.maps hx')
    (by rw [hb'.left hx']; exact ha'.inv_maps hx)).differentiableAt (by simp)
  have he : g' ∘ g =ᶠ[𝓝 x] id := by
    filter_upwards [(h.isOpen _ ha).mem_nhds hx,
      (h.nhds_pt ha hx) ((h.dom_open hb).mem_nhds hx')] with y hy hy'
    simp only [Function.comp_apply, g, g', id_eq, hb'.left hy', ha'.right hy]
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_id, fderiv_comp x h2 h1] at hh
  have : Function.LeftInverse (fderiv ℝ g' (g x)) (fderiv ℝ g x) :=
    fun v => DFunLike.congr_fun hh v
  exact this.injective

open MeasureTheory in
private lemma norm_congr {u v : X d → V} (h : HOn n u K) (e : EqOn u v K) :
    StableAttractors.hNorm n v K = StableAttractors.hNorm n u K :=
  (h.mem.norm_congr ((ae_restrict_mem isOpen_interior.measurableSet).mono
    fun _ hx => e (interior_subset hx))).symm

variable (hB : B.Good)
include hB

private lemma compare (n : ℕ) (ha : a ∈ M.charts) (hb : b ∈ M.charts)
    (hK : IsCompact K) (hs : K ⊆ a.box) (hm : MapsTo a.pt K b.dom)
    {U} (hU : MapsTo (b.coord ∘ a.pt) K U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, HOn n (B.coord b f) U →
      HOn n (B.coord a f) K ∧
      StableAttractors.hNorm n (B.coord a f) K ≤ C * StableAttractors.hNorm n (B.coord b f) U := by
  obtain ⟨A, hA, h₁⟩ := comp_smooth_compact V (n := n) hK hU
    (fun x hx => (hB.closed.compat_at ha hb (hs hx) (hm hx)).lower le_top)
    (fun x hx => inj hB.closed ha hb (hs hx) (hm hx))
  have reg : COn n (B.fromChart a b) K :=
    fun x hx => (hB.from_smooth ha hb (hs hx) (hm hx)).lower le_top
  obtain ⟨C, hC, h₂⟩ := multiplier V (.id ℝ _) hK reg
  refine ⟨C * A, mul_nonneg hC hA, fun f hf => ?_⟩
  obtain ⟨hg, hg'⟩ := h₁ hf
  obtain ⟨hv, hv'⟩ := h₂ _ hg
  refine ⟨hv.congr fun _ hx => hB.from_coord hb (hm hx) f, ?_⟩
  rw [norm_congr hv (v := B.coord a f) (fun _ hx => hB.from_coord hb (hm hx) f), mul_assoc]
  exact hv'.trans (mul_le_mul_of_nonneg_left hg' hC)

lemma change_hAt (ha : a ∈ M.charts) (hb : b ∈ M.charts)
    (hx : x ∈ a.box) (hx' : a.pt x ∈ b.dom)
    (hf : HAt n (B.coord b f) (b.coord (a.pt x))) : HAt n (B.coord a f) x := by
  obtain ⟨U, hU, hf⟩ := hf
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem ((hB.closed.isOpen _ ha).mem_nhds hx) ((hB.closed.nhds_pt ha hx)
      (inter_mem ((hB.closed.dom_open hb).mem_nhds hx') ((hB.closed.nhds_coord hb hx') hU))))
  obtain ⟨_, _, h⟩ := hB.compare n ha hb (isCompact_closedBall x r) (fun _ hx => (hs hx).1)
    (fun _ hx => (hs hx).2.1) (U := U) (fun _ hx => (hs hx).2.2)
  exact ⟨_, Metric.closedBall_mem_nhds x hr, (h f hf).1⟩

lemma isH_of_local
    (hf : ∀ p, ∃ c ∈ M.charts, p ∈ c.dom ∧ HAt n (B.coord c f) (c.coord p)) :
    B.IsH n f := by
  intro a ha x hx
  obtain ⟨c, hc, hx', h⟩ := hf (a.pt x)
  exact hB.change_hAt ha hc hx hx' h

lemma isH_of_cover (h : TilesCover ts)
    (hf : ∀ t ∈ ts, HOn n (B.coord t.c f) t.K) : B.IsH n f := by
  refine hB.isH_of_local fun p => ?_
  obtain ⟨t, ht, hp⟩ := h p
  exact ⟨_, t.chart, hp.1, _, mem_interior_iff_mem_nhds.mp hp.2, hf t ht⟩

omit hB in
private lemma upper {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ∃ A > 0, ∀ i ∈ s, f i ≤ A := by
  obtain ⟨a, ha⟩ := (s.image f).exists_le
  exact ⟨max 1 a, by positivity, fun _ hi =>
    (ha _ (Finset.mem_image_of_mem _ hi)).trans (le_max_right ..)⟩

private lemma coord_le (n : ℕ) (h : TilesCover ts)
    (hc : c ∈ M.charts) (hK : IsCompact K) (hs : K ⊆ c.box) :
    ∃ C > 0, ∀ f, B.IsH n f →
      StableAttractors.hNorm n (B.coord c f) K ≤ C * ∑ t ∈ ts, StableAttractors.hNorm n (B.coord t.c f) t.K := by
  let U (t : M.Tile) := K ∩ c.pt ⁻¹' (t.c.pt '' t.K)
  have hu (t : M.Tile) : ∃ A : ℝ, ∀ f, B.IsH n f →
      StableAttractors.hNorm n (B.coord c f) (U t) ≤ A * StableAttractors.hNorm n (B.coord t.c f) t.K := by
    have v := hB.closed.good.valid t.chart
    have cl := (t.compact.image_of_continuousOn (v.inv_cont.mono t.sub)).isClosed
    have hcpt : IsCompact (U t) := hK.of_isClosed_subset
      (((hB.closed.good.valid hc).inv_cont.mono hs).preimage_isClosed_of_isClosed hK.isClosed cl)
      inter_subset_left
    have hm : MapsTo c.pt (U t) t.c.dom := by
      rintro x ⟨-, y, hy, he⟩
      rw [← he]
      exact v.inv_maps (t.sub hy)
    have hm' : MapsTo (t.c.coord ∘ c.pt) (U t) t.K := by
      rintro x ⟨-, y, hy, he⟩
      rwa [Function.comp_apply, ← he, v.right (t.sub hy)]
    obtain ⟨A, -, hA⟩ := hB.compare n hc t.chart hcpt (fun _ hx => hs hx.1) hm hm'
    exact ⟨_, fun f hf => (hA _ (hf.tile t)).2⟩
  choose A hA using hu
  obtain ⟨C, hC, hCA⟩ := upper ts A
  have hcov : ∀ x ∈ K, ∃ t ∈ ts, U t ∈ 𝓝[K] x := by
    intro x hx
    obtain ⟨t, ht, hp⟩ := h (c.pt x)
    refine ⟨t, ht, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((hB.closed.nhds_pt hc (hs hx)) ?_))⟩
    refine mem_of_superset ((hB.closed.open_inside t).mem_nhds hp) fun p hp => ?_
    exact ⟨_, interior_subset hp.2, (hB.closed.good.valid t.chart).left hp.1⟩
  refine ⟨C, hC, fun f hf => ?_⟩
  rw [Finset.mul_sum]
  refine (hNorm_cover_nhds hcov (fun t _ => (hf.hOn hc hK hs).mem.mono inter_subset_left)).trans ?_
  exact Finset.sum_le_sum fun t ht =>
    (hA t f hf).trans (mul_le_mul_of_nonneg_right (hCA t ht) (StableAttractors.hNorm_nonneg ..))

lemma cover_bound (n : ℕ) (h : TilesCover ts) :
    ∃ C > 0, ∀ f, B.IsH n f →
      B.hNorm n f ≤ C * ∑ t ∈ ts, StableAttractors.hNorm n (B.coord t.c f) t.K := by
  choose C hC hu using (fun t : M.Tile => hB.coord_le n h t.chart t.compact t.sub)
  have hC' := Finset.sum_nonneg (s := M.tiles) (fun t _ => (hC t).le)
  refine ⟨_, add_pos_of_nonneg_of_pos hC' zero_lt_one, fun f hf =>
    le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Finset.sum_nonneg (fun _ _ => StableAttractors.hNorm_nonneg ..)))⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun t _ => hu t _ hf

lemma coord_bound (n : ℕ) (hc : c ∈ M.charts) (hK : IsCompact K) (hs : K ⊆ c.box) :
    ∃ C > 0, ∀ f, B.IsH n f → StableAttractors.hNorm n (B.coord c f) K ≤ C * B.hNorm n f := by
  exact hB.coord_le n hB.closed.tiles_cover hc hK hs

/-- Control a section supported in one chart from just its components there.
Use an adapted tile cover: each tile is either in the prescribed chart
or avoids the support. -/
private lemma localized (n : ℕ) (hc : c ∈ M.charts) {S : Set M} (hS : IsClosed S)
    (hs : S ⊆ c.dom) (hm : MapsTo c.coord S (interior K)) :
    ∃ C > 0, ∀ f, Function.support f ⊆ S → HOn n (B.coord c f) K →
      B.IsH n f ∧ B.hNorm n f ≤ C * StableAttractors.hNorm n (B.coord c f) K := by
  let P (t : M.Tile) := (t.c = c ∧ t.K ⊆ K) ∨ MapsTo t.c.pt t.K Sᶜ
  have hloc : ∀ p, ∃ t, p ∈ Tile.inside t ∧ P t := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨U, hU, hx, hu⟩ := exists_compact_subset
        ((hB.closed.isOpen _ hc).inter isOpen_interior)
        (show c.coord p ∈ c.box ∩ interior K from ⟨(hB.closed.good.valid hc).maps (hs hp), hm hp⟩)
      exact ⟨⟨_, _, hc, hU, hu.trans inter_subset_left⟩, ⟨hs hp, hx⟩,
        Or.inl ⟨rfl, hu.trans (inter_subset_right.trans interior_subset)⟩⟩
    obtain ⟨t, -, ht⟩ := hB.closed.tiles_cover p
    have v := hB.closed.good.valid t.chart
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem ((hB.closed.isOpen _ t.chart).mem_nhds (v.maps ht.1))
        ((hB.closed.nhds_pt t.chart (v.maps ht.1))
          (hS.isOpen_compl.mem_nhds (by rwa [v.left ht.1]))))
    exact ⟨⟨_, _, t.chart, isCompact_closedBall .., h.trans inter_subset_left⟩,
      ⟨ht.1, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hr)⟩,
      Or.inr (fun _ hx => (h hx).2)⟩
  obtain ⟨ts, ht, hp⟩ := hB.closed.cover_of_local hloc
  obtain ⟨C, hC, h⟩ := hB.cover_bound n ht
  refine ⟨C * (ts.card + 1), by positivity, fun f hf hk => ?_⟩
  have hu (t) (hT : t ∈ ts) : HOn n (B.coord t.c f) t.K ∧
      StableAttractors.hNorm n (B.coord t.c f) t.K ≤ StableAttractors.hNorm n (B.coord c f) K := by
    rcases hp t hT with ⟨e, hi⟩ | h
    · rw [e]; exact ⟨hk.mono hi, hk.mem.norm_mono hi⟩
    · have e : EqOn 0 (B.coord t.c f) t.K := by
        intro x hx
        have he : f (t.c.pt x) = 0 := by_contra fun hn => h hx (hf hn)
        rw [coord, he, map_zero]; rfl
      rw [norm_congr hOn_zero e, StableAttractors.hNorm_zero]
      exact ⟨hOn_zero.congr e, StableAttractors.hNorm_nonneg ..⟩
  have hh := hB.isH_of_cover ht (fun t hit => (hu t hit).1)
  rw [mul_assoc]
  refine ⟨hh, (h f hh).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  refine (Finset.sum_le_card_nsmul _ _ _ (fun t ht => (hu t ht).2)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (StableAttractors.hNorm_nonneg ..)

lemma tile_bound (n : ℕ) (t : M.Tile) :
    ∃ C > 0, ∀ f, B.IsH n f → StableAttractors.hNorm n (B.coord t.c f) t.K ≤ C * B.hNorm n f :=
  hB.coord_bound n t.chart t.compact t.sub

lemma paste_bound (n : ℕ) (hc : c ∈ M.charts) (hK : IsCompact K) (hs : K ⊆ c.box) :
    ∃ C > 0, ∀ u, HOn n u c.box → Function.support u ⊆ K →
      B.IsH n (B.paste c u) ∧ B.hNorm n (B.paste c u) ≤ C * StableAttractors.hNorm n u c.box := by
  have v := hB.closed.good.valid hc
  have him : c.pt '' K ⊆ c.dom := by rintro _ ⟨x, hx, rfl⟩; exact v.inv_maps (hs hx)
  obtain ⟨C, hC, h⟩ := hB.localized n hc
    (hK.image_of_continuousOn (v.inv_cont.mono hs)).isClosed him (K := c.box)
    (fun _ hp => (hB.closed.isOpen _ hc).interior_eq.symm ▸ v.maps (him hp))
  refine ⟨C, hC, fun u hu hsup => ?_⟩
  have e := (hB.coord_paste hc u).symm
  rw [← norm_congr hu e]
  exact h _ ((subset_tsupport _).trans (hB.tsupport_paste hc hK hs hsup)) (hu.congr e)

omit hB in
private lemma mul_tile (t : M.Tile) {χ : M → ℝ} (hχ : (M.trivBundle ℝ).IsC n χ) :
    ∃ C : ℝ, ∀ f, HOn n (B.coord t.c f) t.K →
      HOn n (B.coord t.c (fun p => χ p • f p)) t.K ∧
      StableAttractors.hNorm n (B.coord t.c (fun p => χ p • f p)) t.K ≤ C * StableAttractors.hNorm n (B.coord t.c f) t.K := by
  have reg : COn n (χ ∘ t.c.pt) t.K := fun x hx => hχ _ t.chart x (t.sub hx)
  obtain ⟨C, -, h⟩ := multiplier V (.lsmul ℝ ℝ) t.compact reg
  refine ⟨C, fun f hf => ?_⟩
  rw [coord_mul]
  exact h _ hf

lemma mul_bound (n : ℕ) {χ : M → ℝ} (hχ : (M.trivBundle ℝ).IsC n χ) :
    ∃ C > 0, ∀ f, B.IsH n f →
      B.IsH n (fun p => χ p • f p) ∧
      B.hNorm n (fun p => χ p • f p) ≤ C * B.hNorm n f := by
  choose A hA using fun t => mul_tile (B := B) t hχ
  obtain ⟨C, hC, hCA⟩ := upper M.tiles A
  refine ⟨C, hC, fun f hf =>
    ⟨hB.isH_of_cover hB.closed.tiles_cover (fun t _ => (hA t f (hf.tile t)).1), ?_⟩⟩
  unfold hNorm
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t ht =>
    (hA t f (hf.tile t)).2.trans (mul_le_mul_of_nonneg_right (hCA t ht) (StableAttractors.hNorm_nonneg ..))

end Good

/-! ### Embedding -/

lemma IsH.isC (hf : B.IsH n f) (hn : d + 2 * m < 2 * n) : B.IsC m f := by
  exact fun c hc x hx => (hf c hc x hx).cAt hn

lemma isC_top_iff : B.IsC ⊤ f ↔ ∀ n, B.IsH n f := by
  exact ⟨fun h => h.isH_all, fun h c hc x hx => cAt_top_iff_hAt.mpr (fun n => h n c hc x hx)⟩

namespace Good
variable (hB : B.Good)
include hB

lemma pds_bound (n : ℕ) (hc : c ∈ M.charts) (hK : IsCompact K) (hs : K ⊆ c.box) :
    ∃ C > 0, ∀ f, B.IsH n f → ∀ (w : List (Fin d)), d + 2 * w.length < 2 * n →
      ∀ x ∈ K, ‖pds w (B.coord c f) x‖ ≤ C * B.hNorm n f := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1, zero_lt_one, fun _ _ _ _ _ hx => hx.elim⟩
  · rintro U W h ⟨C, hC, H⟩
    exact ⟨C, hC, fun f hf w hw x hx => H f hf w hw x (h hx)⟩
  · rintro U W ⟨C, hC, H⟩ ⟨A, hA, H'⟩
    refine ⟨max C A, by positivity, fun f hf w hw x hx => ?_⟩
    have h0 := B.hNorm_nonneg n f
    rcases hx with h | h
    · exact (H f hf w hw x h).trans (mul_le_mul_of_nonneg_right (le_max_left ..) h0)
    · exact (H' f hf w hw x h).trans (mul_le_mul_of_nonneg_right (le_max_right ..) h0)
  · intro x hx
    obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((hB.closed.isOpen _ hc).mem_nhds (hs hx))
    obtain ⟨L, hL⟩ := (lipDomain_closedBall x hr).hGeom Metric.isBounded_closedBall
    obtain ⟨C, hC, H⟩ := hB.coord_bound n hc (isCompact_closedBall ..) sub
    have hA := hExtCost_nonneg V d n L
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr (Metric.closedBall_mem_nhds x hr)),
      hExtCost V d n L * C + 1, by positivity, fun f hf w hw y hy => ?_⟩
    apply ((hf.hOn hc (isCompact_closedBall ..) sub).pds_le hL hw hy).trans
    rw [add_mul, mul_assoc, one_mul]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (H f hf) hA) (B.hNorm_nonneg ..)

lemma eval_bound (hn : d < 2 * n) (p : M) :
    ∃ C > 0, ∀ f, B.IsH n f → ‖f p‖ ≤ C * B.hNorm n f := by
  obtain ⟨t, -, hp⟩ := hB.closed.tiles_cover p
  obtain ⟨C, hC, H⟩ := hB.pds_bound n t.chart t.compact t.sub
  refine ⟨‖B.ijac t.c p‖ * C + 1, by positivity, fun f hf => ?_⟩
  rw [← hB.ijac_coord t.chart hp.1 f, add_mul, mul_assoc, one_mul]
  apply le_add_of_le_of_nonneg _ (B.hNorm_nonneg ..)
  exact (ContinuousLinearMap.le_opNorm ..).trans (mul_le_mul_of_nonneg_left
    (H f hf [] (by simpa) _ (interior_subset hp.2)) (norm_nonneg _))

omit [FiniteDimensional ℝ V] in
private lemma nice : ∃ ts : Finset M.Tile, TilesCover ts ∧ ∀ t ∈ ts, ∃ L, HGeom t.K L := by
  obtain ⟨ts, h, h'⟩ := hB.closed.cover_cube
  refine ⟨ts, h, fun t ht => ?_⟩
  obtain ⟨x, r, hr, e⟩ := h' t ht
  rw [e]
  exact (lipDomain_closedBall x hr).hGeom Metric.isBounded_closedBall

/-! ### Compactness -/

variable {u : ℕ → M → V} {r : ℝ}

lemma fatou (hn : d < 2 * n) (hu : ∀ j, B.IsH n (u j)) {b : ℕ → ℝ}
    (hb : ∀ j, B.hNorm n (u j) ≤ b j) (ht : Tendsto b atTop (𝓝 r))
    (hf : ∀ p, Tendsto (fun j => u j p) atTop (𝓝 (f p))) :
    B.IsH n f ∧ B.hNorm n f ≤ r := by
  have hf' (c : Chart d M) (x) :
      Tendsto (fun j => B.coord c (u j) x) atTop (𝓝 (B.coord c f x)) :=
    ((B.jac c (c.pt x)).continuous.tendsto _).comp (hf _)
  constructor
  · obtain ⟨ts, h, h'⟩ := hB.nice
    refine hB.isH_of_cover h fun t hT => ?_
    obtain ⟨C, hC, H⟩ := hB.tile_bound n t
    obtain ⟨L, hL⟩ := h' t hT
    exact (hOn_fatou hL hn (fun j => (hu j).tile t)
      (fun j => (H _ (hu j)).trans (mul_le_mul_of_nonneg_left (hb j) hC.le))
      (ht.const_mul C) (fun x _ => hf' _ _)).1
  let N (f : M → V) (t : M.Tile) := StableAttractors.hNorm n (B.coord t.c f) t.K
  have eq (f : M → V) : ∑ t ∈ M.tiles.attach, N f t = B.hNorm n f :=
    Finset.sum_attach _ _
  obtain ⟨R, hR⟩ := ht.bddAbove_range
  have bd (j : ℕ) : (fun t : M.tiles => N (u j) t) ∈ univ.pi (fun _ => Icc 0 R) :=
    fun t _ => ⟨StableAttractors.hNorm_nonneg .., (Finset.single_le_sum (f := N (u j))
      (fun _ _ => StableAttractors.hNorm_nonneg ..) t.property).trans ((hb j).trans (hR ⟨_, rfl⟩))⟩
  obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_univ_pi fun _ => isCompact_Icc).tendsto_subseq bd
  have ha' (t : M.tiles) : Tendsto (fun j => N (u (φ j)) t) atTop (𝓝 (a t)) :=
    tendsto_pi_nhds.mp ha t
  have hsum := tendsto_finsetSum M.tiles.attach (fun t _ => ha' t)
  simp only [eq] at hsum
  rw [← eq]
  refine le_trans ?_ (le_of_tendsto_of_tendsto' hsum (ht.comp hφ.tendsto_atTop) (fun j => hb _))
  refine Finset.sum_le_sum fun t _ => ?_
  exact (memH_fatou (fun j => ((hu (φ j)).tile t).mem) (fun _ => le_rfl) (ha' t)
    (Eventually.of_forall fun x => (hf' _ x).comp hφ.tendsto_atTop)).2

lemma complete (hn : d < 2 * n) : (B.raw n).Complete := by
  constructor
  intro u hu hc
  change ∀ i, B.IsH n (u i) at hu
  have h (p : M) : ∃ v, Tendsto (fun i => u i p) atTop (𝓝 v) := by
    obtain ⟨C, hC, H⟩ := hB.eval_bound hn p
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨N, hN⟩ := hc (ε / C) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    exact (H _ ((hu i).sub (hu j))).trans_lt ((lt_div_iff₀' hC).mp (hN i hi j hj))
  choose f hf using h
  have ha (ε) (hε : 0 < ε) : ∀ᶠ i in atTop,
      B.IsH n (u i - f) ∧ B.hNorm n (u i - f) ≤ ε := by
    obtain ⟨N, hN⟩ := hc ε hε
    filter_upwards [eventually_ge_atTop N] with i hi
    exact hB.fatou hn (fun j => (hu i).sub (hu (j + N)))
      (fun j => (hN i hi (j + N) (by omega)).le) tendsto_const_nhds
      (fun p => tendsto_const_nhds.sub ((hf p).comp (tendsto_add_atTop_nat N)))
  obtain ⟨i, hi, -⟩ := (ha 1 zero_lt_one).exists
  refine ⟨f, sub_sub_cancel (u i) f ▸ (hu i).sub hi, tendsto_order.mpr
    ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (B.hNorm_nonneg ..),
      fun ε h => (ha _ (half_pos h)).mono fun _ a => a.2.trans_lt (half_lt_self h)⟩⟩

omit hB in
instance [Fact B.Good] [Fact (d < 2 * n)] : (B.raw n).Complete :=
  complete Fact.out Fact.out

private lemma extract (hn : d < 2 * n) (hm : m < n)
    (hu : ∀ j, B.IsH n (u j)) (hb : ∀ j, B.hNorm n (u j) ≤ r)
    (ht : ∀ t ∈ ts, ∃ L, HGeom t.K L) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ t ∈ ts, ∃ g, HOn n g t.K ∧
      Tendsto (fun j => StableAttractors.hNorm m (B.coord t.c (u (φ j)) - g) t.K) atTop (𝓝 0) ∧
      ∀ x ∈ t.K, Tendsto (fun j => B.coord t.c (u (φ j)) x) atTop (𝓝 (g x)) := by
  classical
  induction ts using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert t ts _ ih =>
    obtain ⟨φ, hφ, h⟩ := ih (fun t h => ht t (Finset.mem_insert_of_mem h))
    obtain ⟨L, hL⟩ := ht t (Finset.mem_insert_self ..)
    obtain ⟨C, hC, H⟩ := hB.tile_bound n t
    have hd (j) := (H _ (hu j)).trans (mul_le_mul_of_nonneg_left (hb j) hC.le)
    obtain ⟨g, hg, -, ψ, hψ, hlim⟩ :=
      hOn_compact hL hn hm (fun j => (hu (φ j)).tile t) (fun j => hd _)
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun t' ht' => ?_⟩
    rcases Finset.mem_insert.mp ht' with rfl | hmem
    · refine ⟨g, hg, hlim, tendsto_pointwise_of_lp hL hn
        (fun j => (hu _).tile _) (fun _ => hd _) hg ?_⟩
      exact squeeze_zero (fun _ => MeasureTheory.lpNorm_nonneg) (fun _ => lpNorm_le_hNorm ..) hlim
    · obtain ⟨g, hg, hg', hg''⟩ := h t' hmem
      exact ⟨g, hg, hg'.comp hψ.tendsto_atTop, fun x hx => (hg'' x hx).comp hψ.tendsto_atTop⟩

lemma compact_seq (hn : d < 2 * n) (hm : m < n)
    (hu : ∀ j, B.IsH n (u j)) (hb : ∀ j, B.hNorm n (u j) ≤ r) :
    ∃ f, B.IsH n f ∧ B.hNorm n f ≤ r ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j => B.hNorm m (u (φ j) - f)) atTop (𝓝 0) ∧
        ∀ p, Tendsto (fun j => u (φ j) p) atTop (𝓝 (f p)) := by
  obtain ⟨ts, hcov, ht⟩ := hB.nice
  obtain ⟨φ, hφ, H⟩ := hB.extract hn hm hu hb ht
  have hp (p : M) : ∃ v, Tendsto (fun j => u (φ j) p) atTop (𝓝 v) := by
    obtain ⟨t, hit, hp⟩ := hcov p
    obtain ⟨g, -, -, hg⟩ := H t hit
    exact ⟨_, (((B.ijac t.c p).continuous.tendsto _).comp
      (hg _ (interior_subset hp.2))).congr (fun _ => hB.ijac_coord t.chart hp.1 _)⟩
  choose f hf using hp
  obtain ⟨hf', hb'⟩ := hB.fatou hn (fun j => hu (φ j)) (fun j => hb _) tendsto_const_nhds hf
  obtain ⟨C, -, h⟩ := hB.cover_bound m hcov
  refine ⟨f, hf', hb', φ, hφ, squeeze_zero (fun _ => B.hNorm_nonneg ..)
    (fun j => h _ (((hu _).sub hf').of_le hm.le)) ?_, hf⟩
  have hlim (t) (hit : t ∈ ts) :
      Tendsto (fun j => StableAttractors.hNorm m (B.coord t.c (u (φ j) - f)) t.K) atTop (𝓝 0) := by
    obtain ⟨g, hg, hg', hg''⟩ := H t hit
    have e : EqOn g (B.coord t.c f) t.K := fun x hx =>
      tendsto_nhds_unique (hg'' _ hx) (((B.jac t.c _).continuous.tendsto _).comp (hf _))
    refine hg'.congr fun j => ?_
    rw [coord_sub]
    symm
    apply norm_congr ((((hu _).tile t).sub hg).of_le hm.le)
    intro x hx; rw [Pi.sub_apply, Pi.sub_apply, e hx]
  simpa using (tendsto_finsetSum ts hlim).const_mul C

lemma compact_incl (hn : d < 2 * n) (hm : m < n) :
    IsCompactOperator (B.incl hm.le) := by
  let K := {f : (B.raw m).El | B.IsH n f.val ∧ B.hNorm n f.val ≤ 1}
  refine ⟨K, IsSeqCompact.isCompact ?_, mem_of_superset (Metric.closedBall_mem_nhds _ zero_lt_one)
    fun f hf => ⟨f.has, mem_closedBall_zero_iff.mp hf⟩⟩
  intro u hu
  obtain ⟨f, hf, hb, φ, hφ, ht, -⟩ :=
    hB.compact_seq hn hm (fun j => (hu j).1) (fun j => (hu j).2)
  exact ⟨⟨f, hf.of_le hm.le⟩, ⟨hf, hb⟩, φ, hφ, ((B.raw m).tendsto_iff ..).mpr ht⟩

/-! ### Density -/

omit [FiniteDimensional ℝ V] in
private lemma smooth_piece (hc : c ∈ M.charts) {χ : M → ℝ}
    (hχ : (M.trivBundle ℝ).IsC ⊤ χ) (hs : tsupport χ ⊆ c.dom)
    {v : X d → V} (hv : COn ⊤ v c.box) :
    B.IsC ⊤ (fun p => χ p • B.paste c v p) := by
  apply hB.isC_of_tsupport hc ((tsupport_smul_subset_left _ _).trans hs)
  intro x hx
  rw [coord_mul]
  exact (hχ c hc x hx).smul (hB.cOn_coord_paste hc hv _ hx)

private lemma approx_piece (hf : B.IsH n f) (t : M.Tile) {L} (hL : HGeom t.K L)
    {χ : M → ℝ} (hχ : (M.trivBundle ℝ).IsC ⊤ χ) (hs : tsupport χ ⊆ t.inside) :
    ∃ u : ℕ → M → V, (∀ j, B.IsC ⊤ (u j)) ∧
      Tendsto (fun j => B.hNorm n (u j - fun p => χ p • f p)) atTop (𝓝 0) := by
  obtain ⟨v, hv, ht⟩ := (hf.tile t).mem.approx hL
  have hs' : tsupport χ ⊆ t.c.dom := fun _ hp => (hs hp).1
  obtain ⟨C, hC, H⟩ := hB.localized n t.chart (isClosed_tsupport _) hs'
    (K := t.K) (fun _ hp => (hs hp).2)
  obtain ⟨A, hA⟩ := mul_tile (B := B) (n := n) t (hχ.of_le le_top)
  refine ⟨fun j p => χ p • B.paste t.c (v j) p,
    fun j => hB.smooth_piece t.chart hχ hs' (fun _ _ => (hv j).1.contDiffAt), ?_⟩
  replace ht := (ht.const_mul A).const_mul C
  rw [mul_zero, mul_zero] at ht
  refine squeeze_zero (fun j => B.hNorm_nonneg ..) (fun j => ?_) ht
  let g := B.paste t.c (v j) - f
  rw [show (fun p => χ p • _) - (fun p => χ p • _) = (fun p => χ p • g p) from
    funext fun p => (smul_sub _ _ _).symm]
  have e : EqOn (v j - B.coord t.c f) (B.coord t.c g) t.K := by
    rw [coord_sub]
    intro x hx
    rw [Pi.sub_apply, Pi.sub_apply, hB.coord_paste t.chart _ (t.sub hx)]
  have hr := ((hv j).2.2.mono (subset_univ _)).sub (hf.tile t)
  obtain ⟨hg, hg'⟩ := hA g (hr.congr e)
  rw [norm_congr hr e] at hg'
  have hsup : Function.support (fun p => χ p • g p) ⊆ tsupport χ :=
    (Function.support_smul_subset_left ..).trans (subset_tsupport _)
  exact (H _ hsup hg).2.trans (mul_le_mul_of_nonneg_left hg' hC.le)

lemma approx (hf : B.IsH n f) :
    ∃ u : ℕ → M → V, (∀ j, B.IsC ⊤ (u j)) ∧
      Tendsto (fun j => B.hNorm n (u j - f)) atTop (𝓝 0) := by
  obtain ⟨ts, hcov, ht⟩ := hB.nice
  obtain ⟨χ, hχ, hs⟩ := hB.closed.partition ts (fun t _ => hB.closed.open_inside t) hcov
  let g (t) (p) := χ t p • f p
  have reg (t) (hit : t ∈ ts) : (M.trivBundle ℝ).IsC ⊤ (χ t) := (hχ t hit).1
  have hg (t) (hit : t ∈ ts) : B.IsH n (g t) :=
    ((hB.mul_bound n ((reg t hit).of_le le_top)).choose_spec.2 f hf).1
  have e : ∑ t ∈ ts, g t = f := by
    funext p
    simp only [Finset.sum_apply, g, ← Finset.sum_smul, hs, one_smul]
  choose! u hu huv using fun t hit => hB.approx_piece hf t (ht t hit).choose_spec
    (reg t hit) (hχ t hit).2.1
  rw [← e]
  have hsum := tendsto_finsetSum ts huv
  rw [Finset.sum_const_zero] at hsum
  refine ⟨fun j => ∑ t ∈ ts, u t j, fun j => isC_sum (fun t hit => hu t hit j),
    squeeze_zero (fun j => B.hNorm_nonneg ..) (fun j => ?_) hsum⟩
  rw [← Finset.sum_sub_distrib]
  exact hNorm_sum_le fun t hit => ((hu t hit j).isH_all n).sub (hg t hit)

lemma dense (n : ℕ) : Dense {f : (B.raw n).El | B.IsC ⊤ f.val} := by
  intro f
  obtain ⟨u, hu, ht⟩ := hB.approx f.has
  let v (j) : (B.raw n).El := ⟨u j, (hu j).isH_all n⟩
  exact mem_closure_of_tendsto (((B.raw n).tendsto_iff _ v f).mpr ht)
    (Eventually.of_forall fun j => hu j)

end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.Bundle
