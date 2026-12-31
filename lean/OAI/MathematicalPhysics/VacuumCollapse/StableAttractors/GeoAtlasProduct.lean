module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasSub
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.GeoAtlasAppendEquiv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import Mathlib.Analysis.Calculus.Deriv.Comp -- internal
import Mathlib.Analysis.Calculus.Deriv.Prod

-- internal

/-!
# Products and real atlases

`M.prod N` uses concatenation of coordinate spaces (`X.append`)
for chart outputs and tangent vectors. Build from charts up: matrix
identities, concatenation on coordinates, product charts, then the
atlas (`Good.prod`). API for pairing/projecting maps; see also the
differentials `PlotAt.vel_prodMk` and `MapAt.diff_prodMk` (useful
for the geodesic exponential map).

Lastly `Atlas.real` for a scalar parameter (useful e.g. in products
for the flow map); API parallel to `euclid`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology Accelerate FastAdditive
set_option autoImplicit false

section algebra

variable {d e : ℕ}

namespace Mat

variable (A : Mat d) (B : Mat e)

theorem blockDiag_mv (z : X (d+e)) :
    (A.blockDiag B).mv z = X.append (A.mv (X.fst z)) (B.mv (X.snd z)) := /-impl-/ by
  funext i
  refine Fin.addCases (motive := fun i => (A.blockDiag B).mv z i = X.append _ _ i) ?_ ?_ i
  · intro j
    rw [X.append_left, mv_apply, Fin.sum_univ_add, blockDiag, Fin.append_left]
    simp only [X.append_left, X.append_right, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    rfl
  · intro j
    rw [X.append_right, mv_apply, Fin.sum_univ_add, blockDiag, Fin.append_right]
    simp only [X.append_left, X.append_right, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add]
    rfl

theorem blockDiag_mv_append (x : X d) (y : X e) :
    (A.blockDiag B).mv (X.append x y) = X.append (A.mv x) (B.mv y) := /-impl-/ by
  rw [blockDiag_mv, X.fst_append, X.snd_append]

theorem blockDiag_mm (A' : Mat d) (B' : Mat e) :
    (A.blockDiag B).mm (A'.blockDiag B') = (A.mm A').blockDiag (B.mm B') := /-impl-/ by
  refine ext_mv fun z => ?_
  rw [mm_mv, blockDiag_mv A', blockDiag_mv_append, blockDiag_mv, mm_mv, mm_mv]

theorem blockDiag_one : (one d).blockDiag (one e) = one (d+e) := /-impl-/ by
  refine ext_mv fun z => ?_
  rw [blockDiag_mv, one_mv, one_mv, one_mv, X.append_fst_snd]

variable {A B}

theorem blockDiag_det_ne_zero (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (A.blockDiag B).det ≠ 0 := /-impl-/ by
  refine det_ne_of_left_inv (B := A.inv.blockDiag B.inv) ?_
  rw [blockDiag_mm, inv_mm_self hA, inv_mm_self hB, blockDiag_one]

theorem blockDiag_inv (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (A.blockDiag B).inv = A.inv.blockDiag B.inv := /-impl-/ by
  apply inv_eq_left_inv
  rw [blockDiag_mm, inv_mm_self hA, inv_mm_self hB, blockDiag_one]

end Mat

namespace Chart

variable {P Q : Type} (c : Chart d P) (b : Chart e Q)

@[simp] theorem prod_dom : (c.prod b).dom = c.dom ×ˢ b.dom := rfl

@[simp] theorem prod_box :
    (c.prod b).box = {z | X.fst z ∈ c.box ∧ X.snd z ∈ b.box} := rfl

@[simp] theorem prod_coord (p) :
    (c.prod b).coord p = X.append (c.coord p.1) (b.coord p.2) := rfl

@[simp] theorem prod_pt (z) :
    (c.prod b).pt z = (c.pt (X.fst z), b.pt (X.snd z)) := rfl

@[simp] theorem prod_jac (p) :
    (c.prod b).jac p = (c.jac p.1).blockDiag (b.jac p.2) := rfl

end Chart
end algebra

/-! ## The calculation on coordinates -/

theorem Thick.homeomorph_preimage {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {s : Set Q} (hs : Thick s) (e : P ≃ₜ Q) : Thick (e ⁻¹' s) := /-impl-/ by
  rw [← e.image_symm]
  exact hs.homeomorph_image _

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {s : Set E} {x : E} {k : ℕ∞}

theorem cNearAt_clm (A : E →L[ℝ] F) : CNearAt k A s x := /-impl-/
  .of_eventually (Eventually.of_forall fun _ => A.contDiff.contDiffAt)

theorem eDeriv_clm (A : E →L[ℝ] F) (hs : Thick s) (hx : x ∈ s) :
    eDeriv s A x = A := /-impl-/
  (eDeriv_of_cAt hs hx A.contDiff.contDiffAt).trans A.hasFDerivAt.fderiv

theorem CNearAt.eDeriv_post_clm {f : E → F} (hf : CNearAt 1 f s x) (A : F →L[ℝ] G)
    (hs : Thick s) (hx : x ∈ s) :
    eDeriv s (A ∘ f) x = A.comp (eDeriv s f x) := /-impl-/ by
  rw [hf.eDeriv_post hs hx A.contDiff.contDiffAt, A.hasFDerivAt.fderiv]

variable {d e : ℕ} {f : E → X d} {g : E → X e}

theorem CNearAt.xappend (hf : CNearAt k f s x) (hg : CNearAt k g s x) :
    CNearAt k (fun z => X.append (f z) (g z)) s x := /-impl-/
  (hf.prodMk hg).post X.contDiff_append

theorem CNearAt.of_xappend (h : CNearAt k (fun z => X.append (f z) (g z)) s x) :
    CNearAt k f s x ∧ CNearAt k g s x := /-impl-/ by
  constructor
  · simpa only [Function.comp_def, X.fst_append] using h.post X.contDiff_fst
  · simpa only [Function.comp_def, X.snd_append] using h.post X.contDiff_snd

theorem CNearAt.eDeriv_xappend (hf : CNearAt 1 f s x) (hg : CNearAt 1 g s x)
    (hs : Thick s) (hx : x ∈ s) (v) :
    eDeriv s (fun z => X.append (f z) (g z)) x v =
      X.append (eDeriv s f x v) (eDeriv s g x v) := /-impl-/ by
  let A := (X.appendEquiv d e).toContinuousLinearEquiv.toContinuousLinearMap
  change eDeriv s (A ∘ fun z => (f z, g z)) x v = _
  rw [(hf.prodMk hg).eDeriv_post_clm A hs hx, hf.eDeriv_prodMk hg hs hx]
  rfl

end

section
variable {d e : ℕ} {P Q : Type} {p : P × Q}
  {c : Chart d P} {b : Chart e Q} {k : ℕ∞}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Chart.prod_fst_tendsto (c : Chart d P) (b : Chart e Q) (p : P × Q) :
    Tendsto X.fst (𝓝[(c.prod b).box] ((c.prod b).coord p))
      (𝓝[c.box] (c.coord p.1)) := /-impl-/ by
  rw [← X.fst_append (c.coord p.1) (b.coord p.2)]
  exact X.continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hx => hx.1)

theorem CNearAt.prod_fst {f : X d → E}
    (hf : CNearAt k f c.box (c.coord p.1)) :
    CNearAt k (f ∘ X.fst) (c.prod b).box ((c.prod b).coord p) := /-impl-/
  hf.chain' (cNearAt_clm (X.fstL d e)) (c.prod_fst_tendsto b p)

theorem Chart.prod_snd_tendsto (c : Chart d P) (b : Chart e Q) (p : P × Q) :
    Tendsto X.snd (𝓝[(c.prod b).box] ((c.prod b).coord p))
      (𝓝[b.box] (b.coord p.2)) := /-impl-/ by
  rw [← X.snd_append (c.coord p.1) (b.coord p.2)]
  exact X.continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ hx => hx.2)

theorem CNearAt.prod_snd {f : X e → E}
    (hf : CNearAt k f b.box (b.coord p.2)) :
    CNearAt k (f ∘ X.snd) (c.prod b).box ((c.prod b).coord p) := /-impl-/
  hf.chain' (cNearAt_clm (X.sndL d e)) (c.prod_snd_tendsto b p)

variable [TopologicalSpace P] [TopologicalSpace Q] {s : Set P} {t : Set Q}

theorem Chart.Valid.prod (hc : c.Valid s) (hb : b.Valid t) :
    (c.prod b).Valid (s ×ˢ t) := /-impl-/ by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro p hp; rw [prod_coord, prod_box, mem_ofPred, X.fst_append, X.snd_append]
    exact ⟨hc.maps hp.1, hb.maps hp.2⟩
  · exact fun _ hx => ⟨hc.inv_maps hx.1, hb.inv_maps hx.2⟩
  · intro p hp
    rw [prod_coord, prod_pt, X.fst_append, X.snd_append, hc.left hp.1, hb.left hp.2]
  · intro x hx
    rw [prod_pt, prod_coord, hc.right hx.1, hb.right hx.2, X.append_fst_snd]
  · exact X.continuous_append.comp_continuousOn (hc.cont.prodMap hb.cont)
  · exact (hc.inv_cont.comp X.continuous_fst.continuousOn (fun _ hx => hx.1)).prodMk
      (hb.inv_cont.comp X.continuous_snd.continuousOn (fun _ hx => hx.2))
  · obtain ⟨_, hu, hu'⟩ := relOpen_iff.mp hc.isOpen
    obtain ⟨_, hv, hv'⟩ := relOpen_iff.mp hb.isOpen
    exact relOpen_iff.mpr ⟨_, hu.prod hv, by rw [prod_dom, hu', hv', prod_inter_prod]⟩
  · exact (hc.thick.prod hb.thick).homeomorph_preimage (X.appendEquiv d e).symm.toHomeomorph
  · exact fun _ hp => Mat.blockDiag_det_ne_zero (hc.det _ hp.1) (hb.det _ hp.2)

/-- Transition between product charts. Differentiate the concatenation
of the two transitions (each precomposed with a projection). -/
theorem Chart.Compat.prod {c' : Chart d P} {b' : Chart e Q}
    (hc : c.Compat c' k) (hb : b.Compat b' k)
    (vc : c.Valid s) (vb : b.Valid t) :
    (c.prod b).Compat (c'.prod b') k := /-impl-/ by
  intro p hp hq
  obtain ⟨hf, hj⟩ := hc _ hp.1 hq.1
  obtain ⟨hg, hj'⟩ := hb _ hp.2 hq.2
  have hxf := hf.prod_fst (p := p) (b := b)
  have hxg := hg.prod_snd (p := p) (c := c)
  refine ⟨(hxf.xappend hxg :), Mat.ext_mv fun v => ?_⟩
  have hk : 1 ≤ max 1 k := le_sup_left
  have ht := (vc.prod vb).thick
  have hx := (vc.prod vb).maps hp
  have he := (hxf.of_le hk).eDeriv_xappend (hxg.of_le hk) ht hx v
  rw [prod_jac, prod_jac, Mat.blockDiag_inv (vc.det _ hp.1) (vb.det _ hp.2),
    Mat.blockDiag_mm, Mat.blockDiag_mv, eJac_mv, ← hj, ← hj', eJac_mv, eJac_mv]
  refine he.trans ?_
  rw [show @X.fst d e = X.fstL d e from rfl, show @X.snd d e = X.sndL d e from rfl]
  rw [(hf.of_le hk).eDeriv_chain (cNearAt_clm (X.fstL d e)) ht hx (c.prod_fst_tendsto b p),
    (hg.of_le hk).eDeriv_chain (cNearAt_clm (X.sndL d e)) ht hx (c.prod_snd_tendsto b p),
    eDeriv_clm _ ht hx, eDeriv_clm _ ht hx]
  rfl

end

/-! ## Atlas product -/

namespace Atlas

variable {d e a : ℕ} {M : Atlas d} {N : Atlas e} {L : Atlas a}
  {k i j m n l : ℕ∞}
  {p : M} {c : Chart d M} {b : Chart e N}
  {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {x : E}
  {u : E → M} {f : M → N}

theorem chart_prod (hc : c ∈ M.charts) (hb : b ∈ N.charts) :
    c.prod b ∈ (M.prod N).charts := /-impl-/
  ⟨c, hc, b, hb, rfl⟩

theorem Good.prod (hM : M.Good k) (hN : N.Good k) : (M.prod N).Good k := /-impl-/ by
  constructor
  · intro p hp
    obtain ⟨a, ha, hpa⟩ := hM.cover _ hp.1
    obtain ⟨b, hb, hpb⟩ := hN.cover _ hp.2
    exact ⟨_, chart_prod ha hb, hpa, hpb⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (hM.valid ha).prod (hN.valid hb)
  · rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨a', ha', b', hb', rfl⟩
    exact (hM.compat ha ha').prod (hN.compat hb hb') (hM.valid ha) (hN.valid hb)

theorem Open.prod (hM : M.Open) (hN : N.Open) : (M.prod N).Open := /-impl-/ by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact ((hM _ ha).prod (hN _ hb)).preimage (X.appendEquiv d e).symm.continuous

theorem IsChart.prod (hc : M.IsChart k c) (hb : N.IsChart k b)
    (hM : M.Good m) (hN : N.Good n) : (M.prod N).IsChart k (c.prod b) := /-impl-/ by
  refine ⟨hc.toValid.prod hb.toValid, ?_, ?_⟩
  · rintro _ ⟨a, ha, b', hb', rfl⟩
    exact (hc.from_compat ha).prod (hb.from_compat hb') (hM.valid ha) (hN.valid hb')
  · rintro _ ⟨a, ha, b', hb', rfl⟩
    exact (hc.to_compat ha).prod (hb.to_compat hb') hc.toValid hb.toValid

theorem interior_prod_iff (hM : M.Good m) (hN : N.Good n) {p : M × N} :
    (M.prod N).Interior p ↔ M.Interior p.1 ∧ N.Interior p.2 := /-impl-/ by
  by_cases hp : p ∈ (M.prod N).pts
  · obtain ⟨a, ha, hpa⟩ := hM.one.exists_chart hp.1
    obtain ⟨b, hb, hpb⟩ := hN.one.exists_chart hp.2
    let A := (X.appendEquiv d e).toHomeomorph
    rw [(ha.prod hb hM hN).interior_iff (hM.one.prod hN.one) ⟨hpa, hpb⟩,
      ha.interior_iff hM hpa, hb.interior_iff hN hpb]
    change A (_, _) ∈ interior (A.symm ⁻¹' (a.box ×ˢ b.box)) ↔ _
    rw [← A.symm.preimage_interior, interior_prod_eq, mem_preimage, A.symm_apply_apply]
    rfl
  · exact iff_of_false (fun h => hp h.1) (fun h => hp ⟨h.1.1, h.2.1⟩)

/-! ## Pairing and projections -/

theorem PlotAt.prodMk {v : E → N} (hu : M.PlotAt k u s x) (hv : N.PlotAt k v s x) :
    (M.prod N).PlotAt k (fun x => (u x, v x)) s x := /-impl-/ by
  refine ⟨hu.mem.and hv.mem, hu.cont.prodMk_nhds hv.cont, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩ hp
  exact ((hu.reg ha hp.1).xappend (hv.reg hb hp.2) :)

theorem Plot.prodMk {v : E → N} (hu : M.Plot k u s) (hv : N.Plot k v s) :
    (M.prod N).Plot k (fun x => (u x, v x)) s := /-impl-/
  plot_iff.mpr fun _ hx => (hu.plotAt hx).prodMk (hv.plotAt hx)

theorem MapAt.prodMk {g : M → L} (hf : M.MapAt N k f p) (hg : M.MapAt L k g p) :
    M.MapAt (N.prod L) k (fun p => (f p, g p)) p := /-impl-/ by
  refine ⟨hf.mem.and hg.mem, hf.cont.prodMk_nhds hg.cont, ?_⟩
  rintro c hc hp _ ⟨a, ha, b, hb, rfl⟩ hq
  exact ((hf.reg hc hp ha hq.1).xappend (hg.reg hc hp hb hq.2) :)

theorem Map.prodMk {g : M → L} (hf : M.Map N k f) (hg : M.Map L k g) :
    M.Map (N.prod L) k (fun p => (f p, g p)) := /-impl-/ by
  refine ⟨fun _ hp => ⟨hf.maps hp, hg.maps hp⟩, hf.cont.prodMk hg.cont, ?_⟩
  rintro c hc p hp _ ⟨a, ha, b, hb, rfl⟩ hq
  exact ((hf.reg hc p hp ha hq.1).xappend (hg.reg hc p hp hb hq.2) :)

theorem Map.pre_fst (hf : M.Map N k f) (L : Atlas a) :
    (M.prod L).Map N k (f ∘ Prod.fst) := /-impl-/ by
  refine ⟨fun _ hp => hf.maps hp.1,
    hf.cont.comp continuous_fst.continuousOn (fun _ hp => hp.1), ?_⟩
  rintro _ ⟨c, hc, d, hd, rfl⟩ p hp b hb hq
  exact ((hf.reg hc _ hp.1 hb hq).prod_fst (p := p) (b := d) :)

theorem Good.map_fst (hM : M.Good k) (N : Atlas e) : (M.prod N).Map M k Prod.fst := /-impl-/
  hM.map_id.pre_fst _

theorem Map.pre_snd (hf : M.Map N k f) (L : Atlas a) :
    (L.prod M).Map N k (f ∘ Prod.snd) := /-impl-/ by
  refine ⟨fun _ hp => hf.maps hp.2,
    hf.cont.comp continuous_snd.continuousOn (fun _ hp => hp.2), ?_⟩
  rintro _ ⟨c, hc, d, hd, rfl⟩ p hp b hb hq
  exact ((hf.reg hd _ hp.2 hb hq).prod_snd (p := p) (c := c) :)

theorem Good.map_snd (hN : N.Good k) (M : Atlas d) : (M.prod N).Map N k Prod.snd := /-impl-/
  hN.map_id.pre_snd _

section

-- Conversely, project a map or plot to its components. This doesn't
-- require high regularity of the factors; we only need chart coverage
-- for the component being dropped, to test in product charts (and good
-- source in `Map.fst/snd` to use local-global).

variable {u : E → M × N} {f : M → N × L}

theorem PlotAt.fst (hu : (M.prod N).PlotAt k u s x) (hN : N.Good n) (hx : x ∈ s) :
    M.PlotAt k (fun x => (u x).1) s x := /-impl-/ by
  refine ⟨hu.mem.mono fun _ hy => hy.1, hu.cont.fst, fun a ha hp => ?_⟩
  obtain ⟨b, hb, hq⟩ := hN.cover _ (hu.mem_pts hx).2
  exact (hu.reg (chart_prod ha hb) ⟨hp, hq⟩).of_xappend.1

theorem Plot.fst (hu : (M.prod N).Plot k u s) (hN : N.Good n) :
    M.Plot k (fun x => (u x).1) s := /-impl-/
  plot_iff.mpr fun _ hx => (hu.plotAt hx).fst hN hx

theorem MapAt.fst (hf : M.MapAt (N.prod L) k f p) (hL : L.Good l) (hp : p ∈ M.pts) :
    M.MapAt N k (fun p => (f p).1) p := /-impl-/ by
  refine ⟨hf.mem.mono fun _ hy => hy.1, hf.cont.fst, fun c hc hpc a ha hqa => ?_⟩
  obtain ⟨b, hb, hqb⟩ := hL.cover _ (hf.mem_pts hp).2
  exact (hf.reg hc hpc (chart_prod ha hb) ⟨hqa, hqb⟩).of_xappend.1

theorem Map.fst (hf : M.Map (N.prod L) k f) (hM : M.Good m) (hL : L.Good l) :
    M.Map N k (fun p => (f p).1) := /-impl-/
  (map_iff hM).mpr fun _ hp => (hf.mapAt hp).fst hL hp

theorem PlotAt.snd (hu : (M.prod N).PlotAt k u s x) (hM : M.Good m) (hx : x ∈ s) :
    N.PlotAt k (fun x => (u x).2) s x := /-impl-/ by
  refine ⟨hu.mem.mono fun _ hy => hy.2, hu.cont.snd, fun a ha hp => ?_⟩
  obtain ⟨b, hb, hq⟩ := hM.cover _ (hu.mem_pts hx).1
  exact (hu.reg (chart_prod hb ha) ⟨hq, hp⟩).of_xappend.2

theorem Plot.snd (hu : (M.prod N).Plot k u s) (hM : M.Good m) :
    N.Plot k (fun x => (u x).2) s := /-impl-/
  plot_iff.mpr fun _ hx => (hu.plotAt hx).snd hM hx

theorem MapAt.snd (hf : M.MapAt (N.prod L) k f p) (hN : N.Good n) (hp : p ∈ M.pts) :
    M.MapAt L k (fun p => (f p).2) p := /-impl-/ by
  refine ⟨hf.mem.mono fun _ hy => hy.2, hf.cont.snd, fun c hc hpc a ha hqa => ?_⟩
  obtain ⟨b, hb, hqb⟩ := hN.cover _ (hf.mem_pts hp).1
  exact (hf.reg hc hpc (chart_prod hb ha) ⟨hqb, hqa⟩).of_xappend.2

theorem Map.snd (hf : M.Map (N.prod L) k f) (hM : M.Good m) (hN : N.Good n) :
    M.Map L k (fun p => (f p).2) := /-impl-/
  (map_iff hM).mpr fun _ hp => (hf.mapAt hp).snd hN hp

end

/-! ## Differentials -/

/-- Tangent vectors pair by `X.append`. -/
theorem PlotAt.vel_prodMk {w : E → N} (hu : M.PlotAt 1 u s x) (hw : N.PlotAt 1 w s x)
    (hM : M.Good m) (hN : N.Good n) (hs : Thick s) (hx : x ∈ s) (v) :
    (M.prod N).vel s (fun x => (u x, w x)) x v =
      X.append (M.vel s u x v) (N.vel s w x v) := /-impl-/ by
  have hp := hu.mem_pts hx
  have hq := hw.mem_pts hx
  have hc := hM.chart_mem hp
  have hb := hN.chart_mem hq
  have ha := (hM.one.prod hN.one).isChart (chart_prod hc hb)
  have hpc := hM.chart_dom hp
  have hqb := hN.chart_dom hq
  rw [(hu.prodMk hw).vel_chart (hM.one.prod hN.one) ha hs hx ⟨hpc, hqb⟩,
    Chart.prod_jac,
    Mat.blockDiag_inv ((hM.valid hc).det _ hpc) ((hN.valid hb).det _ hqb)]
  have he := (hu.reg hc hpc).eDeriv_xappend (hw.reg hb hqb) hs hx v
  exact (congrArg _ he).trans (Mat.blockDiag_mv_append ..)

theorem MapAt.diff_prodMk {g : M → L} (hf : M.MapAt N 1 f p) (hg : M.MapAt L 1 g p)
    (hM : M.Good m) (hN : N.Good n) (hL : L.Good l) (hp : p ∈ M.pts) (v) :
    (M.diff (N.prod L) (fun p => (f p, g p)) p).mv v =
      X.append ((M.diff N f p).mv v) ((M.diff L g p).mv v) := /-impl-/ by
  have hc := hM.one.chart_isChart hp
  have hd := hM.chart_dom hp
  rw [diff_eq_vel (hc.left hd), diff_eq_vel (hc.left hd), diff_eq_vel (hc.left hd)]
  exact (hf.comp_pt hM hN hc hd).vel_prodMk (hg.comp_pt hM hL hc hd) hN hL hc.thick (hc.maps hd) _

-- begin internal

private theorem diff_proj (hM : M.Good m) (hN : N.Good n) {p : M × N}
    (hp : p ∈ (M.prod N).pts) (v) :
    X.append (((M.prod N).diff M Prod.fst p).mv v) (((M.prod N).diff N Prod.snd p).mv v) = v := by
  have h := hM.one.prod hN.one
  rw [← ((hM.one.map_fst _).mapAt hp).diff_prodMk ((hN.one.map_snd _).mapAt hp) h hM hN hp]
  change ((M.prod N).diff _ id p).mv _ = _
  rw [diff_id h hp, Mat.one_mv]

-- end internal

theorem diff_fst (hM : M.Good m) (hN : N.Good n) {p : M × N}
    (hp : p ∈ (M.prod N).pts) (v) :
    ((M.prod N).diff M Prod.fst p).mv v = X.fst v := /-impl-/ by
  simpa only [X.fst_append] using congrArg X.fst (diff_proj hM hN hp v)

theorem diff_snd (hM : M.Good m) (hN : N.Good n) {p : M × N}
    (hp : p ∈ (M.prod N).pts) (v) :
    ((M.prod N).diff N Prod.snd p).mv v = X.snd v := /-impl-/ by
  simpa only [X.snd_append] using congrArg X.snd (diff_proj hM hN hp v)

theorem tangentAt_prod (hM : M.Good m) (hN : N.Good n) {z : ℝ → M × N} {v : X (d+e)}
    {I : Set ℝ} {t : ℝ} (ht : t ∈ I) :
    (M.prod N).TangentAt z v I t ↔
      M.TangentAt (Prod.fst ∘ z) (X.fst v) I t ∧
      N.TangentAt (Prod.snd ∘ z) (X.snd v) I t := /-impl-/ by
  constructor
  · intro hz
    have hp := hz.mem_pts ht
    rw [← diff_fst hM hN hp, ← diff_snd hM hN hp]
    exact ⟨((hM.one.map_fst _).mapAt hp).comp_tangent hz (hM.one.prod hN.one) hM ht,
      ((hN.one.map_snd _).mapAt hp).comp_tangent hz (hM.one.prod hN.one) hN ht⟩
  · rintro ⟨ha, hb⟩
    refine ⟨ha.mem.and hb.mem, ha.cont.prodMk_nhds hb.cont, ?_⟩
    rintro _ ⟨c, hc, d', hd, rfl⟩ hp
    rw [Chart.prod_jac, Mat.blockDiag_mv]
    exact (((X.appendEquiv d e).toContinuousLinearEquiv.hasFDerivAt).comp_hasDerivWithinAt t
      ((ha.deriv hc hp.1).prodMk (hb.deriv hd hp.2)) :)

/-! ## Embeddings into products -/

theorem Embedding.prodMk {g : M → L} (hf : M.Embedding N k f)
    (hg : M.Map L k g) (hM : M.Good m) (hN : N.Good n) (hL : L.Good l)
    (hk : 1 ≤ k) : M.Embedding (N.prod L) k (fun p => (f p, g p)) := /-impl-/ by
  have h := hf.toMap.prodMk hg
  have he := (hN.one.map_fst L).embedding_of_comp (h.of_le hk)
    hM (hN.one.prod hL.one) hN le_rfl (hf.of_le hk)
  exact ⟨h, he.inj, he.tendsto_inv, he.immersion⟩

theorem Map.prodMk_embedding {g : M → L} (hf : M.Map N k f)
    (hg : M.Embedding L k g) (hM : M.Good m) (hN : N.Good n) (hL : L.Good l)
    (hk : 1 ≤ k) : M.Embedding (N.prod L) k (fun p => (f p, g p)) := /-impl-/ by
  have h := hf.prodMk hg.toMap
  have he := (hL.one.map_snd N).embedding_of_comp (h.of_le hk)
    hM (hN.one.prod hL.one) hL le_rfl (hg.of_le hk)
  exact ⟨h, he.inj, he.tendsto_inv, he.immersion⟩

section

variable {d' e' : ℕ} {M' : Atlas d'} {N' : Atlas e'} {g : M' → N'}
  {m' n' : ℕ∞}

theorem Map.prodMap (hf : M.Map N k f) (hg : M'.Map N' k g) :
    (M.prod M').Map (N.prod N') k (Prod.map f g) := /-impl-/
  (hf.pre_fst M').prodMk (hg.pre_snd M)

theorem Map.diff_prodMap (hf : M.Map N 1 f) (hg : M'.Map N' 1 g)
    (hM : M.Good m) (hM' : M'.Good m') (hN : N.Good n) (hN' : N'.Good n')
    {p : M × M'} (hp : p ∈ (M.prod M').pts) (v) :
    ((M.prod M').diff (N.prod N') (Prod.map f g) p).mv v =
      X.append ((M.diff N f p.1).mv (X.fst v))
        ((M'.diff N' g p.2).mv (X.snd v)) := /-impl-/ by
  have hs := hM.one.prod hM'.one
  have he := ((hf.pre_fst M').mapAt hp).diff_prodMk ((hg.pre_snd M).mapAt hp) hs hN hN' hp v
  rw [hf.diff_comp (hM.one.map_fst M') hs hM hN hp,
    hg.diff_comp (hM'.one.map_snd M) hs hM' hN' hp,
    Mat.mm_mv, Mat.mm_mv, diff_fst hM hM' hp, diff_snd hM hM' hp] at he
  exact he

theorem Embedding.prodMap (hf : M.Embedding N k f) (hg : M'.Embedding N' k g)
    (hM : M.Good m) (hM' : M'.Good m') (hN : N.Good n) (hN' : N'.Good n')
    (hk : 1 ≤ k) :
    (M.prod M').Embedding (N.prod N') k (Prod.map f g) := /-impl-/ by
  refine ⟨hf.toMap.prodMap hg.toMap, hf.inj.prodMap hg.inj, ?_, ?_⟩
  · intro p hp l hl ht
    have hm := eventually_mem_set.mpr hl
    have h1 := hf.tendsto_of_comp (v := Prod.fst) hp.1 (hm.mono fun _ h => h.1) (ht.fst_nhds :)
    have h2 := hg.tendsto_of_comp (v := Prod.snd) hp.2 (hm.mono fun _ h => h.2) (ht.snd_nhds :)
    exact tendsto_id'.mp ((h1.mono_right nhdsWithin_le_nhds).prodMk_nhds
      (h2.mono_right nhdsWithin_le_nhds))
  · intro p hp u v he
    simp only [(hf.toMap.of_le hk).diff_prodMap (hg.toMap.of_le hk) hM hM' hN hN' hp] at he
    refine X.ext_append (hf.immersion _ hp.1 ?_) (hg.immersion _ hp.2 ?_)
    · simpa only [X.fst_append] using congrArg X.fst he
    · simpa only [X.snd_append] using congrArg X.snd he

end
end Atlas

/-! ## Real atlas

Analogous to `euclid`; the extra work is in consistently passing
between `ℝ` and `X 1` using the linear equivalence `R`.
-/

namespace Atlas
open Atlas.Extensions

variable {d : ℕ} {M : Atlas d} {p : M} {k m : ℕ∞}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {x : E} {I J : Set ℝ} {t : ℝ}
  {u : E → ℝ} {r : ℝ → E} {f : ℝ → M} {g : M → ℝ}

theorem real_pts : (real I).pts = I := rfl
theorem real_mem : Chart.real I ∈ (real I).charts := rfl

-- begin internal

private abbrev R : X 1 ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ

private theorem thick_real (hI : Thick I) : Thick (Chart.real I).box :=
  hI.homeomorph_preimage R.toHomeomorph

-- end internal

theorem good_real (hI : Thick I) : (real I).Good k := /-impl-/ by
  refine good_singleton (c := Chart.real I) rfl rfl
    ⟨⟨fun _ hx => hx, fun _ hx => hx, fun _ _ => rfl, fun _ _ => R.symm_apply_apply _,
      R.symm.continuous.continuousOn, R.continuous.continuousOn⟩,
      relOpen_self, thick_real hI, fun _ _ => ?_⟩
  exact Mat.det_one ▸ one_ne_zero

theorem open_real (hI : IsOpen I) : (real I).Open := /-impl-/ by
  rintro _ rfl
  exact hI.preimage R.continuous

theorem interior_real : (real I).Interior t ↔ t ∈ interior I := /-impl-/ by
  have he : (Chart.real I).coord t ∈ interior (Chart.real I).box ↔ t ∈ interior I := by
    change _ ∈ interior (R.toHomeomorph ⁻¹' I) ↔ _
    rw [← R.toHomeomorph.preimage_interior]; rfl
  refine ⟨fun h => he.mp (h.2 real_mem h.1), fun h => ⟨interior_subset h, ?_⟩⟩
  rintro _ rfl _
  exact he.mpr h

-- begin internal

private theorem pre_real (ht : t ∈ I) :
    CNearAt k (r ∘ (Chart.real I).pt) (Chart.real I).box ((Chart.real I).coord t) ↔
      CNearAt k r I t := by
  let P := R.toContinuousLinearMap
  let Q := R.symm.toContinuousLinearMap
  exact ⟨fun h => (h.comp (f := Q) (cNearAt_clm Q) ht self_mem_nhdsWithin :),
    fun h => (h.comp (f := P) (x := Q t) (cNearAt_clm P) (s := (Chart.real I).box)
      ht self_mem_nhdsWithin :)⟩

private theorem chartR (ht : t ∈ I) : (real I).chart t = Chart.real I :=
  chart_singleton rfl ht

private theorem jacR (t) : (Chart.real I).jac t = Mat.one 1 := rfl

-- end internal

theorem funcAt_real (ht : t ∈ I) : (real I).FuncAt k r t ↔ CNearAt k r I t := /-impl-/ by
  refine ⟨fun h => (pre_real ht).mp (h real_mem ht), ?_⟩
  rintro h _ rfl _
  exact (pre_real ht).mpr h

theorem func_real : (real I).Func k r ↔ CNear k r I := /-impl-/
  forall_congr' fun _ => forall_congr' fun ht => funcAt_real ht

theorem deriv_real (hI : Thick I) (ht : t ∈ I) (hr : CNearAt 1 r I t) (v) :
    (real I).deriv r t v = eDeriv I r t (v 0) := /-impl-/ by
  let P := R.toContinuousLinearMap
  let c := Chart.real I
  have hx : c.coord t ∈ c.box := ht
  have he := hr.eDeriv_comp (f := P) (x := c.coord t) (cNearAt_clm P)
    (thick_real hI) hx (eventually_mem_nhdsWithin.mono fun _ hy => hy)
  rw [eDeriv_clm P (thick_real hI) hx] at he
  dsimp only [deriv]
  rw [chartR ht, jacR, Mat.one_mv]
  exact (DFunLike.congr_fun he v :)

theorem plotAt_real (hx : x ∈ s) :
    (real I).PlotAt k u s x ↔ (∀ᶠ x in 𝓝[s] x, u x ∈ I) ∧ CNearAt k u s x := /-impl-/ by
  refine ⟨fun h => ⟨h.mem, ((h.reg real_mem (h.mem_pts hx)).post R.contDiff :)⟩,
    fun h => ⟨h.1, h.2.continuousWithinAt hx, ?_⟩⟩
  rintro _ rfl _; exact (h.2.post R.symm.contDiff :)

theorem plot_real : (real I).Plot k u s ↔ MapsTo u s I ∧ CNear k u s := /-impl-/
  ⟨fun h => ⟨h.maps, fun _ hx => ((plotAt_real hx).mp (h.plotAt hx)).2⟩,
    fun h => plot_iff.mpr fun _ hx => (plotAt_real hx).mpr ⟨h.1.evWithin, h.2 _ hx⟩⟩

theorem vel_real (hs : Thick s) (hx : x ∈ s) (hy : u x ∈ I) (hu : CNearAt 1 u s x) (v) :
    (real I).vel s u x v = fun _ => eDeriv s u x v := /-impl-/ by
  dsimp only [vel]
  rw [chartR hy, jacR, Mat.inv_one, Mat.one_mv]
  exact (DFunLike.congr_fun (hu.eDeriv_post_clm R.symm.toContinuousLinearMap hs hx) v :)

theorem tangentAt_real {z : ℝ → ℝ} {v : X 1} (ht : t ∈ I) :
    (real J).TangentAt z v I t ↔
      (∀ᶠ y in 𝓝[I] t, z y ∈ J) ∧ HasDerivWithinAt z (v 0) I t := /-impl-/ by
  constructor
  · intro h
    have hd := h.deriv real_mem (h.mem_pts ht)
    rw [jacR, Mat.one_mv] at hd
    exact ⟨h.mem, (R.hasFDerivAt.comp_hasDerivWithinAt t hd :)⟩
  · refine fun h => ⟨h.1, h.2.continuousWithinAt, ?_⟩
    rintro _ rfl _
    rw [jacR, Mat.one_mv, ← R.symm_apply_apply v]
    exact (R.symm.hasFDerivAt.comp_hasDerivWithinAt t h.2 :)

theorem mapAt_from_real (ht : t ∈ I) :
    (real I).MapAt M k f t ↔ M.PlotAt k f I t := /-impl-/ by
  refine ⟨fun h => ⟨h.mem, h.cont, fun _ hc hp =>
    (pre_real ht).mp (h.reg real_mem ht hc hp)⟩,
    fun h => ⟨h.mem, h.cont, ?_⟩⟩
  rintro _ rfl _ c hc hp
  exact ((pre_real ht).mpr (h.reg hc hp) :)

theorem map_from_real : (real I).Map M k f ↔ M.Plot k f I := /-impl-/ by
  refine ⟨fun h => plot_iff.mpr fun _ ht => (mapAt_from_real ht).mp (h.mapAt ht),
    fun h => ⟨h.maps, h.cont, ?_⟩⟩
  rintro _ rfl t ht
  exact ((mapAt_from_real ht).mpr (h.plotAt ht)).reg real_mem ht

theorem mapAt_to_real (hM : M.Good m) (hp : p ∈ M.pts) :
    M.MapAt (real I) k g p ↔ (∀ᶠ p in 𝓝[M.pts] p, g p ∈ I) ∧ M.FuncAt k g p := /-impl-/ by
  refine ⟨fun h => ⟨h.mem, fun _ ha hpa =>
      ((h.reg ha hpa real_mem (h.mem_pts hp)).post R.contDiff :)⟩,
    fun h => ⟨h.1, h.2.continuousWithinAt hM hp, ?_⟩⟩
  rintro a ha hpa _ rfl _
  exact ((h.2 ha hpa).post R.symm.contDiff :)

theorem map_to_real (hM : M.Good m) :
    M.Map (real I) k g ↔ MapsTo g M.pts I ∧ M.Func k g := /-impl-/
  ⟨fun h => ⟨h.maps, fun _ hp => ((mapAt_to_real hM hp).mp (h.mapAt hp)).2⟩,
    fun h => (map_iff hM).mpr fun _ hp =>
      (mapAt_to_real hM hp).mpr ⟨h.1.evWithin, h.2 _ hp⟩⟩

theorem diff_from_real (hM : M.Good m) (hI : Thick I) (ht : t ∈ I)
    (hf : M.PlotAt 1 f I t) (v) :
    ((real I).diff M f t).mv v = M.vel I f t (v 0) := /-impl-/ by
  have hp := hf.mem_pts ht
  rw [diff_eq_deriv]
  exact congrArg ((M.chart (f t)).jac _).inv.mv
    (deriv_real hI ht (hf.reg (hM.chart_mem hp) (hM.chart_dom hp)) v)

theorem diff_to_real (hM : M.Good m) (hp : p ∈ M.pts) (hq : g p ∈ I)
    (hg : M.FuncAt 1 g p) (v) :
    (M.diff (real I) g p).mv v = fun _ => M.deriv g p v := /-impl-/ by
  rw [diff_eq_deriv, chartR hq, jacR, Mat.inv_one, Mat.one_mv]
  have he := hg.deriv_post hM hp R.symm.contDiff.contDiffAt v
  rw [R.symm.hasFDerivAt.fderiv] at he
  exact he

end Atlas

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
