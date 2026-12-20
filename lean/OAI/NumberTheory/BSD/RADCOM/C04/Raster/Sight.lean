module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Stencil
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Residual
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.GeometryBasic
import OAI.NumberTheory.BSD.RADCOM.C04.First.Pull

/-!
# Query profiles through residual hatches

At every live index, and for a chosen residual frame, the appropriate
queries have strict levels which can be computed in projection.
We also obtain a pair inequality before projecting.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open OAI.NumberTheory.HeckeWeil.AR Filter Topology First OAI.NumberTheory.ShaFiniteness Jet FA QMat

variable {s : Study} {x : TI} {β : ℝ} {B : Box}


private lemma divide_gate {t u β δ : ℝ} (h : δ ≤ (u - t) / β) (r v : ℝ) :
    (r - u - v) / β + δ ≤ (r - t - v) / β :=
  (add_le_add le_rfl h).trans_eq (by ring)

lemma Query.test_column {E : Curve} {g : ℕ} {v : QRow ℕ}
    (hv : Probe (Finset.range g) v) {u} (hu : u ∈ E.labels) :
    (column (g := g) v u).Test :=
  ⟨valid_column hv _, all_column hu v⟩

namespace Study
variable [GeometryAPI] (s : Study)

lemma profile_mono (hw : B.mass ≤ s.p.W) (c : Find.Color s.E)
    {q r : s.Addr} (hq : q.Test) (hr : r.Test)
    (h : ∀ i, ∀ᶠ j in Tape.limFilter, ∀ t,
      (s.spray (s.k i)).rows s.E.adapt ((s.sourceAt i).slot j) q t ≤
        (s.spray (s.k i)).rows s.E.adapt ((s.sourceAt i).slot j) r (t + slack (s.Lk i)))
    (hb : 0 < β) {t} (ht : 0 ≤ t) :
    strictCut (s.profile B c q β) t ≤ strictCut (s.profile B c r β) t := by
  rw [profile, (s.portrait_ok hw c hq hb.le).read_strict]
  refine iSup₂_le fun u hu => ?_
  obtain ⟨v, hv, hvu⟩ := exists_between hu
  refine le_trans (s.X.cone.mono ?_) ((s.portrait_ok hw c hr hb.le).le_strict hv)
  have e := s.tendsto_slack.eventually_le_const (div_pos (sub_pos.mpr hvu) hb)
  filter_upwards [s.safe hq, s.safe hr, e] with i hq' hr' hi
  apply (s.stencil_panel hw (colorsOf _ c) hq' hb (ht.trans hu.le)).le
    (s.stencil_panel hw (colorsOf _ c) hr' hb (ht.trans hv.le)) le_rfl hw
  intro z _
  exact (h i).mono fun j hj => (hj _).trans
    (Spray.mono_rows _ _ _ r (divide_gate hi _ z))

lemma pair (hw : B.mass ≤ s.p.W) (c : Find.Color s.E)
    {i j : s.Ax} (h : i ≠ j) {u v} (hu : u ∈ s.E.labels) (hv : v ∈ s.E.labels)
    {n : ℤ} (hn : n = 1 ∨ n = -1) (hb : 0 < β) {t} (ht : 0 ≤ t) :
    strictCut (s.profile B c (.axis (.pair i j u v)) β) t ≤
      strictCut (s.profile B c
        (.column (unitRow i.val + n • unitRow j.val) (u + n • v)) β) t := by
  have hp := probe_pair (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt)
    (fun e => h (Fin.ext e)) hn
  exact s.profile_mono hw c (Query.test_pair hu hv i j)
    (Query.test_column hp (s.E.labels.add_mem hu (s.E.labels.zsmul_mem hv n)))
    (fun l => (s.source_pair l).mono fun _ he => he.le_column h u v hn)
    hb ht

end Study

namespace Hatch
variable (h : Hatch s x)

lemma map_strict [ProjectionAPI] {m : s.Mesh} (hm : s.MeshOK m)
    (t : ℝ) (f : ℝ → ∀ i, (s.sourceAt i).L (h.wide i))
    (hd : ∀ u, t < u → ∀ᶠ i in s.U,
      (h.drop i).map (f u i) = strictCut (s.meshAt m i) u) :
    h.p.map (strictCut (s.read m) t) =
      ⨆ u > t, h.Y.cone.lim (fun i => (h.down i).map (f u i)) := by
  simp only [hm.read_strict, Pull.map_iSup]
  exact iSup_congr fun u => iSup_congr fun hu => by
    rw [← h.expand (f u), s.X.cone.congr (hd u hu)]

lemma scale_le (i) (C : Set (s.tape i).Color) :
    (h.page i).scale C ≤ s.p.ρ x := by
  rw [← h.rho i, ← (h.page i).scale_univ]
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.card_mono Set.finite_univ (Set.subset_univ C)))
    (h.page i).dim.ratio_nonneg

/-- Levelwise mask readout in the residual. -/
@[expose] def atLevel (B : Box) (c : Find.Color s.E) (a : s.Patch) (β t : ℝ) : h.Y.L :=
  h.Y.cone.lim (fun i => a.level (h.page i) (s.p.w x) B (colorsOf _ c) β (B.h - t))

variable [GeometryAPI] {a : s.Patch} {q : s.Addr}

lemma continuous_atLevel (hw : B.mass ≤ s.p.w x) (c : Find.Color s.E)
    (ha : a.All (· ∈ s.E.labels)) (hb : 0 ≤ β) :
    Continuous (h.atLevel B c a β) := by
  apply (LipschitzWith.of_dist_le_mul
    (K := ⟨_, mul_nonneg h.live.ρ_pos.le B.ell_pos.le⟩) _).continuous
  intro u v
  apply le_of_tendsto (h.Y.cone.tendsto_dist' _ _)
  filter_upwards [s.mask_safe ha] with i hi
  have hd := (h.valid i).geo.dist_level hw (colorsOf _ c)
    (named_const hi) (a.coef_nonneg hb) (B.h - u) (B.h - v)
  rw [dist_sub_left] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.scale_le i _) B.ell_pos.le) dist_nonneg)

include h in
omit [GeometryAPI] in
private lemma eventually_small (q : s.Addr) {b} (hb : 0 < b) :
    ∀ᶠ i in s.U,
      (-s.delay x i q + slack (s.Lk i) ≤ b) ∧ s.delay x i q + slack (s.Lk i) ≤ b := by
  have ho := s.tendsto_offset h.live.index.wi.nonneg q
  exact ((ho.neg.add s.tendsto_slack).eventually_le_const (by simpa)).and
    ((ho.add s.tendsto_slack).eventually_le_const (by simpa))

lemma map_profile [ProjectionAPI] (hw : B.mass ≤ s.p.w x) (c : Find.Color s.E)
    (hq : q.Test) (ha : q.Attached h.r a) (hb : 0 < β) {t} (ht : 0 ≤ t) :
    h.p.map (strictCut (s.profile B c q β) t) = h.atLevel B c a β t := by
  have hw' := hw.trans h.width_le
  let f (u : ℝ) (i) := strictCut (s.panel i (h.wide i) B (colorsOf _ c) q β) u
  have hdrop (u) (hu : t < u) := (s.safe hq).mono fun i hi =>
    h.drop_panel hw' (colorsOf _ c) hi hb (ht.trans hu.le)
  rw [Study.profile, h.map_strict (s.portrait_ok hw' c hq hb.le) t f hdrop]
  have hal := hq.attached ha
  have hsrc (i) (hi : s.IsSafe i q) {u} (hu : t < u) :=
    s.stencil_panel (hw.trans (h.w_le_wide i)) (colorsOf _ c) hi hb (ht.trans hu.le)
  have htgt (i) (hi : s.IsNamed i a) (r : ℝ) :=
    Mask.stencil_level (h.valid i).geo hi hb (s.p.w x) B (colorsOf _ c) (B.h - r)
  apply le_antisymm
  · refine iSup₂_le fun u hu => h.Y.cone.mono ?_
    filter_upwards [h.small, s.safe hq, s.mask_safe hal,
      h.eventually_small q (div_pos (sub_pos.mpr hu) hb)] with i hm hq' ha' hi
    apply h.upper hw hm hq.valid ha (hsrc i hq' hu) (htgt i ha' t)
    intro z _
    rw [sub_eq_add_neg _ (s.delay ..), add_assoc]
    exact divide_gate hi.1 _ _
  · apply le_of_tendsto ((h.continuous_atLevel hw c hal hb.le).continuousWithinAt
      (s := Set.Ioi t))
    filter_upwards [self_mem_nhdsWithin] with v hv
    obtain ⟨u, hu, huv⟩ := exists_between (show t < v from hv)
    refine le_iSup₂_of_le u hu (h.Y.cone.mono ?_)
    filter_upwards [h.small, s.safe hq, s.mask_safe hal,
      h.eventually_small q (div_pos (sub_pos.mpr huv) hb)] with i hm hq' ha' hi
    apply h.lower hw le_rfl hm hq.valid ha (hsrc i hq' hu) (htgt i ha' v)
    intro z _
    rw [sub_sub _ (s.delay ..), le_sub_iff_add_le]
    exact divide_gate hi.2 _ _

end Hatch
end OAI.NumberTheory.BSD.RADCOM.C04.Raster
