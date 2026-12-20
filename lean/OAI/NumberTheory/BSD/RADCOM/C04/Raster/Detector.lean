module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Sight
import OAI.NumberTheory.BSD.RADCOM.C04.First.Pull
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxPartition

/-!
# Detectors

Finite-join flags sensing arbitrary batches of clouds at high magnification.
Positive support of their limit is a specified cut. Through a hatch, row
bounds tell us when it dies; they also give positive guarantees of how much
it covers.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open Filter Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness First Jet

variable {s : Study} {x : TI}

/-- A scheme of sensors on one band. -/
structure Detector (s : Study) where
  band : Band
  ι : ℕ → Type
  [small : ∀ k, Finite (ι k)]
  q : ∀ k, ι k → s.Addr
  charge : ∀ k, ι k → ℝ

attribute [instance] Detector.small

namespace Detector

variable (d : Detector s)

structure Valid : Prop where
  test (k) (a) : (d.q k a).Test
  pos (k) (a) : 0 < d.charge k a
  bound : ∃ z : ℝ, 0 ≤ z ∧ ∀ k a, d.charge k a ≤ z

/-! Subdivide sufficiently finely to pay for high ages. -/

private def tall (k : ℕ) : ℝ := spread k

private lemma tall_pos (k) : 0 < tall k := Nat.cast_pos.mpr (spread_pos _)

private structure Screen (I : Band) (k : ℕ) where
  cell : Type
  [small : Finite cell]
  box : cell → Box
  part : I.Subdivision (fun b => (box b).band)
  height (b) : (box b).h = tall k
  size (b) : (box b).mass ≤ 1 / tall k

attribute [instance] Screen.small

private def screen (k : ℕ) : Screen d.band k := Classical.choice (by
  obtain ⟨ι, hf, f, h, h'⟩ := d.band.exists_subdivision_fine
    (div_pos (one_div_pos.mpr (tall_pos k)) (tall_pos k))
  exact ⟨⟨ι, fun b => ⟨f b, tall k, (tall_pos k).le⟩, h, fun _ => rfl,
    fun b => (le_div_iff₀' (tall_pos k)).mp (h' b)⟩⟩)

private lemma usable {w} (hw : 0 < w) :
    ∀ᶠ k in atTop, ∀ b, ((d.screen k).box b).mass ≤ w := by
  filter_upwards [(tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop
    spread_top_real).eventually_le_const hw] with k hk
  exact fun b => ((d.screen k).size b).trans hk

private def slope (k : ℕ) (a : d.ι k) : ℝ :=
  d.charge k a / tall k

private def zoom (k : ℕ) (a : d.ι k) : ℝ :=
  tall k ^ 2 / d.slope k a

private def sensor (w : ℝ) (k n : ℕ) (a : d.ι k) (b : (d.screen k).cell) :
    (s.source n).X w :=
  dil (d.slope k a) ((s.spray k).plate (s.source n) w
    ((d.screen k).box b) Set.univ (d.q k a) (d.zoom k a))

private def mesh : s.Mesh := fun k n =>
  pond (fun a => pond (d.sensor s.p.W k n a))

def field : OAI.NumberTheory.ShaFiniteness.F s.L := s.read d.mesh

@[expose] def cut : s.L := strictCut d.field 0

variable {d}

private lemma Valid.slope_pos (hd : d.Valid) (k a) : 0 < d.slope k a :=
  div_pos (hd.pos k a) (tall_pos k)

private lemma Valid.zoom_pos (hd : d.Valid) (k a) : 0 < d.zoom k a :=
  div_pos (pow_pos (tall_pos k) _) (hd.slope_pos k a)

private lemma slope_mul (d : Detector s) (k a) :
    d.slope k a * tall k = d.charge k a :=
  div_mul_cancel₀ _ (tall_pos k).ne'

private lemma mesh_ok [GeometryAPI] (hd : d.Valid) : s.MeshOK d.mesh where
  gen := by
    filter_upwards [d.usable s.Wpos] with k hk
    apply Generated.pond
    intro a
    apply Generated.pond
    intro b
    exact (s.gen_plate (hk b) .all (hd.test k a)
      (hd.zoom_pos k a).le k).dil (hd.slope_pos k a)
  cap := by
    obtain ⟨z, hz, hz'⟩ := hd.bound
    refine ⟨0, z, .of_forall fun i =>
      pond_cap hz (fun a => pond_cap hz (fun b => ?_))⟩
    unfold sensor
    apply ((Spray.plate_cap ..).dil (hd.slope_pos _ a).le).mono (by simp)
    rw [Screen.height, slope_mul]
    exact hz' _ _

lemma Valid.listed [GeometryAPI] (hd : d.Valid) : s.Z d.field :=
  (mesh_ok hd).listed

variable (d)

private def threshold (k) (a : d.ι k) (t u : ℝ) : ℝ :=
  (d.charge k a - t - d.slope k a * u) / tall k ^ 2

private abbrev strip (i : s.Ω) (w : ℝ) (a : d.ι (s.k i))
    (b : (d.screen (s.k i)).cell) (t : ℝ) : (s.sourceAt i).L w :=
  strictCut (d.sensor w (s.k i) (s.n i) a b) t

variable {d}

private lemma safe (hd : d.Valid) :
    ∀ᶠ i in s.U, ∀ a, s.IsSafe i (d.q (s.k i) a) :=
  s.late_event (P := fun k n => ∀ a, (s.spray k).Safe (s.T n) (d.q k a))
    (fun k => eventually_all.mpr (fun a => s.safe_eventually (hd.test k a) k))

variable [GeometryAPI]

private lemma strip_stencil (hd : d.Valid) {i : s.Ω} {w : ℝ} (a b)
    (hs : s.IsSafe i (d.q (s.k i) a))
    (hw : ((d.screen (s.k i)).box b).mass ≤ w)
    {t : ℝ} (ht : 0 ≤ t) :
    s.traceStencil i ((d.screen (s.k i)).box b) Set.univ
      (d.strip i w a b t) (d.q (s.k i) a) (d.threshold (s.k i) a t) := by
  have hp := hd.slope_pos _ a
  have he : d.threshold (s.k i) a t = (fun u =>
      (((d.screen (s.k i)).box b).h - t / d.slope (s.k i) a - u) / d.zoom (s.k i) a) := by
    funext u
    rw [threshold, ← d.slope_mul _ a, Screen.height, zoom]
    field_simp [(tall_pos (s.k i)).ne', hp.ne']
  rw [he, strip, sensor, strictCut_dil hp]
  exact s.stencil_panel hw _ hs (hd.zoom_pos _ a) (div_nonneg ht hp.le)

private def marks (d : Detector s) (h : Hatch s x) (i : s.Ω) (t : ℝ) :
    (h.page i).L (s.p.w x) :=
  ⨆ a, ⨆ b, (h.down i).map (d.strip i (h.wide i) a b t)

variable [ProjectionAPI]

private lemma expose_marks (hd : d.Valid) (h : Hatch s x) :
    h.p.map d.cut = ⨆ t > 0, h.Y.cone.lim (fun i => d.marks h i t) := by
  let lift t i := ⨆ a, ⨆ b, d.strip i (h.wide i) a b t
  have hd' (t) (ht : 0 < t) :
      ∀ᶠ i in s.U, (h.drop i).map (lift t i) = strictCut (s.meshAt d.mesh i) t := by
    filter_upwards [s.k_top.eventually (d.usable s.Wpos), safe hd] with i hw hs
    simp only [lift, Pull.map_iSup, Study.meshAt, mesh, strictCut_pond _ ht.le]
    exact iSup_congr fun a => iSup_congr fun b =>
      (strip_stencil hd a b (hs a) ((hw b).trans (h.le_wide i)) ht.le).drop
        (strip_stencil hd a b (hs a) (hw b) ht.le) (hw b) (h.le_wide i)
  rw [cut, field, h.map_strict (mesh_ok hd) 0 lift hd']
  simp only [lift, Pull.map_iSup, marks]

/-- If all the charges are covered at the index, projection kills the detector. -/
lemma Valid.kill (hd : d.Valid) (h : Hatch s x)
    (hc : ∀ᶠ k in atTop, ∀ a, d.charge k a ≤ s.bill x.1 k (d.q k a)) :
    d.cut ≤ h.p.ker := by
  rw [← Pull.map_eq_bot_iff, expose_marks hd h]
  apply le_bot_iff.mp
  refine iSup₂_le fun t ht => ?_
  rw [← h.Y.cone.lim_bot]
  apply h.Y.cone.mono
  filter_upwards [s.k_top.eventually hc,
    s.tendsto_sq_slack.eventually_le_const ht, safe hd, h.small,
    s.k_top.eventually (d.usable h.live.pos)] with i hi hε hs hm hw
  refine iSup_le fun a => iSup_le fun b => le_of_eq ?_
  apply h.kill (hw b) hm (hd.test _ a).valid
    (strip_stencil hd a b (hs a) ((hw b).trans (h.w_le_wide i)) ht.le)
  intro u hu
  rw [threshold, s.delay_eq]
  change _ / (s.Lk i : ℝ)^2 ≤ _
  rw [div_le_iff₀' (pow_pos (s.Lpos i) 2), mul_sub,
    mul_div_cancel₀ _ (pow_pos (s.Lpos i) 2).ne']
  exact (sub_le_self _ (mul_nonneg (hd.slope_pos _ a).le hu.1.le)).trans
    (sub_le_sub (hi a) hε)

variable {B : Box}

omit [GeometryAPI] [ProjectionAPI] in
private lemma named (hd : d.Valid) (h : Hatch s x) (a : ∀ k, d.ι k → s.Patch)
    (ha : ∀ k j, (d.q k j).Attached h.r (a k j)) :
    ∀ᶠ i in s.U, ∀ j, s.IsNamed i (a (s.k i) j) :=
  s.late_event (P := fun k n => ∀ j, (a k j).All (· ∈ s.E.rational (s.T n).K))
    (fun k => eventually_all.mpr (fun j =>
      s.mask_eventually ((hd.test k j).attached (ha k j))))

omit [GeometryAPI] [ProjectionAPI] in
private lemma eventually_room (hd : d.Valid) (x : TI) {T : ℝ}
    (hc : ∀ᶠ k in atTop, ∀ j, s.bill x.1 k (d.q k j) + T ≤ d.charge k j)
    (B : Box) {t e : ℝ} (he : t < T - e) :
    ∀ᶠ i in s.U, ∀ j, ∀ u ≤ B.h,
      e / (s.Lk i : ℝ)^2 ≤
        d.threshold (s.k i) j t u - s.delay x i (d.q (s.k i) j) - slack (s.Lk i) := by
  obtain ⟨z, _, hz⟩ := hd.bound
  have hs : Tendsto (fun i => z / (s.Lk i : ℝ) * B.h) s.U (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := z)).div_atTop s.spread_grows).mul_const B.h
  have hs' := (hs.add s.tendsto_sq_slack).eventually_le_const
    (show 0 + 0 < T - e - t by simpa using sub_pos.mpr he)
  filter_upwards [s.k_top.eventually hc, hs'] with i hi hε j u hu
  have hsl : d.slope (s.k i) j * u ≤ z / (s.Lk i : ℝ) * B.h :=
    (mul_le_mul_of_nonneg_left hu (hd.slope_pos _ j).le).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hz _ _) (s.Lpos i).le) B.h_nonneg)
  have hp := pow_pos (s.Lpos i) 2
  rw [div_le_iff₀' hp, threshold, s.delay_eq]
  rw [show tall (s.k i) = (s.Lk i : ℝ) from rfl, mul_sub, mul_sub,
    mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']
  linarith only [hi j, hε, hsl]

/-- If all charges have room, projection contains all the pure tests on
any one usable box with the detector band, **joined before taking limits**. -/
lemma Valid.fill (hd : d.Valid) (h : Hatch s x) (a : ∀ k, d.ι k → s.Patch)
    (ha : ∀ k j, (d.q k j).Attached h.r (a k j))
    {T : ℝ} (hc : ∀ᶠ k in atTop, ∀ j, s.bill x.1 k (d.q k j) + T ≤ d.charge k j)
    (hw : B.mass ≤ s.p.w x) (hb : B.band = d.band) {e} (he : e < T) :
    h.Y.cone.lim (fun i => ⨆ j,
      (a (s.k i) j).pure (h.page i) (s.p.w x) B Set.univ (e / (s.Lk i : ℝ)^2)) ≤
        h.p.map d.cut := by
  obtain ⟨t, ht, ht'⟩ := exists_between (sub_pos.mpr he)
  rw [expose_marks hd h]
  refine le_iSup₂_of_le t ht (h.Y.cone.mono ?_)
  filter_upwards [eventually_room hd x hc B ht', named hd h a ha,
    safe hd, h.small, s.k_top.eventually (d.usable h.live.pos),
    s.spread_grows.eventually (eventually_ge_atTop B.h)] with i hh hn hs hm hw' tall
  refine iSup_le fun j => ?_
  have hgeo := (h.valid i).geo
  let J (b) := ((d.screen (s.k i)).box b).band
  have hpart : B.band.Subdivision J := by rw [hb]; exact (d.screen (s.k i)).part
  rw [Mask.pure, Page.pureCut, ← hgeo.event_subdivide hw hpart _
    (named_const (hn j)) (lower_pureTest ((a _ j).coef_nonneg zero_le_one) _)]
  refine iSup_le fun b => le_iSup₂_of_le j b ?_
  have hbox : B.withBand (J b) ≤ (d.screen (s.k i)).box b :=
    ⟨le_rfl, le_trans tall ((d.screen (s.k i)).height b).ge⟩
  exact h.lower (hw' b) hbox hm (hd.test _ j).valid (ha _ j)
    (strip_stencil hd j b (hs j) ((hw' b).trans (h.w_le_wide i)) ht.le)
    (Mask.stencil_pure hgeo (hn j) _ _ _ _) (fun u hu => hh j u hu.2)

end Detector
end OAI.NumberTheory.BSD.RADCOM.C04.Raster
