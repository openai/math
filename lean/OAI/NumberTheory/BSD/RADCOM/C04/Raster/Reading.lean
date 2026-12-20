module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Stem
import OAI.NumberTheory.BSD.RADCOM.C04.First.Pull
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.GeometryBasic

/-!
# Reading horizontal queries

At each live index in a chosen frame, we pull cuts from the residual
pages back to cuts over the stem in the initial tape. Mask readout
through this pull is exact on attached queries, also in the horizontal
convention: at a fixed color use the corresponding vertical labels, and
for the global cut split by the colors of a tower field defining the
labels.

-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open Filter OAI.NumberTheory.HeckeWeil.AR Jet FA First

variable {s : Study} {x : TI} {A B : Box} {k : ℕ} {β t : ℝ}

namespace Hatch
variable (h : Hatch s x) {ι : Type*} [Finite ι]

abbrev Piece (i) := (h.page i).L (s.p.w x)
abbrev Batch := ∀ i, h.Piece i

/-- Read a residual family. -/
@[expose] def take (f : h.Batch) : s.L :=
  h.p.comap (h.Y.cone.lim f)

lemma take_congr {f g} (e : ∀ᶠ i in s.U, f i = g i) : h.take f = h.take g :=
  congrArg h.p.comap (h.Y.cone.congr e)

lemma take_mono {f g} (e : ∀ᶠ i in s.U, f i ≤ g i) : h.take f ≤ h.take g :=
  h.p.comap_mono (h.Y.cone.mono e)

lemma take_inf (f g) : h.take (fun i => f i ⊓ g i) = h.take f ⊓ h.take g := by
  rw [take, h.Y.cone.lim_inf, h.p.comap_inf]
  rfl

variable [ProjectionAPI]

lemma take_sup (f g) : h.take (fun i => f i ⊔ g i) = h.take f ⊔ h.take g := by
  rw [take, h.Y.cone.lim_sup, h.epi.comap_sup]
  rfl

lemma take_iSup' [Nonempty ι] (f : ι → h.Batch) :
    h.take (fun i => ⨆ j, f j i) = ⨆ j, h.take (f j) := by
  rw [take, lim_join, h.epi.comap_iSup]
  rfl

variable [GeometryAPI]

lemma take_bot : h.take (fun _ => ⊥) = s.stem x := by
  rw [take, h.Y.cone.lim_bot]
  exact h.ker

lemma take_iSup (f : ι → h.Batch) :
    h.take (fun i => ⨆ j, f j i) = s.stem x ⊔ ⨆ j, h.take (f j) := by
  rcases isEmpty_or_nonempty ι with hi | hi
  · rw [iSup_of_empty, sup_bot_eq, ← h.take_bot]
    exact h.take_congr (.of_forall fun _ => iSup_of_empty _)
  · rw [take_iSup']
    exact (sup_eq_right.mpr (le_iSup_of_le (Classical.choice hi) (h.stem_le_comap _))).symm

lemma len_take (f) :
    len (h.take f) = len (s.stem x) + len (h.Y.cone.lim f) := by
  rw [take, h.epi.len_comap, h.ker]

lemma len_take_eq {f} {d : ℝ} (e : ∀ᶠ i in s.U, len (f i) = d) :
    len (h.take f) = len (s.stem x) + d := by
  rw [len_take, tendsto_nhds_unique (h.Y.cone.tendsto_len' _)
    (tendsto_const_nhds.congr' (e.mono fun _ => Eq.symm))]

end Hatch

variable {E : Curve} {g : ℕ}

/-- Pass to vertical labels in a color. -/
abbrev vert (c : FA.Color E k) :=
  E.gal (NF.liftGal c)⁻¹

lemma vert_label (c : FA.Color E k) {u} (hu : u ∈ E.labels) :
    vert c u ∈ E.labels :=
  E.gal_labels _ hu

namespace Query
variable {q : Query g (E.Point KB)}

/-- Test with labels at field stage. -/
structure Inks (q : Query g (E.Point KB)) (k : ℕ) : Prop where
  valid : q.Valid
  labels : q.All (· ∈ fieldLabels E k)

lemma Inks.test (h : q.Inks k) : q.Test :=
  ⟨h.valid, h.labels.mono (fun _ hu => ⟨k, hu⟩)⟩

lemma Test.vertical (h : q.Test) (c : FA.Color E k) :
    (q.map (vert c)).Test :=
  ⟨h.valid.map _, h.labels.map (fun _ => vert_label c)⟩

/-- Choose any sufficiently deep field stage. -/
def depth (q : Query g (E.Point KB)) :=
  Classical.epsilon q.Inks

lemma Test.inks (h : q.Test) : q.Inks q.depth := by
  apply Classical.epsilon_spec
  suffices ∀ᶠ k in atTop, q.All (· ∈ fieldLabels E k) from
    this.exists.imp fun _ hk => ⟨h.valid, hk⟩
  cases q with
  | ray => exact E.eventually_label h.labels
  | axis => exact eventually_all.mpr fun i => E.eventually_label (h.labels i)

variable {r : Frame g} {a : Mask g (E.Point KB)}

lemma Attached.vertical (h : q.Attached r a) (c : FA.Color E k) :
    (q.map (vert c)).Attached r (a.map (vert c)) := by
  rcases h with he | ⟨i, _, _, rfl, hi, rfl⟩
  · exact .inl (he.map (map_zero _))
  · exact .inr ⟨i, _, _, rfl, hi, by rw [Mask.map_single (map_zero _), map_neg]⟩

lemma Inks.attached (h : q.Inks k) (ha : q.Attached r a) :
    a.All (· ∈ fieldLabels E k) := by
  rcases ha with he | ⟨i, _, _, rfl, _, rfl⟩
  · exact he.all h.labels (fieldLabels E k).zero_mem
  · exact Mask.all_single (fieldLabels E k).zero_mem ((fieldLabels E k).neg_mem h.labels) i

end Query

namespace Study
variable (s : Study)

/-- Horizontal single-color profile. -/
@[expose] def tint (c : FA.Color s.E k) (q : s.Addr) (β : ℝ) (B : Box) : OAI.NumberTheory.ShaFiniteness.F s.L :=
  s.profile B (.single k c) (q.map (vert c)) β

/-- Horizontal profile. -/
def wash (q : s.Addr) (β : ℝ) (B : Box) : OAI.NumberTheory.ShaFiniteness.F s.L :=
  pond (fun c : FA.Color s.E q.depth => s.tint c q β B)

/-- Horizontal query cut at an index, with or without color. -/
@[expose] def swatch (x : TI) (q : s.Addr) (β : ℝ) (B : Box) : s.L :=
  s.stem x ⊔ strictCut (s.wash q β B) 0

@[expose] def swatchC (x : TI) (c : FA.Color s.E k) (q : s.Addr) (β : ℝ) (B : Box) : s.L :=
  s.stem x ⊔ strictCut (s.tint c q β B) 0

variable {q : s.Addr} [GeometryAPI]

lemma tint_listed (hw : B.mass ≤ s.p.W) (hq : q.Test) (hb : 0 < β) (c : FA.Color s.E k) :
    s.Z (s.tint c q β B) :=
  s.profile_listed hw _ (hq.vertical c) hb.le

lemma wash_listed (hw : B.mass ≤ s.p.W) (hq : q.Test) (hb : 0 < β) :
    s.Z (s.wash q β B) :=
  Listed.pond (s.tint_listed hw hq hb)

lemma swatchC_tagged (hx : s.p.Index s.E x) (hw : B.mass ≤ s.p.w x)
    (hq : q.Test) (hb : 0 < β) (c : FA.Color s.E k) :
    Tagged s.Z (s.swatchC x c q β B) := by
  have hw' := hw.trans (sub_le_self _ (DI.wt_nonneg hx.di.nonneg))
  exact .sup (s.stem_tagged hx) (.level (s.tint_listed hw' hq hb c) 0)

lemma swatch_le [ProjectionAPI] {y} (hx : s.p.Index s.E x) (hy : s.p.Index s.E y)
    (h : x ≤ y) (q β B) :
    s.swatch x q β B ≤ s.swatch y q β B :=
  sup_le_sup (s.stem_mono hx hy h) le_rfl

omit [GeometryAPI] in
lemma named (P : s.Ax → s.Pt) (hP : ∀ i, P i ∈ s.E.labels) :
    ∀ᶠ i in s.U, Named (s.tape i) (horiz _ P) :=
  (s.n_top.eventually (s.names_eventually hP)).mono fun _ hi => named_horiz (hi 1)

end Study

namespace Hatch
variable (h : Hatch s x)

/-- Residual readout. -/
@[expose] def dye (c : Find.Color s.E) (a : s.Patch) (β : ℝ) (B : Box) (r : ℝ) : s.L :=
  h.take (fun i => (h.page i).level (s.p.w x) B (colorsOf _ c) (horiz _ a.label) (a.coef β) r)

variable [GeometryAPI] [ProjectionAPI] {q : s.Addr} {a : s.Patch}

omit [GeometryAPI] in
lemma dye_colors (k : ℕ) (a β B r) :
    h.dye .all a β B r = ⨆ c, h.dye (.single k c) a β B r := by
  unfold dye
  rw [← h.take_iSup']
  apply h.take_congr
  refine .of_forall fun i => ?_
  rw [colors_all, ← colorsOver_all _ (s.E.packetField k)]
  exact Page.event_iUnion ..

lemma tint (hw : B.mass ≤ s.p.w x) (hq : q.Inks k) (ha : q.Attached h.r a)
    (hb : 0 < β) (c : FA.Color s.E k) (ht : 0 ≤ t) :
    s.stem x ⊔ strictCut (s.tint c q β B) t = h.dye (.single k c) a β B (B.h - t) := by
  rw [Study.tint, ← h.comap_map,
    h.map_profile hw _ (hq.test.vertical c) (ha.vertical c) hb ht]
  apply h.take_congr
  refine .of_forall fun i => ?_
  symm
  exact (h.page i).event_congr_color _ _
    (fun _ hc => horiz_colorsOver (hq.attached ha) hc) _

lemma wash (hw : B.mass ≤ s.p.w x) (hq : q.Test) (ha : q.Attached h.r a)
    (hb : 0 < β) (ht : 0 ≤ t) :
    s.stem x ⊔ strictCut (s.wash q β B) t = h.dye .all a β B (B.h - t) := by
  rw [Study.wash, strictCut_pond _ ht, sup_iSup, h.dye_colors q.depth]
  exact iSup_congr fun c => h.tint hw hq.inks ha hb c ht

lemma swatchC (hw : B.mass ≤ s.p.w x) (hq : q.Inks k) (ha : q.Attached h.r a)
    (hb : 0 < β) (c : FA.Color s.E k) :
    s.swatchC x c q β B = h.dye (.single k c) a β B B.h := by
  rw [Study.swatchC, h.tint hw hq ha hb c le_rfl, sub_zero]

lemma swatch (hw : B.mass ≤ s.p.w x) (hq : q.Test) (ha : q.Attached h.r a)
    (hb : 0 < β) :
    s.swatch x q β B = h.dye .all a β B B.h := by
  rw [Study.swatch, h.wash hw hq ha hb le_rfl, sub_zero]

lemma swatch_join (hw : B.mass ≤ s.p.w x) (hq : q.Inks k) (ha : q.Attached h.r a)
    (hb : 0 < β) :
    s.swatch x q β B = ⨆ c : FA.Color s.E k, s.swatchC x c q β B := by
  rw [h.swatch hw hq.test ha hb, h.dye_colors k]
  exact iSup_congr fun c => (h.swatchC hw hq ha hb c).symm

lemma swatch_mono (hw : B.mass ≤ s.p.w x) (hle : A ≤ B) (hq : q.Test)
    (ha : q.Attached h.r a) (hb : 0 < β) :
    s.swatch x q β A ≤ s.swatch x q β B := by
  rw [h.swatch ((Box.mass_le_mass hle).trans hw) hq ha hb, h.swatch hw hq ha hb]
  apply h.take_mono
  filter_upwards [s.named a.label (hq.attached ha)] with i hi
  exact (h.valid i).geo.level_mono hw hle Set.Subset.rfl hi (a.coef_nonneg hb.le) hle.2

lemma profile (hw : B.mass ≤ s.p.w x) (hq : q.Test) (ha : q.Attached h.r a)
    (hb : 0 < β) :
    Profile s.Z (s.stem x) (s.swatch x q β) B := by
  refine ⟨_, s.wash_listed (hw.trans h.width_le) hq hb, fun z hz => ?_⟩
  have hl := Box.band_box_le (B := B) (sub_le_self B.h hz.le)
  have hw' := (Box.mass_le_mass hl).trans hw
  rw [h.wash hw hq ha hb hz.le, h.swatch hw' hq ha hb]
  apply h.take_congr
  filter_upwards [s.named a.label (hq.attached ha)] with i hi
  have g := (h.valid i).geo
  have hc := a.coef_nonneg hb.le
  rw [g.level_thin hw hl rfl _ hi hc (le_max_left (B.h - z) 0), Band.h_box]
  rcases le_total (B.h - z) 0 with hle | hle
  · rw [g.level_bot hw' _ hi hc hle, g.level_bot hw' _ hi hc (max_le hle le_rfl)]
  · rw [max_eq_left hle]

end Hatch

end OAI.NumberTheory.BSD.RADCOM.C04.Raster
