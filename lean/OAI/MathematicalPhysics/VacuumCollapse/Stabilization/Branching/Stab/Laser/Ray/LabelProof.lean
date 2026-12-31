module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserRayLabel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Navigation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleZoom
public import Mathlib.MeasureTheory.Measure.Hausdorff
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeReference
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray

/-!
# Comoving labels of beams, and selection of well-separated launches

Cf. Hc and V.K1 (construction up to and including red past positions).
At the red source, use the match with the gentle angular label.
The match transfers its **sky rank**, ruling out purely angular
launch variations in the kernel. For the remaining variation,
use contact (the launch includes phase normalization). This gives
the needed limiting rank.

* `token`: comoving label of a sky point.
* `Compass`: under matching, all beams marked.
* `Marked.switch`: full rank in the limit; compare `Nozzle.switch`
  for finite times.
* `select`: simultaneous clearance (cf. Ho, also Xn). Use both
  switches and pull-back of Hausdorff null sets.
* Provides `LabelAPI`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray

open Set Filter SmoothBranching.Geometry SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.Stab.Port Cal _root_.Frame SmoothBranching.Frame
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable {a : ℕ}

def token (g : Met) (r : Rates) (slot : ℝ → Slot a) (z : Sky) : Phase :=
  label g r slot z.t z.phase

structure Marked (g : Met) (r : Rates) (slot : ℝ → Slot a) (z : Sky) : Prop where
  label : Frame.Label g r slot z.t z.phase (token g r slot z)
  angle_ne : sp (token g r slot z).1 ≠ 0
  cd : ContDiffAt ℝ 1 (token g r slot) z
  contact (v : Sky) :
    taut (token g r slot z) (fderiv ℝ (token g r slot) z v) = z.cov g ⬝ᵥ v.1
  rank (v : Sky) (hv : v.1 = 0)
      (hz : sp (fderiv ℝ (token g r slot) z v).1 = 0) :
    ∃ b : ℝ, v.2 = b • z.2

/-! ## Marked with a nozzle -/

variable {g : Met} {r : Rates} {slot : ℝ → Slot a}
  {z : Sky} {A : Ray.Label → Sky} {l : Ray.Label}

/-- Limiting positions. -/
def index (g : Met) (r : Rates) (slot : ℝ → Slot a) (A : Ray.Label → Sky) (l : Ray.Label) : V 3 :=
  (token g r slot (A l)).1

namespace Marked

lemma diff (h : Marked g r slot z) : DifferentiableAt ℝ (token g r slot) z :=
  h.cd.differentiableAt one_ne_zero

variable (h : Marked g r slot (A l)) (n : Nozzle g A l)
include h n

lemma index_tan (v : Ray.Label) :
    HasTan l v (index g r slot A) (fderiv ℝ (token g r slot) (A l) (fderiv ℝ A l v)).1 :=
  ((HasTan.of_diff n.diff).comp (HasTan.of_diff h.diff)).fst

lemma pair (v : Ray.Label) :
    (token g r slot (A l)).2 ⬝ᵥ fderiv ℝ (index g r slot A) l v = v.1 := by
  rw [(h.index_tan n v).eq]
  exact (h.contact _).trans (n.taut v)

lemma angular {v : Ray.Label} (hv : v.1 = 0) (hz : sp (fderiv ℝ (index g r slot A) l v) = 0) :
    v = 0 := by
  rw [(h.index_tan n v).eq] at hz
  obtain ⟨b, hb⟩ := h.rank _ (n.vert _ hv) hz
  exact n.rank _ _ hv hb

/-- Full rank of limiting position. -/
lemma switch : Switch 1 (index g r slot A) l := by
  apply Switch.make (f := index g r slot A) (by simp [Ray.Label, V]) one_ne_zero
    (h.cd.comp l (n.cd.of_le (by decide))).fst
  intro v hz
  apply h.angular n
  · rw [← h.pair n v, hz, dotProduct_zero]
  · rw [hz, sp_zero]

lemma gradient {φ : V 3 → ℝ}
    (he : φ ∘ index g r slot A =ᶠ[𝓝 l] Prod.fst) :
    grad φ (index g r slot A l) = (token g r slot (A l)).2 := by
  refine (h.switch n).gradient he contDiffAt_fst fun v => ?_
  rw [h.pair n v]
  exact (HasTan.id l v).fst.eq

end Marked

/-! ## Token and contact -/

lemma tan_z (z v : Sky) : HasTan z v (fun u => (u.t, u.phase)) (v.t, v.phase) :=
  let h := HasTan.id z v
  (h.fst.eval 0).prod (h.fst.sp.prod h.snd)

section

variable {P : ℝ} {t : ℝ} {e : Phase} (F : ZoomFacts P g r slot)
include F

lemma label_diff (h : HasLabel g r slot t e) :
    DifferentiableAt ℝ (Function.uncurry (label g r slot)) (t, e) :=
  (F.labelFacts h.spec).cd_label.differentiableAt one_ne_zero

lemma label_fixed_diff (h : HasLabel g r slot t e) :
    DifferentiableAt ℝ (label g r slot t) e :=
  (label_diff F h).comp e (differentiableAt_const t |>.prodMk differentiableAt_id)

lemma label_fixed_deriv (h : HasLabel g r slot t e) (v : Phase) :
    fderiv ℝ (label g r slot t) e v = fderiv ℝ (Function.uncurry (label g r slot)) (t, e) (0, v) :=
  (((HasTan.const e v t).prod (HasTan.id _ _)).comp
    (HasTan.of_diff (label_diff F h))).eq

lemma label_null (h : HasLabel g r slot t e) :
    fderiv ℝ (Function.uncurry (label g r slot)) (t, e) (1, Bichar.field g (t, e)) = 0 := by
  have hh := h.spec.lives t le_rfl
  have hd := hh.deriv
  rw [ray_self] at hd
  apply ((label_diff F h).hasFDerivAt.comp_hasDerivAt_of_eq t
    ((hasDerivAt_id' t).prodMk hd) (by simp)).unique
  refine (hasDerivAt_const t (label g r slot t e)).congr_of_eventuallyEq ?_
  have tn : Tendsto (fun u => (t, e, u)) (𝓝 t) (𝓝 (t, e, t)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  exact (tn.eventually hh.eventually).mono fun _ hu =>
    ((F.labelFacts h.spec).shift hu).label_eq

lemma label_pair (h : HasLabel g r slot t e) (dt : ℝ) (v : Phase) :
    taut (label g r slot t e) (fderiv ℝ (Function.uncurry (label g r slot)) (t, e) (dt, v)) =
      cov g t e ⬝ᵥ tx dt v.1 := by
  have hv : (dt, v) = (0, v - dt • Bichar.field g (t, e)) +
      dt • (1, Bichar.field g (t, e)) :=
    Prod.ext (by simp) (by simp)
  have h0 := (h.spec.lives t le_rfl).start
  rw [hv, map_add, map_smul, label_null F h, smul_zero, add_zero, ← label_fixed_deriv F h,
    (F.labelFacts h.spec).label_taut, taut, cov, dot_tx, sp_wav, wav_time]
  rw [Prod.fst_sub, Prod.smul_fst, dotProduct_sub, dotProduct_smul]
  rw [Bichar.field, dot_vel h0.1.sliced h0.2, smul_eq_mul]
  ring

lemma token_deriv (h : HasLabel g r slot z.t z.phase) (v : Sky) :
    fderiv ℝ (token g r slot) z v =
    fderiv ℝ (Function.uncurry (label g r slot)) (z.t, z.phase) (v.t, v.phase) :=
  ((tan_z z v).comp (HasTan.of_diff (label_diff F h))).eq

lemma token_pair (h : HasLabel g r slot z.t z.phase) (v : Sky) :
    taut (token g r slot z) (fderiv ℝ (token g r slot) z v) = z.cov g ⬝ᵥ v.1 := by
  rw [token_deriv F h, token, label_pair F h]
  simp only [cov, Sky.t, Sky.phase, tx_sp]
  rfl

end

/-! ## Gentle angular label in matched coordinates -/

section

variable {H : Sheet}

/- Replace with basic horizon lemmas. -/

private lemma step_back (h : H.Valid g) {x : V 3} (hx : rad x = 1) (t t' : ℝ) :
    H.step g t' (H.step g t x t') t = x := by
  rw [Sheet.step, ← h.invariant, (h.lives t x t').p_comp (h.lives ..), pRay_self]
  exact (h.angle_phase ..).trans (angle_eq hx)

private lemma step_diff (h : H.Valid g) (t t' : ℝ) {x : V 3} (hx : rad x = 1) :
    DifferentiableAt ℝ (fun x => H.step g t x t') x := by
  have dc := (h.reg.phase t hx).comp x
    (f := fun y => (t, y)) (contDiffAt_const.prodMk contDiffAt_id)
  have dr := (h.lives t x t').p_cd1.comp x
    (f := fun y => (t, H.phase t y, t')) (contDiffAt_const.prodMk
      ((dc.of_le (by decide)).prodMk contDiffAt_const))
  have ne : (pRay g t (H.phase t x) t').1 ≠ 0 := by
    rw [h.invariant]
    exact h.phase_ne _ _
  exact ((contDiffAt_angle ne).comp x dr.fst).differentiableAt one_ne_zero

end

variable {φ : Farm} {R : ℝ} {s : Shell}

/-- Matching both at the sheet and for comoving ray geometry. -/
structure Compass (s : Shell) (r : Rates) (slot : ℝ → Slot a) : Prop where
  sheet : s.sheet.Valid s.i
  ns : s.sheet.NS s.i 1 s.src s.sink
  unit {t : ℝ} {e : Phase} (h : s.sheet.Approaches s.i t e) :
    rad (s.sheet.label s.i t e) = 1
  plot : s.sheet.ZoomFacts s.i s.P s.src s.sink r slot
  zoom : ZoomFacts s.P s.i r slot

namespace Compass

lemma of_match [ReadingAPI] [ZoomAPI] [Sheet.LabelAPI] [Sheet.ZoomGentleAPI]
    (h : s.sheet.Matched s.i s.P s.src s.sink r slot) (v : s.sheet.Valid s.i) :
    Compass s r slot where
  sheet := v
  ns := h.ns
  unit ha := by
    obtain ⟨_, b⟩ := h.labeling
    exact b.label_unit ha
  plot := h.zoom
  zoom := by
    refine Ready.facts ⟨h.aligned, fun t _ => ?_⟩
    rw [← h.aligned.facts.pt]
    exact (h.cd t).of_le (Nat.cast_le.mpr (by omega))

variable {t : ℝ} {e : Phase} (c : Compass s r slot)
include c

lemma undo {t' : ℝ} (ha : s.sheet.Approaches s.i t e) :
    s.sheet.step s.i t' (s.sheet.labelAt s.i t e t') t = s.sheet.label s.i t e :=
  step_back c.sheet (c.unit ha) _ _

/-- From comoving angular-only to the gentle label. -/
def dial (s : Shell) (r : Rates) (slot : ℝ → Slot a) (t : ℝ) (v : V 2) : V 3 :=
  s.sheet.step s.i 0 (s.sheet.toA s.i r slot v) t

lemma dial_eq (h : HasLabel s.i r slot t e) :
    dial s r slot t (sp (label s.i r slot t e).1) = s.sheet.label s.i t e := by
  obtain ⟨ha, hn⟩ := c.plot.ray.mp h
  rw [dial, c.plot.angular h.spec,
    c.plot.toA_toY (x := s.sheet.labelAt s.i t e 0) (s.sheet.rad_step ..) hn]
  exact c.undo ha

lemma dial_zero (t) : dial s r slot t 0 = s.src t := by
  rw [dial, c.plot.toA_zero, c.ns.sourcePole.orbit.step]

lemma dial_diff (t v) : DifferentiableAt ℝ (dial s r slot t) v :=
  (step_diff c.sheet _ _ (c.plot.rad_toA v)).comp _
    ((c.plot.cd_toA.differentiable one_ne_zero) _)

lemma dial_kernel (h : HasLabel s.i r slot t e) (v : Phase)
    (hz : sp (fderiv ℝ (label s.i r slot t) e v).1 = 0) :
    fderiv ℝ (s.sheet.label s.i t) e v = 0 := by
  have dn := (HasTan.of_diff (v := v) (label_fixed_diff c.zoom h)).fst.sp
  rw [hz] at dn
  have df := dn.comp (HasTan.of_diff (c.dial_diff t _))
  have eq : s.sheet.label s.i t =ᶠ[𝓝 e] (fun y => dial s r slot t (sp (label s.i r slot t y).1)) :=
    ((continuousAt_const (y := t) |>.prodMk continuousAt_id).eventually
      (c.zoom.labelFacts h.spec).eventually_hasLabel).mono fun _ hy => (c.dial_eq hy).symm
  rw [eq.fderiv_eq, df.eq, map_zero]

lemma angle_rank (h : HasLabel s.i r slot t e) (hr : s.sheet.SkyRank s.i t e) (v : V 3)
    (hz : sp (fderiv ℝ (label s.i r slot t) e (0, v)).1 = 0) :
    ∃ b : ℝ, v = b • e.2 := by
  have dr := fderiv_radial (label_fixed_diff c.zoom h) fun _ hb =>
    ((c.zoom.labelFacts h.spec).rescaled hb).label_eq
  -- Use sky rank after subtracting radial component.
  let b := (e.2 ⬝ᵥ v) / (e.2 ⬝ᵥ e.2)
  have ne := mt dotProduct_self_eq_zero.mp (h.spec.lives t le_rfl).start.2
  refine ⟨b, sub_eq_zero.mp (hr _ ?_ (c.dial_kernel h _ ?_))⟩
  · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ ne, sub_self]
  · rw [show (0, v - b • e.2) = (0, v) - b • radial e from Prod.ext (by simp [radial]) rfl,
      map_sub, map_smul, dr]
    simpa only [radial, Prod.fst_sub, Prod.smul_fst, smul_zero, sub_zero]

lemma mark (n : Nav φ R s z) : Marked s.i r slot z := by
  obtain ⟨h₁, h₂⟩ := n.vi.nonpolar n.beam.incoming
  have h : HasLabel s.i r slot z.t z.phase := by
    refine c.plot.ray.mpr ⟨n.vi.approaches, fun he => h₂ ?_⟩
    simp only [Sky.t, Sky.phase] at he
    rw [← c.undo (t' := 0) n.vi.approaches, he, c.ns.sinkPole.orbit.step]
  refine
    { label := h.spec
      angle_ne := ?_
      cd := (c.zoom.labelFacts h.spec).cd_label.comp z (f := fun z : Sky => (z.t, z.phase))
        (cd_z.of_le (by decide)).contDiffAt
      contact := token_pair c.zoom h
      rank := ?_ }
  · intro he
    exact h₁ ((c.dial_eq h).symm.trans ((congrArg _ he).trans (c.dial_zero _)))
  · intro v hv hz
    rw [token_deriv c.zoom h,
      show v.t = 0 by rw [Sky.t, hv]; rfl, ← label_fixed_deriv c.zoom h,
      show v.phase = (0, v.2) by rw [Sky.phase, hv, sp_zero]] at hz
    exact c.angle_rank h n.vi.rank _ hz

end Compass

/-! ## Changing the metric outside -/

namespace Nav

variable (n : Nav φ R s z)
include n

lemma all_past {t : ℝ} (ht : t ≤ z.t) : Check s z (atTime s.i z t) :=
  via_at (n.vi.past ht)

lemma inside_past {t : ℝ} (ht : t ≤ z.t) :
    Through s.i {x | radius x < 0.106} z.t z.phase t := by
  refine ⟨(n.vi.past ht).lives, ?_⟩
  intro u hu
  rw [uIcc_of_ge ht] at hu
  exact (n.gap_small (n.gap_past (n.all_past hu.2) hu.2).le).trans (by norm_num)

lemma copy {l : Phase} (m : Frame.Label s.i r slot z.t z.phase l)
    (eq : ∀ x, radius x < 0.106 → g x = s.i x) :
    Frame.Label g r slot z.t z.phase l := by
  have ray (t) (ht : t ≤ z.t) := (n.inside_past ht).congr (g' := g) fun x hx =>
    (cont_radius.continuousAt.eventually (eventually_lt_nhds hx)).mono eq
  refine ⟨m.pos, fun u hu => (ray u hu).1.lives, m.tendsto.congr' ?_⟩
  filter_upwards [eventually_le_atBot z.t] with t ht
  rw [(ray t ht).2]

end Nav

section

variable [SiteCore] [HeaderFace] [BeamAPI]
  [Sheet.LabelAPI] [Sheet.ZoomGentleAPI] [ReadingAPI] [ZoomAPI]

private lemma compass_mark {x p} (h : Header φ R s)
    (al : Frame.Aligned s.P s.i r slot) (red : seam slot = s.red 0)
    (cd : ∀ t, ContDiffAt ℝ (a + 20 : ℕ) s.i ((slot t).pt t))
    (b : Beam φ s x p) :
    Nav φ R s (x, p) ∧ Marked s.i r slot (x, p) := by
  have n : Nav φ R s (x, p) := ⟨.of_header h, b⟩
  exact ⟨n, (Compass.of_match (h.matched al red cd) n.sheet).mark n⟩

theorem label_laws : LabelAPI where
  hasLabel h al red cd b := (compass_mark h al red cd b).2.label.hasLabel
  angle_ne h al red cd b := (compass_mark h al red cd b).2.angle_ne
  label_copy h al red cd b _ he :=
    let m := compass_mark h al red cd b
    m.1.copy m.2.label he

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Ray.label_laws

end

/-! ## Hausdorff-null (dimension two) -/

open MeasureTheory

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

def Thin (S : Set E) : Prop := μH[2] S = 0

namespace Thin

variable {S T : Set E}

lemma sub (h : Thin T) (hs : S ⊆ T) : Thin S :=
  measure_mono_null hs h

lemma union (h : Thin S) (k : Thin T) : Thin (S ∪ T) :=
  measure_union_null h k

lemma iUnion {ι : Type} [Countable ι] {U : ι → Set E} (h : ∀ i, Thin (U i)) :
    Thin (⋃ i, U i) :=
  measure_iUnion_null h

lemma countable (h : S.Countable) : Thin S :=
  letI := Measure.nullSingletonClass_hausdorff E (show (0 : ℝ) < 2 by norm_num)
  h.measure_zero _

lemma image_lip {K} {f : E → F} (h : Thin S) (hf : LipschitzOnWith K f S) :
    Thin (f '' S) :=
  le_zero_iff.mp ((hf.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2)).trans
    (by rw [h, mul_zero]))

open TopologicalSpace

lemma local_image {D : Type} [TopologicalSpace D] [SecondCountableTopology D]
    {U : Set D} {f : D → E}
    (h : ∀ x ∈ U, ∃ W ∈ 𝓝 x, Thin (f '' (W ∩ U))) :
    Thin (f '' U) := by
  choose! W wn wt using h
  obtain ⟨t, sub, hc, cover⟩ := countable_cover_nhdsWithin (s := U) (f := W) fun x hx =>
    nhdsWithin_le_nhds (wn x hx)
  have := hc.to_subtype
  refine (iUnion (fun x : t => wt x (sub x.2))).sub ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.mp (cover hx)
  exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_image_of_mem _ ⟨hy', hx⟩⟩

lemma of_local [SecondCountableTopology E]
    (h : ∀ x ∈ S, ∃ W ∈ 𝓝 x, Thin (W ∩ S)) : Thin S := by
  rw [← image_id (s := S)]
  apply local_image
  simpa

lemma real (T : Set ℝ) : Thin T := by
  apply of_local
  intro x _
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds _ one_pos,
    sub ?_ inter_subset_left⟩
  apply (Measure.hausdorffMeasure_zero_or_top (by norm_num : (1 : ℝ) < 2) _).resolve_right
  rw [hausdorffMeasure_real]
  exact (isCompact_closedBall x 1).measure_lt_top.ne

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E]

lemma image (h : Thin S) {f : E → F} (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x) :
    Thin (f '' S) := by
  apply local_image
  intro x hx
  obtain ⟨K, W, hw, lip⟩ := (hf _ hx).exists_lipschitzOnWith
  exact ⟨W, hw, (h.sub inter_subset_right).image_lip (lip.mono inter_subset_left)⟩

lemma pull {U : Set F} (h : Thin U) {f : E → F} (hf : MapsTo f S U)
    (he : ∀ x ∈ S, Switch 1 f x) : Thin S := by
  apply of_local
  intro x hx
  obtain ⟨e, rfl, xe, ed⟩ := (he x hx).chart
  obtain ⟨_, V, hv, lip⟩ := ed.exists_lipschitzOnWith
  refine ⟨e.source ∩ e ⁻¹' V, inter_mem (e.open_source.mem_nhds xe) ((e.continuousAt xe) hv),
    ((h.sub inter_subset_left).image_lip (lip.mono inter_subset_right)).sub ?_⟩
  rintro y ⟨⟨ye, yv⟩, ys⟩
  exact ⟨e y, ⟨hf ys, yv⟩, e.left_inv ye⟩

lemma outside (h : Thin S) (hd : 2 ≤ Module.finrank ℝ E)
    {x : E} {P : E → Prop} (hp : ∀ᶠ y in 𝓝 x, P y) : ∃ y, P y ∧ y ∉ S := by
  by_contra! ht
  have lo := (μH[Module.finrank ℝ E]).measure_pos_of_mem_nhds (hp.mono ht)
  exact lo.not_ge ((Measure.hausdorffMeasure_mono (by exact_mod_cast hd) S).trans_eq h)

end Thin

end

/-! ## Selection

Across different nodes we impose the following separations,
through the whole stage and at the limiting comoving positions.
(The corresponding self-avoidance comes from the controller.)
-/

/-- Arc through stage. -/
def arc (s : Shell) (R : ℝ) (j : Node) : Set (V 4) :=
  {x | Trace s j.ray x ∧ radius x ≤ R}

/-- Limiting comoving position. -/
def imprint (s : Shell) (r : Rates) (slot : ℝ → Slot a) (j : Node) : V 3 :=
  (token s.i r slot j.ray).1

/-- Echo displacement. -/
def tick (s : Shell) (k : ℤ) : V 4 := tx (k * s.P) 0

structure Apart (R : ℝ) (s : Shell) (r : Rates) (slot : ℝ → Slot a) (i j : Node) : Prop where
  now {x} (k : ℤ) : x ∈ arc s R i → x + tick s k ∉ arc s R j
  then_ (k : ℤ) : r.dil (k * s.P) * imprint s r slot i ≠ imprint s r slot j

section

variable {i j : Node}

lemma thin_arc (s : Shell) (R : ℝ) (j : Node) : Thin (arc s R j) := by
  let T := stamp '' arc s R j
  let g := Cyl.met s.g
  let z := castX j.ray
  have eq {x} (hx : x ∈ arc s R j) : atTime g z (stamp x) = ofI x := at_via hx.1
  have hf (t) (ht : t ∈ T) : ContDiffAt ℝ 1 (toI ∘ atTime g z) t := by
    obtain ⟨x, hx, rfl⟩ := ht
    have hd : atTime g z (stamp x) ∈ domI := by rw [eq hx]; exact ofI_mem x
    refine ((contDiffAt_toI hd).of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).comp _ ?_
    exact (cd_at hx.1.through.lives).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  exact ((Thin.real T).image hf).sub fun x hx =>
    ⟨_, mem_image_of_mem stamp hx, (congrArg toI (eq hx)).trans (toI_ofI x)⟩

@[simp] lemma tick_neg (k : ℤ) : tick s (-k) = -tick s k := by
  simp [tick, ← tx_neg]

@[simp] lemma tick_zero : tick s 0 = 0 := by simp [tick]

lemma Apart.symm (h : Apart R s r slot i j) : Apart R s r slot j i where
  now k hx hy := h.now (-k) hy (by simpa)
  then_ k e := h.then_ (-k) (by rw [← e, ← mul_assoc, ← Rates.dil_add]; simp [Rates.dil_zero])

lemma token_rescale (c : Compass s r slot) (n : Nav φ R s z) {b : ℝ} (hb : 0 < b) :
    token s.i r slot (z.1, b • z.2) = rescale b (token s.i r slot z) :=
  ((c.zoom.labelFacts (c.mark n).label).rescaled hb).label_eq

lemma Pod.index_zero [Node.Theory] (p : Pod φ R s j) (c : Compass s r slot) :
    index s.i r slot (jets s j) 0 = imprint s r slot j := by
  obtain ⟨b, hb, e⟩ := p.good.spot_zero
  change jets s j 0 = (j.ray.1, b • j.ray.2) at e
  rw [index, e, token_rescale c p.toNav hb]
  rfl

end

section

variable [LensAPI] [ChangeAPI]
  {W : Set Node} {U : Set (V 4)} {T : Set (V 3)}

private lemma spray_select (c : Compass s r slot)
    {P : V 2 → Prop} (hp : ∀ᶠ d in 𝓝 0, P d) (n : Spray φ R s A 0)
    (hu : Thin U) (ht : Thin T) :
    ∃ d, P d ∧ Spray φ R s A (0, d) ∧ index s.i r slot A (0, d) ∉ T ∧
      ∀ x ∈ U, Trace s (A (0, d)) x → radius x ≤ R → x = (A (0, d)).1 := by
  -- Pull back, then project both exceptional sets on angle disk.
  let S₁ := {l | Spray φ R s A l ∧ index s.i r slot A l ∈ T}
  have h₁ : Thin (Prod.snd '' S₁) :=
    (ht.pull (S := S₁) (f := index s.i r slot A) (fun _ h => h.2)
      fun _ h => (c.mark h.1.toNav).switch h.1.nozzle).image (fun _ _ => contDiffAt_snd)
  let S₂ := {p | cart s A p ∈ ofI '' U ∧ Switch 1 (cart s A) p}
  have h₂ : Thin ((Prod.snd ∘ Prod.fst) '' S₂) :=
    ((hu.image fun _ _ => (contDiff_ofI.of_le (by decide)).contDiffAt).pull (S := S₂)
      (f := cart s A) (fun _ h => h.1) (fun _ h => h.2)).image (fun _ _ => contDiffAt_fst.snd)
  have tn : Tendsto (fun d => (0, d)) (𝓝 0) (𝓝 (0 : Ray.Label)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨d, ⟨hp, hd⟩, hn⟩ := (h₁.union h₂).outside (by simp [V]) (hp.and (tn.eventually n.near))
  refine ⟨d, hp, hd, fun hx => hn (.inl ⟨(0, d), ⟨hd, hx⟩, rfl⟩), ?_⟩
  intro x hx tr rr
  by_contra ne
  exact hn (.inr ⟨_, ⟨⟨x, hx, (cart_at tr).symm⟩, hd.switch tr rr ne⟩, rfl⟩)

variable [Node.Theory]

lemma node_select (c : Compass s r slot) (op : IsOpen W) (he : W.Nonempty)
    (pods : ∀ i ∈ W, Pod φ R s i)
    (hu : Thin U) (ht : Thin T) :
    ∃ j ∈ W, Disjoint (arc s R j) U ∧ imprint s r slot j ∉ T := by
  -- Choose vertex outside U.
  obtain ⟨j, hj, hj'⟩ : ∃ j ∈ W, j.event ∉ U := by
    obtain ⟨j, hj⟩ := he
    have e : ∀ᶠ x in 𝓝 j.1, (x, j.2) ∈ W :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds) (op.mem_nhds hj)
    obtain ⟨x, hx, hx'⟩ := hu.outside (by simp [V]) e
    exact ⟨_, hx, hx'⟩
  have p := pods j hj
  let A := jets s j
  obtain ⟨b, hb, eq⟩ := p.good.spot_zero
  let vary (d : V 2) : Node := (j.event, b⁻¹ • (A (0, d)).2, j.2.2)
  have ca : ContinuousAt A 0 := p.spray.nozzle.cd.continuousAt
  have cv : ContinuousAt vary 0 :=
    continuousAt_const.prodMk (((ca.snd.comp (f := fun d => (0, d))
      (continuousAt_const.prodMk continuousAt_id)).const_smul b⁻¹).prodMk continuousAt_const)
  have v0 : vary 0 = j := by
    change A (0, 0) = _ at eq
    unfold vary
    rw [eq, inv_smul_smul₀ hb.ne']
    rfl
  obtain ⟨d, hd, n, h₁, h₂⟩ := spray_select c
    (P := fun d => vary d ∈ W) (cv (op.mem_nhds (v0.symm ▸ hj))) p.spray hu ht
  have ev : (A (0, d)).1 = j.event := j.center_zero s.i
  have eq : (vary d).ray = ((A (0, d)).1, b⁻¹ • (A (0, d)).2) :=
    Prod.ext ev.symm rfl
  refine ⟨_, hd, disjoint_left.mpr ?_, ?_⟩
  · rintro x ⟨tr, hr⟩ hx
    rw [eq] at tr
    change RayOn _ _ _ (_ • b⁻¹ • _) _ at tr
    rw [smul_comm _ b⁻¹, rayOn_smul (inv_pos.mpr hb)] at tr
    exact hj' (((h₂ _ hx tr hr).trans ev) ▸ hx)
  · rw [imprint, eq, token_rescale c n.toNav (inv_pos.mpr hb)]
    exact h₁

variable {ι : Type}

private lemma next_node [Finite ι] (c : Compass s r slot)
    (op : IsOpen W) (he : W.Nonempty) (pods : ∀ i ∈ W, Pod φ R s i)
    (hu : Thin U) (b : ι → Node) :
    ∃ j ∈ W, Disjoint (arc s R j) U ∧ ∀ i, Apart R s r slot (b i) j := by
  let A := fun p : ι × ℤ => (· + tick s p.2) '' arc s R (b p.1)
  let e := fun p : ι × ℤ => r.dil (p.2 * s.P) * imprint s r slot (b p.1)
  have ta : Thin (⋃ p, A p) :=
    .iUnion fun p => (thin_arc ..).image fun _ _ => contDiffAt_id.add contDiffAt_const
  obtain ⟨j, hj, h₁, h₂⟩ := node_select c op he pods (hu.union ta)
    (.countable (countable_range e))
  refine ⟨j, hj, h₁.mono_right subset_union_left, fun i => ⟨?_, ?_⟩⟩
  · exact fun k hx hy => disjoint_left.mp h₁ hy (.inr (mem_iUnion.mpr ⟨(i, k), _, hx, rfl⟩))
  · exact fun k eq => h₂ ⟨(i, k), eq⟩

/-- In any open pool we can choose a tuple with pairwise separation,
avoiding the given thin set. -/
lemma select [Finite ι] (c : Compass s r slot) {S : Set (ι → Node)}
    (op : IsOpen S) (he : S.Nonempty)
    (pods : ∀ b ∈ S, ∀ i, Pod φ R s (b i))
    (hu : Thin U) :
    ∃ b ∈ S, (∀ i, Disjoint (arc s R (b i)) U) ∧
      Pairwise (fun i j => Apart R s r slot (b i) (b j)) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ F : Finset ι, ∃ b ∈ S,
      (∀ i ∈ F, Disjoint (arc s R (b i)) U) ∧
      (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Apart R s r slot (b i) (b j)) by
    obtain ⟨b, bs, h₁, h₂⟩ := this Finset.univ
    exact ⟨_, bs, fun i => h₁ i (Finset.mem_univ _),
      fun _ _ => h₂ _ (Finset.mem_univ _) _ (Finset.mem_univ _)⟩
  intro F
  induction F using Finset.induction_on with
  | empty => simpa [Set.Nonempty] using he
  | @insert i F _ ih =>
    obtain ⟨b, bs, h₁, h₂⟩ := ih
    let f := Function.update b i
    have cf : Continuous f :=
      (continuous_update i).comp (f := fun x => (b, x)) (continuous_const.prodMk continuous_id)
    have ne : (f ⁻¹' S).Nonempty := ⟨b i, by simp [f, bs]⟩
    have q (x) (hx : f x ∈ S) : Pod φ R s x := by
      simpa [f] using pods (f x) hx i
    obtain ⟨x, hx, dx, px⟩ := next_node c (op.preimage cf) ne q hu b
    have old {j} (hj : j ∈ insert i F) (ji : j ≠ i) : j ∈ F :=
      (Finset.mem_insert.mp hj).resolve_left ji
    refine ⟨f x, hx, ?_, ?_⟩
    · intro j hj
      simp only [f, Function.update_apply]
      split
      · exact dx
      · exact h₁ _ (old hj ‹_›)
    · intro j hj k hk ne
      simp only [f, Function.update_apply]
      split_ifs with ji ki ki
      · exact absurd (ji.trans ki.symm) ne
      · exact (px _).symm
      · exact px _
      · exact h₂ _ (old hj ji) _ (old hk ki) ne

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray
