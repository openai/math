module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Leaf.Active
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Intrinsic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Leaf.Front
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# Properties of leaf potentials from the slot geometry

* Verifies that the frames used for leaf calculus apply in any live album.
  This establishes `Basic` and the crossing test.
* Proves the activity facts. For the quiet-ray statement one must handle
  possibly shrinking tubes of agreement, and use intrinsic privacy to
  transport even through a change of cell. For the insertion test we
  factor a potential change through the slab ray-map change.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Leaf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section

open Filter Set Hb
open Bichar hiding Phase
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : Album E} {m : ℕ} {e : E} {a : Address} {p : Patch}

namespace Album.Joined

variable (h : α.Joined m e)
include h

lemma here : (α.read e).Valid := h.valid.self_of_nhds

lemma nz : (m : ℕ∞ω) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide)
  (show (2 : ℕ∞ω) ≤ m by exact_mod_cast h.two))

lemma clock (ha : (α.read e).Peeled a) :
    (α.c e).win.onClock α.s 0 a.x.2.1 :=
  ha.onClock ⟨le_rfl, h.here.chart.bound.le⟩

lemma label_eq (v : E) (b : Address) :
    (α.read v).label b = (α.c v).chart.clock α.s 0 b.x.2.1 + b.i :=
  mul_div_cancel_left₀ _ h.here.pos.ne'

lemma cd_label (ha : (α.read e).Peeled a) :
    ContDiffAt ℝ m (fun z => (α.read z.1).label ⟨a.i, z.2⟩) (e, a.x) := by
  have hc := (h.cells.chart.clock (s := α.s) (a := a.x.2.1)
    (tendsto_const_nhds (x := (0 : ℝ))) (.of_forall fun _ => le_rfl)
    one_pos (by rw [zero_mul]; exact h.clock ha)).contDiffAt
  simp only [zero_mul] at hc
  simp only [h.label_eq]
  exact (hc.comp (e, a.x) (f := fun z => (z.1, 1, z.2.2.1))
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd.snd.fst))).add contDiffAt_const

lemma scale (ha : p.Faces (α.read e)) :
    ∃ r > 0, ∀ v, fderiv ℝ (p.key (α.read e)) p.center.x v = r * v.2.1 := by
  unfold Patch.key Patch.addr
  simp only [h.label_eq]
  have d := (hasFDerivAt_id (𝕜 := ℝ) p.center.x).snd.fst
  cases c : p.central
  · have k := h.clock (ha.peeled c)
    have h' := (h.here.chart.reg.cd_clock k).differentiableAt (by decide)
    refine ⟨_, h.here.chart.deriv_clock_pos k, fun v => ?_⟩
    rw [mul_comm]
    exact DFunLike.congr_fun ((h'.hasDerivAt.hasFDerivAt.comp p.center.x
      (f := fun x => x.2.1) d).add_const _).fderiv v
  · refine ⟨1, one_pos, fun v => ?_⟩
    rw [one_mul]
    exact DFunLike.congr_fun d.fderiv v

lemma outer (ha : (α.read e).Good a) :
    ‖α.s.embed a.x.2‖ ≤ (α.c e).win.outer := by
  rw [End.norm_embed]
  exact (ha.bound.trans h.here.chart.larger).le

variable [CellAPI]

lemma cd_start (ha : (α.read e).Good a) :
    ContDiffAt ℝ m (fun z => (Address.mk a.i z.2).start (α.c z.1) α.s) (e, a.x) :=
  (h.cells.cellPlot.dir (h.outer ha)).contDiffAt.comp (e, a.x)
    (f := fun z => (z.1, α.s.embed z.2.2)) (contDiffAt_fst.prodMk
      (α.s.embed.contDiff.contDiffAt.comp _ contDiffAt_snd.snd))

omit h [CellAPI] [NormedAddCommGroup E] [NormedSpace ℝ E] in
def fromSeam (α : Album E) (i : ℤ) (z : E × X) :=
  (z.1, i * α.P, (Address.mk i z.2).start (α.c z.1) α.s, z.2.1)

lemma cd_first (ha : (α.read e).Good a) :
    ContDiffAt ℝ m (fromSeam α a.i) (e, a.x) :=
  contDiffAt_fst.prodMk (contDiffAt_const.prodMk ((h.cd_start ha).prodMk contDiffAt_snd.fst))

variable [CompleteSpace E]

lemma cd_dir (ha : (α.read e).Good a) :
    ContDiffAt ℝ m (fun z => (α.read z.1).dir ⟨a.i, z.2⟩) (e, a.x) :=
  (cd_normed ha.lives.finish.2).comp (e, a.x)
    ((h.cd_ray ha.lives).comp (e, a.x) (f := fromSeam α a.i) (h.cd_first ha))

lemma good (ha : (α.read e).Good a) :
    ∀ᶠ z in 𝓝 (e, a.x), (α.read z.1).Good ⟨a.i, z.2⟩ := by
  filter_upwards [
    (h.cd_first ha).continuousAt.eventually (h.eventually_lives ha.lives),
    continuousAt_fst.eventually h.cells.fixed,
    continuousAt_snd.snd.norm.eventually (gt_mem_nhds ha.bound)] with z hl hw hb
  refine ⟨?_, hl⟩
  change ‖z.2.2‖ < (α.c z.1).win.r
  rw [hw.1]
  exact hb

lemma charts : α.Charts m e where
  two := h.two
  near {p} hf := by
    have pos : ∀ᶠ z in 𝓝 (e, p.center.x),
        p.central = false → 0 < signed α.s z.2.2.1 := by
      by_cases c : p.central = false
      · have t : ContinuousAt (fun z => signed α.s z.2.2.1) (e, p.center.x) :=
          (continuous_signed α.s).continuousAt.comp continuousAt_snd.snd.fst
        exact (t.eventually (lt_mem_nhds (hf.peeled c).sign)).mono fun _ hz _ => hz
      · exact .of_forall fun _ e => (c e).elim
    filter_upwards [pos, h.good hf.good,
      (h.cd_dir hf.good).continuousAt.eventually hf.valid.eventually] with z h₁ h₂ h₃
    exact ⟨h₂, fun c => ⟨h₂, h₁ c⟩, h₃⟩
  dir := h.cd_dir
  label := h.cd_label
  visible ha := (h.here.facts.visible_iff ha).symm

end Album.Joined

variable {d : Book}
namespace Book.Valid
variable [CellAPI] (h : d.Valid)
include h

/-- Fixed-time contact from the seam. -/
lemma taut_dir (ha : d.Good a) :
    ∃ c > 0, ∀ v : X, v.1 = 0 →
      taut (d.dir a) (fderiv ℝ (fun x => d.dir ⟨a.i, x⟩) a.x v) = c * v.2.1 := by
  have hb : ‖d.s.embed a.x.2‖ ≤ d.c.win.r := by
    rw [End.norm_embed]
    exact ha.bound.le
  have di := hasFDerivAt_id (𝕜 := ℝ) a.x
  have de := d.s.embed.hasFDerivAt.comp a.x di.snd
  have ds := ((h.facts.cd_dir (hb.trans h.chart.larger.le)).differentiableAt
    (by decide)).hasFDerivAt.comp a.x (f := fun x => d.s.embed x.2) de
  have dd := (ha.lives.p_cd1.differentiableAt_one).hasFDerivAt.comp a.x
    (f := fun x => (a.i * d.P, (Address.mk a.i x).start d.c d.s, x.1))
    ((hasFDerivAt_const (a.i * d.P) a.x).prodMk (ds.prodMk di.fst))
  refine ⟨_, mul_pos (inv_pos.mpr ha.lives.rad_pos) (h.facts.pitch_pos hb), fun v hv => ?_⟩
  have e : fderiv ℝ (fun x => d.dir ⟨a.i, x⟩) a.x v =
      fderiv ℝ (inputs (pRay d.g)) (a.i*d.P, a.start d.c d.s, a.x.1)
        (0, fderiv ℝ d.c.dir (d.s.embed a.x.2) (d.s.embed v.2), v.1) :=
    DFunLike.congr_fun dd.fderiv v
  rw [e, hv, ha.lives.fderiv_pRay, zero_smul, zero_smul, sub_zero, add_zero, mul_assoc]
  exact (ha.lives.taut_pRay _).trans (congrArg (_ * ·) (h.facts.taut ha.bound.le v.2))

lemma contact (hf : p.Faces d) :
    ∃ c > 0, ∀ v : X, v.1 = 0 →
      pair (p.point d p.center.x) (p.DP d p.center.x v) = c * v.2.1 := by
  obtain ⟨c, hc, e⟩ := h.taut_dir hf.good
  refine ⟨_, mul_pos (inv_pos.mpr hf.valid.pos) hc, fun v hv => ?_⟩
  rw [mul_assoc, ← e v hv]
  apply (eq_inv_mul_iff_mul_eq₀ hf.valid.pos.ne').mpr
  have hd : DifferentiableAt ℝ (fun x => d.dir ⟨p.center.i, x⟩) p.center.x :=
    (h.facts.good hf.good).cd_direction.differentiableAt_one
  have eq : p.DP d p.center.x _ =
      fderiv ℝ p.cut.chart (d.dir p.center) (fderiv ℝ (fun x => d.dir ⟨p.center.i, x⟩) p.center.x v) :=
    DFunLike.congr_fun (fderiv_comp p.center.x (f := fun x => d.dir ⟨p.center.i, x⟩)
      hf.valid.cd_chart.differentiableAt_one hd) v
  rw [eq]
  exact hf.valid.contact _

lemma dir_eq (hf : p.Faces d) :
    normed (p.cut.ofChart (p.point d p.center.x)) = d.dir p.center := by
  have hd : normed (d.dir p.center) = d.dir p.center :=
    normed_eq (h.facts.good hf.good).unit
  change normed (p.cut.ofChart (p.cut.chart (d.dir p.center))) = _
  rw [hf.valid.ofChart, normed_rescale (inv_pos.mpr hf.valid.pos), hd]

def rebuild (f : Face) (x : Phase) := normed ((front f).ofChart x)

omit h [CellAPI] in
lemma d_rebuild (f : Face) : Differentiable ℝ (rebuild f) := by
  intro x
  have ne : ((front f).ofChart x).2 ≠ 0 := ((front_global f).there _).valid.ne
  exact (diff_normed ne).comp x (f := (front f).ofChart)
    (front_cd_ofChart f).contDiffAt.differentiableAt_one

def unpack (d : Book) (p : Patch) (z : ℝ × Phase) : X :=
  (d.c.decode d.P d.g d.s p.center.i z.1 (rebuild p.face z.2)).x

lemma rebuild_eq (hf : p.Faces d) :
    rebuild p.face (p.point d p.center.x) = d.dir p.center :=
  h.dir_eq hf

attribute [local irreducible] rebuild

lemma d_unpack (hf : p.Faces d) :
    DifferentiableAt ℝ (unpack d p) (p.t, p.point d p.center.x) := by
  have hd := (h.facts.good hf.good).cd_decode.differentiableAt_one
  change DifferentiableAt ℝ _ (p.t, d.dir p.center) at hd
  rw [← h.rebuild_eq hf] at hd
  let x := (p.t, p.point d p.center.x)
  exact hd.comp x (f := fun z => (z.1, rebuild p.face z.2))
    (differentiableAt_fst.prodMk ((d_rebuild p.face _).comp x (f := Prod.snd) differentiableAt_snd))

lemma immersion (hf : ∀ᶠ x in 𝓝 p.center.x, (p.move x).Faces d)
    (hc : DifferentiableAt ℝ (p.point d) p.center.x)
    (v) (hv : v.1 = 0) (e : p.DP d p.center.x v = 0) : v = 0 := by
  have eq : ∀ᶠ x in 𝓝 p.center.x, unpack d p (x.1, p.point d x) = x := hf.mono fun x hx => by
    have hd : rebuild p.face (p.point d x) = d.dir (p.addr x) := h.rebuild_eq hx
    simp only [unpack, hd]
    exact congrArg Address.x (h.facts.good hx.good).decode
  have ha : p.Faces d := by
    obtain ⟨a, b, c⟩ := hf.self_of_nhds
    exact ⟨a, b, c⟩
  have df := (h.d_unpack ha).hasFDerivAt.comp p.center.x
    (f := fun x => (x.1, p.point d x))
    ((hasFDerivAt_id _).fst.prodMk hc.hasFDerivAt)
  have de : fderiv ℝ (unpack d p) (p.t, p.point d p.center.x)
      (v.1, p.DP d p.center.x v) = v :=
    DFunLike.congr_fun (df.unique ((hasFDerivAt_id _).congr_of_eventuallyEq eq)) v
  rwa [hv, e, Prod.mk_zero_zero, map_zero, eq_comm] at de

end Book.Valid

attribute [local irreducible] Book.dir Book.label

namespace Album.Joined

variable [CompleteSpace E] [CellAPI] (h : α.Joined m e)
include h

lemma faces (hf : p.Faces (α.read e)) :
    ∀ᶠ x in 𝓝 p.center.x, (p.move x).Faces (α.read e) :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (h.charts.near hf)

lemma atlas : α.Atlas m e := by
  refine ⟨h.charts, ?_⟩
  intro p hf
  have hp : ContDiffAt ℝ m (p.point (α.read e)) p.center.x :=
    (h.charts.cd_point hf).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have hk : ContDiffAt ℝ m (p.key (α.read e)) p.center.x :=
    (h.charts.cd_key hf).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have hm : (2 : ℕ∞ω) ≤ m := by exact_mod_cast h.two
  exact ⟨hp.of_le hm, hk.of_le hm, h.scale hf, h.here.contact hf,
    h.here.immersion (h.faces hf) (hp.differentiableAt h.nz)⟩

end Album.Joined

public theorem basic [CellAPI] : Basic where
  laws h := h.joined.atlas.laws
  persists h := h.joined.charts.persists

/-! ## Rays within a leaf -/

variable {r : ℝ} {y : Y}

lemma signed_le {t : ℝ} {s : End} :
    0 ≤ signed s (r-t) ↔ signed s t ≤ signed s r := by
  cases s <;> simp [signed]

lemma before : p.Before d r ↔ signed d.s p.t ≤ signed d.s r := signed_le

lemma far (hd : d.Valid) (r : ℝ) :
    ∀ᶠ j : ℤ in d.s.towards, signed d.s r ≤ signed d.s (j * d.P) := by
  have eq (s : End) (a b) : signed s (a*b) = signed s a * b := by
    cases s <;> simp [signed]
  filter_upwards [d.s.tendsto_signed.eventually
    (eventually_ge_atTop (signed d.s r / d.P))] with j hj
  rw [eq]
  exact (div_le_iff₀ hd.pos).mp hj

lemma interval {s : End} {a b : ℝ} (h : signed s a ≤ signed s b) :
    r ∈ uIcc a b ↔ signed s a ≤ signed s r ∧ signed s r ≤ signed s b := by
  cases s
  · rw [uIcc_of_le (show a ≤ b from h)]; rfl
  · simp [signed] at h
    simp [uIcc_of_ge h, signed, and_comm]

lemma open_interval {s : End} {a b : ℝ} (h : signed s a ≤ signed s b) :
    r ∈ uIoo a b ↔ signed s a < signed s r ∧ signed s r < signed s b := by
  cases s
  · rw [uIoo_of_le (show a ≤ b from h)]; rfl
  · simp [signed] at h
    simp [uIoo_of_ge h, signed, and_comm]

namespace Book

abbrev Stays (d : Book) (a : Address) := a.Stays d.c d.P d.g d.s

lemma Pinned.lives [TailAPI] (hd : d.Pinned) (ha : d.Stays a)
    (hr : signed d.s a.x.1 ≤ signed d.s r) :
    Lives d.g a.x.1 (d.dir a) r := by
  obtain ⟨j, hj, hjr⟩ := ((d.s.eventually_later a.i).and (far hd.valid r)).exists
  rw [Book.dir]
  exact ((hd.tail.stays ha).remains j hj).1.sub ((interval (hr.trans hjr)).mpr ⟨hr, hjr⟩)

/-- Same ray as the one at this slot address, not necessarily normalized. -/
structure Tags (d : Book) (a : Address) (z : Bichar.Phase) : Prop where
  good : d.Good a
  eq : normed z = d.dir a

lemma Tags.time [CellAPI] {z} (h : d.Tags a z) (hd : d.Valid)
    (hl : Lives d.g a.x.1 z r) :
    d.Tags (a.atTime r) (ray d.g a.x.1 z r) := by
  have h' := lives_normed.mpr hl
  have he := h.eq
  rw [he, dir] at h'
  obtain ⟨ha, e⟩ := (hd.facts.good h.good).time h'
  refine ⟨ha, ?_⟩
  rw [dir] at he ⊢
  rw [e, ← he, pRay_normed]
  rfl

end Book

namespace Patch

variable (p d)

/-- Leaf coordinates → full terminal coordinates. -/
def slice (u : U) : Y := (p.t, p.label d, u)

def atSeed (y : Y) := p.addr (p.lift d y)

/-- Terminal ray with cut-normalized frequency. -/
def finalRay (y : Y) := p.cut.ofChart (p.point d (p.lift d y))

/-- Orbit with variable terminal time. -/
def path (r : ℝ) (y : Y) := Bichar.ray d.g y.1 (p.finalRay d y) r

lemma cd_slice {k : ℕ∞ω} : ContDiff ℝ k (p.slice d) :=
  contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)

/-- Calculus at the reference ray. -/
structure Rig (m : ℕ) : Prop where
  home : p.Home d
  pinned : d.Pinned
  nz : (m : ℕ∞ω) ≠ 0
  faces : ∀ᶠ x in 𝓝 p.center.x, (p.move x).Faces d
  lined : p.Lined d p.center.x
  opens : p.Opens d m

/-- Calculus at nearby coordinates. -/
structure Spot (y : Y) : Prop where
  valid : d.Valid
  face : (p.move (p.lift d y)).Faces d
  lined : p.Lined d (p.lift d y)
  coords : p.coords d (p.lift d y) = y

variable {p d}
namespace Spot

variable (h : p.Spot d y)
include h

lemma time : (p.atSeed d y).x.1 = y.1 := congrArg Prod.fst h.coords

omit h in
lemma tag_here [CellAPI] (ha : p.Faces d) (hd : d.Valid) :
    d.Tags p.center (p.cut.ofChart (p.point d p.center.x)) :=
  ⟨ha.good, hd.dir_eq ha⟩

lemma tags [CellAPI] : d.Tags (p.atSeed d y) (p.finalRay d y) :=
  tag_here h.face h.valid

lemma key : p.key d (p.lift d y) = y.2.1 :=
  congrArg (fun z : Y => z.2.1) h.coords

lemma stays (hy : p.central = true → y.2.1 = 0) : d.Stays (p.atSeed d y) := by
  refine ⟨h.face.good, ?_⟩
  cases c : p.central
  · exact (h.face.peeled c).sign.le
  · have k := h.key
    simp only [Patch.key, c, ite_true, hy c] at k
    change 0 ≤ signed d.s (p.lift d y).2.1
    rw [k, signed_zero]

lemma tags_path [CellAPI] (hl : Lives d.g y.1 (p.finalRay d y) r) :
    d.Tags ((p.atSeed d y).atTime r) (p.path d r y) := by
  unfold path
  rw [← h.time] at hl ⊢
  exact h.tags.time h.valid hl

end Spot

namespace Rig

variable (h : p.Rig d m)
include h

lemma spots : ∀ᶠ y in 𝓝 (p.seed d), p.Spot d y := by
  filter_upwards [h.lined.tends.eventually h.faces, h.lined.inverse_eventually, h.lined.coords_lift]
    with y hf hl he using ⟨h.pinned.valid, hf, hl, he⟩

lemma root : p.Spot d (p.seed d) := h.spots.self_of_nhds

lemma atSeed_seed : p.atSeed d (p.seed d) = p.center := by
  rw [atSeed, h.lined.here]; rfl

lemma stays : d.Stays p.center := by
  have ha := h.root.stays h.home.label_zero
  rwa [h.atSeed_seed] at ha

lemma cd_finish : ContDiffAt ℝ m (p.finalRay d) (p.seed d) := by
  have hc := h.opens.cd_point
  nth_rw 1 [← h.lined.here] at hc
  exact (front_cd_ofChart p.face).contDiffAt.comp (p.seed d)
    (hc.comp _ (f := p.lift d) h.opens.cd_lift)

lemma cd_terminus : ContDiffAt ℝ m (p.terminus d) (p.root d) :=
  h.cd_finish.comp _ (f := p.slice d) (p.cd_slice d).contDiffAt

lemma origin [CellAPI] : normed (p.finalRay d (p.seed d)) = d.dir p.center := by
  have he := h.root.tags.eq
  rwa [h.atSeed_seed] at he

lemma lives [CellAPI] [TailAPI] (hr : p.Before d r) :
    Lives d.g p.t (p.finalRay d (p.seed d)) r := by
  rw [← lives_normed, h.origin]
  exact h.pinned.lives h.stays (before.mp hr)

lemma contact (u) :
    taut (p.terminus d (p.root d)) (fderiv ℝ (p.terminus d) (p.root d) u) = 0 := by
  have hp := h.opens.cd_point
  nth_rw 1 [← h.lined.here] at hp
  have dq := ((front_cd_ofChart p.face).contDiffAt.differentiableAt_one).hasFDerivAt.comp
    (p.seed d) (f := (p.point d) ∘ p.lift d)
      ((hp.differentiableAt h.nz).hasFDerivAt.comp (p.seed d) (f := p.lift d)
        (h.opens.cd_lift.differentiableAt h.nz).hasFDerivAt)
  have e := Lined.du_of dq u
  change fderiv ℝ (p.terminus d) (p.root d) u =
    fderiv ℝ p.cut.ofChart (p.point d (p.lift d (p.seed d)))
      (fderiv ℝ (p.point d) (p.lift d (p.seed d)) (p.tip d p.center.x u)) at e
  rw [e]
  change taut (p.cut.ofChart (p.point d (p.lift d (p.seed d)))) _ = _
  rw [h.lined.here, ((front_global p.face).there _).contact]
  exact h.lined.frame.annihilates (h.lined.vertical u)

variable [CellAPI] [TailAPI]

lemma eventually_lives (hr : p.Before d r) :
    ∀ᶠ y in 𝓝 (p.seed d), Lives d.g y.1 (p.finalRay d y) r :=
  (continuousAt_fst.prodMk (h.cd_finish.continuousAt.prodMk continuousAt_const)).eventually
    (h.lives hr).eventually

lemma lives_orbit (hr : p.Before d r) :
    Lives d.g p.t (p.terminus d (p.root d)) r := h.lives hr

lemma contact_orbit (hr : p.Before d r) (u : U) :
    taut (p.orbit d r (p.root d)) (fderiv ℝ (p.orbit d r) (p.root d) u) = 0 := by
  have l := h.lives_orbit hr
  have e : fderiv ℝ (p.orbit d r) (p.root d) u =
      phaseD (Bichar.ray d.g) p.t (p.terminus d (p.root d)) r
        (fderiv ℝ (p.terminus d) (p.root d) u) :=
    DFunLike.congr_fun ((phaseD_deriv l.cd1).comp _ (f := p.terminus d)
      (h.cd_terminus.differentiableAt h.nz).hasFDerivAt).fderiv u
  rw [e, orbit, l.taut_ray, h.contact]

omit h [TailAPI] in
lemma sliced {a : Address} (hd : d.Valid) (ha : d.Good a) :
    DifferentiableAt ℝ (fun w => (d.dir ⟨a.i, a.x.1, w⟩).1) a.x.2 := by
  have hc : DifferentiableAt ℝ (fun x => d.dir ⟨a.i, x⟩) a.x := by
    unfold Book.dir
    exact (hd.facts.good ha).cd_direction.differentiableAt_one
  exact hc.fst.comp a.x.2 (f := Prod.mk a.x.1) (differentiableAt_const _ |>.prodMk differentiableAt_id)

lemma immersive (hr : p.Before d r) (hg : d.Regular (p.also r))
    (hc : DifferentiableAt ℝ (p.orbit d r) (p.root d)) :
    Function.Injective fun u => (fderiv ℝ (p.orbit d r) (p.root d) u).1 := by
  let f (w : Wing) := (d.dir ⟨p.center.i, r, w⟩).1
  have hf : DifferentiableAt ℝ f p.center.x.2 := by
    have ha := (h.root.tags_path (h.lives hr)).good
    rw [h.atSeed_seed] at ha
    exact sliced h.pinned.valid ha
  rw [← h.lined.here] at hf
  have dg := hf.hasFDerivAt.comp (p.seed d) (f := fun y => (p.lift d y).2)
    (h.opens.cd_lift.differentiableAt h.nz).hasFDerivAt.snd
  have e : (fun y => (p.path d r y).1) =ᶠ[𝓝 (p.seed d)] f ∘ (fun y => (p.lift d y).2) := by
    filter_upwards [h.spots, h.eventually_lives hr] with y hy hl
    rw [← normed_fst]
    exact congrArg Prod.fst (hy.tags_path hl).eq
  have rel (u : U) : (fderiv ℝ (p.orbit d r) (p.root d) u).1 =
      fderiv ℝ f p.center.x.2 (p.tip d p.center.x u).2 := by
    have ed : fderiv ℝ (fun z => (p.orbit d r z).1) (p.root d) u =
        fderiv ℝ f (p.lift d (p.seed d)).2 (p.tip d p.center.x u).2 :=
      Lined.du_of (dg.congr_of_eventuallyEq e) u
    rw [h.lined.here, hc.hasFDerivAt.fst.fderiv] at ed
    exact ed
  intro u v he
  have he' : p.tip d p.center.x u = p.tip d p.center.x v :=
    Prod.ext ((h.lined.vertical u).1.trans (h.lined.vertical v).1.symm)
      (hg.injective ((rel u).symm.trans (he.trans (rel v))))
  rw [← h.lined.uv u, he', h.lined.uv]

end Rig
end Patch

namespace Album.Joined

variable [CompleteSpace E] (h : α.Joined m e)
include h

lemma cd_sail {r₁ r₂} {z : Bichar.Phase} (hl : Lives (α.read e).g r₁ z r₂) :
    ContDiffAt ℝ m (fun x => (α.read x.1).sail r₁ r₂ x.2) (e, z) :=
  (h.cd_ray hl).comp (e, z) (f := fun x => (x.1, r₁, x.2, r₂))
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_const)))

variable [CellAPI]

lemma rig (hp : p.Home (α.read e)) (hpin : (α.read e).Pinned) :
    p.Rig (α.read e) m :=
  ⟨hp, hpin, h.nz, h.faces hp.toFaces, h.atlas.lined hp.toFits, h.atlas.opens hp.toFits⟩

lemma along [TailAPI] (rig : p.Rig (α.read e) m) :
    p.Along (α.read e) m := by
  have cd {r} (hr : p.Before (α.read e) r) :
      ContDiffAt ℝ m (p.orbit (α.read e) r) (p.root (α.read e)) :=
    (h.cd_sail (rig.lives_orbit hr)).comp (p.root (α.read e))
      (f := fun u => (e, p.terminus (α.read e) u))
      (contDiffAt_const.prodMk rig.cd_terminus)
  exact ⟨rig.origin, rig.lives_orbit, cd, rig.contact_orbit,
    fun hr hg => rig.immersive hr hg ((cd hr).differentiableAt h.nz)⟩

end Album.Joined

/-! ## Entry

To compare potentials, first lift nearby reference rays through one deep
seam, chosen uniformly before perturbing. We say that a ray *enters* if,
assuming it can be continued to the observation time, the potential
records it there (for the specified label).

The intrinsic transfer gives a nearby new address at the deep seam.
It has **the same label**, by privacy (for the central ray: detected as
staying and not peeled). If we have life from this seam to the terminal
time, the address updated to terminal time names the actual endpoint on
the correct potential branch, by local inversion. Thus entry propagates
along a ray, and transfers along any prior stretch of exact agreement.
-/

namespace Entry

/-- Vertical error measured by the potential. -/
def error (p : Patch) (d : Book) (y : Y) (z : Bichar.Phase) :=
  p.mode.height (p.cut.chart z) - p.G d (y.1, y.2.1, p.mode.uv (p.cut.chart z))

def Enters (p : Patch) (d : Book) (y : Y) (r : ℝ) (z : Bichar.Phase) : Prop :=
  Lives d.g r z y.1 → error p d y (ray d.g r z y.1) = 0

variable {s : ℝ} {z : Bichar.Phase}

lemma Enters.move (h : Enters p d y r z) (hl : Lives d.g r z s) :
    Enters p d y s (ray d.g r z s) := by
  intro h'
  rw [hl.comp (hl.trans h')]
  exact h (hl.trans h')

lemma norm_chart : p.cut.chart (normed z) = p.cut.chart z := by
  obtain ⟨_, hr, e⟩ := exists_rescale z
  rw [e, Cut.chart_rescale _ hr.ne']

lemma of_addr [CellAPI] {w : Wing} (hd : d.Valid) (ht : d.Tags (p.addr (r, w)) z)
    (hk : p.key d (y.1, w) = y.2.1)
    (hi : p.lift d (p.coords d (y.1, w)) = (y.1, w)) :
    Enters p d y r z := by
  intro hl
  have he : p.cut.chart (ray d.g r z y.1) = p.point d (y.1, w) :=
    norm_chart.symm.trans (congrArg p.cut.chart (ht.time hd hl).eq)
  unfold error
  rw [he, ← hk]
  change _ - p.G d (p.coords d (y.1, w)) = _
  rw [Patch.G, hi, sub_self]

/-- Fixed leaf-coordinate label on central ray. -/
def Central (p : Patch) (y : Y) : Prop := p.central = true → y.2.1 = 0

lemma zero_iff (ha : d.Stays a) : ¬d.Peeled a ↔ a.x.2.1 = 0 := by
  constructor
  · intro h
    have he := ha.sign.eq_or_lt.resolve_right (fun hh => h ⟨ha.good, hh⟩)
    apply abs_eq_zero.mp
    rw [← abs_signed d.s, ← he, abs_zero]
  · exact fun e hp => hp.sign.ne (by rw [e, signed_zero])

def same (d d' : Book) : Set (V 4) := {z | d.g =ᶠ[𝓝 z] d'.g}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Use the new address found at a deep seam. -/
lemma transfer [CellAPI] {v : E} {w : Wing}
    (h : p.Spot (α.read e) y)
    (hl : Lives (α.read e).g y.1 (p.finalRay (α.read e) y) r)
    (hy : Central p y)
    (hp : (α.c e).Privacy α.P (α.g e) (α.c v) (α.g v))
    (hh : ((p.atSeed (α.read e) y).atTime r).half (α.c e) α.P (α.g e) α.s
      (same (α.read e) (α.read v)))
    (hv : (α.read v).Valid)
    (hw : (α.read v).Stays (p.addr (r, w)))
    (hg : (α.read v).Peeled (p.addr (r, w)) ↔ (α.read e).Peeled (p.atSeed (α.read e) y))
    (he : (α.read v).dir (p.addr (r, w)) = (α.read e).dir ((p.atSeed (α.read e) y).atTime r))
    (hi : p.lift (α.read v) (p.coords (α.read v) (y.1, w)) = (y.1, w)) :
    Enters p (α.read v) y r (p.path (α.read e) r y) := by
  have ht := h.tags_path hl
  refine of_addr hv ⟨hw.good, ht.eq.trans he.symm⟩ ?_ hi
  rw [← h.key]
  cases c : p.central with
  | false =>
    have ha : (α.read e).Peeled (p.atSeed (α.read e) y) := h.face.peeled c
    rw [Book.dir, Book.dir] at he
    have ev := (hp.agreement ⟨⟨ht.good, ha.sign⟩, hg.mpr ha, rfl, he.symm⟩ hh).value
    rw [add_zero] at ev
    simp only [Patch.key, c, Bool.false_eq_true, ite_false, Book.label]
    exact congrArg (· / α.P) ev
  | true =>
    have h₀ : (p.atSeed (α.read e) y).x.2.1 = 0 := by
      have eq := h.key
      simp only [Patch.key, c, ite_true, hy c] at eq
      exact eq
    have h₁ := (zero_iff hw).mp (hg.not.mpr ((zero_iff (h.stays hy)).mpr h₀))
    simp only [Patch.key, c, ite_true]
    exact h₁.trans h₀.symm

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma privacy [TransferAPI] {v : E} {U : Set (V 4)}
    (h : (α.read e).Pinned) (hp : (α.read e).Protection U)
    (ha : (α.read e).Hushed (α.read v) U)
    (hw : (α.c v).win = (α.c e).win) (hf : (α.c v).face = (α.c e).face) :
    (α.c e).Privacy α.P (α.g e) (α.c v) (α.g v) :=
  h.privacy ha.pinned ha.same.symm (congrArg Hb.Window.z hw.symm) hf.symm
    (Through.mono hp (fun _ hz => Eventually.mono (show ∀ᶠ _ in _, _ from mem_interior_iff_mem_nhds.mp hz)
      (fun _ hz => (ha.agree hz).symm)))

variable {U₀ : Set (V 4)}

lemma start [CompleteSpace E] [CellAPI] [TailAPI] [TransferAPI]
    (h : α.Joined m e) (g : p.Rig (α.read e) m)
    (hp : (α.read e).Protection U₀) (ha : p.Before (α.read e) s) :
    ∃ r, signed α.s s ≤ signed α.s r ∧
      ∀ᶠ v in 𝓝 e, (α.read e).Hushed (α.read v) U₀ →
        ∀ᶠ y in 𝓝 (p.seed (α.read e)), Central p y →
          Enters p (α.read v) y r (p.path (α.read e) r y) := by
  obtain ⟨j, far, hj⟩ := ((far h.here s).and (g.pinned.tiny g.stays hp)).exists
  let r := (j:ℝ)*α.P
  refine ⟨r, far, ?_⟩
  have hr : p.Before (α.read e) r := before.mpr ((before.mp ha).trans far)
  let d := α.read e
  let l := 𝓝[{q : E × Y | d.Hushed (α.read q.1) U₀ ∧ Central p q.2}] (e, p.seed d)
  suffices H : ∀ᶠ q in l, Enters p (α.read q.1) q.2 r (p.path d r q.2) by
    have H' := eventually_inf_principal.mp H
    rw [nhds_prod_eq] at H'
    exact (eventually_curry_iff.mp (H'.filter_mono curry_le_prod)).mono
      fun v hv hh => hv.mono fun y hy hc => hy ⟨hh, hc⟩
  have h₀ : ∀ᶠ q in l, d.Hushed (α.read q.1) U₀ ∧ Central p q.2 :=
    self_mem_nhdsWithin
  have tid : Tendsto id l (𝓝 (e, p.seed d)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have tv : Tendsto Prod.fst l (𝓝 e) := tid.fst_nhds
  have ty : Tendsto Prod.snd l (𝓝 (p.seed d)) := tid.snd_nhds
  have ta : Tendsto (fun q => p.atSeed d q.2) l (𝓝 p.center) :=
    Address.tendsto_iff.mpr ⟨.of_forall fun _ => rfl, g.lined.tends.comp ty⟩
  have good := ty.eventually g.spots
  have tc := ((h.cells.box₀).of_le (one_le_two.trans h.two)).reindex tv
  obtain ⟨tb, hb⟩ := hj (l := l) (G := fun q => α.g q.1) ((h₀.and good).mono fun _ hz =>
    ⟨hz.1.1.pinned, hz.1.1.same, hz.1.1.agree, hz.2.stays hz.1.2⟩) tc ta
  have tw := (Address.tendsto_iff.mp tb).2.snd_nhds
  have inv := (tv.prodMk_nhds (ty.fst_nhds.prodMk_nhds tw)).eventually
    (h.charts.persists g.home.toFits).lift_coords
  filter_upwards [h₀, good, hb, inv, tv.eventually h.cells.fixed, ty.eventually (g.eventually_lives hr)]
    with q hh hq hb hi hf hl
  exact transfer hq hl hh.2 (privacy g.pinned hp hh.1 hf.1 hf.2) hb.2.1 hh.1.pinned.valid
    hb.2.2.1 hb.2.2.2.1 (by rw [Book.dir, Book.dir]; exact hb.2.2.2.2) hi

variable [CellAPI] [TailAPI]

omit [TailAPI] in
lemma event (h : p.Rig d m) (t : ℝ) :
    tx t (p.path d t (p.seed d)).1 = p.event d t := by
  unfold Patch.event
  rw [← h.origin]
  change _ = tx t (pRay _ _ _ _).1
  rw [pRay_normed]
  rfl

lemma travel (h : p.Rig d m) {d' : Book} {b : Y → ℝ}
    (hr : p.Before d r) (hs : p.Before d s)
    (hb : Tendsto b (𝓝 (p.seed d)) (𝓝 s))
    (agree : ∀ t ∈ uIcc r s, d'.g =ᶠ[𝓝 (p.event d t)] d.g) :
    ∀ᶠ y in 𝓝 (p.seed d),
      Lives d'.g r (p.path d r y) (b y) ∧
      ray d'.g r (p.path d r y) (b y) = p.path d (b y) y := by
  have lr := h.lives hr
  have ls := h.lives hs
  have lt := lr.changeStart ls
  have tr : Through d.g (same d' d) r (p.path d r (p.seed d)) s := by
    refine ⟨lt, fun t ht => ?_⟩
    have le := lr.trans (lt.sub ht)
    have he : ray d.g r (p.path d r (p.seed d)) t = p.path d t (p.seed d) := lr.comp le
    rw [he, event h]
    exact agree t ht
  have ho : IsOpen (same d' d) :=
    isOpen_iff_mem_nhds.mpr fun _ hz => EventuallyEq.eventuallyEq_nhds hz
  have tp : ContinuousAt (p.path d r) (p.seed d) :=
    lr.cd1.continuousAt.comp (x := p.seed d) (f := fun y : Y => (y.1, p.finalRay d y, r))
      (continuousAt_fst.prodMk (h.cd_finish.continuousAt.prodMk continuousAt_const))
  filter_upwards [(tendsto_const_nhds.prodMk_nhds (tp.tendsto.prodMk_nhds hb)).eventually
    (tr.eventually ho), h.eventually_lives hr] with y hy hl
  obtain ⟨tr', e⟩ := hy.congr (g' := d'.g) (fun _ => id)
  exact ⟨tr'.lives, e.trans (hl.comp (hl.trans hy.lives))⟩

omit [CellAPI] [TailAPI] in
lemma error_final {d' : Book} (h : p.Spot d y) :
    error p d' y (p.finalRay d y) = p.G d y - p.G d' y := by
  have hq := (front_global p.face).there (p.point d (p.lift d y)).1
  have hu := congrArg (fun z : Y => z.2.2) h.coords
  change p.mode.uv (p.point d (p.lift d y)) = _ at hu
  have hc : p.cut.chart (p.finalRay d y) = _ := hq.chart
  rw [error, hc, hu]
  rfl

omit [CellAPI] [TailAPI] in
lemma path_self : p.path d y.1 y = p.finalRay d y := ray_self ..

lemma quiet [CompleteSpace E] [TransferAPI]
    (h : α.Joined m e) (g : p.Rig (α.read e) m) (hp : (α.read e).Protection U₀) :
    ∀ᶠ v in 𝓝 e, (α.read e).Hushed (α.read v) U₀ →
      p.Quiet (α.read e) (α.read v) → p.Silent (α.read e) (α.read v) := by
  obtain ⟨r, hr, H⟩ := start h g hp (p.before_refl _)
  filter_upwards [H] with v hv
  intro ha hq
  have eq := travel g (before.mpr hr) (p.before_refl _)
    continuousAt_fst.tendsto (d' := α.read v) (fun t ht =>
      hq t (before.mpr ((interval hr).mp (uIcc_comm r p.t ▸ ht)).1))
  filter_upwards [hv ha, eq, g.spots] with y he hl hs
  intro hc
  have e := he hc hl.1
  rw [hl.2, path_self, error_final hs] at e
  exact (sub_eq_zero.mp e).symm

end Entry

public theorem activity [CellAPI] [TailAPI] [TransferAPI] : Activity where
  along h hp hpin := h.joined.along (h.joined.rig hp hpin)
  quiet h hp hpin := Entry.quiet h.joined (h.joined.rig hp hpin)
  crosses h _ := h.joined.atlas.crosses

/-! ## Slab response

Consider the error of a ray after flight from slab exit to
observation. With just reference data, its derivative at exit data in
the leaf is exactly the tautological form. With perturbed data, the
difference of two such errors (one zero by entry) gives the potential
change. Divide that difference by the change in exit data.
-/

namespace Entry
open SmoothBranching.Extensions

variable {b q : ℝ} {u : U}
open Patch

/-- Height error in the cut with a fixed observation time and label. -/
def defect (p : Patch) (d d' : Book) (x : Phase) :=
  p.mode.height x - p.page d d' (p.mode.uv x)

def chart (p : Patch) (d : Book) (u : U) :=
  p.point d (p.lift d (p.slice d u))

def terminal (p : Patch) (d d' : Book) (z : Bichar.Phase) :=
  defect p d d' (p.cut.chart z)

def exit (p : Patch) (d d' : Book) (b : ℝ) (z : Bichar.Phase) :=
  terminal p d d' (d'.sail b p.t z)

lemma there (p : Patch) (d : Book) (u : U) : p.cut.There (chart p d u).1 :=
  (front_global p.face).there _

lemma term_chart (p : Patch) (d : Book) (u : U) :
    p.cut.chart (p.terminus d u) = chart p d u :=
  (there p d u).chart

lemma uv (h : p.Spot d (p.slice d u)) :
    p.mode.uv (chart p d u) = u :=
  congrArg (fun z : Y => z.2.2) h.coords

lemma d_defect (h : p.Spot d (p.slice d u))
    (hc : DifferentiableAt ℝ (p.leaf d) u) (v) :
    DifferentiableAt ℝ (defect p d d) (chart p d u) ∧
    fderiv ℝ (defect p d d) (chart p d u) v = pair (chart p d u) v := by
  have eq (w : U) := h.lined.gradient w
  simp only [h.coords] at eq
  change ∀ w, fderiv ℝ (p.leaf d) u w =
    (p.mode.normal (chart p d u)).1 * w.1 + (p.mode.normal (chart p d u)).2 * w.2 at eq
  rw [← uv h] at hc
  have he := (p.mode.cd_height.contDiffAt.differentiableAt_one.hasFDerivAt).sub
    (hc.hasFDerivAt.comp _ (f := p.mode.uv) p.mode.cd_uv.contDiffAt.differentiableAt_one.hasFDerivAt)
  refine ⟨he.differentiableAt, (DFunLike.congr_fun he.fderiv v).trans ?_⟩
  rw [sub_apply, ContinuousLinearMap.comp_apply, Mode.d_uv,
    Mode.d_height, uv h, eq, add_sub_cancel_right]

lemma d_terminal (h : p.Spot d (p.slice d u))
    (hc : DifferentiableAt ℝ (p.leaf d) u) (v) :
    DifferentiableAt ℝ (terminal p d d) (p.terminus d u) ∧
    fderiv ℝ (terminal p d d) (p.terminus d u) v = taut (p.terminus d u) v := by
  have hd := d_defect h hc
  rw [← term_chart] at hd
  have hv : p.cut.Valid (p.terminus d u) := (there p d u).valid
  have hw : p.cut.omega (p.terminus d u) = 1 := (there p d u).omega
  have de := (hd 0).1.hasFDerivAt.comp _ (f := p.cut.chart)
    hv.cd_chart.differentiableAt_one.hasFDerivAt
  refine ⟨de.differentiableAt, (DFunLike.congr_fun de.fderiv v).trans ?_⟩
  rw [ContinuousLinearMap.comp_apply, (hd _).2, ← hv.contact v, hw, one_mul]

lemma d_exit (h : p.Spot d (p.slice d u))
    (hc : DifferentiableAt ℝ (p.leaf d) u)
    (hl : Lives d.g p.t (p.terminus d u) b) (v) :
    fderiv ℝ (exit p d d b) (p.orbit d b u) v = taut (p.orbit d b u) v := by
  have eq : d.sail b p.t (p.orbit d b u) = _ := hl.back
  have hd := d_terminal h hc
  rw [← eq] at hd
  have de := (hd 0).1.hasFDerivAt.comp _ (f := d.sail b p.t) (phaseD_deriv hl.rev.cd1)
  refine (DFunLike.congr_fun de.fderiv v).trans ?_
  rw [ContinuousLinearMap.comp_apply, (hd _).2]
  exact hl.rev.taut_ray v

/-- Division of the change in a function of parameters and state.
Second state equals first at the base parameter (germ in U). -/
lemma divide {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hm : 1 ≤ m) {f : E → Z → ℝ} {z : U → Z} {w : E → U → Z}
    (hf : ContDiffAt ℝ m (Function.uncurry f) (e, z u))
    (hz : ContDiffAt ℝ m z u) (hw : ContDiffAt ℝ m (Function.uncurry w) (e, u))
    (he : w e =ᶠ[𝓝 u] z) :
    ∃ L : E → U → Z →L[ℝ] ℝ,
      ContDiffAt ℝ (m-1 : ℕ) (Function.uncurry L) (e, u) ∧
      (∀ᶠ v in 𝓝 u, L e v = fderiv ℝ (f e) (z v)) ∧
      ∀ᶠ a in 𝓝 e, ∀ᶠ v in 𝓝 u, L a v (w a v - z v) = f a (w a v) - f a (z v) := by
  let F := Function.uncurry f
  let L := ContinuousLinearMap.inr ℝ E Z
  let S (a v) := segDeriv F (a, z v) (a, w a v)
  have cx := contDiffAt_fst.prodMk (hz.comp (e, u) contDiffAt_snd)
  have cy := contDiffAt_fst.prodMk hw
  have c₁ := hf.of_le (show 1 ≤ (m:ℕ∞ω) by exact_mod_cast hm)
  refine ⟨fun a v => (S a v).comp L, ?_, ?_, ?_⟩
  · have le : ((m-1 : ℕ) : ℕ∞ω) ≤ m := by exact_mod_cast Nat.sub_le _ _
    have le' : ((m-1 : ℕ) : ℕ∞ω) + 1 ≤ m := by
      exact_mod_cast (show m-1+1 ≤ m by omega)
    have H : TendsCOn m (pure ()) (fun _ => F) F (segment ℝ (e, z u) (e, w e u)) := by
      rw [he.self_of_nhds, segment_same]
      rintro _ rfl
      exact hf.tendsCAt
    exact ((cx.of_le le).tendsCAt.segDeriv (cy.of_le le).tendsCAt H le' (by simp)).contDiffAt.clm_comp
      contDiffAt_const
  · filter_upwards [he, (tendsto_const_nhds.prodMk_nhds hz.continuousAt).eventually
      (c₁.eventually (by decide))] with v hv cv
    unfold S
    rw [hv, segDeriv_self]
    exact (cv.differentiableAt_one.hasFDerivAt.comp (z v) (f := Prod.mk e)
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv.symm
  · obtain ⟨r, hr, b⟩ := Metric.eventually_nhds_iff_ball.mp (c₁.eventually (by decide))
    have tx := cx.continuousAt
    have ty : Tendsto (fun x => (x.1, w x.1 x.2)) (𝓝 (e, u)) (𝓝 (e, z u)) := by
      rw [← he.self_of_nhds]; exact cy.continuousAt
    have h := (tx.eventually (Metric.ball_mem_nhds _ hr)).and (ty.eventually (Metric.ball_mem_nhds _ hr))
    rw [nhds_prod_eq] at h
    filter_upwards [h.curry] with a ha
    filter_upwards [ha] with v hv
    rw [ContinuousLinearMap.comp_apply, show L (w a v - z v) = (a, w a v) - (a, z v) from
      Prod.ext (sub_self _).symm rfl]
    exact segDeriv_apply_sub fun x hx => b x ((convex_ball _ _).segment_subset hv.1 hv.2 hx)

variable [CellAPI] [TailAPI] [CompleteSpace E]
variable (h : α.Joined m e) (g : p.Rig (α.read e) m)
include h g

lemma cd_exit (hb : p.Before (α.read e) b) :
    ContDiffAt ℝ m (fun x => exit p (α.read e) (α.read x.1) b x.2)
      (e, p.orbit (α.read e) b (p.root (α.read e))) := by
  let d := α.read e
  let u := p.root d
  let x := (e, p.orbit d b u)
  let z (x : E × Bichar.Phase) := (α.read x.1).sail b p.t x.2
  let y (x : E × Bichar.Phase) := p.cut.chart (z x)
  have l := g.lives_orbit hb
  have ez : z x = p.terminus d u := l.back
  have hv : p.cut.Valid (z x) := ez.symm ▸ (there p d u).valid
  have cy : ContDiffAt ℝ m y x := (front_cd_chart hv).comp x (f := z) (h.cd_sail l.rev)
  have eu : p.mode.uv (y x) = u := by
    unfold y; rw [ez, term_chart]
    exact uv g.root
  have cs := contDiffAt_fst.prodMk ((p.cd_slice d).contDiffAt.comp x
    (p.mode.cd_uv.contDiffAt.comp x cy))
  have cG : ContDiffAt ℝ m (fun z => p.G (α.read z.1) z.2)
      (x.1, p.slice d (p.mode.uv (y x))) := by
    rw [eu]
    exact (h.charts.persists g.home.toFits).cd_G
  exact (p.mode.cd_height.contDiffAt.comp x cy).sub
    (cG.comp x (f := fun v => (v.1, p.slice d (p.mode.uv (y v)))) cs)

variable [TransferAPI] {U₀ : Set (V 4)}

lemma factor (hp : (α.read e).Protection U₀) (hs : p.Slab (α.read e) q b) :
    ∃ L, p.Factor α m e U₀ q b L := by
  let d := α.read e
  have tb := before.mp hs.before
  have bq := signed_le.mp hs.order
  have hq : p.Before d q := before.mpr (tb.trans bq)
  let u := p.root d
  let z := p.orbit d b
  let w (a v) := (α.read a).sail q b (p.orbit d q v)
  let f (a) := exit p d (α.read a) b
  have A := h.along g
  have l₁ := A.sails hq hs.before
  have l₂ := A.sails hq (p.before_refl _)
  have c := contDiffAt_fst.prodMk ((A.cd hq).comp (e, u) contDiffAt_snd)
  have cw : ContDiffAt ℝ m (Function.uncurry w) (e, u) :=
    (h.cd_sail l₁).comp (e, u) (f := fun x => (x.1, p.orbit d q x.2)) c
  obtain ⟨L, cd, base, eq⟩ := divide (one_le_two.trans h.two) (f := f) (z := z)
    (cd_exit h g hs.before) (A.cd hs.before) cw (A.move hq hs.before)
  have t : Tendsto (p.slice d) (𝓝 u) (𝓝 (p.seed d)) :=
    (p.cd_slice (k := 1) d).continuous.continuousAt
  refine ⟨L, cd, ?_, ?_⟩
  · filter_upwards [base, t.eventually g.spots, g.opens.cd_leaf.eventually (by simp),
      A.eventually_lives hs.before] with v e₁ h₁ h₂ h₃ k
    rw [e₁]
    exact d_exit h₁ (h₂.differentiableAt h.nz) h₃ k
  have life {k} (hl : Lives d.g q (p.orbit d q u) k) :
      ∀ᶠ a in 𝓝 e, ∀ᶠ v in 𝓝 u, Lives (α.read a).g q (p.orbit d q v) k := by
    have tt : Tendsto (fun j : E × U => (j.1, q, p.orbit d q j.2, k))
        (𝓝 (e, u)) (𝓝 (e, q, p.orbit d q u, k)) :=
      continuousAt_fst.prodMk (continuousAt_const.prodMk
        (c.snd.continuousAt.prodMk continuousAt_const))
    rw [nhds_prod_eq] at tt
    exact (tt.eventually (h.eventually_lives hl)).curry
  obtain ⟨r, qr, H⟩ := start h g hp hq
  have hr := before.mpr ((before.mp hq).trans qr)
  filter_upwards [eq, H, life l₁, life l₂] with a he ha hb ht
  intro _ _ hh ac
  have pre := travel g hr hq tendsto_const_nhds (d' := α.read a) (fun j hj => by
    have qj := ((interval qr).mp (uIcc_comm r q ▸ hj)).1
    exact ac j (before.mpr ((before.mp hq).trans qj)) fun hm =>
      not_lt_of_ge qj ((open_interval bq).mp (uIoo_comm q b ▸ hm)).2)
  have post := travel g hs.before (p.before_refl _) continuousAt_fst.tendsto
    (d' := α.read a) (fun j hj => by
      have tj := (interval tb).mp (uIcc_comm b p.t ▸ hj)
      exact ac j (before.mpr tj.1) fun hm =>
        not_lt_of_ge tj.2 ((open_interval bq).mp (uIoo_comm q b ▸ hm)).1)
  filter_upwards [he, hb, ht, t.eventually (ha hh), t.eventually pre, t.eventually post,
    t.eventually g.spots] with v hv lb lt hi pre post hspot
  have inq := (hi g.home.label_zero).move pre.1
  rw [pre.2] at inq
  have ew : f a (w a v) = 0 := (inq.move lb) (lb.changeStart lt)
  have ez : f a (z v) = p.leaf d v - p.page d (α.read a) v := by
    have e := post.2.trans path_self
    exact (congrArg (error p (α.read a) (p.slice d v)) e).trans (error_final hspot)
  rw [ew, ez, zero_sub, neg_sub] at hv
  exact hv.symm

end Entry

public theorem response [CellAPI] [TailAPI] [TransferAPI] : Response where
  factor h hp hpin := Entry.factor h.joined (h.joined.rig hp hpin)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Generic.Leaf.basic SmoothBranching.Generic.Leaf.activity SmoothBranching.Generic.Leaf.response

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Leaf
