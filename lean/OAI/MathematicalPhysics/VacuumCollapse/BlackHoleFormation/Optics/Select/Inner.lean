module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select.Actual
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select.Maneuver
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormTools

/-!
# Inner selection

Here the scale and prototype are fixed, with a catalog of model tapes with
steerable, nondegenerate last contact. We first choose a generic parameter
(for birth analysis on the prototype), then the tilt so that the steering
motion of threshold and address has a simple derivative in suitable chart. We keep these fixed through the framing of birth
for actual runs, even before finally shrinking to the offered addresses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter
open scoped Topology ContDiff

/-!
## From frames to selectors
-/

section

variable {N : ℕ}

/-- Thresholds found with the given frame. -/
def solve (h : House) (P : Prototype N) (k : Frame) (R : Run) : Scenario where
  d := late h P R
  B y := (tape h P R y).B k
  C y := (tape h P R y).arc.C
  birth y := (tape h P R y).birth k
  contact y := (tape h P R y).arc.point

variable [Cyl.API] [Bridge.CoreAPI] [Lens.API]
variable {h : House} {P : Prototype N} {k : Frame}

lemma segment {R : Run} {y} (f : Tape.Framed h k (tape h P R y)) :
    (solve h P k R).Segment R k.a y where
  left := f.crossing.left
  between := f.between
  right := f.tracks.mem.2
  birth := Tape.birth_unit _ _
  contact := f.tracks.unit
  phase _ hb := f.regime hb
  cyl _ hb := f.cyl (f.span hb)
  edge _ hb := f.edgeTends (f.inner hb)
  addr_inv _ hb := f.mild.addr_inv _ (f.span hb)
  stable_win := f.stable_win
  stable_outside := f.stable_outside
  bounds := by
    obtain ⟨L, pos, bd⟩ := f.tracks.bounds f.mild
    refine ⟨L, pos, fun b hb n hn => ?_⟩
    rw [← neg_sub]
    have v := bd b ⟨f.tracks.mem.1.le.trans hb.1, hb.2.le⟩ hb.1 n hn
    rw [Tape.gap_eq _ _ hn] at v
    exact v
  slope := by
    obtain ⟨_, hm, _, hM, s⟩ := f.tracks.slope
    refine ⟨_, hm, _, hM, fun b hb c hc le n hn => ?_⟩
    dsimp only
    rw [← neg_sub_neg (_ - _), neg_sub, neg_sub]
    have v := s b (f.span hb) c (f.span hc) le n hn
    rw [Tape.gap_eq _ b hn, Tape.gap_eq _ c hn] at v
    exact v

structure ReadyDisk (h : House) (k : Frame) (t : V 3 → Tape) (D : Set (V 3))
    (z z₂ : V 3) (r : ℝ) : Prop where
  framed : ∀ y ∈ D, Tape.Framed h k (t y)
  cd : ∀ y ∈ D, ContDiffAt ℝ 1 (fun y => (t y).arc.mark) y
  early : ∀ y ∈ D, (t y).birthAddr k ∈ Metric.ball z r
  cloak : ∀ y ∈ D, (t y).arc.mark ∈ Metric.ball z₂ r
  steers : Helmed D (fun y => (t y).arc.C) (fun y => (t y).arc.mark)

lemma selector [Bridge.QuadAPI] {u : Tilt N} {δ ρ : ℝ} {z z₂ : V 3} {r : ℝ}
    (ready : h.Ready P.p P.η) (le : ρ ≤ 1)
    (all : ∀ R : Run, R.Near h.k P u δ → R.Solo → ReadyDisk h k (tape h P R) (disk ρ) z z₂ r) :
    Selector (solve h P k) h.good h.k P u δ k.a (disk ρ) z z₂ r where
  tailored {R} n solo := by
    have a := all R n solo
    have mem : Ioo k.a 1 ×ˢ disk ρ ⊆ box 3 := fun _ hw =>
      box_mem ((a.framed _ hw.2).span hw.1) (disk_mono le hw.2)
    exact {
      segment := fun _ hy => segment (a.framed _ hy)
      steering := a.steers
      address_cd := a.cd
      late := fun _ hw => (delivered ready n (mem hw)).success.late
      agree := fun _ hw => (delivered ready n (mem hw)).agree
      early := a.early
      cloak := a.cloak
    }
  tends {ι l _ R i₀} center runs reg y hy := by
    have reel : Reel h P u δ l R i₀ := ⟨ready, center, runs, reg⟩
    have ev := runs.mono fun _ b => all _ b.1 b.2
    have rd : ReadyDisk _ _ (tape h P (R i₀)) _ _ _ _ := center ev
    have p := reel.motion (disk_mono le hy) (rd.framed y hy).toGood
    have fs : ∀ᶠ z in l ×ˢ 𝓝 y, Tape.Framed h k (tape h P (R z.1) z.2) := by
      filter_upwards [tendsto_fst.eventually ev, tendsto_snd.eventually
        (Metric.isOpen_ball.mem_nhds hy)] with z v m using v.framed z.2 m
    exact (p.birth fs).fst.prodMk p.contact.fst

end

/-!
## Inner selection: choosing a generic path

On the prototype we have a region for lens genericity: the escaping
parameters in a fixed window. We have a smooth family of edges with
fixed exterior and control of jets.
-/

section

open Kerr

variable {N : ℕ}

/-- Amplitude scale for genericity argument. -/
structure Window where
  a : ℝ
  pos : 0 < a
  tiny : a < 0.1

namespace Window

variable (w : Window)

def start := - (w.a / 2)

lemma small : w.a < 1 := w.tiny.trans (by norm_num)

lemma neg : w.start < 0 := neg_neg_of_pos (half_pos w.pos)

lemma start_mem : w.start ∈ Ioo (-w.a) w.a :=
  ⟨neg_lt_neg (half_lt_self w.pos), w.neg.trans w.pos⟩

lemma inner : Ioo (-w.a) w.a ⊆ innerB :=
  Ioo_subset_Ioo (neg_le_neg w.small.le) w.small.le

lemma span : Ioo (-w.a) w.a ⊆ spanB :=
  w.inner.trans Ioo_subset_Icc_self

end Window

/-- Desired rank on a region. -/
def Rank (P : Prototype N) (a : ℝ) :=
  ∀ b ∈ Ioo (-a) a, ∀ p ∈ disk a, JetControl.OnSphere 4 3
    (fun (v : V N) n => fderiv ℝ P.f ((b, p), n) ((0, v), 0))

variable (h : House) (w : Window) (P : Prototype N)

def back := h.E P.p P.η P.g

/-- Ideal tape: evolve on the prototype directly, with all `N`
steering parameters available, and no slab variation. -/
def hero (p : V N) : Tape where
  d _ := back h P
  f z := P.f ((z.1, p), z.2)
  addr z := P.A ((z.1, p), z.2)

lemma model_tape (u : Tilt N) (y) : tape h P (model P u) y = hero h P (u.p + u.L y) := rfl

lemma center_tape (u : Tilt N) : tape h P (model P u) 0 = hero h P u.p := by
  rw [model_tape, map_zero, add_zero]

def aim (t : Tape) (s : Bool) := (t.arc.C, sph.proj s t.arc.mark)

/-- Requirements at a center. -/
structure Shot (p : V N) : Prop extends Tape.Good h (hero h P p) where
  contact : (hero h P p).arc.C ∈ Ioo w.start w.a
  band : Tape.Motion.Band P.p (hero h P p).arc.point
  clear : ((hero h P p).lens w.start).Clear
  steer : ∃ s q, (hero h P p).arc.mark = sph.param s q ∧
    Function.Surjective (fderiv ℝ (fun x => aim (hero h P x) s) p)

/-- Input to inner selection at the prototype scale. -/
structure Catalog : Prop where
  ready : h.Ready P.p P.η
  reg : P.Reg
  input : Input h.k P.p P.g P.η
  rank : Rank P w.a
  shots : ∀ᶠ p in 𝓝 0, Shot h w P p

private def edge (z : ℝ × V N) (n : V 3) := P.f (z, n)

/-- A generic central parameter in the prototype. -/
lemma Catalog.choose [Cyl.API] [Bridge.API] [Lens.API] {h w P} (c : Catalog h w P) :
    ∃ p : V N, ‖p‖ ≤ 0.1 ∧ Shot h w P p ∧
      Lens.GoodPath (hero h P p).lens (Ico w.start (hero h P p).arc.C) := by
  obtain ⟨D, sub, op, zero⟩ := mem_nhds_iff.mp
    (inter_mem (Metric.ball_mem_nhds (0 : V N) w.pos) c.shots)
  let U := (Ioo (-w.a) w.a ×ˢ D) ∩ {z | Escape (back h P) (edge P z)}
  have cd {z} (hz : z ∈ U) {n} (hn : rad n = 1) : ContDiffAt ℝ 6 P.f (z, n) := by
    have v := box_mem (w.span hz.1.1) (disk_mono w.small.le (sub hz.1.2).1)
    exact (c.reg.f_cd (z, n) ⟨v, layer_mem hn⟩).of_le (by decide)
  have openU : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => inter_mem
      ((isOpen_Ioo.prod op).mem_nhds hz.1) ?_
    obtain ⟨n, hn, lt⟩ := hz.2
    have v : Tendsto (fun x => edge P x n) (𝓝 z) (𝓝 (edge P z n)) :=
      ((cd hz hn).continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds) : _)
    exact mem_of_superset (v.eventually (gt_mem_nhds lt)) fun _ lt => ⟨n, hn, lt⟩
  have fine : Lens.Fine (fun z => (back h P).cyl.lens (edge P z)) U := by
    refine Bridge.API.fine (F := P.f) (M := 100) openU ?_
      (fun _ hz _ hn => cd hz hn) (fun _ hz => c.rank _ hz.1.1 _ (sub hz.1.2).1)
    rintro ⟨b, p⟩ hz
    have s := (sub hz.1.2).2
    have mem := w.span hz.1.1
    exact hasLens (s.ok _ mem) (s.edge _ mem) hz.2
  obtain ⟨p, path, hp⟩ := (Lens.API.generic fine).exists_mem_open op ⟨_, zero⟩
  have s := (sub hp).2
  refine ⟨p, ((disk_norm (sub hp).1).trans w.tiny).le, s, fun u v lt sub => path u v lt ?_⟩
  intro b hb
  obtain ⟨lo, hi⟩ := sub hb
  have mem : b ∈ Ioo (-w.a) w.a := ⟨lt_of_lt_of_le w.start_mem.1 lo, hi.trans s.contact.2⟩
  exact ⟨⟨mem, hp⟩, s.escape (w.span mem) hi⟩

end

/-!
## Inner selection

With the window, prototype, tilt etc. fixed by the catalog and generic choice, we
contemplate trials of the construction ever closer to the prototype, with steering
variable near zero. Frame selection applies, and continuity gives control of birth
addresses. Thus we can issue a selector for all sufficiently fine trials.
-/

variable {N : ℕ}

def Selected (h : House) (P : Prototype N) :=
  ∃ (u : Tilt N) (l : ℝ) (z z₂ : V 3),
    u.Small ∧ l ∈ innerB ∧ rad z = 1 ∧ rad z₂ = 1 ∧
    ∀ r > 0, ∃ δ > 0, ∃ ρ ∈ Ioo 0 1, ∃ S,
      Selector S h.good h.k P u δ l (disk ρ) z z₂ r

/-- Trial at tolerance σ. -/
structure Trial (h : House) (P : Prototype N) (u : Tilt N) where
  σ : ℝ
  R : Run
  near : R.Near h.k P u σ
  solo : R.Solo

namespace Trial

variable {h : House} {P : Prototype N} {u : Tilt N}

def finer : Filter (Trial h P u) := comap σ (𝓝 0)

instance : (finer (h := h) (P := P) (u := u)).IsCountablyGenerated := by
  unfold finer; infer_instance

lemma fine : Tendsto σ (finer (h := h) (P := P) (u := u)) (𝓝 0) := tendsto_comap

section
open scoped VacuumCollapse.Extensions.Matrix

open Kerr SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

/-- Given model at tolerance zero, this is our central trial. -/
def center (n : (model P u).Near h.k P u 0) : Trial h P u :=
  ⟨0, _, n, fun _ _ _ _ _ _ => Quad.Smooth.const _⟩

private lemma slab_bound {k f g δ z} (close : InClose k f g δ) (hz : z ∈ InSlab) :
    ‖f z - g z‖ ≤ δ :=
  (norm_le_bnorm k (f - g) _).trans (bnorm_le_bnorm2.trans (close _ hz))

/-- The trial reel converges even through secants: the limit run
has fixed slab, and slab increments along a trial are small compared
to parameter changes. -/
lemma regular : RegularRun (ι := Trial h P u) h.k finer R (model P u) where
  close η pos := (fine.eventually (ge_mem_nhds pos)).mono fun i le =>
    close_model (near_raise i.near le)
  smooth s hs θ w smooth dom z hz := by
    refine Quad.Smooth.of_near (x := P.g z) (v := 0) ?_ ?_
    · intro a
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
        ((dom a).mono fun m => slab_bound ((s a.1).near.slab _ m) hz) ((hs a.1).map fine)
    · intro j
      have v := ((hs j).map fine).mul (smooth.secant j).norm
      rw [zero_mul] at v
      refine squeeze_zero_norm' ?_ v
      filter_upwards [dom (j, true), dom (j, false)] with _ ht hf
      rw [Quad.slope, Quad.slope, norm_smul, norm_smul,
        ← dist_eq_norm (w _) _, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (slab_bound ((s j).near.slow _ ht _ hf) hz)
        (norm_nonneg _)

end

def family (i : Trial h P u) := tape h P i.R

variable (n : (model P u).Near h.k P u 0)

lemma reel (ready : h.Ready P.p P.η) :
    Reel h P u 1 finer R (center n) where
  ready := ready
  center := by
    apply map_le_iff_le_comap.mp
    rw [map_pure]
    exact pure_le_nhds _
  runs := (fine.eventually (ge_mem_nhds zero_lt_one)).mono fun i le =>
    ⟨near_raise i.near le, i.solo⟩
  reg := regular

lemma family_center : family (center n) 0 = hero h P u.p := center_tape ..

lemma scale (ready : h.Ready P.p P.η)
    (band : Tape.Motion.Band P.p (hero h P u.p).arc.point) :
    Tape.Motion.Scale finer family (center n) 0 := by
  refine ⟨_, mul_pos h.Cp ready.pos, ?_⟩
  rw [family_center]
  filter_upwards [tendsto_snd.eventually (Metric.ball_mem_nhds 0 zero_lt_one)]
    with z hy b hb
  have v := delivered ready z.1.near (box_mem hb hy)
  exact ⟨v.scale.ge, v.param.symm ▸ band⟩

lemma realize {q : (V 3 → Tape) → Prop}
    (ev : ∀ᶠ i : Trial h P u in finer, q (family i)) :
    ∃ δ > 0, ∀ R : Run, R.Near h.k P u δ → R.Solo → q (tape h P R) := by
  obtain ⟨δ, pos, all⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_comap.mp ev).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  exact ⟨δ, pos, fun R near solo => all ⟨δ, R, near, solo⟩ rfl⟩

/-- Use framing on the trial reel to issue addresses and achieve selection,
finally shrinking for any requested accuracy. -/
lemma issue [Cyl.API] [Bridge.CoreAPI] [Lens.API] [Bridge.QuadAPI]
    (ready : h.Ready P.p P.η) (us : u.Small) {k}
    (p : Tape.Motion h finer family (center n) 0)
    (fs : ∀ᶠ z : Trial h P u × V 3 in finer ×ˢ 𝓝 0, Tape.Framed h k (family z.1 z.2))
    {d s q} (pos : 0 < d)
    (chart : (family (center n) 0).arc.mark = sph.param s q)
    (response : fderiv ℝ (fun y => aim (family (center n) y) s) 0 = dilation d) :
    Selected h P := by
  obtain ⟨S, hS, steer⟩ := helm p.contact.fst p.mark
    (p.goods.mono fun _ g => g.mark_unit) chart pos response
  have f := p.here fs
  let z := (family (center n) 0).birthAddr k
  let z₂ := (family (center n) 0).arc.mark
  refine ⟨u, k.a, z, z₂, us, f.left, f.birthAddr_unit, f.mark_unit, fun r hr => ?_⟩
  have a := (p.tendsto_birthAddr fs).eventually (Metric.ball_mem_nhds z hr)
  have b := p.mark.tendsto.eventually (Metric.ball_mem_nhds z₂ hr)
  have cd := p.mark.eventually_contDiffAt le_rfl (by decide)
  obtain ⟨I, hI, D, hD, ok⟩ := mem_prod_iff.mp ((fs.and cd).and (a.and b))
  obtain ⟨r', hr', sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hD hS)
  obtain ⟨ρ, hρ, lt⟩ := exists_between (lt_min hr' zero_lt_one)
  obtain ⟨lt, small⟩ := lt_min_iff.mp lt
  have inc := (disk_mono lt.le).trans sub
  have ev : ∀ᶠ i : Trial h P u in finer, ReadyDisk h k (family i) (disk ρ) z z₂ r := by
    filter_upwards [hI, steer] with i hi st
    have v := fun y hy => ok (a := (i, y)) ⟨hi, (inc hy).1⟩
    exact ⟨fun y hy => (v y hy).1.1, fun y hy => (v y hy).1.2,
      fun y hy => (v y hy).2.1, fun y hy => (v y hy).2.2,
      st _ (inc.trans inter_subset_right) Metric.isOpen_ball (disk_zero hρ)⟩
  obtain ⟨δ, hd, all⟩ := realize (q := fun t => ReadyDisk h k t _ _ _ _) ev
  exact ⟨_, hd, _, ⟨hρ, small⟩, _, selector ready small.le all⟩

end Trial

theorem Catalog.select [Cyl.API] [Bridge.CoreAPI] [Bridge.API] [Bridge.QuadAPI] [Lens.API]
    {h : House} {w : Window} {P : Prototype N} (c : Catalog h w P) :
    Selected h P := by
  obtain ⟨p, small, s, path⟩ := c.choose
  obtain ⟨side, q, chart, onto⟩ := s.steer
  obtain ⟨d, pos, B, tiny, response⟩ := tilt_response onto
  let u : Tilt N := ⟨p, B⟩
  have us : u.Small := ⟨small, tiny⟩
  have n := near_model c.reg c.input us
  have eq : Trial.family (Trial.center n) 0 = hero h P p := Trial.family_center n
  have good : Tape.Good h (Trial.family (Trial.center n) 0) := eq ▸ s.toGood
  have motion : Tape.Motion h Trial.finer Trial.family (Trial.center n) 0 :=
    (Trial.reel n c.ready).motion (disk_zero zero_lt_one) good
  have pick := motion.pick (Trial.scale n c.ready s.band) (w.inner w.start_mem)
  rw [eq] at pick
  obtain ⟨k, fs⟩ := pick s.contact.1 path s.clear
  exact Trial.issue n c.ready us motion fs pos (eq ▸ chart) response

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select
