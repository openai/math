module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Emboss
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondExteriorRun
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Threading the nominal exterior tubes

We use the collar representations to get global initial data for WKB.
(This stage is after all wedge corrections, but before choosing the
exterior.) Choose two radial cutoffs to this collar, one for the initial
optical fields and a narrower one for the slow field. Keep exact matching
where even the narrower cutoff is identically one: this is `ring` in Loom.
We can ignore possible nonperiodicity of the fast representations
because of disjoint tubes and the freedom in the slow initial field:
just define the latter by subtracting off the locally chosen fast
contribution, periodically.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Spool

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open Set Filter
open scoped Topology

open Cyl ER Focus Aug Weaving Robust.Train

open scoped Dominance Price

variable {c : Source.Config} {j : Job c} (S : Spool j)
local notation "k" => (S.K.val)
local notation "n" => (S.d.n)
local notation "tr" => (S.r.trace S.f)
local notation "gm" => (S.r.metric j.root.toCoreModel)
local notation "rail" => (S.d.rail)
local notation "Y" => (S.r.y j)
local notation "l" => (S.d.loom S.r S.K.val)
local notation "cut" => (S.d.cut S.K.val)

def layer (a : ℝ) := {x | |rad x - S.r.R| ≤ a*S.r.d}

/-- Bump of radius `a*d`, transition zone of width `.01d` (used for a ≥ .02). -/
def bump (a : ℝ) : ContDiffBump S.r.R :=
  ⟨(max a 0.02 - 0.01)*S.r.d, max a 0.02 * S.r.d,
    mul_pos (by price only []) S.atlas.width,
    mul_lt_mul_of_pos_right (by price only []) S.atlas.width⟩

def fade (a : ℝ) (x : X 4) := S.bump a (rad x)

def φ : ℋ (Tube → ScalF) := fun t => t.lab 0 + S.fade 0.38 • (S.shot.Φ - t.lab 0)
def V : ℋ (X 4 × ℝ → Ten ℝ) := fun z => S.fade 0.38 z.1 • S.shot.V z

def blank : ℋ Cloth := ⟨0, S.φ, fun _ => S.V⟩

/-- Physical oscillation to subtract. -/
def bell : ℋ TenF := (l).emit k S.blank
def stitch : ℋ TenF := tr - S.bell

def thread : ℋ Cloth :=
  { S.blank with b := gm + S.fade 0.34 • (S.stitch - gm) }

variable {S} {a b : ℝ} {z : X 4}

lemma layer_mono (h : a ≤ b) : S.layer a ⊆ S.layer b :=
  fun _ hx => le_trans hx (mul_le_mul_of_nonneg_right h S.atlas.width.le)

lemma layer_collar (ha : a ≤ 1) : S.layer a ⊆ S.r.collar := by
  intro x hx
  have b : |rad x - S.r.R| ≤ 1 * S.r.d := layer_mono ha hx
  constructor <;> price only [b]

variable (S)

lemma layer_closed (a) : IsClosed (S.layer a) :=
  isClosed_le (continuous_rad.sub continuous_const).abs continuous_const

lemma fade_per (a) : Periodic (S.fade a) j.root.L := by
  intro x
  simp [fade, Cyl.rad]

variable {S}

lemma fade_off (hz : z ∉ S.layer a) (ha : 0.02 ≤ a := by norm_num) : S.fade a =ᶠ[𝓝 z] 0 := by
  filter_upwards [(S.layer_closed a).isOpen_compl.mem_nhds hz] with x hx
  apply ContDiffBump.zero_of_le_dist
  rw [Real.dist_eq, bump]
  simp only [max_eq_left ha]
  exact le_of_not_ge hx

lemma fade_on (hz : z ∈ S.layer b) (ha : b < a - 0.01) : S.fade a =ᶠ[𝓝 z] 1 := by
  refine continuous_rad.continuousAt.eventually
    ((S.bump a).eventuallyEq_one_of_mem_ball ?_)
  rw [Metric.mem_ball, Real.dist_eq]
  exact lt_of_le_of_lt hz (mul_lt_mul_of_pos_right
    (ha.trans_le (sub_le_sub_right (le_max_left ..) _)) S.atlas.width)

lemma fade_reg (a) (hz : z ∈ S.r.collar) : CAt n (S.fade a) z :=
  (S.bump a).contDiffAt.comp z (rad_cAt ((zero_lt_one.trans S.atlas.ample).trans_le hz.1))

/-! ### Profile darkness -/

variable {i : j.Id} {x : ℋ (X 4)}

lemma flare (hx : Ev (x ∈ (cut i).image)) (hb : Ev (x ∈ S.r.collar)) :
    ∃ z, S.Flare i x z := by
  have p := S.ready.pipes.good i
  obtain ⟨C, age⟩ := p.age
  let A := C - (rail i).lo 0
  have h : IsCompact ((rail i).cut A).image :=
    isCompact_Icc.image_of_continuousOn (fun _ hy =>
      (p.reg _ (Pipe.cut_box.mp hy).1).continuousAt.continuousWithinAt)
  have xx : Ev (x ∈ ((rail i).cut A).image) := by
    evt [hx, hb]
    have hm := Pipe.cut_sub _ _ hx
    apply p.cut_image hm
    unfold A; price only [age x hm hb.1]
  obtain ⟨z, hz, u⟩ := exists_cv_mem h xx
  exact ⟨z, ⟨hb, u.mem_closed (Rim.ann_closed _ _) hb, u⟩, Pipe.cut_sub _ _ hz⟩

lemma Flare.vanish [c.Ready] (h : S.Flare i x z) (off : Y z ∉ j.lines) : Ev (Dark S.V x) := by
  evt [h.under.dark off] with g
  filter_upwards [g] with x hx z
  simp [V, hx]

lemma Flare.ends (h : S.Flare i x z) :
    Ev (x 0 < (cut i).hi 0 - 0.25) := by
  evt [h.cv.ev ((continuous_apply 0).continuousAt.eventually
    (gt_mem_nhds (lt_add_one (z 0)))),
    S.ready.run S.K (z 0 + 2 - (rail i).lo 0)] with h g
  change x 0 < (rail i).lo 0 + S.d.run k - _
  price only [h, g]

lemma Flare.margin (h : S.Flare i x z) (on : Y z ∈ j.lines) :
    Ev ((cut i).margin x (l).H⁻¹) := by
  obtain ⟨δ, hδ, g⟩ := S.ready.pipes.margin i
  apply Ev.forall_finite.mpr
  intro m
  obtain ⟨lo, hi⟩ := g _ ⟨h.face, h.there⟩ on m
  have cl : Cv ((rail i).lab m x) ((rail i).lab m z) :=
    h.cv.post ((continuous_apply _).continuousAt.comp
      ((S.ready.pipes.good i).reg' _ h.face).continuousAt)
  have band : Ev ((rail i).lab m x ∈ Icc ((rail i).lo m.succ + δ/2) ((rail i).hi m - δ/2)) :=
    cl (Icc_mem_nhds (by price only [lo, hδ]) (by price only [hi, hδ]))
  evt [band, (S.ready.cost S.K).inv (δ/2) (by price only [hδ])] with g a
  simpa only [Rack.cut, Pipe.cut, X.cons_succ] using!
    (Icc_subset_Icc (add_le_add_right a _) (sub_le_sub_left a _) g)

lemma dark_null (hoff : Ev (x ∉ S.layer 0.38)) : Ev (Dark S.V x) := by
  evt [hoff]
  filter_upwards [fade_off hoff] with z hz θ
  simp [V, hz]

lemma dark [c.Ready] (hx : Ev (x ∈ (cut i).image)) (hem : Ev ((l).hem (cut i) x)) :
    Ev (Dark S.V x) := by
  by_cases g : Ev (x ∈ S.layer 0.38)
  · obtain ⟨z, h⟩ := flare hx (g.mono fun h => layer_collar (by norm_num) h)
    apply h.vanish
    intro on
    apply Ev.const_iff.mp
    evt [hx, hem, g, h.ends, h.margin on] with hx hem g he hm
    have start : x 0 = (cut i).lo 0 :=
      hem.resolve_right (not_or.mpr ⟨not_le.mpr he, not_not.mpr hm⟩)
    have big := (S.ready.pipes.good i).start x (Pipe.cut_sub _ _ hx) start
    change |rad x - S.r.R| ≤ _ at g
    price only [big, g, S.atlas.width]
  exact dark_null (Ev.not_iff.mpr g)

variable (S)

lemma all_tiles {p : ℋ (Tube → Prop)} (h : ∀ i, Ev (p (cut i))) :
    Ev (∀ t ∈ (l).tiles, p t) := by
  evt [Ev.forall_finite.mpr h] with g
  intro t ht
  obtain ⟨i, rfl⟩ := (S.d.tiles_mem _ _).mp ht
  exact g i

variable [c.Ready]

lemma board : Ev (l).Board := (S.ready.deck S.K).mono fun h => h.board

lemma neat : Ev ((l).Neat S.blank) := by
  have d : Ev (∀ t ∈ (l).tiles, ∀ x ∈ t.image, (l).hem t x → Dark S.V x) := by
    refine S.all_tiles fun i => Ev.forall_imp.mpr fun _ hx => Ev.imp_iff.mpr (dark hx)
  evt [d, S.loops] with g v
  exact ⟨fun _ => rfl, fun _ _ x θ => congrArg (S.fade 0.38 x • ·) (v x θ), g⟩

lemma periodic : Ev (Periodic S.stitch j.root.L) := by
  evt [S.patch.trace, S.board, S.neat] with a b h
  exact Function.Periodic.sub a.periodic (h.emit_per b k)

lemma thread_neat : Ev ((l).Neat S.thread) := by
  evt [S.periodic, S.neat] with p h
  refine ⟨fun x => ?_, h.loops, h.dark⟩
  exact congrArg₂ (·+·) (S.atlas.g_per x)
    (congrArg₂ (· • ·) (S.fade_per _ x) (congrArg₂ (· - ·) (p x) (S.atlas.g_per x)))

/-! ### The subtraction actually gives a slow metric -/

variable {S}

lemma stitch_jet (hx : Ev (x ∈ (cut i).image)) (hl : Ev (x ∈ S.layer 0.34))
    (h : S.Flare i x z) :
    Ev (JEq x n (S.stitch - gm) (S.shot.slow - gm)) := by
  evt [h.under.trace_jet, h.under.slow.reg, hx, hl, S.neat, S.board]
      with fit reg hx hl neat b
  have near : S.bell =ᶠ[𝓝 x] S.shot.wave k 0 - S.shot.slow := by
    have tile : cut i ∈ (l).tiles := (S.d.tiles_mem ..).mpr ⟨i, rfl⟩
    refine (neat.emit_tile b tile hx k).trans ?_
    filter_upwards [fade_on hl (show _ < 0.38 - 0.01 by norm_num)] with y eq
    simp [Packet.wave, Image.wave, Cloth.packet, blank, φ, V, eq]
  have j := (JEq.refl reg).sub ((JEq.refl fit.right).sub fit)
  rw [sub_self, sub_zero] at j
  refine (JEq.of_eq j.left ?_).symm.trans j
  filter_upwards [near] with y eq
  simp only [stitch, Pi.sub_apply, eq]
  abel

lemma stitch_tile (hx : Ev (x ∈ (cut i).image)) (hl : Ev (x ∈ S.layer 0.34)) :
    Slow S.K (-0.25) n (S.stitch - gm) x := by
  obtain ⟨_, h⟩ := flare hx (hl.mono fun g => layer_collar (by norm_num) g)
  exact h.under.slow.jeq ((stitch_jet hx hl h).mono fun q => q.symm)

omit [c.Ready] in
lemma off (hl : Ev (x ∈ S.layer 0.34)) (h : S.Seen x z) (dark : Ev (x ∉ (l).lit)) :
    Y z ∉ j.lines := by
  intro line
  have hz := h.cv.mem_closed (S.layer_closed _) hl
  have hz' : |rad z - S.r.R| ≤ 0.34*S.r.d := hz
  obtain ⟨i, m, him⟩ := S.ready.pipes.cover z h.there
    (by price only [hz', S.atlas.width]) line
  have cm : Cv (j.echo m x) (j.echo m z) :=
    h.cv.post (continuous_id.add continuous_const).continuousAt
  let t := j.echo m z 0
  have a : Ev (j.echo m x ∈ (rail i).image) := cm (mem_interior_iff_mem_nhds.mp him)
  have b : Ev (j.echo m x 0 < t+1) :=
    cm.ev ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds (lt_add_one t)))
  apply Ev.const_iff.mp
  evt [dark, a, b, S.ready.run S.K (t+1-(rail i).lo 0)] with h hx ht ht'
  apply h
  exact ⟨(cut i, m), (S.d.tiles_mem ..).mpr ⟨i, rfl⟩,
    (S.ready.pipes.good i).cut_image (x := j.echo m x) hx (by price only [ht, ht'])⟩

lemma stitch_gap (hl : Ev (x ∈ S.layer 0.34)) (h : S.Seen x z) (dark : Ev (x ∉ (l).lit)) :
    Slow S.K (-0.25) n (S.stitch - gm) x := by
  refine (h.dim (off hl h dark)).congr ?_
  evt [dark, S.board] with dark b
  have zero : S.bell =ᶠ[𝓝 x] 0 := Loom.emit_dark b dark k S.blank
  filter_upwards [zero] with y hy
  simp [stitch, hy]

lemma stitch_echo {m : ℋ ℤ} {y : ℋ (X 4)} (hy : Ev ((l).echo m x = y))
    (h : Slow S.K (-0.25) n (S.stitch - gm) y) :
    Slow S.K (-0.25) n (S.stitch - gm) x := by
  refine (Slow.of_sym ((h.sym.along_move (hy.mono fun h => h.symm)).translate)).congr ?_
  evt [S.periodic] with hp
  have hq : Periodic (S.stitch - gm) (l).L :=
    Function.Periodic.sub hp S.atlas.g_per
  exact .of_forall fun _ => Loom.periodic_echo hq m _

lemma stitch_all (hl : Ev (x ∈ S.layer 0.34)) :
    Slow S.K (-0.25) n (S.stitch - gm) x := by
  by_cases lit : Ev (x ∈ (l).lit)
  · have g : Ev (∃ i m, (l).echo m x ∈ (cut i).image) := by
      evt [lit]
      obtain ⟨⟨t, m⟩, ht, g⟩ := lit
      obtain ⟨i, e⟩ := (S.d.tiles_mem ..).mp ht
      exact ⟨i, m, e.symm ▸ g⟩
    obtain ⟨i, g⟩ := Ev.exists_finite.mp g
    obtain ⟨m, g⟩ := Ev.exists_iff.mp g
    refine stitch_echo (m := m) (.all rfl) (stitch_tile g ?_)
    evt [hl]
    change |rad ((l).echo m x) - _| ≤ _
    rw [Loom.rad_echo]
    exact hl
  obtain ⟨m, hy, z, hz, c⟩ :=
    S.atlas.collar_periodCompact.slip_cv (hl.mono fun g => layer_collar (by norm_num) g)
  refine stitch_echo (m := m) (.all rfl) (stitch_gap ?_ ⟨hy.mono (·.1), hz.1, c⟩ ?_)
  · evt [hl]
    change |rad ((l).echo m x) - _| ≤ _
    rwa [Loom.rad_echo]
  · exact (Ev.not_iff.mpr lit).mono fun hx h => hx ((Loom.lit_echo m).mp h)

/-! ### Details for applying `Weaves` -/

local notation "δ" => (k ^ (-0.25 : ℝ))
local notation "amp" => (Loom.H l * δ)
local notation "G" => (S.K.g)

section
omit [c.Ready]

lemma to_jets
    {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Finite ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℋ (E → F)} {x : ℋ E} {w : ℋ ℝ}
    (hu : (G).Sym n u x 1 w) (hw : Ev (0 < w)) :
    Ev (Jets n u x ((l).H * w)) := by
  have b := Ev.forall_words fun v hv => hu.along_bound v (by exact_mod_cast hv) _ S.ready.pos
  evt [b, hw, hu.uc.ev_nat] with b hw r
  rw [abs_of_pos hw] at b
  exact ⟨r, b⟩

variable (S) in
lemma pos : Ev (0 < δ) := .all (Real.rpow_pos_of_pos S.K.pos _)

lemma fade_sym (a) (hx : Ev (x ∈ S.r.collar)) : (G).Sym n (S.fade a) x 1 1 :=
  S.atlas.collar_periodCompact.sym (S.fade_per _) (fun _ => fade_reg _) hx

lemma fade_jets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℋ (X 4 → E)} (ha : 0.02 ≤ a) (hb : a ≤ 1)
    (h : Ev (x ∈ S.layer a) → Slow S.K (-0.25) n (f-g) x) :
    Ev (Jets n (g + S.fade a • (f-g) - g) x amp) := by
  simp only [add_sub_cancel_left]
  apply to_jets _ S.pos
  by_cases hx : Ev (x ∈ S.layer a)
  · simpa only [one_mul] using! (fade_sym a (hx.mono fun g => layer_collar hb g)).smul (h hx).sym
  · refine Gauge.Sym.zero.congr ?_
    evt [Ev.not_iff.mpr hx] with g
    filter_upwards [fade_off g ha] with y hy
    simp [hy]

end

lemma slow : Ev (Jets n (S.thread.b - gm) x amp) :=
  fade_jets (by norm_num) (by norm_num) stitch_all

lemma phase (hx : Ev (x ∈ (cut i).image)) :
    Ev (Jets n (S.φ (cut i) - (cut i).lab 0) x amp) := by
  apply fade_jets (by norm_num) (by norm_num)
  intro h
  obtain ⟨_, u⟩ := flare hx (h.mono fun g => layer_collar (by norm_num) g)
  exact u.phase

omit [c.Ready] in
lemma Flare.weight (h : S.Flare i x z) :
    (G).Dom δ (δ * Loom.wt (cut i) x) := by
  have cv : Cv (Loom.wt (cut i) x) (Real.exp (((rail i).lo 0 - z 0)/2)) :=
    (tendsto_const_nhds.sub (h.cv.post (continuous_apply 0).continuousAt)).div_const 2 |>.rexp
  have inv : (G).Dom (Loom.wt (cut i) x)⁻¹ 1 :=
    .of_ordinary (Cv.dom (cv.inv₀ (Real.exp_pos _).ne'))
  have ne : Ev (Loom.wt (cut i) x ≠ 0) := .all (Loom.wt_pos ..).ne'
  dominance only [inv, ne]

lemma fast (hx : Ev (x ∈ (cut i).image)) (z : ℋ ℝ) :
    Ev (Jets n S.V (x, z) (amp * Loom.wt (cut i) x)) := by
  simp only [mul_assoc]
  apply to_jets _ (S.pos.mono fun g => mul_pos g (Loom.wt_pos ..))
  by_cases h : Ev (x ∈ S.layer 0.38)
  · have c := h.mono fun g => layer_collar (by norm_num) g
    obtain ⟨_, u⟩ := flare hx c
    have d : (G).Drift n id (x, z) 1 1 := .id
    exact (((fade_sym 0.38 c).comp (f := Prod.fst) (x := (x, z)) d.fst.fits_one).smul
      (u.fast z)).mono (by simpa using u.weight)
  · refine Gauge.Sym.zero.congr ?_
    evt [dark_null (Ev.not_iff.mpr h)] with g
    filter_upwards [continuous_fst.continuousAt.eventually g] with y hy
    exact hy _

variable (S)

lemma tame : Ev ((l).Tame S.thread n amp) := by
  have ph : Ev (∀ t ∈ (l).tiles, ∀ x ∈ t.image, Jets n (S.φ t - t.lab 0) x amp) :=
    S.all_tiles fun _ => Ev.forall_imp.mpr fun _ hx => phase hx
  have fs : Ev (∀ t ∈ (l).tiles, ∀ x ∈ t.image, ∀ z, Jets n S.V (x, z) (amp * Loom.wt t x)) :=
    S.all_tiles fun _ => Ev.forall_imp.mpr fun _ hx => Ev.forall_iff.mpr (fast hx)
  have sl : Ev (∀ x, Jets n (S.thread.b - gm) x amp) := Ev.forall_iff.mpr fun _ => slow
  evt [S.thread_neat, sl, ph, fs] with h u v w
  exact ⟨h, fun x _ => u x, v, w⟩

omit [c.Ready] in
lemma middle : Ev (∀ z ∈ (l).ring, S.thread.b =ᶠ[𝓝 z] S.stitch) := by
  evt []
  intro z hz
  have h : z ∈ S.layer 0.30 := hz
  filter_upwards [fade_on h (show _ < 0.34 - 0.01 by norm_num)] with y hy
  simp [thread, hy]

lemma emit :
    Ev (∀ z ∈ (l).ring, (l).emit k S.thread =ᶠ[𝓝 z] tr) := by
  evt [S.middle, S.thread_neat, S.board] with m a b
  have e (x) : (l).emit k S.thread x = S.thread.b x + S.bell x := by
    unfold bell Loom.emit
    by_cases h : x ∈ (l).lit
    · obtain ⟨p, g⟩ := h
      rw [b.graft_here g, b.graft_here g]
      rw [← Loom.periodic_echo a.periodic p.2 x]
      simp [thread, Cloth.packet, Packet.wave, blank]
    · rw [Loom.Board.graft_default h, Loom.Board.graft_default h]
      exact (add_zero _).symm
  intro z hz
  filter_upwards [m z hz] with y hy
  rw [e, hy, stitch, Pi.sub_apply, sub_add_cancel]

lemma solves : Ev (∀ z ∈ (l).ring, (l).law.F ((l).emit k S.thread) z = 0) := by
  evt [S.emit, S.patch.trace] with e u
  intro z hz
  have g := layer_collar (by norm_num) (show z ∈ S.layer 0.30 from hz)
  have r := S.atlas.ample.trans_le g.1
  exact (Frozen.F_congr_at (e _ hz)
    ((S.atlas.quiet _ _ r).trans (S.atlas.quiet _ _ r).symm)).trans (u.wave _ g)

lemma eik (hx : Ev (x ∈ (l).ring ∩ (cut i).image)) :
    Ev (|(S.thread.packet (cut i)).eik x| ≤ (k^n)⁻¹) := by
  have ht := hx.mono fun h => h.2
  have hl : Ev (x ∈ S.layer 0.30) := hx.mono fun h => h.1
  obtain ⟨_, h⟩ := flare ht (hl.mono fun h => layer_collar (by norm_num) h)
  have jet := stitch_jet ht (hl.mono fun h => layer_mono (by norm_num) h) h
  have small := h.eik (-n-1) (-n) (by price only [])
  evt [hx, hl, S.middle, jet, small] with hx hl m j b
  have eq : S.thread.b x = S.shot.slow x :=
    (m _ hx.1).eq_of_nhds.trans (sub_left_inj.mp j.value)
  have p : S.thread.φ (cut i) =ᶠ[𝓝 x] S.shot.Φ := by
    filter_upwards [fade_on hl (show _ < 0.38 - 0.01 by norm_num)] with y hy
    simp [thread, blank, φ, hy]
  have g : grad4 (S.thread.φ (cut i)) x = grad4 S.shot.Φ x :=
    funext fun i => pd_congr i p
  simp only [Packet.eik, Cloth.packet, tensor, g, eq]
  simpa only [Image.eik, invTen_unpack, Real.norm_eq_abs,
    Real.rpow_neg S.K.pos.le, Real.rpow_natCast] using b

public theorem start : ∃ s, S.d.Start S.r S.K tr s := by
  refine ⟨S.thread, S.ready, ?_, ?_⟩
  · have g : Ev (∀ t ∈ (l).tiles, ∀ x ∈ (l).ring ∩ t.image,
        |(S.thread.packet t).eik x| ≤ (k^n)⁻¹) :=
      S.all_tiles fun _ => Ev.forall_imp.mpr fun _ h => S.eik h
    evt [S.tame, S.solves, g] with a b c
    exact ⟨a, b, c⟩
  · evt [S.emit] with e
    exact fun x hx => (e x hx).eq_of_nhds

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Spool
