module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Support
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.RedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.RedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PrepAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.CellAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Redshift.RedAdapt
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.RocketStageBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.ShellProfileDuet
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketSchTrace
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Cue
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Graph
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinFiber
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Pad
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCountable
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureSmoothTopology

/-!
# Redshift stage provider

* Realizing the ideal experiment
* Tracking the old edge
* Composing limits
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section

section
namespace Pulse.Redshift
open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed _root_.ContDiff
open _root_.Filter _root_.Set Topology AP Block Edge Rocket AP.Scri

/-! ## Realization of a redshift experiment

Here the scale and cargo are fixed. The ideal solution describes the
slab *following* a jump of zero duration. Thus we get the ideal end cut
as a reachable limit: represent the jump with a concentrated pulse,
then use a steady step. The ideal solution serves also as an incidence
witness, guaranteeing regularity of the optical frame for the pulse. -/

/-! ### Ideal slab as a cell -/

section
namespace Scale
variable {D : Design} {k : ℕ}

variable (i : Scale D)

def seed := Front.seed i.c.edge

def cue : Cue Param := Cue.const i.T (1, 0)

def cell (s : Solution) : Cell Param := ⟨i.top, i.field s⟩

/-- Data just after the jump. -/
def post (z : Param) : Face := ⟨fun _ => i.mass z, 0, i.c.inlet.left⟩

/-- Data after waiting. -/
def result (s : Solution) (z : Param) : Face :=
  ⟨fun _ => i.mass z, 0, fun p => (i.field s z ((i.T, p.1), p.2)).ψ 4⟩

lemma cue_level : i.cue.L = level := rfl

lemma cue_lapse : i.cue.lapse = fun _ => 1 :=
  funext fun _ => tilt_level _

lemma cue_affine : i.cue.IsAffine := .of_const (fun _ _ => rfl)

lemma bill_result (s z) :
    (i.result s z).bill = fun _ => (i.mass z, 0, 0) := by
  funext u
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (i.field s z ((_, 0), u)).ψ 4 = 0
  rw [bottom _ _ _ rfl]; rfl

variable {i} {s : Solution} {z : Param}

lemma Ready.bill_post (H : i.Ready k) (z) :
    (i.post z).bill = fun _ => (i.mass z, 0, 0) :=
  funext fun u => Prod.ext rfl (Prod.ext rfl (H.composed.left u))

lemma Ready.post_proper (H : i.Ready k) (z) :
    (i.post z).Proper :=
  ⟨H.bill_post z ▸ cash_mass _, H.good.inlet.spin⟩

lemma Ready.paid (H : i.Ready k) (s z u) :
    i.cue.payEnd z 1 (i.post z) u = (i.result s z).bill u := by
  rw [bill_result, Cue.payEnd, H.bill_post]
  exact pay_level_zero_of_const _ _ _ _ (fun _ => rfl) (fun _ => rfl)

namespace Adapted
variable (H : i.Adapted k s z)
include H

lemma result_proper : (i.result s z).Proper := by
  refine ⟨bill_result i s z ▸ cash_mass _, fun w d u hd hu => ?_⟩
  let p : Pt := ((i.T, w), u)
  change (i.field s z (p.turn d)).ψ 4 = _
  rw [H.equiv p hu d hd, State.turn_ψ]; rfl

lemma result_cd {x : Sky} (hw : x.1 < 1) (hu : x.2 ≠ 0) :
    ContDiffAt ℝ k (fun y : Param × Sky => (i.result s y.1).pack y.2) (z, x) := by
  have m := (i.patch_cd (k := k) H.balanced.m_pos).fst.comp (z, x) contDiffAt_fst
  have c := H.cd_covered (Patch.covered_end H.balanced.sound i.T hw _) hu
  have d := c.comp (z, x) (contDiffAt_fst.prodMk
    ((contDiffAt_const.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd))
  exact m.prodMk (contDiffAt_const.prodMk ((State.ψL 4).contDiff.contDiffAt.comp _ d))

lemma cell_solves (hk : 2 ≤ k) {n} (hr : i.Ready n) :
    (i.cue.problem z 1 (i.post z)).Solves k (i.slab.grow i.margin) (i.field s z) where
  equiv := H.equiv
  cd p hp :=
    (H.cd_covered (H.balanced.covered_margin hp) hp.2.2).comp p
      (contDiffAt_const.prodMk contDiffAt_id)
  onSet p hp := by
    have h := H.balanced.covered_margin hp
    refine ⟨?_, fun he => H.axis hr.quiet h hp.2.2 he hp.2.1.1, fun he => ?_⟩
    · change FullAt 1 i.cue.lapse _ _
      rw [cue_lapse]
      exact H.full hk h hp.2.2
    · change _ = broadcast 1 level 0 0 (i.post z).bill _
      have he : p.w = 0 := he
      rw [i.bottom s z he, he, hr.bill_post]
      exact (Sch.broadcast_rest _ hp.2.2 _ _).symm

end Adapted

/-- A successful ideal slab. Ask for one additional derivative of the
cargo to start the front smoothly. -/
structure Trial (i : Scale D) (k : ℕ) (s : Solution) : Prop where
  ready : i.Ready (k + 1)
  good : ∀ᶠ z in 𝓝ˢ K, i.Adapted k s z

namespace Trial
variable (H : i.Trial k s)
include H

lemma at_K (hz : z ∈ K) : i.Adapted k s z :=
  H.good.self_of_nhdsSet _ hz

lemma balanced : i.Balanced 0 := (H.at_K zero_mem_K).balanced

lemma small : (i.cell s).Small i.cue :=
  fun _ hv => (H.balanced.top_small hv.2).trans (by norm_num)

lemma result_cd : Face.CD k K (i.top i.T) (i.result s) :=
  fun _ hz _ hw => (H.at_K hz).result_cd (hw.2.trans_lt (H.balanced.top_small le_rfl))

lemma valid (hk : 2 ≤ k) :
    (i.cell s).Valid k K i.cue i.post (i.result s) where
  good := Cue.good_const H.balanced.T (fun u _ => zero_lt_one.trans_eq
    (tilt_level (0, u)).symm)
  box := H.balanced.slab
  out := by
    intro z hz v hv u hu
    rw [cue_level, tilt_level]
    exact (H.at_K hz).top (p := ((v, i.top v), u)) hv rfl hu
  cd y hy :=
    (H.at_K hy.1).cd_covered ((H.at_K hy.1).balanced.covered hy.2) hy.2.2.2
  margin := ⟨_, H.balanced.margin, H.good.mono fun _ h =>
    ⟨h.cell_solves hk H.ready, H.ready.post_proper _, h.result_proper,
      fun u _ => H.ready.paid _ _ u, fun _ _ _ _ => rfl⟩⟩

end Trial

end Scale

lemma Adapts.result {D : Design} {l : Filter (Scale D)} {s : Scale D → Solution} {k n}
    (H : Adapts k l s) (h : Approach n l) (x : Param × Sky)
    (hz : x.1 ∈ K) (hw : x.2.1 < 1) (hu : x.2.2 ≠ 0) :
    TendsCAt k l (fun i y => (i.result (s i) y.1).pack y.2)
      (fun y => (Sch.faceRest D.m).pack y.2) x := by
  have e : ∀ z, (Sch.faceRest D.m).pack z = (D.m, 0, 0) :=
    fun _ => Prod.ext (Sch.mass_zero _ _) rfl
  simp only [e]
  exact (tendsCAt_fst.andThen (h.mass _)).prodMk
    (tendsCAt_fixed.prodMk ((H.end_tends h x hz hw hu).clm (State.ψL 4)))

namespace Scale
variable {D : Design} {i : Scale D} {s : Solution} {k : ℕ}

/-! ### Starting data -/

namespace Ready
variable (H : i.Ready (k + 1))
include H

lemma enter : i.c.face.Ready k 1 (1, 0) := by
  have hb : i.c.face.bill = fun _ => (i.c.ε, 0, 0) :=
    funext fun _ => Prod.ext rfl (Prod.ext rfl (H.composed.left _))
  refine ⟨⟨hb ▸ cash_mass _, H.good.inlet.spin⟩,
    fun p => Sch.rest i.c.ε p.w, fun x hx => ?_⟩
  have hw : x.w < (2 * D.m)⁻¹ := by
    rw [show x.w = 0 from hx.2.2]
    exact inv_pos.mpr (mul_pos (by norm_num) D.pos)
  filter_upwards [continuousAt_fst.snd.eventually (gt_mem_nhds hw)] with p hp
  refine ⟨Sch.cd_rest contDiffAt_const contDiffAt_fst.snd, fun h => ⟨?_, ?_, ?_⟩⟩
  · change FullAt 1 (fun q => tilt level (q.v, q.u)) _ _
    simp only [tilt_level]
    exact Sch.fullAt_rest _ h.2.2
  · intro _
    exact (H.quiet _ ⟨h.2.1, le_of_lt hp⟩ _ h.2.2).symm
  · intro e
    change _ = broadcast 1 level 0 0 i.c.face.bill _
    rw [hb, show p.w = 0 from e]
    exact (Sch.broadcast_rest _ h.2.2 _ _).symm

lemma approx {W : ℝ} (hw : W < 2) :
    Face.Approximates k K W (1, 0) (atTop : Filter ℕ)
      (fun _ _ => i.c.face) (fun _ => i.c.face) := by
  have hg := H.good.lower (Nat.le_succ k)
  have cd : Face.CD k K W (fun _ => i.c.face) :=
    fun _ _ _ hv hu => contDiffAt_const.prodMk (contDiffAt_const.prodMk
      ((hg.inlet.cd ⟨hv.1, hv.2.trans hw.le⟩ hu).comp _ contDiffAt_snd))
  exact .refl cd (.of_forall fun _ => H.enter)

lemma smooth (z : Param) : Front.Smooth k (fun _ => i.seed) z := by
  apply Front.smooth_graph
  intro y hy
  exact (((H.good.edge hy).inv (H.good.bound hy).1.ne').comp (z, y) contDiffAt_snd).of_le
    (show (k : ℕ∞ω) + 1 ≤ ↑(k + 1 : ℕ) by simp)

end Ready

/-! ### A jump from the starting data to post -/

abbrev Oracle (q : ℕ) := Cargo → ℝ → Tilt → Beam →ₗ[ℝ] V q

variable {q : ℕ}

def Silent (read : Oracle q) (i : Scale D) (d : Cue Param) :=
  ∀ z, read i.c d.T d.L (d.S z) = 0

/-- Exact metadata about stage a (with the readings taken
on d, which may include extra quiet time). -/
structure Note (read : Oracle q) (i : Scale D) (a : Stage) (d : Cue Param) : Prop where
  cargo : a.cargo = i.c
  affine : a.cue.IsAffine
  silent : Silent read i d
  mass : ∀ᶠ z in 𝓝ˢ K, ∀ u : Q, u ≠ 0 → (a.face z).mass u = i.mass z

private lemma Note.wait {a b : Stage} {read : Oracle q}
    (h : Note read i a (a.cue.concat i.cue))
    (hd : a.Changes b K i.cue i.cue) :
    Note read i b b.cue := by
  refine ⟨hd.cargo.trans h.cargo, hd.cue.symm ▸ h.affine.concat i.cue_affine,
    hd.cue.symm ▸ h.silent, ?_⟩
  filter_upwards [h.mass, hd.mass] with z hz hz' u hu
  rw [hz' _ hu]
  change (a.face z).mass u + ∫ v in 0.._, flux _ 0 (v, u) = _
  simp only [flux_zero, Pi.zero_apply, intervalIntegral.integral_zero, add_zero, hz u hu]

section Play
variable (i) (d : Duet q level (fun _ => 1) (fun _ => 1))

private def play : Cue (Param × V (2 * q + 1)) :=
  ⟨1, level, fun p => d.play p.2 (i.amp p.1) 0⟩

private lemma play_good : (play i d).Good (K ×ˢ d.safe) :=
  d.good (c := Prod.snd) (a := i.amp ∘ Prod.fst) (b := fun _ => 0)
    (.of_forall fun _ => ⟨contDiffAt_snd, (i.amp_cd _).comp _ contDiffAt_fst,
      contDiffAt_const⟩)

private lemma play_affine (v) : ((play i d).atChoice v).IsAffine := by
  intro b y z
  simpa only [← amp_affine, sub_self, mul_zero, add_zero] using!
    d.affine v (i.amp (0, y)) (i.amp (1, y)) 0 0 b z

private lemma play_mass {v} (hv : v ∈ d.safe) (z) {u} (hu : u ≠ 0) :
    (i.c.face.jump (play i d) (z, v)).mass u = i.mass z := by
  change i.c.ε + energy level (d.play v (i.amp z) 0) u = i.c.ε + i.amp z ^ 2
  rw [d.energy hv _ _ u hu, mul_one, mul_one, sq (0 : ℝ), zero_mul, add_zero]

private lemma play_silent (read : Oracle q) (r : ℝ) :
    ∃ v ∈ d.safe, Silent read i ((((play i d).atChoice v).pulse r).concat i.cue) := by
  -- Duration and tilt do not depend on the choice.
  let composite := ((((play i d).atChoice 0).pulse r).concat i.cue)
  obtain ⟨v, hv, h⟩ := d.kill ((read i.c composite.T composite.L).comp (compress r))
  refine ⟨v, hv, fun z => ?_⟩
  rw [show ((((play i d).atChoice v).pulse r).concat i.cue).S z
       = compress r (d.play v (i.amp z) 0) from funext fun _ => add_zero _]
  exact h _ _

end Play

/-! ### Stages at fixed scale -/

namespace Trial
variable [SupportAPI] [EvolutionAPI] [CellAPI] {g : Param → Front}

private lemma jump (hk : 3 ≤ k) (H : i.Trial (needStep k) s)
    (hr : (i.cell s).Rides i.cue K (fun _ => i.seed) g) (read : Oracle q) :
    ∃ t, Series D.B K k (1, 0) (i.top 0) i.post (fun _ => i.seed) t ∧
      ∀ᶠ j in atTop, Note read i (t j) ((t j).cue.concat i.cue) := by
  -- Widen the witness slightly, so the pulse can taper.
  have hs := H.small 0 ⟨le_rfl, H.balanced.T.le⟩
  have wide := SupportAPI.widen
    (H.valid (le_trans (by decide) (hk.trans (needStep_ge _)))) compact_K
  obtain ⟨t, ht, ht', hv⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually
    ((gt_mem_nhds (sub_pos.mpr hs)).and wide)).exists
  have hw : i.top 0 + t < 2 := add_lt_of_lt_sub_left ht'
  have reg : RegularForPulse (needStep k) K (i.top 0 + t) (fun _ => i.c.face) :=
    .inr ⟨_, _, _, _, hv, le_rfl, fun _ => rfl⟩

  -- The seed fits at the start of the ideal slab.
  have ride := (hr.self_of_nhdsSet _ zero_mem_K).1
  have station : Stationed i.seed (i.top 0) := by
    have clear := ride.clear _ left_mem_uIcc
    rw [Ham.advance_self] at clear
    exact ⟨ride.toCross.initial, clear⟩

  -- Pick plays for a sequence of pulse widths; extract a limit.
  obtain ⟨d⟩ := duet q pleasant_level Chroma.one Chroma.one
  obtain ⟨r, hr⟩ := exists_seq_tendsto (𝓝[≠] (0 : ℝ))
  choose u hu hsil using fun j => play_silent i d read (r j)
  obtain ⟨v, hv, φ, hφ, htend⟩ := d.isCompact.tendsto_subseq hu

  have adv := advance_jump (d := play i d) compact_K hk (H.ready.approx hw)
    (fun z _ => ((H.ready.smooth z).of_le (Nat.cast_le.mpr (needStep_ge k))).tends)
    (.of_forall fun _ => .of_forall fun _ => station.1.sphere)
    d.isCompact htend (.of_forall fun _ => hu _) (play_good i d) rfl
    (hr.comp hφ.tendsto_atTop)
    (H.balanced.top_pos H.balanced.T.le) (lt_add_of_pos_right _ ht)
    hw (.of_forall fun _ => H.ready.enter.toProper) reg (fun _ _ => station)
  obtain ⟨a, ha, hn⟩ := adv.first H.ready.mem
    (H.ready.good.lower ((needStep_ge k).trans (Nat.le_succ _))) H.ready.composed
  refine ⟨a, ha.congr (.of_forall fun _ _ hz =>
    Prod.ext (play_mass i d hv _ hz) rfl), ?_⟩
  filter_upwards [hn] with j hj
  obtain ⟨hc, hd, hm⟩ := hj
  exact ⟨hc, hd.symm ▸ (play_affine i d _).pulse _, by rw [hd]; exact hsil _,
    hm.mono fun _ hz _ hx => (hz _ hx).trans (play_mass i d (hu _) _ hx)⟩

lemma reach [JoinAPI] (hk : 3 ≤ k) (H : i.Trial (needStep (needStep k)) s)
    (hr : (i.cell s).Rides i.cue K (fun _ => i.seed) g) (read : Oracle q) :
    ∃ t, Series D.B K k (1, 0) 0.9 (i.result s) g t ∧
      ∀ᶠ j in atTop, Note read i (t j) (t j).cue := by
  rw [← i.top_end]
  have hk' := hk.trans (needStep_ge k)
  have le := needStep_ge (needStep k)
  obtain ⟨a, ha, hn⟩ := H.jump hk' hr read
  have hv := (H.valid (le_trans (by decide) (hk'.trans le))).lower le
  obtain ⟨t, ht, hd⟩ := Series.steady compact_K hk ha hv
    (H.result_cd.weaken le Subset.rfl le_rfl) H.small hr
  exact ⟨t, ht, (hn.and hd).mono fun _ h => h.1.wait h.2⟩

end Trial

end Scale
end

/-! ## Following the edge

The old edge, expressed as graph in the adapted radius x, has a
nontrivial round limit: the old edge is nearly at a fixed radius in
ordinary gauge, but its distance to the horizon radius of the patch
depends on the parameter. This dependence survives propagation
through the patch. At the final cut it is still there even when
transforming back to ordinary gauge. -/

section

variable {D : Design}

private lemma red_x {x} (hx : x ∈ Red.range) : x ∈ Ioo 1.8 4 :=
  ⟨lt_trans (by norm_num) hx.1, hx.2.trans (by norm_num)⟩

private lemma red_t {t : ℝ} (ht : t ∈ Icc 0 1) : t ∈ Ico 0 1.02 :=
  ⟨ht.1, ht.2.trans_lt (by norm_num)⟩

private lemma red_box {t x : ℝ} {u : Q} (ht : t ∈ Icc 0 1)
    (hx : x ∈ Red.range) (hu : u ≠ 0) :
    ((t, x⁻¹), u) ∈ box.set :=
  box_mem (Ico_subset_Icc_self (red_t ht)) (Ioo_subset_Icc_self (red_x hx)) hu

private lemma Design.model (D : Design) :
    Red.Model D.m D.ref.lapse D.ref.model := by
  intro t ht x hx u hu p Y Z
  have hp := red_box ht hx hu
  have hw := box_w hp
  have gl := D.sound.ok.lapse
  have eq : D.ref.lapse • Y = quad 1 0 0
      (((3 - x) ^ 2 * x⁻¹ ^ 2 / (2 * D.m - t * (3 - x)) : ℝ) : ℂ) := by
    have hd : D.ref.d = 1 := sub_zero _
    have hv : D.ref.V t = t := by rw [Patch.V, hd, one_mul]; exact zero_add _
    dsimp only [Y]
    rw [D.sound.ok.model_Y hw, Patch.radius, show (Pt.w p)⁻¹ = x from inv_inv _,
      show Pt.v p = t from rfl, hd, mul_one, hv, div_eq_mul_inv]
    rfl
  refine ⟨D.sound.model_cd (box_more hp), D.sound.ok.model_good hw (D.sound.r hp),
    ?_, ?_, D.ref.model_Z p, ?_⟩
  · exact (smul_eq_zero.mp (congrFun eq 1)).resolve_left gl.ne'
  · exact (smul_eq_zero.mp (congrFun eq 2)).resolve_left gl.ne'
  · have h := congrArg Complex.re (congrFun eq 3)
    rw [quad_3, Complex.ofReal_re, Pi.smul_apply, Complex.smul_re, smul_eq_mul] at h
    rw [mul_comm _ (x ^ 2), mul_assoc,
      h, ← mul_div_assoc, mul_left_comm (x ^ 2),
      inv_pow, mul_inv_cancel₀, mul_one]
    exact pow_ne_zero _ (lt_trans (by norm_num) hx.1).ne'

namespace Scale
variable (i : Scale D)

/-- Old edge in adapted coordinates at the start. -/
def start (z : Param) : Front :=
  .graph (fun n => 3 - (i.c.depth D.m i.h n + i.offset z) / i.ratio z)

def ham (s : Solution) (z : Param) : Ham :=
  engine 1 (fun _ => (i.P z).lapse) (s z)

def finish (s : Solution) (z : Param) : Front :=
  ((i.ham s z).advance 0 (i.start z) 1).affine (2 * i.mass z - 3) 1

def Cross (s : Solution) (z : Param) : Prop :=
  (i.ham s z).Cross 0 (i.start z) 1 ∧
    (i.ham s z).Clear 0 (i.start z) 1 {w | w.2.2.1 ∈ Red.range}

namespace Balanced
variable {i} {z : Param} (h : i.Balanced z)
include h

lemma start :
    (i.start z).affine ((i.clock z).a 0) ((i.clock z).b 0) = i.seed := by
  rw [Scale.start, Front.affine_graph]
  refine Front.graph_congr (s := fun n => (i.c.edge n)⁻¹) (fun y hy => ?_)
  let b := (i.P z).b
  change 2 * i.mass z - 3 * b + b * _ = _
  rw [Cargo.depth, dir_eq hy, offset, ratio, ← add_div,
    div_div_div_cancel_right₀ h.hp.ne', mul_sub, mul_div_cancel₀ _ (i.b_pos _).ne']
  ring

variable {v x : ℝ} (hv : v ∈ Icc 0 i.T) (hx : x ∈ Red.range)
include hv hx

lemma afloat :
    i.radius z v x ∈ Ioo 1.8 2.2 ∧ (i.radius z v x)⁻¹ < i.top v := by
  have hr : i.R v < i.radius z v x :=
    (h.R_below hv.2).trans_lt
      (h.sound.ok.radius_mono _ _ (lt_trans (by norm_num) hx.1))
  refine ⟨?_, inv_strictAnti₀ (zero_lt_one.trans (h.R_pos hv.2)) hr⟩
  have hhi := h.mass.2.trans h.hi
  have hr' := rise_pos (i.mass z) i.T v
  have hub := ((rise_mono h.m_pos _).monotone hv.2).trans_eq (rise_end ..)
  rw [h.radius_eq]
  constructor
  · linarith only [h.m_lo, mul_lt_mul_of_pos_left hx.1 hr', hub]
  · linarith only [hhi, mul_lt_mul_of_pos_left hx.2 hr', hub]

omit hv hx in
lemma x_old (v x u) :
    (i.clock z).old ((v, (i.radius z v x)⁻¹), u) = x :=
  (h.sound.ok.radius_mono i.T v).injective
    ((h.sound.ok.radius_old i.T ((v, (i.radius z v x)⁻¹), u)).trans (inv_inv _))

lemma central {u} (hu : u ≠ 0) :
    (i.P z).Central i.T ((v, (i.radius z v x)⁻¹), u) :=
  ⟨inv_pos.mpr (lt_trans (by norm_num) (h.afloat hv hx).1.1),
    by
      change (i.clock z).old _ ∈ _
      rw [h.x_old]
      exact red_x hx,
    red_t (h.time hv), hu⟩

end Balanced

namespace Adapted
variable [EngineAPI] {i} {k : ℕ} {s : Solution} {z : Param}
  (H : i.Adapted k s z)
include H

/-- Exact change of speed in the central region. -/
private lemma engine_eq {p : Pt} (hp : (i.P z).Central i.T p)
    {n : V 3} (hn : AP.n p.u = hat n) (ξ : V 3) :
    let c := i.clock z
    let x := c.old p
    engine 1 (fun _ => 1) (i.field s z) (p.v, n, p.w⁻¹, c.b p.v • ξ) =
      c.da p.v + c.db p.v * x +
        c.b p.v * c.τ p.v * i.ham s z (c.T p.v, n, x, ξ) := by
  intro c x
  have ho := H.balanced.sound.ok
  have g : (c.slot p).Valid := (hp.regular ho).valid
  have hl : (c.slot p).lapse (i.P z).lapse = 1 :=
    congrFun (ho.lapse_one i.T) p
  rw [EngineAPI.engine_eq _ (fun _ _ _ _ => rfl) H.equiv hp.u hn,
    ham, EngineAPI.engine_eq _ (fun _ _ _ _ => rfl) H.solves.equiv hp.u hn]
  rw [inv_inv, show ((p.v, p.w), p.u) = p from rfl, H.exact_act hp]
  have e := g.speed (l := (i.P z).lapse) 1 p.u (H.solves.onSet _ hp.mem).full.good ξ
  rw [hl] at e
  exact e

omit H [EngineAPI] in
private lemma cell_ham :
    (i.cell s).ham 1 i.cue z = engine 1 (fun _ => 1) (i.field s z) := by
  rw [Cell.ham, cue_lapse]
  rfl

private lemma change (hk : 3 ≤ k) {v x} (hv : v ∈ Icc 0 i.T)
    (hx : x ∈ Red.range) {n : V 3} (hn : n ≠ 0) (ξ : V 3) :
    let c := (i.P z).clock i.T
    let G := (i.cell s).ham 1 i.cue z
    let y := (v, n, c.a v + c.b v * x, c.b v • ξ)
    ContDiffAt ℝ 3 G.val y ∧
    G y = deriv c.a v + deriv c.b v * x +
      c.b v * deriv c.T v * i.ham s z (c.T v, n, x, ξ) := by
  have h := H.balanced
  have eq : i.radius z v x = _ := h.sound.ok.radius_eq i.T v x
  have hpos := lt_trans (by norm_num : (0 : ℝ) < 1.8) (h.afloat hv hx).1.1
  dsimp only
  rw [← eq, cell_ham]
  constructor
  · refine EngineAPI.engine_cd _ (by decide) hpos.ne' hn _ ?_
    intro u hu p
    have hp := h.central hv hx hu
    exact ⟨H.central_good hp, contDiffAt_const, ((H.cd (.inr hp)).comp p
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by exact_mod_cast hk)⟩
  · rw [((i.P z).da ..).deriv, ((i.P z).db ..).deriv, ((i.P z).dt ..).deriv]
    have e := H.engine_eq (h.central hv hx (spinor_ne_zero hn))
      ((n_spinor hn).trans (ite_eq_right hn).symm) ξ
    dsimp only [Pt.w] at e
    rw [h.x_old, inv_inv] at e
    exact e

/-- Convert successful crossings from adapted to ordinary gauge.
The hypothesis will follow from stability *in adapted gauge*. -/
lemma ride [RedAPI] (hk : 3 ≤ k) (hc : i.Cross s z) :
    let G := (i.cell s).ham 1 i.cue z
    G.Ride 0 i.seed i.T i.top ∧ G.advance 0 i.seed i.T = i.finish s z := by
  intro G
  have h := H.balanced
  let c := i.clock z
  have ord {v} : v ∈ uIcc 0 i.T → v ∈ Icc 0 i.T := by rw [uIcc_of_le h.T.le]; exact id
  have ht {v} (hv : v ∈ uIcc 0 i.T) : c.T v ∈ uIcc (0 : ℝ) 1 :=
    Icc_subset_uIcc (h.time (ord hv))
  obtain ⟨cross, path⟩ := RedAPI.gauge (H' := G) hc.1 isOpen_Ioo hc.2
    c.T c.a c.b (i.clock_zero z)
    (fun _ hv => ⟨ht hv, (rise_pos ..).ne', ((i.P z).dt ..).differentiableAt,
      ((i.P z).da ..).differentiableAt, ((i.P z).db ..).differentiableAt⟩)
    (fun _ hv _ hn _ hx => H.change hk (ord hv) hx hn)
  rw [← h.start]
  refine ⟨⟨cross, fun v hv y => ?_⟩, ?_⟩
  · rw [path v hv, Front.affine_run]
    let x := ((i.ham s z).advance 0 (i.start z) (c.T v) y).2.1
    have hx : x ∈ Red.range := hc.2 _ (ht hv) y
    change c.a v + c.b v * x ∈ _ ∧ _
    have eq : c.a v + c.b v * x = i.radius z v x := (h.sound.ok.radius_eq ..).symm
    exact eq.symm ▸ h.afloat (ord hv) hx
  · have b : c.b i.T = 1 := rise_end ..
    have a : c.a i.T = 2 * i.mass z - 3 := by
      change 2 * i.mass z - 3 * c.b i.T = _
      rw [b, mul_one]
    have t : c.T i.T = 1 := h.sound.ok.clock_end i.T
    rw [path _ right_mem_uIcc, a, b, t]
    rfl

end Adapted

lemma Trial.rides [EngineAPI] [RedAPI] {i : Scale D} {k : ℕ} {s : Solution}
    (H : i.Trial k s) (hk : 3 ≤ k) (hc : ∀ᶠ z in 𝓝ˢ K, i.Cross s z) :
    (i.cell s).Rides i.cue K (fun _ => i.seed) (i.finish s) := by
  filter_upwards [H.good, hc] with z h hc using h.ride hk hc

end Scale

def Design.goal (D : Design) (z : Param) : Front :=
  .round (Red.radius D.m (D.β z))

variable {k n j : ℕ} {l : Filter (Scale D)} {s : Scale D → Solution}

/-! ### Edge stability -/

private lemma Approach.start (h : Approach n l) (hk : k + 1 ≤ n) (z : Param) :
    Front.Tends k l Scale.start (fun y => .round (3 - D.target y)) z := by
  simp only [← Front.graph_const]
  apply Front.tends_graph
  intro y hy
  have hd := tendsCAt_snd (p := (z, y)) |>.andThen
    ((h.depth hy).of_le (show (k : ℕ∞ω) + 1 ≤ n by exact_mod_cast hk))
  exact tendsCAt_fixed.sub (((hd.add (tendsCAt_fst.andThen (h.offset z))).div
    (tendsCAt_fst.andThen (h.ratio z)) one_ne_zero).congr (.of_forall fun _ => rfl) (by simp))

namespace Adapts
variable [RedAPI] (H : Adapts j l s) (h : Approach n l)
  (hn : k + 1 ≤ n) (hk : 2 ≤ k) (hj : k + 1 ≤ j)
include H h hn hk hj

private lemma propagate {z} (hz : z ∈ K) :
    (∀ᶠ x in l ×ˢ 𝓝 z, x.1.Cross (s x.1) x.2) ∧
      Front.Tends k l (fun i => i.finish (s i)) D.goal z := by
  obtain ⟨cross, tends⟩ := RedAPI.stable (k := k) (Li := fun i q _ => (i.P q).lapse) (si := s)
    (by exact_mod_cast hk) (WithTop.coe_le_coe.mpr le_top) D.hm D.model (D.beta_near hz)
    (fun _ ht _ hx _ hu => ⟨tendsCAt_fst.andThen (h.lapse _),
      (H.tends _ ⟨hz, red_box ht hx hu⟩).of_le (by exact_mod_cast hj)⟩)
    (h.start hn z)
  refine ⟨cross.mono (fun _ h => h (Front.onSphere_graph _)), ?_⟩
  have eq : D.goal = fun q =>
      (Front.round (3 - Red.U D.m (D.β q) 1)).affine (2 * D.m - 3) 1 := by
    funext q
    rw [Front.affine_round, one_mul, ← add_sub_assoc, sub_add_cancel]; rfl
  rw [eq]
  exact tends.affine ((tendsCAt_fixed.mul (h.mass _)).sub tendsCAt_fixed) tendsCAt_fixed

lemma cross : ∀ᶠ x in l ×ˢ 𝓝ˢ K, x.1.Cross (s x.1) x.2 :=
  compact_K.mem_prod_nhdsSet_of_forall (fun _ hz => (H.propagate h hn hk hj hz).1)

lemma finish {z} (hz : z ∈ K) :
    Front.Tends k l (fun i => i.finish (s i)) D.goal z :=
  (H.propagate h hn hk hj hz).2

end Adapts

end

/-! ## Composing limits

Two limits: at fixed scale, the end data of an ideal experiment are
reachable. Along the scale filter, these ideal end data converge. Compose
the limits, retaining the exact constraints, then take a diagonal
sequence.

One subtlety: at fixed scale the end face approximants need only
converge on *some* neighborhood. We post-process the approximation
(using Block padding) so as to get convergence on a *fixed* depth
interval. This works because the validity conditions on the stage use
the face physically only through some (possibly smaller) margin,
and we have control of the ideal faces on the fixed interval. -/

variable {D : Design} {q k : ℕ} {i : Scale D} {read : Scale.Oracle q}

private structure Lands (k : ℕ) (i : Scale D) (read : Scale.Oracle q) (a : Stage) : Prop where
  valid : a.Valid D.B k
  finish : a.cue.finish = (1, 0)
  top : a.cell.top a.cue.T = 0.9
  note : Scale.Note read i a a.cue
  slope : 0 < i.slope
  ready : ∀ z ∈ K, (a.face z).Ready k 1 (1, 0)

private lemma lands {a : Stage}
    (hp : 0 < i.h) (hv : a.Valid D.B k K) (hf : a.cue.finish = (1, 0))
    (ht : a.cell.top a.cue.T = 0.9) (hn : Scale.Note read i a a.cue)
    {X : Param → Face} (hx : a.cell.Valid k K a.cue (fun _ => a.cargo.face) X)
    (hr : ∀ z ∈ K, (X z).Ready k 1 (1, 0)) :
    Lands k i read {a with face := X} := by
  have sub := params_interior.trans interior_subset
  refine ⟨⟨hv.mem, hv.good, hv.composed, hv.start, hx.shrink sub, hv.small,
    hv.rides.filter_mono (nhdsSet_mono sub)⟩, hf, ht,
    ⟨hn.cargo, hn.affine, hn.silent, ?_⟩, i.slope_pos hp, hr⟩
  filter_upwards [hv.plays.paid, hx.paid, hn.mass] with z ha hb hm u hu
  exact (congrArg Prod.fst ((hb _ hu).symm.trans (ha _ hu))).trans (hm u hu)

private def faces := interior K ×ˢ Iio (1 : ℝ) ×ˢ {u : Q | u ≠ 0}
private def labels := interior K ×ˢ {y : V 3 | y ≠ 0}

private lemma open_faces : IsOpen faces :=
  isOpen_interior.prod (isOpen_Iio.prod (isOpen_ne_fun continuous_id continuous_const))

private lemma open_labels : IsOpen labels :=
  isOpen_interior.prod (isOpen_ne_fun continuous_id continuous_const)

private def pack (x : Param → Face) (z : Param × Sky) := (x z.1).pack z.2
private def run (f : Param → Front) (z : Param × V 3) := f z.1 z.2

private lemma run_tends {ι : Type} {l : Filter ι} {f} {F : ι → Param → Front}
    (h : ∀ z ∈ K, Front.Tends k l F f z) :
    TendsCOn k l (fun i => run (F i)) (run f) labels := by
  intro z hz
  have d : ContDiffAt ℝ k (fun z => (z.1, hat z.2)) z :=
    contDiffAt_fst.prodMk ((smooth_hat hz.2).comp _ contDiffAt_snd)
  have e := d.tendsCAt.andThen (h _ (interior_subset hz.1) _ (rad_hat z.2))
  exact e.congr (.of_forall fun _ => Front.radial ..) (.of_forall fun _ => Front.radial ..)

section
variable [SupportAPI] [EvolutionAPI] [JoinAPI]
  [EngineAPI] [RedAPI] [CellAPI]

-- Arrange the approximants so as to converge on fixed open sets.

private lemma inner {s : Solution} (hk : 3 ≤ k)
    (H : i.Trial (needStep (needStep k)) s) (hc : ∀ᶠ z in 𝓝ˢ K, i.Cross s z)
    (read : Scale.Oracle q) :
    ∃ a : ℕ → Stage,
      (∀ᶠ j in atTop, Lands k i read (a j)) ∧
      TendsCOn k atTop (fun j => pack (a j).face) (pack (i.result s)) faces ∧
      TendsCOn k atTop (fun j => run (a j).front) (run (i.finish s)) labels := by
  have hle := (needStep_ge k).trans (needStep_ge _)
  obtain ⟨t, ht, hn⟩ := H.reach hk (H.rides (hk.trans hle) hc) read
  obtain ⟨X, hx, hs, hv⟩ := ht.approx.pad compact_K (by norm_num)
    (H.good.mono fun _ h => h.result_proper) (D := Iio 1)
    (fun _ hz _ hw hu => ((H.at_K hz).result_cd hw hu).of_le (Nat.cast_le.mpr hle))
  refine ⟨fun j => {t j with face := X j}, ?_,
    fun z hz => (hs _ ⟨interior_subset hz.1, hz.2⟩).self_of_nhds, run_tends ht.front⟩
  filter_upwards [ht.valid, hn, hx.ready.curry] with j v n r
  exact lands H.ready.small.1 v.1 v.2.1 v.2.2 n (hv _ v.2.2 v.1.plays) r.self_of_nhdsSet

-- We can now compose the two limits.

private lemma glue {n} {l : Filter (Scale D)} [l.NeBot] {s : Scale D → Solution}
    (hk : 3 ≤ k) (hn : needStep (needStep k) + 1 ≤ n)
    (h : Approach n l) (H : Adapts (needStep (needStep k)) l s)
    (read : Scale.Oracle q) :
    ∃ a : Scale D × ℕ → Stage,
      (∀ᶠ j in l.curry atTop, Lands k j.1 read (a j)) ∧
      TendsCOn k (l.curry atTop) (fun j => pack (a j).face)
        (pack (fun _ => Sch.faceRest D.m)) faces ∧
      TendsCOn k (l.curry atTop) (fun j => run (a j).front) (run D.goal) labels := by
  have hle : k + 1 ≤ needStep (needStep k) :=
    ((Nat.le_add_right _ 4).trans (EvolutionAPI.need_ge _)).trans (needStep_ge _)
  have hkn := hle.trans ((Nat.le_succ _).trans hn)
  have hk2 : 2 ≤ k := le_trans (by decide) hk
  have trials : ∀ᶠ i in l, i.Trial (needStep (needStep k)) (s i) := by
    filter_upwards [h.ready, H.regular.curry] with i r g
    exact ⟨{r with good := r.good.lower hn}, g⟩
  have steps := ((trials.and (H.cross h hkn hk2 hle).curry).mono fun i hi =>
    inner hk hi.1 hi.2 read)
  obtain ⟨a, ha⟩ := steps.choice
  refine ⟨fun p => a p.1 p.2,
    eventually_curry_iff.mpr (ha.mono fun _ h => h.1),
    TendsCOn.curry open_faces (f := fun i => pack (i.result (s i))) ?_
      (ha.mono fun _ h => h.2.1),
    TendsCOn.curry open_labels
      (run_tends (fun _ hz => H.finish h hkn hk2 hle hz)) (ha.mono fun _ h => h.2.2)⟩
  intro z hz
  exact (H.result h z (interior_subset hz.1) hz.2.1 hz.2.2).of_le
    (Nat.cast_le.mpr ((Nat.le_succ k).trans hle))

end

private lemma series {i : ℕ → Scale D} {a : ℕ → Stage}
    (hx : TendsCOn k atTop (fun j => pack (a j).face)
      (pack (fun _ => Sch.faceRest D.m)) faces)
    (hf : TendsCOn k atTop (fun j => run (a j).front) (run D.goal) labels)
    (hv : ∀ᶠ j in atTop, Lands k (i j) read (a j)) :
    Series D.B params k (1, 0) 0.9 (fun _ => Sch.faceRest D.m) D.goal a := by
  have hk : K ∈ 𝓝ˢ params := subset_interior_iff_mem_nhdsSet.mp params_interior
  refine ⟨hv.mono (fun _ h => ⟨h.valid, h.finish, h.top⟩), ⟨?_, ?_⟩,
    fun _ hz _ hy => hf _ ⟨params_interior hz, nz hy⟩⟩
  · intro z hz
    have hz' : z ∈ faces := ⟨params_interior hz.1, hz.2.1.2.trans_lt (by norm_num), hz.2.2⟩
    filter_upwards [open_faces.mem_nhds hz'] with y hy using hx y hy
  · filter_upwards [tendsto_fst.eventually hv, tendsto_snd.eventually (eventually_mem_set.mpr hk)]
      with _ h hz using h.ready _ hz

public theorem provider
    [GoursatAPI]
    [SupportAPI] [EvolutionAPI] [JoinAPI]
    [EngineAPI] [RedAPI] [CellAPI] :
    RedshiftAPI := by
  constructor
  intro low
  -- Two strides, plus solving the adapted problem.
  let k := max 3 low
  let j := needStep (needStep k)
  let n := max (j + 1) (GoursatAPI.need j)
  have hk : 3 ≤ k := le_max_left ..
  have hj : k ≤ j := (needStep_ge k).trans (needStep_ge _)
  have hn : j + 1 ≤ n := le_max_left ..
  refine ⟨n, (le_max_right ..).trans (hj.trans ((Nat.le_succ _).trans hn)), ?_⟩
  intro m hm B hB η hη q read
  let D : Design := ⟨B, m, η, hm, hη⟩
  obtain ⟨l, hl, h⟩ := exists_approach (D := D) hB
  obtain ⟨s, H⟩ := h.solve (le_trans (by decide) (hk.trans hj)) (le_max_right ..)
  obtain ⟨a, hv, hx, hf⟩ := glue hk hn h H read

  -- Reduce to a sequence.
  have t : Tendsto Prod.fst (l.curry (atTop : Filter ℕ)) l :=
    tendsto_fst.mono_left curry_le_prod
  obtain ⟨L, _, hle, hv, hx, hf, he, ha, hs⟩ :=
    (hv.coarsen.and (hx.coarsen.and (hf.coarsen.and ((h.epsilon.comp t).coarsen.and
      (((h.amp 0).comp t).coarsen.and (h.slope.comp t).coarsen))))).exists
  have : L.NeBot := neBot_curry.mono hle
  obtain ⟨r, hr⟩ := exists_seq_tendsto L
  have hv := hr.eventually hv
  refine ⟨a ∘ r, fun j => (r j).1.amp 0, fun j => (r j).1.slope,
    (series (fun _ hz => (hx _ hz).reindex hr) (fun _ hz => (hf _ hz).reindex hr) hv).lower
      (le_max_right ..),
    (he.comp hr).congr' (hv.mono fun _ h => congrArg Cargo.ε h.note.cargo.symm),
    ha.comp hr, hs.comp hr, ?_⟩
  filter_upwards [hv] with j v
  simp only [Function.comp_apply, v.note.cargo]
  refine ⟨v.slope, v.note.affine, v.note.silent, ?_⟩
  have sub := params_interior.trans interior_subset
  filter_upwards [v.note.mass.filter_mono (nhdsSet_mono sub)] with z hz u hu
  rw [hz _ hu, Scale.mass, Scale.amp_eq]

end Pulse.Redshift
end

namespace Assembly.Main

attribute [scoped instance] BlackHoleFormation.Pulse.Redshift.provider

end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
