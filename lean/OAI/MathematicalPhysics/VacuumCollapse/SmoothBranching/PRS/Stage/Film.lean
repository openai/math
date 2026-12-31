module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage.Pile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.CenterBerth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Wrap.Raw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Installing the Cartesian solution

We assemble the metric and brightness of the effective solution on
the punctured Cartesian spacetime. The placement plan uses a voyage of
static chart data (and a few small widths). We assume that each static
placement admits an actual realization, with the desired temporal
properties, serving as a reference for the low norm comparisons.

The actual installation is done under an open condition on each patch.
Compatibility is exact, in particular at the seam via the DN overlap.
To verify the condition (and the temporal properties), we rely on
first-order control of the charts in the low norm argument, and the
exact scaling compatibility with `Tape.window`.

Finally we use the rate of convergence to the stationary Box
at the asymptotic end, and exact constancy near the tip, to get a
core with the bounds needed by the vacuum construction (`Center.Stage`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Sphere Ultra
open Real (exp)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped Stage.Notation FastInstances FastInstances.Elementwise
sb_fix_matrix

open Glass

variable {j : Plan} {x : V 4} {L : Lamp}
variable {i : Bool} {n : ℕ}

def blank : Lamp := ⟨0, 0⟩

lemma shows_same {f f' : V 4 → ℝ × ℝ} {p p' : Pulse} {σ}
    (e : f =ᶠ[𝓝 x] f') (a : p.Same p' (f x) (f' x)) :
    Shows f x p σ L ↔ Shows f' x p' σ L := by
  have b : beam p (f x) = beam p' (f' x) := by
    funext z; rw [beam, a.f_eq, e.self_of_nhds]; rfl
  unfold Shows Picture area
  rw [frame_congr e, a.q_eq, b, a.R_eq, e.self_of_nhds]

namespace Tape
variable (W : Tape) (j : Plan)

/-- Correct installation on the radial patch (including admissibility
of the EF tag). -/
structure Rad (i : Bool) (x : V 4) (L : Lamp) : Prop where
  zone : W.loc j i x ∈ W.zone i j.S
  shows : Shows (W.loc j i) x (W.center i) (Box.sign i) L

/-- All applicable patches. -/
structure Stamp (x : V 4) (L : Lamp) : Prop where
  blank : x = 0 → L = Stage.blank
  clear : ∀ i, j.Clear i x → W.Rad j i x L
  white : ∀ i, j.White i x → Pale (W.ice j i) x L

open Classical in
/-- Cartesian metric-and-gas installation. -/
def film (x : V 4) :=
  if h : ∃ L, W.Stamp j x L then h.choose else blank

/-- Tape ready, with admissibility on each patch (a priori independently). -/
structure Fit (n : ℕ) : Prop extends W.Ready j.S n where
  clear' : ∀ i x, j.Clear i x → ∃ L, W.Rad j i x L
  white' : ∀ i x, j.White i x → ∃ L, Pale (W.ice j i) x L

variable {W j} {L' : Lamp}

lemma Rad.unique (a : W.Rad j i x L) (b : W.Rad j i x L') : L = L' :=
  a.shows.unique b.shows

/-! ## Compatibility -/

namespace Ready
variable (h : W.Ready j.S n)
include h

lemma tip_pale (m : j.Clear i x) (w : j.White i x)
    (a : W.Rad j i x L) : Pale (W.ice j i) x L :=
  let t := (h.tip w m).1
  pale_of_flat ((h.loc_cd m.field).differentiableAt h.cast_pos)
    ((w.around.and m.around).mono fun _ e => (h.tip e.1 e.2).2)
    (t.trans (by norm_num)).ne
    ((shows_same .rfl (h.floor _ (t.le.trans (by norm_num)))).mp a.shows)

private lemma area_net (i) {s} (b : j.S.band s) :
    area (W.center i) ((W.dial i).tag (W.net j.S i s)) =
      ((exp s.1 * (W.raw i).R (W.net j.S i s))⁻¹) ^ 2 := by
  have d := (h.good i).d_pos s.1
  rw [area, (h.collar_paint i (x := W.net j.S i s) (h.mem_Y i b).1.le).R_eq]
  simp only [Dial.tag, Dial.σ, net, neg_sub, Real.exp_sub, Real.exp_log d,
    paint, Dial.repaint, mul_inv_rev]
  field_simp

private lemma beam_net (i) {s} (b : j.S.band s) (z) :
    beam (W.center i) ((W.dial i).tag (W.net j.S i s)) (z / (W.dial i).a s.1) =
      exp (-s.1) * (W.raw i).f (W.net j.S i s) z := by
  have p := h.collar_top i (x := W.net j.S i s) (h.mem_Y i b).1.le
  have d := (h.good i).d_pos s.1
  rw [beam, (h.above i (le_trans (by norm_num) p.le)).f_eq, Tape.central, (h.good i).f]
  simp only [Dial.tag, Dial.σ, net, neg_sub, Real.exp_sub, Real.exp_log d,
    mul_div_cancel₀ _ ((h.good i).a_ne _), Real.exp_neg]
  field_simp

/-- Both radial patches apply: `loc` is the DN prescription.
Appeal to the exact overlap and the frame comparison. -/
lemma overlap (m : j.Clear i x) (r : j.Clear (!i) x)
    (a : W.Rad j i x L) (b : W.Rad j (!i) x L') : L = L' := by
  have c := m.cut r
  have c' := r.cut (by simpa using m)
  have e := W.both m r
  have e' := W.both r (by simpa using m)
  have z := h.band c
  let d := fderiv ℝ (W.nulls j i) x
  let s := W.nulls j i x
  have ds (v) : fderiv ℝ (W.nulls j (!i)) x v = (d v).swap := by
    rw [W.swap_nulls]
    let f := Fwd.of_df (dx := v) ((h.nulls_cd c).differentiableAt h.cast_pos) rfl
    exact (f.snd.prod f.fst).fd
  refine Picture.dn_unique (s := fun v => (d v).1) (t := fun v => (d v).2)
    (b := (W.dial i).a s.1) (b' := (W.dial (!i)).a s.2)
    a.shows ⟨(h.good i).a_pos _, ?_⟩ b.shows ⟨(h.good _).a_pos _, ?_⟩ (h.pos_H i z)
    (Box.sign_not _) ?_ ?_
  · intro v
    rw [e.fderiv_eq, e.self_of_nhds]
    exact (h.d_dn c v).fd
  · intro v
    rw [e'.fderiv_eq, e'.self_of_nhds, (h.d_dn c' v).fd, ds, W.swap_nulls, h.across_H _ z]
    rfl
  · rw [e'.self_of_nhds, e.self_of_nhds, dn, dn, W.swap_nulls, h.area_net _ z,
      h.area_net _ z.swap]
    exact congrArg (fun u => (u⁻¹) ^ 2) (h.across_R i z)
  · intro v hv
    rw [e'.self_of_nhds, e.self_of_nhds, dn, dn, W.swap_nulls, h.beam_net _ z]
    exact (h.beam_net (!i) z.swap _).trans (h.across_f _ z hv)

end Ready

/-! ## Installation -/

namespace Fit
variable (h : W.Fit j n)
include h

private lemma exists_stamp (x) : ∃ L, W.Stamp j x L := by
  by_cases z : x = 0
  · exact ⟨blank, fun _ => rfl, fun _ m => (m.ne z).elim, fun _ m => (m.ne z).elim⟩
  by_cases s : ∃ i, j.Clear i x
  · obtain ⟨i, m⟩ := s
    obtain ⟨L, a⟩ := h.clear' i x m
    refine ⟨L, fun e => (z e).elim, ?_, ?_⟩
    · intro c l
      rcases show c = i ∨ c = !i by cases c <;> cases i <;> decide with rfl|rfl
      · exact a
      obtain ⟨L', a'⟩ := h.clear' _ _ l
      exact (h.overlap m l a a').symm ▸ a'
    · intro c w
      obtain rfl := w.either (.inl m)
      exact h.tip_pale m w a
  · obtain ⟨i, m|w⟩ := j.cover z
    · exact (s ⟨_, m⟩).elim
    obtain ⟨L, a⟩ := h.white' _ _ w
    refine ⟨L, fun e => (z e).elim, fun _ m => (s ⟨_, m⟩).elim, fun c l => ?_⟩
    rw [w.either (.inr l)]
    exact a

/-- For a Fit tape, the installation works simultaneously. -/
lemma stamp (x) : W.Stamp j x (W.film j x) := by
  rw [film, dite_eq_left (h.exists_stamp x)]
  exact (h.exists_stamp x).choose_spec

lemma zero : W.film j 0 = blank := (h.stamp _).blank rfl

lemma clear (m : j.Clear i x) : W.Rad j i x (W.film j x) :=
  (h.stamp x).clear i m

lemma white (m : j.White i x) : Pale (W.ice j i) x (W.film j x) :=
  (h.stamp x).white i m

lemma laws [DisplayAPI] [CurvatureAPI] (z : x ≠ 0) : Laws (W.film j) x := by
  obtain ⟨i, m|w⟩ := j.cover z
  · have s := (h.zone_open i).mem_nhds (h.clear m).zone
    exact Glass.laws ((h.loc_cd m.field).of_le h.three_le) ((by decide : 2 ≤ 4).trans h.order)
      (mem_of_superset s fun _ k => h.toReady.center k)
      (m.around.mono fun _ l => (h.clear l).shows)
  · exact laws_pale ((h.ice_cd i z).of_le h.three_le)
      (w.around.mono fun _ l => h.white l)

end Fit

/-- Regularity in families, losing one order. -/
lemma Joint.soft {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
    {x : E → V 4} {p : E → V 3} {s : E → ℝ} {F : ℝ → Tape}
    (a : Joint F j.S (n + 1)) (f : ∀ t, (F t).Fit j (n + 1))
    (ne : x z ≠ 0) (c : ContDiffAt ℝ (n + 1 : ℕ) x z)
    (d : ContDiffAt ℝ (n + 1 : ℕ) s z) (e : ContDiffAt ℝ n p z) :
    Lamp.Soft n (fun u => (F (s u)).film j (x u)) p z := by
  have dz := (link (contDiffAt_fst (p := (z, x z))) d).prodMk contDiffAt_snd
  obtain ⟨i, m|w⟩ := j.cover ne
  · exact shows_soft (f := fun u => (F (s u)).loc j i)
      ((c.continuousAt.eventually m.around).mono fun u k => ((f _).clear k).shows)
      (link dz (a.loc_cd _ m.field)) c e a d ((f _).clear m).zone
  · exact pale_soft (M := fun u => (F (s u)).ice j i)
      ((c.continuousAt.eventually w.around).mono fun u k => (f _).white k)
      (link dz (a.ice_cd _ _ ne)) (c.of_le (by norm_cast; omega))

lemma Fit.cont (h : W.Fit j n) (z : x ≠ 0) : ContinuousAt (mat (W.film j)) x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.npos
  exact (Lamp.cd_metric_iff.mp (h.joint_const.soft (fun _ => h)
    z contDiffAt_id (contDiffAt_const (c := 0)) (contDiffAt_const (c := 0))).metric).continuousAt

/-! ## Scaling -/

namespace Ready
variable (h : W.Ready j.S n) (k : ℝ)
include h

lemma scale_rad (m : j.Clear i x) (a : (W.window k).Rad j i x L) :
    W.Rad j i (exp (-k) • x) L := by
  have e := h.scale_loc m.field k
  refine ⟨e.symm ▸ (h.window_zone _ k _).mp a.zone, ?_⟩
  have s : ((W.window k).center i).Same (W.center i) ((W.window k).loc j i x)
      (W.loc j i (exp (-k) • x)) := e.symm ▸ h.window_center i k _
  have ex : exp (-(W.loc j i (exp (-k) • x)).1) =
      exp (-k) * exp (-((W.window k).loc j i x).1) := by
    rw [e, tr, ← Real.exp_add]
    simp
  have b : beam (W.center i) (W.loc j i (exp (-k) • x)) =
      fun z => exp (-k) * beam ((W.window k).center i) ((W.window k).loc j i x) z := by
    funext z; rw [beam, beam, s.f_eq, ex, mul_assoc]
  unfold Shows area
  rw [← s.q_eq, ← s.R_eq, ex, mul_div_assoc, mul_pow, b]
  refine a.shows.scale (Real.exp_pos _)
    ((h.loc_cd (m.scale _).field).differentiableAt h.cast_pos) (b := (k, 0)) ?_
  filter_upwards [m.around] with y l
  rw [h.scale_loc l.field k]
  exact Prod.ext rfl (by simp [tr])

lemma scale_pale (m : j.White i x) (a : Pale ((W.window k).ice j i) x L) :
    Pale (W.ice j i) (exp (-k) • x) L := by
  have e := jac_scale (Real.exp_pos (-k))
    ((h.ice_cd i (m.scale _).ne).differentiableAt h.cast_pos)
    (m.around.mono fun _ l => W.scale_ice j i l.ne k)
  exact ⟨by rw [e]; exact a.det, by rw [e]; exact a.mat, a.dark⟩

end Ready

lemma scale_cancel (k : ℝ) (x : V 4) :
    exp (-k) • (exp k • x) = x := by simp [smul_smul, ← Real.exp_add]

namespace Fit

lemma window (h : W.Fit j n) (k) : (W.window k).Fit j n := by
  have r := h.toReady.window k
  have a : ((W.window k).window (-k)).Fit j n := by
    rwa [window_window, neg_add_cancel, window_zero]
  constructor
  · exact r
  · intro i x m
    have l := m.scale (-k)
    have b := r.scale_rad (-k) l (a.clear l)
    rw [scale_cancel] at b
    exact ⟨_, b⟩
  · intro i x m
    have l := m.scale (-k)
    have b := r.scale_pale (-k) l (a.white l)
    rw [scale_cancel] at b
    exact ⟨_, b⟩

/-- Reading at another scale is exactly reading another window. -/
lemma scale (h : W.Fit j n) (k x) :
    W.film j (exp (-k) • x) = (W.window k).film j x := by
  by_cases z : x = 0
  · rw [z, smul_zero, h.zero, (h.window k).zero]
  obtain ⟨i, m|w⟩ := j.cover z
  · exact (h.clear (m.scale _)).unique (h.scale_rad _ m ((h.window k).clear m))
  · exact (h.white (w.scale _)).unique (h.scale_pale _ w ((h.window k).white w))

end Fit
end Tape

/-! ## Static comparisons -/

def metricOf (J : V 4 → Lamp) : Cyl.Fabric := fun x => (J x).metric

namespace Plan
variable (j : Plan)

/-- Reference pose at phase θ. We require a Cartesian realization
with the temporal properties, not regularity or field equations. -/
structure Pose (θ : ℝ) (J : V 4 → Lamp) : Prop where
  blank : J 0 = Stage.blank
  base : Cyl.Base (metricOf J)
  shows : ∀ {i x}, j.Field i x →
    Shows ((j.F θ).mark i) x ((j.P θ).rad i).pulse (Box.sign i) (J x)
  pale : ∀ {i x}, j.White i x →
    Pale ((j.F θ).snow i) x (J x)
  det : ∀ i x, (jacmat ((j.F θ).snow i) x).det ≠ 0

def Poses : Prop := ∀ θ ∈ Icc (0 : ℝ) 1, ∃ J, j.Pose θ J

end Plan

variable {θ : ℝ} {J : V 4 → Lamp}

namespace Tape

variable {W : Tape}

lemma FlatFrom.eq {b} (f : W.FlatFrom j θ b) (z : θ ∈ Icc (0 : ℝ) 1)
    (h : W.Fit j n) (p : j.Pose θ J) (m : j.Safe θ b x) :
    W.film j x = J x := by
  obtain ⟨l, i, w|⟨c, r⟩⟩ := m
  · have e := (f.ice i w.ne l).fderiv_eq (𝕜 := ℝ)
    have a := h.white w
    exact Pale.unique ⟨by unfold jacmat pd; rw [← e]; exact a.det,
      by unfold jacmat pd; rw [← e]; exact a.mat, a.dark⟩ (p.pale w)
  · have a := h.clear c
    refine Picture.unique ((shows_same (f.loc h.toReady z c.field l r) ?_).mp a.shows)
      (p.shows c.field)
    rw [f.spot h.toReady z c.field l r]
    exact f.same h.toReady z c.field r

lemma Fit.still (h : (Tape.still (j.P 0) 0).Fit j n) (p : j.Pose 0 J) :
    (Tape.still (j.P 0) 0).film j = J := by
  funext x
  by_cases z : x = 0
  · rw [z, h.zero, p.blank]
  obtain ⟨b, m⟩ := j.safe 0 z
  exact (still_flatFrom j 0 b).eq (by simp) h p m

/-- Thus on any compactum, late windows reproduce the last pose. -/
lemma Late.film (d : W.Late j.S (j.P 1)) (h : W.Fit j n) (p : j.Pose 1 J)
    {K : Set (V 4)} (c : IsCompact K) (ne : ∀ x ∈ K, x ≠ 0) :
    ∀ᶠ k in atTop, ∀ x ∈ K, (W.window k).film j x = J x := by
  obtain ⟨b, m⟩ := j.safe_compact 1 c ne
  filter_upwards [d.flatFrom b]
  exact fun k f x l => f.eq (by simp) (h.window k) p (m x l)

end Tape

/-! ## Open conditions on arbitrary windows

With any fixed centering of scale (an arbitrary window), the open
installation conditions hold around standard configurations, and
the installed metric approximates that of the reference pose.
-/

namespace Tape
variable {X : Hy (V 4)} {W : Hy Tape}

namespace Freeze
variable (h : Freeze W j.S n (j.P θ) θ) (p : j.Pose θ J)
include h p

lemma radial (m : j.Field i x) (k : X ⇒ₒ x) :
    Ev (∃ L, W.Rad j i X L) ∧
      ∀ H : Hy Lamp, Ev (W.Rad j i X H) → H.mat ⇒ₒ (J x).mat := by
  have l := h.loc k m
  have v := h.loc_values k m
  have r := ((j.pair θ).frozen _ _ ((j.valid θ).top i _ m.row)).R_pos
  have a : area (W.center i) (W.loc j i X) ⇒ₒ
      area ((j.P θ).rad i).pulse ((j.F θ).mark i x) :=
    ((l.val.fst.neg.map_nhds Real.continuous_exp.continuousAt).div v.R r.ne').pow 2
  obtain ⟨g, s⟩ := (p.shows m).stable k l.deriv v.q a
  refine ⟨?_, fun _ u => s _ _ (u.mono fun w => w.shows)⟩
  filter_upwards [g, h.loc_zone k m]
  exact fun _ t z => (t.make _).imp fun _ w => ⟨z, w⟩

lemma pale (i : Bool) (k : X ⇒ₒ x) (ne : x ≠ 0) :
    Ev (∃ L, Pale (W.ice j i) X L) :=
  (near_det (near_jac (h.ice k i ne).deriv) (p.det _ _)).mono fun t => Pale.make t

lemma metric (f : Ev (W.Fit j n)) (k : X ⇒ₒ x) (ne : x ≠ 0) :
    mat (W.film j) X ⇒ₒ mat J x := by
  obtain ⟨i, m|w⟩ := j.cover ne
  · exact (h.radial p m.field k).2 _
      ((f.and (k.ev m.around)).mono fun e => e.1.clear e.2)
  · exact ((p.pale w).stable (h.ice k i ne).deriv).2 _
      ((f.and (k.ev w.around)).mono fun e => e.1.white e.2)

end Freeze

/-- Control retained on *all* windows. -/
def Paced (W : Hy Tape) (j : Plan) (n : ℕ) : Prop :=
  ∀ k : Hy ℝ, ∃ θ, Freeze (W.window k) j.S n (j.P θ) θ

namespace Paced
open Ultra.Extensions
variable (h : Paced W j n)
include h

lemma ready : Ev (W.Ready j.S n) := by
  obtain ⟨θ, t⟩ := h 0
  simpa only [window_zero] using t.ready

omit h in
private lemma cluster {a b : ℝ} (m : Ev (X ∈ port i ∧ rod i X ∈ Icc a b)) :
    ∃ x : V 4, x ∈ port i ∧ rod i x ∈ Icc a b ∧ exp (stern i X) • X ⇒ₒ x := by
  have c : IsCompact {v : V 3 | rad v ∈ Icc a b} :=
    (isCompact_rad_le b).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
      (fun _ l => l.2)
  obtain ⟨v, r, z⟩ := c.exists_near (x := sp (outof i X)) m.right
  have g : Continuous (fun v => into i (tx 0 v)) :=
    (contDiff_into i).continuous.comp
      ((txCLE 3).continuous.comp (continuous_const.prodMk continuous_id))
  refine ⟨_, into_mem i (tx 0 v), by simpa [rod] using r, (z.map_nhds g.continuousAt).congr ?_⟩
  filter_upwards [m.left] with _ l
  have e : tx 0 (sp (outof i X)) = outof i (exp (stern i X) • X) := by
    rw [outof_exp_smul l]
    conv_rhs => lhs; rw [← tx_sp (outof i X)]
    rw [← tx_sub, stern, sub_self, sub_zero]
  rw [e, into_outof ((smul_mem_port _ (Real.exp_pos _) _).mpr l)]

variable (all : j.Poses)
include all

lemma radial (m : Ev (j.Clear i X)) : Ev (∃ L, W.Rad j i X L) := by
  obtain ⟨x, a, ⟨l, u⟩, k⟩ := cluster (m.mono fun g => ⟨g.mem, g.span.1.le, g.span.2.le⟩)
  obtain ⟨θ, t⟩ := h (stern i X)
  obtain ⟨J, p⟩ := all θ t.range
  have w := j.field a (j.a_pos.trans_le l) (u.trans_lt j.wide)
  filter_upwards [h.ready, m, (t.radial p w k).1] with _ b c e
  obtain ⟨L, d⟩ := e
  have g := b.scale_rad _ (c.scale _) d
  rw [scale_cancel] at g
  exact ⟨_, g⟩

lemma white (m : Ev (j.White i X)) : Ev (∃ L, Pale (W.ice j i) X L) := by
  obtain ⟨x, a, -, k⟩ := cluster (m.mono fun g => ⟨g.mem, rad_nonneg _, g.lt.le⟩)
  obtain ⟨θ, t⟩ := h (stern i X)
  obtain ⟨J, p⟩ := all θ t.range
  filter_upwards [h.ready, m, t.pale p i k (port_subset _ a)] with _ b c e
  obtain ⟨L, d⟩ := e
  have g := b.scale_pale _ (c.scale _) d
  rw [scale_cancel] at g
  exact ⟨_, g⟩

/-- Independent admissibility on every patch by freezing suitably
rescaled data — so the whole installation succeeds. -/
lemma fit : Ev (W.Fit j n) := by
  have c : Ev (∀ i x, j.Clear i x → ∃ L, W.Rad j i x L) :=
    ev_every fun _ => ev_forall.mpr fun _ => ev_imp.mpr (h.radial all)
  have w : Ev (∀ i x, j.White i x → ∃ L, Pale (W.ice j i) x L) :=
    ev_every fun _ => ev_forall.mpr fun _ => ev_imp.mpr (h.white all)
  filter_upwards [h.ready, c, w]
  exact fun _ => Fit.mk

end Paced

private lemma limit_C {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (o : IsOpen U) {f : Hy (E → F)} {g : E → F}
    (d : Ev (∀ x ∈ U, ContinuousAt f x))
    (c : ∀ x : E, x ∈ U → ∀ y : Hy E, y ⇒ₒ x → f y ⇒ₒ g x) :
    TendsCOn 0 uf @f g U := by
  intro x m
  refine TendsCAt.zero ((tendsto_prod_near _ _).mpr (c x m))
    ((eventually_prod_near _).mpr fun y k =>
      (d.and (k.mem (o.mem_nhds m))).mono fun e => e.1 _ e.2) ?_
  filter_upwards [o.mem_nhds m] with y l
  intro S h
  obtain ⟨t, v, p, a⟩ := exists_mem_nhds_isClosed_subset h
  obtain ⟨r, b, s, n, k⟩ := mem_prod_iff.mp ((tendsto_prod_near _ _).mpr (c y l) v)
  change g ⁻¹' S ∈ 𝓝 y
  filter_upwards [o.mem_nhds l, n] with z w u
  exact a (p.mem_of_tendsto (c _ w _ (.const _)).tendsto
    (mem_of_superset b fun i e => k (a := (i, z)) ⟨e, u⟩))

/-- Order zero convergence of the metric after any rescaling. -/
lemma Paced.limit (h : Paced W j n) (all : j.Poses) (k : Hy ℝ) :
    ∃ g, Cyl.Base g ∧
      TendsCOn 0 uf (fun _ x => mat (W.film j) (exp (-k) • x)) (Cyl.met g) Cyl.X := by
  obtain ⟨θ, t⟩ := h k
  obtain ⟨J, p⟩ := all θ t.range
  have f := h.fit all
  refine ⟨_, p.base, limit_C Cyl.isOpen_X ?_ ?_⟩
  · exact f.mono fun b x m =>
      (b.cont (smul_ne_zero (Real.exp_pos _).ne' m)).comp
        (continuous_id.const_smul (exp (-k))).continuousAt
  · intro x m y ny
    exact (t.metric p (f.mono fun b => b.window _) ny m).congr
      (f.mono fun b => congrArg Lamp.mat (b.scale _ _).symm)

lemma Paced.base (h : Paced W j n) (all : j.Poses) :
    Ev (Cyl.Base (metricOf (W.film j))) := by
  refine Cyl.stable_base_met (n := 0) (p := 1) Nat.zero_lt_one fun k => ?_
  simpa [Cyl.dy, Cyl.exp_shift] using! h.limit all (-Cyl.shift (k inferInstance))

/-! ## Standard extraction -/

structure Installed (W : Tape) (j : Plan) (n : ℕ) (α : ℝ) : Prop where
  pos : 0 < α
  fit : W.Fit j n
  still_fit : (still (j.P 0) 0).Fit j n
  base : Cyl.Base (metricOf (W.film j))
  curl : Joint (W.curl (j.P 0) α) j.S n
  late : W.Late j.S (j.P 1)

/-- Return with a standard installation. -/
lemma Inner.install (h : Inner W j.S n j.P) (all : j.Poses) :
    ∃ (w : Tape) (α : ℝ), w.Installed j n α := by
  have p : Paced W j n := fun k => (h.low k).imp fun _ a => a.2
  have q : Paced (still (j.P 0) 0) j n := fun _ => ⟨0, h.stationary⟩
  apply ev_const.mp
  filter_upwards [p.fit all, q.fit all, p.base all, h.head, h.late] with _ f g a b d
  obtain ⟨α, l, c⟩ := b
  exact ⟨_, α, l, f, g, a, c, d⟩

end Tape

/-- Box as a field of lamps. -/
def lit (b : Box) (x : V 4) : Lamp := ⟨b.g x, b.root x⟩

open Classical in
/-- Punctured constant. -/
def fixed (L : Lamp) (x : V 4) := if x = 0 then blank else L

/-- Reference hypotheses on the static data. In particular:
at the start, realization by the box for the initial pair;
at the end, a constant dark Lamp (blanked at 0). -/
structure Plan.Catalog (j : Plan) : Prop where
  start : j.Pose 0 (lit (j.B (j.P 0)))
  last : ∃ L, L.root = 0 ∧ j.Pose 1 (fixed L)
  poses : j.Poses

/-! ## Output: compactification of the orbit under scaling -/

structure Carousel where
  α : ℝ
  lamps : ℝ → V 4 → Lamp
  last : Lamp

/-- Scaling orbit with exponential face, ending in a plateau.
`z=1`: chosen installation; `z=0`: anchor box. -/
structure Carousel.Valid (c : Carousel) (n : ℕ) (b : Box) : Prop where
  pos : 0 < c.α
  zero (z : ℝ) : c.lamps z 0 = blank
  scale (z k x) :
    c.lamps z (exp (-k) • x) = c.lamps (z * exp (k / c.α)) x
  start : c.lamps 0 = lit b
  dark : c.last.root = 0
  late {K : Set (V 4)} : IsCompact K → (∀ x ∈ K, x ≠ 0) →
    ∀ᶠ z in atTop, ∀ x ∈ K, c.lamps z x = c.last
  metric : ∀ z x, x ≠ 0 →
    ContDiffAt ℝ n (fun u => (c.lamps u.1 u.2).metric) (z, x)
  root : ∀ z x p, x ≠ 0 →
    ContDiffAt ℝ n (fun u => (c.lamps u.1 u.2.1).root u.2.2) (z, x, p)
  laws : ∀ z x, x ≠ 0 → Laws (c.lamps z) x
  base : Cyl.Base (metricOf (c.lamps 1))

namespace Tape

/-- Via a standard installation, including installation over
the curl family. -/
theorem Inner.carousel [DisplayAPI] [CurvatureAPI] {W : Hy Tape}
    (h : Inner W j.S (n + 1) j.P) (g : j.Catalog) :
    ∃ c : Carousel, c.Valid n (j.B (j.P 0)) := by
  obtain ⟨L, d, p⟩ := g.last
  obtain ⟨w, α, a⟩ := h.install g.poses
  have f (z) : (w.curl (j.P 0) α z).Fit j (n + 1) := by
    rw [curl]
    split
    · exact a.fit.window _
    exact a.still_fit
  refine ⟨⟨α, fun z => (w.curl (j.P 0) α z).film j, L⟩, a.pos, fun z => (f z).zero,
    ?_, ?_, d, ?_, ?_, ?_, fun z _ l => (f z).laws l, ?_⟩ <;> dsimp only
  · intro z k x
    rw [(f z).scale, curl_window _ _ a.pos.ne']
  · rw [curl_zero, a.still_fit.still g.start]
  · intro K c ne
    filter_upwards [(Real.tendsto_log_atTop.const_mul_atTop a.pos).eventually
      (a.late.film a.fit p c ne), eventually_gt_atTop 0] with z m l x xK
    rw [curl, ite_eq_left l, m x xK, fixed, ite_eq_right (ne x xK)]
  · intro z x ne
    exact (a.curl.soft f (z := (z, x)) (x := Prod.snd) ne
      contDiffAt_snd contDiffAt_fst (contDiffAt_const (c := 0))).metric
  · intro z x q ne
    exact (a.curl.soft f (z := (z, x, q)) (x := fun u => u.2.1) ne
      contDiffAt_snd.fst contDiffAt_fst contDiffAt_snd.snd).root
  · rw [curl_one]
    exact a.base

end Tape

/-! ## Bounds for the Cartesian solution

PRS I.D.9. Use the compactified parameter `z`: it scales under spacetime
dilation, and a Lipschitz bound in `z` on a compact set thus gives a
rate of convergence to the initial datum. At the other end we have
exact constancy.
-/

namespace Carousel

open Cyl Render Render.Gas

section bounds
open SmoothBranching.Extensions

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma slice {f : ℝ × E → F} {t : ℝ} {y : E}
    (c : ContDiffAt ℝ n f (t, y)) :
    jnorm n (fun x => f (t, x)) y ≤ jnorm n f (t, y) := by
  let L := ContinuousLinearMap.inr ℝ ℝ E
  have h := jnorm_comp_clm (y := y) L (f := fun v => f ((t, 0) + v)) (k := n)
  have l : ‖L‖ ≤ 1 := by apply L.opNorm_le_bound zero_le_one; intro v; simp [L]
  rw [max_eq_left l, one_pow, one_mul, jnorm_comp_add_left] at h
  have g (v) : (t, 0) + L v = (t, v) := by ext <;> simp [L]
  simp_rw [g] at h
  exact h (link (contDiffAt_const.add contDiffAt_id) (by rwa [id, g]))

private lemma bound {f : ℝ × E → F} (hn : 1 ≤ n)
    {K : Set E} (c : IsCompact K) (g : ∀ t y, y ∈ K → ContDiffAt ℝ n f (t, y))
    {M : ℝ} (p : 0 ≤ M)
    (e : ∀ t y, y ∈ K → ∀ᶠ z in 𝓝 y, f (t, z) = f (min t M, z)) :
    ∃ C > 0, ∀ t ≥ (0 : ℝ), ∀ y ∈ K,
      jnorm n (fun v => f (t, v)) y ≤ C ∧ ‖f (t, y) - f (0, y)‖ ≤ C * t := by
  obtain ⟨B, b⟩ := ((isCompact_Icc (a := 0) (b := M)).prod c).bddAbove_image
    (f := jnorm n f) (fun _ y =>
      (g _ _ y.2).continuousAt_jnorm.continuousWithinAt)
  have pC : 0 < max B 1 := one_pos.trans_le (le_max_right _ _)
  refine ⟨_, pC, fun t pt y m => ?_⟩
  rw [jnorm_congr (e t y m), (e t y m).self_of_nhds]
  have l := le_min pt p
  have w : min t M ∈ Icc 0 M := ⟨l, min_le_right _ _⟩
  have q : ∀ v ∈ Icc 0 M ×ˢ ({y} : Set E), v ∈ Icc 0 M ×ˢ K :=
    fun v h => ⟨h.1, (mem_singleton_iff.mp h.2).symm ▸ m⟩
  have d : ∀ v ∈ Icc 0 M ×ˢ K, jnorm n f v ≤ max B 1 :=
    fun v h => le_max_of_le_left (b ⟨v, h, rfl⟩)
  refine ⟨(slice (g _ _ m)).trans (d _ ⟨w, m⟩), ?_⟩
  apply le_trans (Convex.norm_image_sub_le_of_norm_fderiv_le
    (x := (0, y)) (y := (min t M, y))
    (fun v h => (g _ _ (q v h).2).differentiableAt (by norm_cast; omega))
    (fun v h => (fderiv_le_jnorm hn).trans (d v (q v h)))
    ((convex_Icc ..).prod (convex_singleton _)) ⟨⟨le_rfl, p⟩, rfl⟩ ⟨w, rfl⟩)
  apply mul_le_mul_of_nonneg_left _ pC.le
  simpa [Prod.norm_def, abs_of_nonneg l] using pt

end bounds

private lemma rtx (u : V 3) : rad (tx 0 u) = rad u := by
  simp [rad_tx, Real.sqrt_sq (rad_nonneg u)]

private lemma ntx {u : V 3} (w : u ≠ 0) : tx 0 u ≠ 0 := fun e =>
  w (by simpa using congrArg sp e)

private lemma trace {f : Light} {C : ℝ} (h : PhaseBall 1 n f C) :
    PhaseBall 1 n (fun u => f (tx 0 u)) C := by
  let X := (txCLE 3).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (V 3))
  let L := X.prodMap (ContinuousLinearMap.id ℝ (V 3))
  have l (u) : L u = (tx 0 u.1, u.2) := rfl
  have c : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro v; simp [l, Prod.norm_def, norm_tx]
  refine ⟨⟨?_, fun _ => h.isPhase.profile _, fun {u p} m =>
    link (L.contDiff.contDiffAt (x := (u, p))) (h.isPhase.contDiffAt (ntx m))⟩, h.nonneg, ?_⟩
  · rw [tx_zero_zero, h.isPhase.at_zero]
  intro u p m
  refine le_trans ?_ (h.bound (p := p) (ntx m))
  have s (a u) : a • tx 0 u = tx 0 (a • u) := X.map_smul a u |>.symm
  have d : dir (tx 0 u) = tx 0 (dir u) := by rw [dir, rtx, s]; rfl
  have g := h.isPhase.at_dir (p := p) (ntx m)
  rw [d, rtx] at g
  have k := jnorm_comp_clm L (y := (dir u, p)) g
  unfold pnorm
  rw [d, rtx]
  simpa only [max_eq_left c, one_pow, one_mul, Function.uncurry, l,
    dilate_apply, s] using! k

/-- Core data. -/
def seed (c : Carousel) : Seed :=
  (metricOf (c.lamps 1), fun u => (c.lamps 1 (tx 0 u)).root)

def decay (c : Carousel) (x : V 4) := exp (-c.α⁻¹ * ell x)

namespace Valid

private lemma ne (m : rad x = 1) : x ≠ 0 := by rintro rfl; simp at m

variable {c : Carousel} {b : Box} (h : c.Valid n b)
include h

lemma reg (z) : IsCd n (metricOf (c.lamps z)) :=
  ⟨by rw [metricOf, h.zero]; rfl,
    fun m => link (contDiffAt_const.prodMk contDiffAt_id) (h.metric z _ m)⟩

lemma phase (z) : IsPhase 1 n (Glass.root (c.lamps z)) := by
  have e : Glass.root (c.lamps z) 0 = 0 := by rw [Glass.root, h.zero]; rfl
  refine ⟨e, ?_, fun {x p} m =>
    link (contDiffAt_const.prodMk contDiffAt_id) (h.root z x p m)⟩
  intro x
  by_cases m : x = 0
  · rw [m, e]; exact Gas.Profile.zero
  exact (h.laws z x m).profile
private lemma clip : ∃ M ≥ (0 : ℝ), ∀ t, ∀ y : V 4, rad y = 1 →
    c.lamps t =ᶠ[𝓝 y] c.lamps (min t M) := by
  have k : IsCompact {y : V 4 | rad y ∈ Icc (1 / 2) 2} :=
    (isCompact_rad_le _).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
      (fun _ m => m.2)
  obtain ⟨M, l⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (0 : ℝ)).and
      (h.late k fun _ m => rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) m.1)))
  refine ⟨M, (l M le_rfl).1, fun t y m => ?_⟩
  rcases le_total t M with w|w
  · rw [min_eq_left w]
  rw [min_eq_right w]
  filter_upwards [continuous_rad.continuousAt (Icc_mem_nhds
      (show 1 / 2 < rad y by rw [m]; norm_num) (show rad y < 2 by rw [m]; norm_num))]
    with _ g
  exact ((l t w).2 _ g).trans ((l M le_rfl).2 _ g).symm

private lemma read (m : x ≠ 0) (v) :
    c.lamps 1 (rad x • v) = c.lamps (c.decay x) v := by
  have k := h.scale 1 (-ell x) v
  rw [neg_neg, exp_ell m, one_mul, div_eq_mul_inv, neg_mul, mul_comm (ell x), ← neg_mul] at k
  exact k

private lemma here (m : x ≠ 0) : c.lamps (c.decay x) (dir x) = c.lamps 1 x := by
  rw [← h.read m, rad_smul_dir]

private lemma there (m : x ≠ 0) : c.lamps 0 (dir x) = lit b x := by
  have k := h.scale 0 (-ell x) (dir x)
  rw [neg_neg, exp_ell m, zero_mul, rad_smul_dir] at k
  rw [← k, h.start]

/-- Shell norm bound and convergence rate: metric. -/
lemma g (hn : 1 ≤ n) :
    ∃ C > 0, ∀ x, x ≠ 0 →
      cnorm n c.seed.1 x ≤ C ∧ ‖c.seed.1 x - b.g x‖ ≤ C * c.decay x := by
  obtain ⟨M, w, e⟩ := h.clip
  obtain ⟨C, p, k⟩ := bound hn (isCompact_rad_eq _)
    (fun t y l => h.metric t y (ne l)) w
    (fun t y l => (e t y l).mono fun _ a => congrArg Lamp.metric a)
  refine ⟨C, p, fun x m => ?_⟩
  obtain ⟨d, v⟩ := k (c.decay x) (Real.exp_pos _).le _ (rad_dir m)
  rw [h.here m, h.there m] at v
  refine ⟨?_, v⟩
  simpa only [cnorm, seed, metricOf, h.read m] using d

/-- Shell norm bound and convergence rate: profile. -/
lemma light (hn : 1 ≤ n) :
    ∃ C > 0, ∀ x p, x ≠ 0 →
      pnorm n (Glass.root (c.lamps 1)) x p ≤ C ∧
      |(c.lamps 1 x).root p - b.root x p| ≤ C * c.decay x := by
  obtain ⟨M, w, e⟩ := h.clip
  obtain ⟨C, p, k⟩ := bound hn ((isCompact_rad_eq _).prod isCompact_shell)
    (fun t y l => h.root t y.1 y.2 (ne l.1)) w (fun t y l =>
      (continuous_fst.continuousAt.eventually (e t _ l.1)).mono
        fun v a => congrArg (fun J : Lamp => J.root v.2) a)
  refine ⟨C, p, fun x u m => ?_⟩
  have a : 0 ≤ c.decay x := (Real.exp_pos _).le
  have d : dilate (rad x) (Glass.root (c.lamps 1)) = Glass.root (c.lamps (c.decay x)) := by
    funext v; rw [dilate_apply, Glass.root, h.read m]; rfl
  rw [pnorm, d]
  by_cases s : u ∈ shell
  · obtain ⟨r, v⟩ := k _ a (dir x, u) ⟨rad_dir m, s⟩
    rw [h.here m, h.there m] at v
    exact ⟨r, v⟩
  constructor
  · rw [jnorm_congr (off_shell one_ne_zero (h.phase _).profile s)]
    change jnorm n (fun _ => (0 : ℝ)) _ ≤ C
    simpa [jnorm_const] using p.le
  · have e (t) : (c.lamps t x).root u = 0 :=
      eq_zero_off_shell one_ne_zero ((h.phase t).profile x) s
    have e' : b.root x u = 0 := by simpa only [h.start] using! e 0
    rw [e, e', sub_self, abs_zero]
    exact mul_nonneg p.le a

lemma left : ∃ r > (0 : ℝ), ∀ x, rad x ≤ r → c.lamps 1 x = fixed c.last x := by
  obtain ⟨M, e⟩ := eventually_atTop.mp (h.late (isCompact_rad_eq _) fun _ => ne)
  refine ⟨exp (-(c.α * M)), Real.exp_pos _, fun x w => ?_⟩
  rw [fixed]
  split
  · rename_i m; rw [m, h.zero]
  rename_i m
  rw [← h.here m]
  apply e _ _ _ (rad_dir m)
  apply le_trans (Real.add_one_le_exp M |>.trans' (le_add_of_nonneg_right zero_le_one))
  rw [decay, Real.exp_le_exp, neg_mul, ← mul_neg, le_inv_mul_iff₀ h.pos,
    ← neg_le_neg_iff, neg_neg]
  rwa [← Real.exp_le_exp, exp_ell m]

/-- This gives the actual core solution properties required. -/
theorem stage [Wrap.RawAPI] (hn : 2 ≤ n) :
    Cone.Center.Stage n c.seed b.seed (metricOf (fixed c.last)) := by
  have n1 := Nat.one_le_of_lt hn
  obtain ⟨A, a, g⟩ := h.g n1
  obtain ⟨B, d, l⟩ := h.light n1
  have w := a.trans_le (le_max_left _ B)
  have p : PhaseBall 1 n (Glass.root (c.lamps 1)) (max A B) :=
    ⟨h.phase 1, w.le, fun {x u} m => le_max_of_le_right (l x u m).1⟩
  refine ⟨?_, h.base, ?_, ?_, ?_, c.α⁻¹, max A B, inv_pos.mpr h.pos, w, ?_, ?_⟩
  · exact ⟨max A B, ⟨h.reg 1, w.le, fun m => le_max_of_le_left (g _ m).1⟩, by simp [gasMode], trace p⟩
  · exact ⟨_, Wrap.RawAPI.raw (d := c.seed) h.base.good
      ((h.reg 1).of_le (by exact_mod_cast hn)) ⟨_, p.of_le n1⟩ rfl
      (fun x u m => (h.laws 1 x m).liouville u) (fun x m => (h.laws 1 x m).ricci)⟩
  · exact ⟨by rw [metricOf, fixed, ite_eq_left rfl]; rfl, c.last.metric,
      fun x m => by rw [metricOf, fixed, ite_eq_right m]⟩
  · obtain ⟨r, k, v⟩ := h.left
    refine ⟨r, k, fun x m => congrArg Lamp.metric (v x m), fun u m => ?_⟩
    change (c.lamps 1 (tx 0 u)).root = 0
    rw [v _ (by rwa [rtx]), fixed]
    split
    · rfl
    exact h.dark
  · exact fun x m => (g x m).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le)
  · intro u q m
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)
    simpa only [decay, ell, rtx] using! (l _ q (ntx m)).2

end Valid
end Carousel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage
