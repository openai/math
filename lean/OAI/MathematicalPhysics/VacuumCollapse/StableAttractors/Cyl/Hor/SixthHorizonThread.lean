module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Hor.SixthHorizonRecords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeTopAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthConeTools
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Corrected geometry for the horizon graph transform

Internal to persistence. Here we carry out the main geometry of propagation
from a seed in a window modeled on a bunched attractor. This includes
arbitrarily late propagation, when one sees a possibly different model.
We get uniform C¹ control and bunching inputs into the finite-regularity
graph transform estimates.

* `Patch`: Actual-geometry coordinates with correction. The correction is
  invertible on direction spheres. `jump` is direction flow
  in these coordinates. We use `Wire` to keep track of phases in these
  coordinates being linked.
* `Slice`, `Woven`: for representing graphs (coordinates include correction)
  and transitions. We get `wind`, the angular transition. `slip` gives
  displacement from the target graph. Using the frozen normal/tangent
  estimates of `Growth`, we identify a suitably small coefficient in
  frozen dynamics.
* `Around`, `Scene`: local C¹ comparison for these transitions. `Tracks`
  expresses comparison of graph slices.
* `Looks`: the horizontal test for an endpoint of propagation. Implies
  that we can reparameterize to a graph, with C¹ comparison.
* `Bud`: seed graph matching a freeze. Propagation is horizontal: after
  finite time by direct comparison; after long time by the record
  argument. We get the propagated graphs (`sail`).
* `Family.route`: for dynamics with suitable seeds arbitrarily far back,
  the propagated graphs have good position and slope control, and there
  is a suitably contracting incoming step for each sufficiently late
  arrival (by freezing).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Hor

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Extensions

open Ray Set _root_.Filter Topology

variable {s : Side} {k : ℕ}

/-! ## Inverting on the direction sphere -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}

/-- If an expression is regular after a regular local change of coordinates,
then it's regular. -/
lemma regular_factor [FiniteDimensional ℝ E] {f : E → E} {g : E → F} {x : E}
    (rf : CAt n f x) (hn : 1 ≤ n)
    (inj : ∀ v, fderiv ℝ f x v = 0 → v = 0)
    (rg : CAt n (g ∘ f) x) : CAt n g (f x) := by
  obtain ⟨u, hu⟩ := inverseAt rf hn rfl inj
  rw [← hu.value] at rg
  exact (rg.comp _ hu.reg).congr_of_eventuallyEq
    (hu.right.mono fun _ h => congrArg g h.symm)

lemma skew_kernel {p : E} {x : F} {f : E × F → F}
    (rf : DifferentiableAt ℝ f (p, x))
    (inj : ∀ v, fderiv ℝ (fun y => f (p, y)) x v = 0 → v = 0) :
    ∀ v, fderiv ℝ (fun z => (z.1, f z)) (p, x) v = 0 → v = 0 := by
  rintro ⟨a, b⟩ e
  have dv := ((Moves.id (p, x) (a, b)).fst.pair (.of_diff rf)).velocity.symm.trans e
  have : a = 0 := congrArg Prod.fst dv
  subst a
  exact Prod.ext rfl (inj b <| (fderiv_right rf b).trans (congrArg Prod.snd dv))

/-- A family of angular maps, immersions of sphere. -/
structure Angular (n : ℕ∞) (U : Set E) (f : E × X 3 → X 3) : Prop where
  pos : 1 ≤ n
  zone : IsOpen U
  reg {p : E} {θ : X 3} : p ∈ U → θ ∈ shell 3 → CAt n f (p, θ)
  mem {p : E} {θ : X 3} : p ∈ U → θ ∈ shell 3 → f (p, θ) ∈ shell 3
  rank {p : E} {θ : X 3} : p ∈ U → θ ∈ shell 3 →
    ∀ v : X 3, θ ⬝ᵥ v = 0 → fderiv ℝ (fun x => f (p, x)) θ v = 0 → v = 0

/-- The inverse on the sphere, extended as a degree-zero function. -/
def recall (f : E × X 3 → X 3) (p : E × X 3) :=
  Classical.epsilon fun θ => θ ∈ shell 3 ∧ f (p.1, θ) = ang p.2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma recall_ang (f : E × X 3 → X 3) (p : E) (x : X 3) :
    recall f (p, ang x) = recall f (p, x) := by simp [recall, ang_ang]

namespace Angular
variable {U : Set E} {f : E × X 3 → X 3} (A : Angular n U f)
    {p : E} (hp : p ∈ U) {θ x : X 3}
include A hp

lemma bij : BijOn (fun θ => f (p, θ)) (shell 3) (shell 3) :=
  SkyRank.bijOn (fun _ => A.mem hp) (fun _ h => (A.reg hp h).right.lower A.pos)
    (fun _ => A.rank hp)

lemma spec (hx : x ≠ 0) : recall f (p, x) ∈ shell 3 ∧ f (p, recall f (p, x)) = ang x :=
  Classical.epsilon_spec ((A.bij hp).surjOn (ang_mem hx))

lemma cancel (hx : x ≠ 0) (hθ : θ ∈ shell 3) (he : ang x = f (p, θ)) :
    recall f (p, x) = θ :=
  (A.bij hp).injOn (A.spec hp hx).1 hθ ((A.spec hp hx).2.trans he)

/-- Radial extension of a sphere map. It allows inversion of angular maps
via ordinary Euclidean IFT, retaining regularity in parameters. -/
def stretchRay (f : E × X 3 → X 3) (z : E × X 3) := len z.2 • f (z.1, ang z.2)

lemma stretches (hx : x ≠ 0) :
    len (stretchRay f (p, x)) = len x ∧ stretchRay f (p, x) ≠ 0 ∧
    ang (stretchRay f (p, x)) = f (p, ang x) := by
  have m := A.mem hp (ang_mem hx)
  have pos := len_pos.mpr hx
  have e : len (stretchRay f (p, x)) = len x := by
    rw [stretchRay, len_smul, abs_of_pos pos, len_of_mem_shell m, mul_one]
  exact ⟨e, len_pos.mp (by rwa [e]), by rw [stretchRay, ang_smul pos, ang_of_mem m]⟩

lemma reg_on [FiniteDimensional ℝ E] (hθ : θ ∈ shell 3) :
    CAt n (recall f) (p, f (p, θ)) := by
  have hn := ne_zero_of_mem_shell hθ
  have ra : CAt n (fun z : E × X 3 => ang z.2) (p, θ) :=
    (contDiffAt_ang hn).comp (f := Prod.snd) (p, θ) contDiffAt_snd
  have rs : CAt n (stretchRay f) (p, θ) :=
    ((contDiffAt_len hn).comp (f := Prod.snd) (p, θ) contDiffAt_snd).smul
      ((A.reg hp (ang_mem hn)).comp (f := fun z => (z.1, ang z.2)) (p, θ)
        (contDiffAt_fst.prodMk ra))
  have e (y) (hy : y ∈ shell 3) : stretchRay f (p, y) = f (p, y) := by
    rw [stretchRay, len_of_mem_shell hy, one_smul, ang_of_mem hy]
  rw [← e _ hθ]
  refine regular_factor (contDiffAt_fst.prodMk rs) A.pos
    (skew_kernel (rs.diff A.pos) (fun v hv => ?_)) ?_
  -- In a kernel direction the variation of length vanishes. Thus it
  -- lies in the tangent plane, where we can use rank (cf. SkyRank.inverse).
  · have ds := rs.right.diff A.pos
    have D := (Moves.of_diff ds).change rfl hv
    have L := D.trans (.zero (differentiableAt_len (A.stretches hp hn).2.1))
    have el := (L.congr (g := len)
      ((eventually_ne_nhds hn).mono fun _ hy => (A.stretches hp hy).1.symm)).velocity
    rw [fderiv_len_ang hn, ang_of_mem hθ] at el
    have t := shell_fderiv_congr hθ ds ((A.reg hp hθ).right.diff A.pos)
      (eventually_mem_nhdsWithin.mono e) el
    exact A.rank hp hθ v el (t.symm.trans hv)
  -- In the new coordinates recall is just the input angle.
  · refine ra.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst (A.zone.mem_nhds hp),
      continuousAt_snd (eventually_ne_nhds hn)] with y hy hn
    exact A.cancel hy (A.stretches hy hn).2.1 (ang_mem hn) (A.stretches hy hn).2.2

lemma regular [FiniteDimensional ℝ E] (hx : x ≠ 0) : CAt n (recall f) (p, x) := by
  have h := A.reg_on hp (A.spec hp hx).1
  rw [(A.spec hp hx).2] at h
  have i : CAt n (fun z : E × X 3 => (z.1, ang z.2)) (p, x) :=
    contDiffAt_fst.prodMk ((contDiffAt_ang hx).comp (f := Prod.snd) (p, x) contDiffAt_snd)
  refine (h.comp (p, x) i).congr_of_eventuallyEq (Eventually.of_forall ?_)
  rintro ⟨a, b⟩
  exact (recall_ang f a b).symm

end Angular

end

/-! ## The correction and its inverse -/

/-- Positions interior, directions on shell. -/
structure Spot (z : Phase 3) : Prop where
  lt : len z.1 < 1
  unit : freq z = 1

lemma Spot.adm {z : Phase 3} (hz : Spot z) : Admits z :=
  ⟨hz.lt.le, ne_of_freq_eq hz.unit⟩

lemma Spot.disk {z : Phase 3} (hz : Spot z) : z ∈ disk := ⟨hz.adm.loc, hz.unit⟩

/-- Compact neighborhood of the lifted graphs (relative to unit shell). -/
def bandSpot : Set (Phase 3) :=
  {z | z ∈ disk ∧ len z.1 ∈ Icc 0.24 0.26}

lemma compact_bandSpot : IsCompact bandSpot :=
  disk_compact.inter_right (isClosed_Icc.preimage (continuous_len.comp continuous_fst))

lemma band_spot {z : Phase 3} (hz : z ∈ bandSpot) : Spot z :=
  ⟨lt_of_le_of_lt hz.2.2 (by norm_num), hz.1.2⟩

lemma bandSpot_ne {z : Phase 3} (hz : z ∈ bandSpot) : z.1 ≠ 0 :=
  len_pos.mp (lt_of_lt_of_le (by norm_num) hz.2.1)

/-- Jet budget for the propagation. -/
abbrev depth (k : ℕ) := k + 12

/-- Regularity and rank hypotheses on metric and low-comparison correction.
Everything here is at *actual* (not ultralimit) index. -/
structure Patch (k : ℕ) (s : Side) (g : GField) (c : Corr) : Prop where
  good : GoodSide (k+15) s g
  corr : Corr.Regular (depth k) c
  ker : ∀ (t : ℝ) (z : Phase 3), z.1 ∈ ball 1 → z.2 ≠ 0 → ∀ v,
    fderiv ℝ (Corr.act c) (t, z) (0, v) = 0 ↔ fderiv ℝ dir z v = 0

def fiber (c : Corr) (p : (ℝ × X 3) × X 3) := (c.act (p.1.1, p.1.2, p.2)).2

/-- Undo the correction at a spot. -/
def undo (c : Corr) (p : ℝ × Phase 3) : Phase 3 :=
  (p.2.1, recall (fiber c) ((p.1, p.2.1), p.2.2))

lemma depth_pos : (1 : ℕ∞) ≤ depth k := by
  exact_mod_cast (show 1 ≤ k + 12 by omega)

namespace Patch

variable {g : GField} {c : Corr} (P : Patch k s g c)
include P

lemma basic : GoodSide 2 s g :=
  P.good.of_le (by exact_mod_cast (show 2 ≤ k + 15 by omega))

lemma angular :
    Angular (depth k) {p : ℝ × X 3 | len p.2 < 1} (fiber c) := by
  refine ⟨depth_pos, isOpen_lt (continuous_len.comp continuous_snd) continuous_const,
    ?_, ?_, ?_⟩
  · rintro ⟨t, x⟩ θ (hx : len x < 1) hθ
    have r := P.corr.reg (z := (x, θ)) t hx.le (ne_zero_of_mem_shell hθ)
    exact (r.comp (f := fun z => (z.1.1, z.1.2, z.2)) ((t, x), θ)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))).snd
  · rintro ⟨t, x⟩ θ (hx : len x < 1) hθ
    exact P.corr.freq_eq (z := (x, θ)) t hx.le (ne_zero_of_mem_shell hθ)
  · rintro ⟨t, x⟩ θ (hx : len x < 1) hθ v ht hv
    have hloc : x ∈ ball 1 := hx.le
    have hn := ne_zero_of_mem_shell hθ
    have d := (P.corr.reg (z := (x, θ)) t hloc hn).diff depth_pos
    have i := (Moves.const θ v t).pair ((Moves.const θ v x).pair (.id θ v))
    have ds := (i.trans (.of_diff d)).snd
    have e : fderiv ℝ (Corr.act c) (t, x, θ) (0, 0, v) = 0 :=
      Prod.ext ((P.corr.of_le depth_pos).diff_fst (z := (x, θ)) _ hloc hn _ _)
        (ds.velocity.symm.trans hv)
    have e := (P.ker _ (x, θ) hloc hn _).mp e
    rw [fderiv_dir_of_tangent (z := (x, θ)) (v := (0, v)) hθ ht] at e
    exact congrArg Prod.snd e

variable {z : Phase 3}

lemma undo_spot' (a : ℝ) (hx : len z.1 < 1) (hn : z.2 ≠ 0) :
    Spot (undo c (a, z)) :=
  ⟨hx, (P.angular.spec (p := (a, z.1)) hx hn).1⟩

lemma undo_spot (a : ℝ) (hz : Spot z) : Spot (undo c (a, z)) :=
  P.undo_spot' a hz.lt hz.adm.ne

lemma act_undo' (a : ℝ) (hx : len z.1 < 1) (hn : z.2 ≠ 0) :
    c.act (a, undo c (a, z)) = dir z :=
  Prod.ext rfl (P.angular.spec (p := (a, z.1)) hx hn).2

lemma act_undo (a : ℝ) (hz : Spot z) : c.act (a, undo c (a, z)) = z := by
  rw [P.act_undo' a hz.lt hz.adm.ne, dir_of_freq hz.unit]

lemma act_spot (a : ℝ) (hz : Spot z) : Spot (c.act (a, z)) :=
  ⟨hz.lt, P.corr.freq_eq _ hz.adm.loc hz.adm.ne⟩

lemma undo_act (a : ℝ) (hz : Spot z) : undo c (a, c.act (a, z)) = z :=
  Prod.ext rfl (P.angular.cancel (p := (a, z.1)) hz.lt (P.act_spot a hz).adm.ne hz.unit
    (ang_of_mem (P.act_spot a hz).unit))

lemma undo_reg (a : ℝ) (hz : Spot z) : CAt (depth k) (undo c) (a, z) :=
  contDiffAt_snd.fst.prodMk ((P.angular.regular (p := (a, z.1)) hz.lt hz.adm.ne).comp
    (f := fun p => ((p.1, p.2.1), p.2.2)) (a, z)
    ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd))

lemma diff_undo (a : ℝ) (hz : Spot z) (t : ℝ) (v : Phase 3) :
    fderiv ℝ c.act (a, undo c (a, z)) (t, fderiv ℝ (undo c) (a, z) (t, v)) =
      fderiv ℝ dir z v := by
  have u := (P.undo_reg a hz).diff depth_pos
  have ad := (P.undo_spot a hz).adm
  have d := (P.corr.reg a ad.loc ad.ne).diff depth_pos
  have i := Moves.id (a, z) (t, v)
  refine ((i.fst.pair (.of_diff u)).trans (.of_diff d)).eq
    (i.snd.trans (.of_diff (diff_dir hz.adm.ne))) ?_
  have cont := (continuous_len.comp (continuous_fst.comp continuous_snd)).continuousAt
    (x := (a, z))
  filter_upwards [cont (gt_mem_nhds hz.lt),
    continuousAt_snd.snd (eventually_ne_nhds hz.adm.ne)] with p hx hn
  exact P.act_undo' _ hx hn

end Patch

/-! ## Segments in corrected coordinates -/

/-- Direction flow in corrected coordinates (first un-correct, finally correct). -/
def jump (g : GField) (c : Corr) (a b : ℝ) (z : Phase 3) :=
  c.act (b, dflow g a b (undo c (a, z)))

def crossing (g : GField) (c : Corr) (p : ℝ × ℝ × Phase 3) :=
  jump g c p.1 p.2.1 p.2.2

/-- Two spots connected by corrected flow. A groupoid-like relation,
with all outgoing forward segments available by smooth propagation. -/
structure Wire (g : GField) (c : Corr) (a b : ℝ) (z y : Phase 3) : Prop where
  start : Spot z
  stop : Spot y
  unit : freq (undo c (a, z)) = 1
  seg : Segment g a b (undo c (a, z)) (tube 1)
  follow : dflow g a b (undo c (a, z)) = undo c (b, y)

section
variable {g : GField} {c : Corr} {a b t : ℝ} {z y x : Phase 3}

lemma Wire.symm (w : Wire g c a b z y) : Wire g c b a y z := by
  refine ⟨w.stop, w.start, ?_, ?_, ?_⟩
  · rw [← w.follow, w.seg.flows.freq_dflow]
  · rw [← w.follow]
    exact w.seg.dsymm
  · rw [← w.follow, w.seg.flows.dflow_symm, dir_of_freq w.unit]

lemma Wire.trans (w : Wire g c a b z y) (u : Wire g c b t y x) : Wire g c a t z x := by
  have h := u.seg
  rw [← w.follow] at h
  refine ⟨w.start, u.stop, w.unit, w.seg.dtrans h, ?_⟩
  rw [← w.seg.flows.dflow_trans h.flows, w.follow, u.follow]

variable (P : Patch k s g c)
include P

lemma Wire.go (w : Wire g c a b z y) : jump g c a b z = y := by
  rw [jump, w.follow, P.act_undo _ w.stop]

lemma Patch.self (hz : Spot z) (a : ℝ) : Wire g c a a z z := by
  have h := P.undo_spot a hz
  refine ⟨hz, hz, h.unit, P.basic.segment le_rfl h.adm.ne h.adm.loc (by simp), ?_⟩
  rw [dflow_self, dir_of_freq h.unit]

lemma Patch.forward (hz : Spot z) (hab : 0 ≤ dur s a b) :
    Wire g c a b z (jump g c a b z) := by
  rcases hab.eq_or_lt with h | h
  · have : a = b := by simpa [← h, fwd] using fwd_dur s a b
    subst b
    rw [(P.self hz a).go P]
    exact P.self hz a
  have u := P.undo_spot a hz
  have w := P.basic.segment le_rfl u.adm.ne u.adm.loc hab
  have v : Spot (dflow g a b (undo c (a, z))) :=
    ⟨P.good.ends_inside h w, w.flows.freq_dflow⟩
  exact ⟨hz, P.act_spot _ v, u.unit, w, (P.undo_act _ v).symm⟩

lemma Wire.act_reg (w : Wire g c a b z y) :
    CAt (depth k) c.act (b, dflow g a b (undo c (a, z))) := by
  rw [w.follow]
  have ad := (P.undo_spot b w.stop).adm
  exact P.corr.reg _ ad.loc ad.ne

lemma Wire.reg (w : Wire g c a b z y) :
    CAt (depth k) (crossing g c) (a, b, z) := by
  have h := w.seg.flows.dreg_of (k := depth k) (fun u hu =>
    (P.good.good _ (w.seg.stays _ hu)).smooth.lower
      (by exact_mod_cast (show k + 12 + 1 ≤ k + 15 by omega)))
  let I (p : ℝ × ℝ × Phase 3) := (p.1, p.2.1, undo c (p.1, p.2.2))
  have r := h.comp (f := I) (a, b, z) (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    ((P.undo_reg a w.start).comp (f := fun p => (p.1, p.2.2)) (a, b, z)
      (contDiffAt_fst.prodMk contDiffAt_snd.snd))))
  exact (w.act_reg P).comp (a, b, z) (contDiffAt_snd.fst.prodMk r)

lemma Wire.jump_reg (w : Wire g c a b z y) : CAt (depth k) (jump g c a b) z :=
  (w.reg P).right.right

lemma Wire.diff (w : Wire g c a b z y) (da db : ℝ) (v : Phase 3) :
    fderiv ℝ (crossing g c) (a, b, z) (da, db, v) =
      fderiv ℝ c.act (b, dflow g a b (undo c (a, z)))
        (db, dflowVar g a b (undo c (a, z)) da db (fderiv ℝ (undo c) (a, z) (da, v))) := by
  have i := Moves.id (a, b, z) (da, db, v)
  have u := (i.fst.pair i.snd.snd).trans (.of_diff ((P.undo_reg a w.start).diff depth_pos))
  have f := (i.fst.pair (i.snd.fst.pair u)).trans (.of_diff (w.seg.flows.dreg.diff le_rfl))
  exact ((i.snd.fst.pair f).trans (.of_diff ((w.act_reg P).diff depth_pos))).velocity

lemma Wire.jump_diff (w : Wire g c a b z y) (v : Phase 3) :
    fderiv ℝ (jump g c a b) z v =
      fderiv ℝ c.act (b, dflow g a b (undo c (a, z)))
        (0, fderiv ℝ (dflow g a b) (undo c (a, z)) (fderiv ℝ (undo c) (a, z) (0, v))) := by
  rw [← w.seg.flows.dflowVar_fixed, ← w.diff P, ← fderiv_right ((w.reg P).diff depth_pos),
    ← fderiv_right ((w.reg P).right.diff depth_pos)]
  rfl

end

/-! ## Radial graph slices -/

/-- Parameterized surface in phase space. The parameter is on the direction
sphere, extended radially. -/
abbrev Loom := X 3 → Phase 3

/-- Depends only on angle (away from zero). -/
def Round (G : Loom) : Prop := ∀ θ, θ ≠ 0 → G (ang θ) = G θ

/-- Regular parameterized surface lying in the band. -/
structure Parametric (n : ℕ∞) (G : Loom) : Prop where
  pos : 1 ≤ n
  round : Round G
  reg {θ : X 3} : θ ≠ 0 → CAt n G θ
  band {θ : X 3} : θ ≠ 0 → G θ ∈ bandSpot

variable {n : ℕ∞} {G : Loom} {θ : X 3} in
lemma Parametric.spot (p : Parametric n G) (hn : θ ≠ 0) : Spot (G θ) :=
  band_spot (p.band hn)

variable {n : ℕ∞} {G : Loom} {θ : X 3} in
lemma Parametric.away (p : Parametric n G) (hn : θ ≠ 0) : (G θ).1 ≠ 0 :=
  bandSpot_ne (p.band hn)

/-- Radial graph. Parameter angle = position angle (`az`). -/
structure Slice (n : ℕ∞) (G : Loom) : Prop extends Parametric n G where
  angle {θ : X 3} : θ ≠ 0 → az (G θ) = ang θ

/-- Precondition on a parameterized surface to make it into a `Slice`:
the angular map on the sphere has full rank. -/
structure Graphical (n : ℕ∞) (G : Loom) : Prop extends Parametric n G where
  horizontal {θ v : X 3} : θ ∈ shell 3 → θ ⬝ᵥ v = 0 →
    turn (G θ) (fderiv ℝ G θ v) = 0 → v = 0

/-- Inverse to angular map. -/
def yieldTo (G : Loom) (θ : X 3) :=
  recall (fun p : ℝ × X 3 => az (G p.2)) (0, θ)

/-- Reparameterize by position angle. -/
def regraph (G : Loom) (θ : X 3) := G (yieldTo G θ)

lemma az_reg {z : Phase 3} {n : ℕ∞} (hn : z.1 ≠ 0) : CAt n az z :=
  (contDiffAt_ang hn).comp (f := Prod.fst) z contDiffAt_fst

namespace Graphical

variable {n : ℕ∞} {G : Loom} (gp : Graphical n G) {θ : X 3}
include gp

lemma angular : Angular n univ (fun p : ℝ × X 3 => az (G p.2)) := by
  refine ⟨gp.pos, isOpen_univ, ?_, ?_, ?_⟩
  · intro p θ _ hθ
    have hn := ne_zero_of_mem_shell hθ
    exact (az_reg (gp.away hn)).comp (f := fun p => G p.2) (p, θ)
      ((gp.reg hn).comp (f := Prod.snd) (p, θ) contDiffAt_snd)
  · exact fun _ hθ => ang_mem (gp.away (ne_zero_of_mem_shell hθ))
  · intro p θ _ hθ v ht hv
    have hn := ne_zero_of_mem_shell hθ
    apply gp.horizontal hθ ht
    have d := (az_diff (gp.away hn)).comp θ ((gp.reg hn).diff gp.pos).hasFDerivAt
    exact (d.fderiv_apply v).symm.trans hv

lemma yields (hn : θ ≠ 0) : yieldTo G θ ∈ shell 3 ∧ az (regraph G θ) = ang θ :=
  gp.angular.spec (mem_univ _) hn

lemma yield_ne (hn : θ ≠ 0) : yieldTo G θ ≠ 0 :=
  ne_zero_of_mem_shell (gp.yields hn).1

lemma yield_reg (hn : θ ≠ 0) : CAt n (yieldTo G) θ :=
  (gp.angular.regular (mem_univ _) hn).right

lemma slice : Slice n (regraph G) where
  pos := gp.pos
  round θ _ := congrArg G (recall_ang _ _ θ)
  reg hn := (gp.reg (gp.yield_ne hn)).comp _ (gp.yield_reg hn)
  band hn := gp.band (gp.yield_ne hn)
  angle hn := (gp.yields hn).2

/-- Regraphing did not lose any points. -/
lemma back (hn : θ ≠ 0) {φ : X 3} (hf : φ ≠ 0) (he : ang φ = az (G θ)) :
    regraph G φ = G θ := by
  have e : yieldTo G φ = ang θ := gp.angular.cancel (mem_univ _) hf (ang_mem hn)
    (show ang φ = az (G (ang θ)) from by rw [gp.round _ hn, he])
  rw [regraph, e, gp.round _ hn]

lemma diff (hn : θ ≠ 0) (v : X 3) :
    fderiv ℝ (regraph G) θ v =
      fderiv ℝ G (yieldTo G θ) (fderiv ℝ (yieldTo G) θ v) :=
  fderiv_chain ((gp.reg (gp.yield_ne hn)).diff gp.pos) ((gp.yield_reg hn).diff gp.pos) v

end Graphical

namespace Slice

variable {n : ℕ∞} {G : Loom} (sl : Slice n G) {θ φ : X 3}
include sl

lemma turn_diff (hn : θ ≠ 0) (v : X 3) :
    turn (G θ) (fderiv ℝ G θ v) = fderiv ℝ ang θ v := by
  have d := (az_diff (sl.away hn)).comp θ ((sl.reg hn).diff sl.pos).hasFDerivAt
  have e : az ∘ G =ᶠ[𝓝 θ] ang := (eventually_ne_nhds hn).mono fun _ h => sl.angle h
  rw [← e.fderiv_eq]
  exact (d.fderiv_apply v).symm

lemma congr (hn : θ ≠ 0) (hf : φ ≠ 0) (he : ang θ = ang φ) : G θ = G φ := by
  rw [← sl.round _ hn, he, sl.round _ hf]

lemma at_pos (hn : θ ≠ 0) : G (G θ).1 = G θ :=
  sl.congr (sl.away hn) hn (sl.angle hn)

end Slice

/-! ## Graph transition -/

/-! Slices are graphs from punctured parameter space to (corrected) phase
space, but the dynamics is defined on phase space. Here is our device to
write a graph transform. Enlarge the ambient space by the redundant
independent variable (so graphs embed by `wrap`). Lift the dynamics
(`send` for a general map, `carry` for corrected flow) by resetting this
variable to have the angle of the output position, retaining length.
On graphs we get a base transition (`baseMap` / `wind`) which is invertible
*in the Euclidean variables*. This will let us apply ordinary higher chain
rule. -/

abbrev Both := X 3 × Phase 3

def wrap (G : Loom) (θ : X 3) : Both := (θ, G θ)

def send (J : Phase 3 → Phase 3) (p : Both) : Both :=
  (len p.1 • az (J p.2), J p.2)

def baseMap (J : Phase 3 → Phase 3) (G : Loom) (θ : X 3) :=
  (send J (wrap G θ)).1

def carry (g : GField) (c : Corr) (a b : ℝ) := send (jump g c a b)

def wind (g : GField) (c : Corr) (a b : ℝ) := baseMap (jump g c a b)

def Threads (g : GField) (c : Corr) (a b : ℝ) (G H : Loom) : Prop :=
  ∀ θ, θ ≠ 0 → ∃ φ, φ ≠ 0 ∧ Wire g c a b (G θ) (H φ)

/-- Two graphs joined by the flow (as sets). -/
structure Woven (n : ℕ∞) (g : GField) (c : Corr) (a b : ℝ) (G H : Loom) : Prop where
  start : Slice n G
  stop : Slice n H
  there : Threads g c a b G H
  back : Threads g c b a H G

section

variable {n : ℕ∞} {g : GField} {c : Corr} {a b : ℝ} {G H : Loom} {θ φ : X 3}

lemma wrap_reg (h : CAt n G θ) : CAt n (wrap G) θ := contDiffAt_id.prodMk h

lemma send_reg {J : Phase 3 → Phase 3} {z : Phase 3} (hj : CAt n J z)
    (hn : θ ≠ 0) (hx : (J z).1 ≠ 0) : CAt n (send J) (θ, z) :=
  (((contDiffAt_len hn).comp (f := Prod.fst) (θ, z) contDiffAt_fst).smul
    (((az_reg hx).comp z hj).comp (f := Prod.snd) (θ, z) contDiffAt_snd)).prodMk
      (hj.comp (f := Prod.snd) (θ, z) contDiffAt_snd)

namespace Woven

variable (W : Woven n g c a b G H)
include W

lemma symm : Woven n g c b a H G := ⟨W.stop, W.start, W.back, W.there⟩

variable (P : Patch k s g c)
include P

lemma wind_of_wire (w : Wire g c a b (G θ) (H φ)) (hf : φ ≠ 0) :
    wind g c a b G θ = len θ • ang φ := by
  change len θ • az (jump g c a b (G θ)) = _
  rw [w.go P, W.stop.angle hf]

lemma wind_len (hn : θ ≠ 0) : len (wind g c a b G θ) = len θ := by
  obtain ⟨φ, hf, w⟩ := W.there _ hn
  rw [W.wind_of_wire P w hf, len_smul, abs_of_pos (len_pos.mpr hn), len_ang hf, mul_one]

lemma wind_ne (hn : θ ≠ 0) : wind g c a b G θ ≠ 0 :=
  len_pos.mp (by rw [W.wind_len P hn]; exact len_pos.mpr hn)

lemma wind_mem (ht : θ ∈ shell 3) : wind g c a b G θ ∈ shell 3 :=
  (W.wind_len P (ne_zero_of_mem_shell ht)).trans ht

lemma wire (hn : θ ≠ 0) : Wire g c a b (G θ) (H (wind g c a b G θ)) := by
  obtain ⟨φ, hf, w⟩ := W.there _ hn
  rw [W.stop.congr (W.wind_ne P hn) hf]
  · exact w
  · rw [W.wind_of_wire P w hf, ang_smul (len_pos.mpr hn), ang_ang]

lemma wind_graph (hn : θ ≠ 0) :
    H (wind g c a b G θ) = jump g c a b (G θ) :=
  ((W.wire P hn).go P).symm

lemma carry_graph (hn : θ ≠ 0) :
    wrap H (wind g c a b G θ) = carry g c a b (wrap G θ) :=
  Prod.ext rfl (W.wind_graph P hn)

lemma wind_back (hn : θ ≠ 0) : wind g c b a H (wind g c a b G θ) = θ := by
  rw [W.symm.wind_of_wire P (W.wire P hn).symm hn, W.wind_len P hn, len_smul_ang]

lemma carry_reg (hn : θ ≠ 0) : CAt (depth k) (carry g c a b) (wrap G θ) :=
  send_reg ((W.wire P hn).jump_reg P) hn
    (by rw [← W.wind_graph P hn]; exact W.stop.away (W.wind_ne P hn))

lemma wind_diff (hn : θ ≠ 0) : DifferentiableAt ℝ (wind g c a b G) θ :=
  (((W.carry_reg P hn).diff depth_pos).comp θ
    ((wrap_reg (W.start.reg hn)).diff W.start.pos)).fst

lemma wind_inverse (hn : θ ≠ 0) (v : X 3) :
    fderiv ℝ (wind g c a b G) θ
      (fderiv ℝ (wind g c b a H) (wind g c a b G θ) v) = v := by
  have hφ := W.wind_ne P hn
  have e : (fun x => wind g c a b G (wind g c b a H x)) =ᶠ[𝓝 (wind g c a b G θ)] id :=
    (eventually_ne_nhds hφ).mono fun _ h => W.symm.wind_back P h
  have d := fderiv_chain (W.wind_diff P (W.symm.wind_ne P hφ)) (W.symm.wind_diff P hφ) v
  rw [e.fderiv_eq, fderiv_id, W.wind_back P hn] at d
  exact d.symm

end Woven

lemma wind_self (P : Patch k s g c) (sl : Slice n G) (t : ℝ) (hn : θ ≠ 0) :
    wind g c t t G θ = θ := by
  change len θ • az (jump g c t t (G θ)) = _
  rw [(P.self (sl.spot hn) t).go P, sl.angle hn, len_smul_ang]

end

/-! ## Frozen bunching, in graph coordinates -/

/-- Residual of a transition off the target graph. The derivative of
this controls the highest-order coefficient in graph transform. -/
def slip (T : Both → Both) (H : Loom) (p : Both) :=
  T p - wrap H (T p).1

section
variable {g : GField} {h : Horizon} {μ : ℝ}
open Real (exp)

lemma Point.spot {a : ℝ} {z : Phase 3} (p : Point s g h a z) : Spot z :=
  ⟨p.len_range.2.trans (by norm_num), p.unit⟩

namespace Base

variable (H : Base s g h)
include H

lemma slice (a : ℝ) : Slice 1 (horLift s h a) where
  pos := le_rfl
  round _ _ := H.hor.lift_ang _ _
  reg hn := H.lift_reg a hn
  band hn := ⟨(H.point a hn).spot.disk, Ioo_subset_Icc_self (H.point a hn).len_range⟩
  angle hn := H.az_lift a hn

lemma slip_eq (a b : ℝ) (p : Both) (hn : p.1 ≠ 0) :
    slip (send (dflow g a b)) (horLift s h b) p =
      (0, offset s h b (dflow g a b p.2)) := by
  simp [slip, send, offset, snap, wrap, dflow, dir_dir, H.hor.lift_smul _ _ (len_pos.mpr hn)]

lemma slip_bound {r : ℝ} (hm : 0 < μ) (hw : HorGrowth s g h μ)
    (hr : HorGain s g h r) :
    ∃ C > (0 : ℝ), ∀ (a b : ℝ) (θ : X 3), 0 ≤ dur s a b → θ ≠ 0 →
      ‖fderiv ℝ (slip (send (dflow g a b)) (horLift s h b)) (wrap (horLift s h a) θ)‖ ≤
        C * exp (-(r-μ)*dur s a b) := by
  obtain ⟨N, hN, normal⟩ := H.normal_dflow hw hm
  obtain ⟨G, hG, gain⟩ := point_gain hr
  refine ⟨G*N, by positivity, fun a b θ hab hn => ?_⟩
  let z := horLift s h a θ
  have p := H.point a hn
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have u := ((Moves.id (θ, z) v).snd.trans (.of_diff (p.seg b).flows.diff_dflow)).trans
    (.of_has (p.move b).offset_diff)
  have d := ((Moves.const _ _ (0 : X 3)).pair u).congr
    (g := slip (send (dflow g a b)) (horLift s h b))
    ((continuousAt_fst.eventually (eventually_ne_nhds hn)).mono fun q hq => H.slip_eq _ _ q hq)
  rw [show wrap (horLift s h a) θ = (θ, z) from rfl, d.velocity]
  rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), ← abs_dur hab]
  refine (unweight (norm_nonneg _) hG.le (gain _ _ _ p hab) (normal _ _ _ p v.2)).trans ?_
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

lemma base_bound (hm : 0 < μ) (hw : HorGrowth s g h μ) :
    ∃ C > (0 : ℝ), ∀ (a b : ℝ) (θ : X 3), θ ∈ shell 3 →
      ‖fderiv ℝ (baseMap (dflow g a b) (horLift s h a)) θ‖ ≤ C * exp (μ * |b-a|) := by
  obtain ⟨A, hA, dyn⟩ := rate_bound hw
  have co : ContinuousOn (fderiv ℝ len) (shell 3) := fun θ ht =>
    ((contDiffAt_len (n := 1) (ne_zero_of_mem_shell ht)).continuousAt_fderiv
      (by simp)).continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_shell 3).exists_bound_of_continuousOn co
  refine ⟨A+|B|, by positivity, fun a b θ ht => ?_⟩
  have hn := ne_zero_of_mem_shell ht
  have d : DifferentiableAt ℝ (horFlow s g h a b) θ :=
    (H.hor.reg_flow H.good a b hn).right.right.diff le_rfl
  change ‖fderiv ℝ (fun θ => len θ • horFlow s g h a b θ) θ‖ ≤ _
  rw [fderiv_fun_smul (differentiableAt_len hn) d, len_of_mem_shell ht, one_smul, add_mul]
  refine (norm_add_le ..).trans (add_le_add (dyn a b θ ht) ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_mul ((hB θ ht).trans (le_abs_self _))
    ((norm_le_one_of_mem_shell (H.hor.flow_mem H.good a b hn)).trans
      (Real.one_le_exp (mul_nonneg hm.le (abs_nonneg _)))) (norm_nonneg _) (abs_nonneg _)

lemma factor_back_bound {r : ℝ} (hr : HorGain s g h r) :
    ∃ C > (0 : ℝ), ∀ a b θ, 0 ≤ dur s a b → θ ≠ 0 →
      factor g b a (horLift s h b θ) ≤ C * exp (-r*dur s a b) := by
  obtain ⟨C, hC, gain⟩ := point_gain hr
  refine ⟨C, hC, fun a b θ hab hn => ?_⟩
  have p := H.point b hn
  have hg := gain _ _ _ (p.move a) hab
  rw [abs_dur hab, (p.seg a).flows.factor_symm, ← div_eq_mul_inv,
    le_div_iff₀ (p.seg a).flows.factor_pos] at hg
  rwa [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]

end Base

/-- Common contraction coefficient: slip × (inverse angular stretch)^j
for the j-jet (also j = 0 for final attraction); and inverse frequency
gain × inverse angular stretch to contract a contact form, a convenient
way of identifying the graph's direction as the conormal of its position
surface. -/
def compound (k : ℕ) (slipSize factorBack windBack : ℝ) :=
  max slipSize factorBack * max 1 windBack ^ depth k

def frozenCoeff (k : ℕ) (s : Side) (g : GField) (h : Horizon) (a b : ℝ) (θ φ : X 3) :=
  compound k
    ‖fderiv ℝ (slip (send (dflow g a b)) (horLift s h b)) (wrap (horLift s h a) θ)‖
    (factor g b a (horLift s h b φ))
    ‖fderiv ℝ (baseMap (dflow g b a) (horLift s h b)) φ‖

/-- Some fixed step makes the coefficient small in a frozen model:
slip is normal decay (slip = offset of endpoint; differentiation and
the normal estimate give decay rate r - μ); inverse frequency has
decay rate r; angular maps grow with exponent μ both ways. Bunching
ensures a negative net exponent. -/
lemma frozen_small (ha : IsAttractor k s g h) :
    ∃ T ≥ (1 : ℝ), ∀ a b, dur s a b = T → ∀ θ ∈ shell 3, ∀ φ ∈ shell 3,
      frozenCoeff k s g h a b θ φ < 1/2 := by
  obtain ⟨μ, hm, hw, hr⟩ := ha.bunched
  let r := bunch k * μ
  change HorGain s g h r at hr
  obtain ⟨N, hN, hn⟩ := ha.hbase.slip_bound hm hw hr
  obtain ⟨F, hF, hf⟩ := ha.hbase.factor_back_bound hr
  obtain ⟨A, hA, hq⟩ := ha.hbase.base_bound hm hw
  have neg : -(r-μ) + depth k * μ < 0 := by
    unfold r depth bunch
    push_cast
    linarith only [hm, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hm.le]
  have lim := (exp_decay neg).const_mul (max N F * max 1 A ^ depth k)
  rw [mul_zero] at lim
  obtain ⟨T, small, hT⟩ := ((lim.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))).and
    (eventually_ge_atTop 1)).exists
  refine ⟨T, hT, fun a b he θ ht φ hp => ?_⟩
  subst T
  have hab := zero_le_one.trans hT
  apply lt_of_le_of_lt _ small
  change _ ≤ _ * exp (_ * dur s a b)
  rw [add_mul, Real.exp_add, mul_assoc (depth k : ℝ), Real.exp_nat_mul,
    mul_mul_mul_comm, ← mul_pow]
  unfold frozenCoeff compound
  apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) _ _) (by positivity) (by positivity)
  · apply max_le
    · exact (hn _ _ _ hab (ne_zero_of_mem_shell ht)).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le)
    · refine (hf _ _ _ hab (ne_zero_of_mem_shell hp)).trans
        (mul_le_mul (le_max_right ..) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
          (by positivity))
      exact mul_le_mul_of_nonneg_right (neg_le_neg (sub_le_self _ hm.le)) hab
  · apply max_le
    · exact one_le_mul_of_one_le_of_one_le (le_max_left ..) (Real.one_le_exp (by positivity))
    · have h := hq b a φ hp
      rw [abs_sub_comm, abs_dur hab] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)

/-- The same expression in corrected coordinates. -/
def coeff (k : ℕ) (g : GField) (c : Corr) (a b : ℝ) (G H : Loom) (θ φ : X 3) :=
  compound k
    ‖fderiv ℝ (slip (carry g c a b) H) (wrap G θ)‖
    (factor g b a (undo c (b, H φ)))
    ‖fderiv ℝ (wind g c b a H) φ‖

lemma compound_slip {s f w : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w) {j : ℕ} (hj : j ≤ depth k) :
    s * w ^ j ≤ compound k s f w :=
  mul_le_mul (le_max_left ..)
    ((pow_le_pow_left₀ hw (le_max_right 1 w) _).trans (pow_le_pow_right₀ (le_max_left ..) hj))
    (by positivity) (by positivity)

lemma compound_factor {s f w : ℝ} (hf : 0 ≤ f) (hw : 0 ≤ w) :
    f * w ≤ compound k s f w := by
  unfold compound
  rw [max_comm s]
  simpa only [pow_one, compound] using (compound_slip (k := k) (f := s) (j := 1) hf hw
    (by unfold depth; omega))

end

/-! ## Comparing in a window -/

lemma Patch.lower {j : ℕ} {g : GField} {c : Corr} (P : Patch k s g c) (hle : j ≤ k) :
    Patch j s g c :=
  ⟨P.good.of_le (by exact_mod_cast (show j+15 ≤ k+15 by omega)), P.corr.of_le
    (by exact_mod_cast (show depth j ≤ depth k by unfold depth; omega)), P.ker⟩

/-- A freeze on some cut window. -/
structure Around (k : ℕ) (s : Side) (g : ℋ GField) (c : ℋ Corr) (B : ℋ ℝ)
    (g₀ : GField) (h₀ : Horizon) : Prop where
  patches : Ev (Patch k s g c)
  att : IsAttractor k s g₀ h₀
  cmp : WeakCmp g c B g₀ (horSet s h₀)

section

variable {g : ℋ GField} {c : ℋ Corr} {B a b : ℋ ℝ} {g₀ : GField} {h₀ : Horizon}
    {a₀ b₀ : ℝ} {z y : ℋ (Phase 3)} {z₀ : Phase 3}

lemma around (fr : Freezes k s g c) (P : Ev (Patch k s g c)) (a : ℋ ℝ) :
    ∃ B : ℋ ℝ, ∃ a₀ g₀ h₀, Around k s g c B g₀ h₀ ∧ Cv (a-B) a₀ := by
  obtain ⟨B, ⟨a₀, ca⟩, g₀, h₀, att, cmp⟩ := fr.freeze a
  exact ⟨B, a₀, g₀, h₀, ⟨P, att, cmp⟩, ca⟩

lemma jetOne {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (E → F)} {x : ℋ E} {f₀ : E → F} {x₀ : E}
    (rf : Ev (CAt 1 f x)) (r₀ : CAt 1 f₀ x₀) (v : Cv (f x) (f₀ x₀))
    (d : ∀ w : E, Cv (fderiv ℝ f x w) (fderiv ℝ f₀ x₀ w)) :
    CvJet 1 f x f₀ x₀ := by
  refine ⟨fun _ h => rf.mono fun r => r.lower h, r₀, ?_⟩
  rintro (_|⟨i, _|⟨j, w⟩⟩) h
  · exact v
  · exact d _
  · norm_cast at h

namespace Around

variable (M : Around k s g c B g₀ h₀)
include M

lemma basic : Around 0 s g c B g₀ h₀ :=
  ⟨M.patches.mono (fun P => P.lower (Nat.zero_le k)), M.att.of_le (Nat.zero_le k), M.cmp⟩

variable (ca : Cv (a-B) a₀)
include ca

lemma act (hz : Ev (z ∈ disk)) (cz : Cv z z₀) : Cv (Corr.act c (a, z)) z₀ :=
  (M.cmp.corr ca cz (hz.mono fun h => h.2) (hz.mono fun h => h.1)).1

lemma cv_undo (hz : Ev (Spot z)) (cz : Cv z z₀) : Cv (undo c (a, z)) z₀ := by
  have hd : Ev (undo c (a, z) ∈ disk) := by
    evt [M.patches, hz] with P hz
    exact (P.undo_spot _ hz).disk
  obtain ⟨x, _, cx⟩ := exists_cv_mem disk_compact hd
  have cu : Cv z x := (M.act ca hd cx).congr_ev (by
    evt [M.patches, hz] with P hz
    exact P.act_undo _ hz)
  rwa [tendsto_nhds_unique cz cu]

variable (cb : Cv (b-B) b₀) (w : Ev (Wire g c a b z y)) (cz : Cv z z₀)
include cb w cz

lemma end_pair :
    Cv y (dflow g₀ a₀ b₀ z₀) ∧
    Cv (factor g a b (undo c (a, z))) (factor g₀ a₀ b₀ z₀) := by
  have cmp := M.cmp.ray ca cb (M.cv_undo ca (w.mono Wire.start) cz)
    (w.mono Wire.unit) (w.mono Wire.seg)
  refine ⟨(M.act cb (w.mono fun w => disk_end w.seg) cmp.2.1).congr_ev ?_, cmp.2.2⟩
  evt [M.patches, w] with P w
  exact w.go P

variable (p : Point s g₀ h₀ a₀ z₀)
include p

/-- Key consequence of weak comparison. Start on-shell, at a spot
infinitely close to the frozen graph. To vary the crossing map at
that spot (including times), pass variations through the initial
inverse correction. They need not stay bounded; what *does* converge
is their correction (to Ddir at the frozen point). So linear comparison
applies; we have full C¹ approximation there in corrected coordinates. -/
lemma crossingJet :
    CvJet 1 (crossing g c) (a, b, z)
      (fun q => dflow g₀ q.1 q.2.1 q.2.2) (a₀, b₀, z₀) := by
  refine jetOne ?_ (p.seg b₀).flows.dreg ?_ ?_
  · evt [M.patches, w] with P w
    exact (w.reg P).lower depth_pos
  · exact (M.end_pair ca cb w cz).1.congr_ev (by
      evt [M.patches, w] with P w
      exact (w.go P).symm)
  · rintro ⟨da, db, v⟩
    have ini : Cv (fderiv ℝ (Corr.act c) (a, undo c (a, z))
        (da, fderiv ℝ (undo c) (a, z) (da, v))) (fderiv ℝ dir z₀ v) := by
      refine ((cz.post ((dir_reg p.snd_ne).continuousAt_fderiv (by simp))).clm_apply
        cv_const).congr_ev ?_
      evt [M.patches, w] with P w
      exact (P.diff_undo _ w.start _ _).symm
    have cv := M.cmp.linear ca cb (M.cv_undo ca (w.mono Wire.start) cz)
      (w.mono Wire.unit) (w.mono Wire.seg) (fun x _ => (p.move x).mem)
      cv_const (cv_const : Cv db db) ini
    have e := (p.seg b₀).flows.dflowVar_dir da db v
    rw [dir_of_freq p.unit] at e
    rw [e] at cv
    refine cv.congr_ev ?_
    evt [M.patches, w] with P w
    exact (w.diff P _ _ _).symm

lemma jumpJet : CvJet 1 (jump g c a b) z (dflow g₀ a₀ b₀) z₀ :=
  (M.crossingJet ca cb w cz p).right.right

end Around

lemma sendJet {n : ℕ∞} {θ : ℋ (X 3)} {θ₀ : X 3}
    {J : ℋ (Phase 3 → Phase 3)} {J₀ : Phase 3 → Phase 3}
    (cz : Cv z z₀) (cj : CvJet n J z J₀ z₀)
    (ct : Cv θ θ₀) (hn : θ₀ ≠ 0) (hx : (J₀ z₀).1 ≠ 0) :
    CvJet n (send J) (θ, z) (send J₀) (θ₀, z₀) := by
  have i := CvJet.id (k := n) (ct.prodMk_nhds cz)
  have j := i.snd.thenPost cj
  exact ((i.fst.smooth (contDiffAt_len hn)).smul (j.smooth (az_reg hx))).prodMk j

end

/-- Compare a family of slices to a limiting slice on punctured space. -/
def Tracks (n : ℕ∞) (G : ℋ Loom) (H : Loom) : Prop :=
  ∀ ⦃θ : ℋ (X 3)⦄ ⦃θ₀ : X 3⦄, Cv θ θ₀ → θ₀ ≠ 0 → CvJet n G θ H θ₀

lemma Tracks.wrapJet {n : ℕ∞} {G : ℋ Loom} {H : Loom} (t : Tracks n G H)
    {θ : ℋ (X 3)} {θ₀ : X 3} (ct : Cv θ θ₀) (hn : θ₀ ≠ 0) :
    CvJet n (wrap G) θ (wrap H) θ₀ :=
  (CvJet.id ct).prodMk (t ct hn)

/-- Two C¹-matched slices in a window, joined by corrected flow.
Everything in the graph transition can be compared to first order. -/
structure Scene (k : ℕ) (n : ℕ∞) (s : Side) (g : ℋ GField) (c : ℋ Corr)
    (a b : ℋ ℝ) (G H : ℋ Loom) (B : ℋ ℝ)
    (g₀ : GField) (h₀ : Horizon) (a₀ b₀ : ℝ) : Prop extends Around k s g c B g₀ h₀ where
  ca : Cv (a-B) a₀
  cb : Cv (b-B) b₀
  woven : Ev (Woven n g c a b G H)
  ta : Tracks 1 G (horLift s h₀ a₀)
  tb : Tracks 1 H (horLift s h₀ b₀)

/-- Strict bunching for this step. -/
def Cheap (k : ℕ) (g : GField) (c : Corr) (a b : ℝ) (G H : Loom) : Prop :=
  ∀ θ ∈ shell 3, ∀ φ ∈ shell 3, coeff k g c a b G H θ φ < 1/2

/-- Raw bounds (without smallness) on a step: slope at target,
backward angular cost, contraction coefficient. -/
def Rates (k : ℕ) (g : GField) (c : Corr) (a b : ℝ) (G H : Loom) (K : ℝ) : Prop :=
  ∀ φ ∈ shell 3, ‖fderiv ℝ (wrap H) φ‖ ≤ K ∧ ‖fderiv ℝ (wind g c b a H) φ‖ ≤ K ∧
    ∀ θ ∈ shell 3, coeff k g c a b G H θ φ ≤ K

lemma Long.bounds {x y : ℋ ℝ} {y₀ : ℝ} (hx : Long x) (cy : Cv y y₀) :
    Ev (y ≤ x) := by
  obtain ⟨Y, hY⟩ := exists_gt y₀
  evt [cy.ev (gt_mem_nhds hY), hx Y] with hy hx
  exact le_trans (le_of_lt hy) hx

namespace Scene

variable {n : ℕ∞} {g : ℋ GField} {c : ℋ Corr} {a b : ℋ ℝ} {G H : ℋ Loom} {B : ℋ ℝ}
    {g₀ : GField} {h₀ : Horizon} {a₀ b₀ : ℝ}
    (S : Scene k n s g c a b G H B g₀ h₀ a₀ b₀)
include S

lemma symm : Scene k n s g c b a H G B g₀ h₀ b₀ a₀ :=
  ⟨S.toAround, S.cb, S.ca, S.woven.mono Woven.symm, S.tb, S.ta⟩

variable {θ : ℋ (X 3)} {θ₀ : X 3} (ct : Cv θ θ₀) (hn : θ₀ ≠ 0)
include ct hn

lemma wire : Ev (Wire g c a b (G θ) (H (wind g c a b G θ))) := by
  evt [S.woven, S.patches, ct.ev (eventually_ne_nhds hn)] with W P ht
  exact W.wire P ht

lemma carried :
    CvJet 1 (carry g c a b) (wrap G θ)
      (send (dflow g₀ a₀ b₀)) (wrap (horLift s h₀ a₀) θ₀) := by
  have p := S.att.hbase.point a₀ hn
  have cz := (S.ta ct hn).val
  exact sendJet cz (S.jumpJet S.ca S.cb (S.wire ct hn) cz p) ct hn (p.move b₀).ne

lemma windJet :
    CvJet 1 (wind g c a b G) θ
      (baseMap (dflow g₀ a₀ b₀) (horLift s h₀ a₀)) θ₀ :=
  ((S.ta.wrapJet ct hn).thenPost (S.carried ct hn)).fst

lemma factor_cv :
    Cv (factor g a b (undo c (a, G θ))) (factor g₀ a₀ b₀ (horLift s h₀ a₀ θ₀)) :=
  (S.end_pair S.ca S.cb (S.wire ct hn) (S.ta ct hn).val).2

omit ct in
lemma slipJet {w : ℋ Both}
    (j : CvJet 1 (carry g c a b) w (send (dflow g₀ a₀ b₀)) (wrap (horLift s h₀ a₀) θ₀)) :
    CvJet 1 (slip (carry g c a b) H) w
      (slip (send (dflow g₀ a₀ b₀)) (horLift s h₀ b₀)) (wrap (horLift s h₀ a₀) θ₀) := by
  have ne : baseMap (dflow g₀ a₀ b₀) (horLift s h₀ a₀) θ₀ ≠ 0 :=
    smul_ne_zero (len_pos.mpr hn).ne' ((S.att.hbase.point a₀ hn).move b₀).az_ne
  exact j.sub (j.fst.thenPost (S.tb.wrapJet j.fst.val ne))

lemma coeff_cv {φ : ℋ (X 3)} {φ₀ : X 3} (cp : Cv φ φ₀) (hp : φ₀ ≠ 0) :
    Cv (coeff k g c a b G H θ φ) (frozenCoeff k s g₀ h₀ a₀ b₀ θ₀ φ₀) :=
  (((S.slipJet hn (S.carried ct hn)).fderiv_cv le_rfl).norm.max (S.symm.factor_cv cp hp)).mul
    ((tendsto_const_nhds.max (((S.symm.windJet cp hp).fderiv_cv le_rfl).norm)).pow _)

omit ct hn in
lemma coeff_small
    (small : ∀ θ ∈ shell 3, ∀ φ ∈ shell 3, frozenCoeff k s g₀ h₀ a₀ b₀ θ φ < 1/2) :
    Ev (Cheap k g c a b G H) := by
  simp only [Cheap, Ev.forall_iff, Ev.imp_iff]
  intro θ ht φ hp
  obtain ⟨θ₀, ht, ct⟩ := exists_cv_mem (isCompact_shell 3) ht
  obtain ⟨φ₀, hp, cp⟩ := exists_cv_mem (isCompact_shell 3) hp
  exact (S.coeff_cv ct (ne_zero_of_mem_shell ht) cp (ne_zero_of_mem_shell hp)).ev
    (gt_mem_nhds (small _ ht _ hp))

omit ct hn in
lemma rates {K : ℋ ℝ} (large : Long K) : Ev (Rates k g c a b G H K) := by
  simp only [Rates, Ev.forall_iff, Ev.imp_iff, Ev.and_iff]
  intro φ hp
  obtain ⟨_, hp, cp⟩ := exists_cv_mem (isCompact_shell 3) hp
  have hn := ne_zero_of_mem_shell hp
  refine ⟨large.bounds ((S.tb.wrapJet cp hn).fderiv_cv le_rfl).norm,
    large.bounds ((S.symm.windJet cp hn).fderiv_cv le_rfl).norm, fun θ ht => ?_⟩
  obtain ⟨_, ht, ct⟩ := exists_cv_mem (isCompact_shell 3) ht
  exact large.bounds (S.coeff_cv ct (ne_zero_of_mem_shell ht) cp hn)

end Scene

/-! ## A horizontal test for a propagated graph

Take a sequence of parameterized surfaces. Suppose each sequence of parameters
sees a limit on a given frozen graph, and that for *every* limiting nonzero
tangent parameter, its image by the differential has a nonzero horizontal
limit after rescaling. This suffices for regraphing and C¹ comparison of
the regraphed slices. No bound on stretching of the parameterization itself
is needed.
-/

structure View (s : Side) (G : ℋ Loom) (α : ℋ (X 3)) (g : GField) (h : Horizon)
    (b : ℝ) (α₀ : X 3) (z : Phase 3) : Prop where
  parameter : Cv α α₀
  cv : Cv (G α) z
  point : Point s g h b z
  sees {v : ℋ (X 3)} {v₀ : X 3} :
    Cv v v₀ → v₀ ≠ 0 → α₀ ⬝ᵥ v₀ = 0 →
    ∃ (r : ℋ ℝ) (w : Phase 3), Ev (0 < r) ∧
      Cv (r • fderiv ℝ G α v) w ∧ w ≠ 0 ∧ w = project s h b z w

def Looks (s : Side) (G : ℋ Loom) (g : GField) (h : Horizon) (b : ℝ) : Prop :=
  ∀ ⦃α : ℋ (X 3)⦄, Ev (α ∈ shell 3) → ∃ α₀ z, View s G α g h b α₀ z

section
variable {G : ℋ Loom} {α v : ℋ (X 3)} {g : GField} {h : Horizon} {b : ℝ}

open ContinuousLinearMap renaming map_zero → clm_zero, map_smul → clm_smul

namespace View

variable {α₀ : X 3} {z : Phase 3} (V : View s G α g h b α₀ z)
include V

/-- Test on arbitrary nonzero tangent v (by normalizing v). -/
lemma image (ht : Ev (α ⬝ᵥ v = 0)) (hn : Ev (v ≠ 0)) :
    ∃ (r : ℋ ℝ) (w : Phase 3), Ev (0 < r) ∧ Cv (r • fderiv ℝ G α v) w ∧
      turn z w ≠ 0 ∧ w = project s h b z w := by
  obtain ⟨v₀, hv, cv⟩ := cv_unit hn
  have ht₀ : α₀ ⬝ᵥ v₀ = 0 := cvEqK (cv_dot V.parameter cv)
    (by evt [ht]; rw [dotProduct_smul, ht, smul_zero])
  obtain ⟨r, w, hr, cw, hw, tw⟩ := V.sees cv hv ht₀
  refine ⟨r/‖v‖, w, ?_, cw.congr_ev ?_, ?_, tw⟩
  · evt [hr, hn]; positivity
  · evt []
    rw [clm_smul, smul_smul, div_eq_mul_inv]
  · intro he
    exact hw (tw.trans (by simp [project, he]))

lemma rank (ht : Ev (α ⬝ᵥ v = 0))
    (he : Ev (turn (G α) (fderiv ℝ G α v) = 0)) : Ev (v = 0) := by
  by_contra hn
  obtain ⟨_, _, _, cw, ne, _⟩ := V.image ht (Ev.not_iff.mpr hn)
  have cv := (cv_turn V.cv V.point.ne).clm_apply cw
  exact ne (cvEqK cv (by evt [he]; rw [clm_smul, he, smul_zero]))

/-- To identify the image of a tangent under DG, we only need to
know its change of position angle. Indeed a positive multiple has
nonzero horizontal limit w, so the scale can be recovered from the
angle change (its norm divided by that of the multiple's). -/
lemma recover (ht : Ev (α ⬝ᵥ v = 0)) {q : X 3}
    (cq : Cv (turn (G α) (fderiv ℝ G α v)) q) :
    Cv (fderiv ℝ G α v) (fderiv ℝ (horLift s h b) (az z) q) := by
  by_cases hz : Ev (v = 0)
  · obtain rfl : q = 0 := cvEqK cq (by evt [hz]; rw [hz, clm_zero, clm_zero])
    rw [clm_zero]
    exact cv_const.congr_ev (by evt [hz]; rw [hz, clm_zero])
  obtain ⟨r, w, hr, cw, ne, tw⟩ := V.image ht (Ev.not_iff.mpr hz)
  have c := cv_turn V.cv V.point.ne
  have cv := c.clm_apply cw
  let m := ‖q‖ / ‖turn z w‖
  have cm : Cv r⁻¹ m := by
    refine Cv.congr_ev (cq.norm.div cv.norm (norm_ne_zero_iff.mpr ne)) ?_
    evt [hr, cv.ev (eventually_ne_nhds ne)] with hr tv
    rw [Pi.div_apply, div_eq_iff (norm_ne_zero_iff.mpr tv), clm_smul, norm_smul,
      Real.norm_of_nonneg hr.le, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have result : Cv (fderiv ℝ G α v) (m • w) :=
    Cv.congr_ev (cm.smul cw) (by evt [hr]; exact inv_smul_smul₀ hr.ne' _)
  have e := tendsto_nhds_unique cq (c.clm_apply result)
  rwa [e, clm_smul, clm_smul, show fderiv ℝ (horLift s h b) (az z) (turn z w) = w from tw.symm]

end View

lemma Point.band {z : Phase 3} (p : Point s g h b z) {y : ℋ (Phase 3)} (cy : Cv y z)
    (hd : Ev (y ∈ disk)) : Ev (y ∈ bandSpot) :=
  hd.and ((cy.post (continuous_len.comp continuous_fst).continuousAt).ev
    (Icc_mem_nhds p.len_range.1 p.len_range.2))

variable {n : ℕ∞}

lemma Looks.graphical (L : Looks s G g h b) (P : Ev (Parametric n G)) :
    Ev (Graphical n G) := by
  have : Ev (∀ θ v, θ ∈ shell 3 → θ ⬝ᵥ v = 0 →
      turn (G θ) (fderiv ℝ G θ v) = 0 → v = 0) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro θ v hθ
    obtain ⟨_, _, V⟩ := L hθ
    exact V.rank
  evt [P, this]
  exact ⟨P, fun h => this _ _ h⟩

lemma Base.lift_ang_diff (H : Base s g h) (a : ℝ) {θ : X 3} (hn : θ ≠ 0) (v : X 3) :
    fderiv ℝ (horLift s h a) θ v =
      fderiv ℝ (horLift s h a) (ang θ) (fderiv ℝ ang θ v) := by
  have dne : ang θ ≠ 0 := ne_zero_of_mem_shell (ang_mem hn)
  rw [← fderiv_chain ((H.lift_reg a dne).diff le_rfl) (differentiableAt_ang hn),
    show (fun p => horLift s h a (ang p)) = horLift s h a from funext (H.hor.lift_ang _)]

lemma Base.lift_tan_ne (H : Base s g h)
    (a : ℝ) {θ v : X 3} (ht : θ ∈ shell 3) (hv : v ≠ 0) (hd : θ ⬝ᵥ v = 0) :
    fderiv ℝ (horLift s h a) θ v ≠ 0 := by
  intro he
  have t := (H.slice a).turn_diff (ne_zero_of_mem_shell ht) v
  rw [he, clm_zero, fderiv_ang_of_mem ht, tanPart_of_dot hd] at t
  exact hv t.symm

/-- Regraph. Now az ∘ regraph = ang, so the angular differential
is known. `recover` applied to the tangent v = D(yieldTo)(input)
gives the full limit of the differential, as required. -/
lemma Looks.tracks (L : Looks s G g h b) (gp : Ev (Graphical n G)) :
    Tracks 1 (regraph G) (horLift s h b) := by
  intro θ θ₀ ct hn
  have ht := ct.ev (eventually_ne_nhds hn)
  obtain ⟨_, z, V⟩ := L (α := yieldTo G θ) (by evt [gp, ht]; exact (gp.yields ht).1)
  have H := V.point.toBase
  have e : az z = ang θ₀ :=
    cvEq (V.cv.post (az_diff V.point.ne).continuousAt) (ct.post (continuousAt_ang hn))
      (by evt [gp, ht]; exact (gp.yields ht).2)
  refine jetOne ?_ (H.lift_reg b hn) ?_ (fun v => ?_)
  · evt [gp, ht]; exact (gp.slice.reg ht).lower gp.pos
  · rw [← H.hor.lift_ang, ← e, V.point.lift]
    exact V.cv
  · let w : ℋ (X 3) := fderiv ℝ (yieldTo G) θ v
    have htw : Ev (yieldTo G θ ⬝ᵥ w = 0) := by
      evt [gp, ht]
      exact shell_fderiv_tan ((gp.yield_reg ht).diff gp.pos)
        ((eventually_ne_nhds ht).mono fun _ h => (gp.yields h).1) v
    have d : Cv (fderiv ℝ ang θ v) (fderiv ℝ ang θ₀ v) :=
      (ct.post ((contDiffAt_ang (k := 1) hn).continuousAt_fderiv (by simp))).clm_apply cv_const
    rw [H.lift_ang_diff b hn v, ← e]
    refine (V.recover htw (d.congr_ev ?_)).congr_ev ?_
    · evt [gp, ht]
      rw [← gp.slice.turn_diff ht, gp.diff ht]; rfl
    · evt [gp, ht]; exact (gp.diff ht v).symm

end

/-! ## Propagation from a seed -/

/-- Push the parameterized seed forward in corrected coordinates. -/
def pushSeed (g : GField) (c : Corr) (a b : ℝ) (G : Loom) :=
  jump g c a b ∘ G

/-- The propagated graph, after reparameterization. -/
def sail (g : GField) (c : Corr) (G : Loom) (a b : ℝ) :=
  regraph (pushSeed g c a b G)

/-- Successful propagation from a seed starting at a to a later cut b. -/
structure Bloom (k : ℕ) (s : Side) (g : GField) (c : Corr) (G : Loom)
    (a b : ℝ) : Prop where
  patch : Patch k s g c
  seed : Slice (depth k) G
  dur_ok : 0 ≤ dur s a b
  graphical : Graphical (depth k) (pushSeed g c a b G)

namespace Bloom

variable {g : GField} {c : Corr} {G : Loom} {a b t : ℝ}
    (bl : Bloom k s g c G a b)
include bl

lemma slice : Slice (depth k) (sail g c G a b) := bl.graphical.slice

lemma outbound : Threads g c a b G (sail g c G a b) := by
  intro θ ht
  let P := pushSeed g c a b G
  have hn := bl.graphical.away ht
  refine ⟨(P θ).1, hn, ?_⟩
  rw [sail, bl.graphical.back ht hn rfl]
  exact bl.patch.forward (bl.seed.spot ht) bl.dur_ok

lemma inbound : Threads g c b a (sail g c G a b) G := by
  intro θ ht
  have hn := bl.graphical.yield_ne ht
  exact ⟨_, hn, (bl.patch.forward (bl.seed.spot hn) bl.dur_ok).symm⟩

lemma weave : Woven (depth k) g c a b G (sail g c G a b) :=
  ⟨bl.seed, bl.slice, bl.outbound, bl.inbound⟩

lemma connect (bt : Bloom k s g c G a t) :
    Threads g c b t (sail g c G a b) (sail g c G a t) := by
  intro θ ht
  obtain ⟨_, hn, w⟩ := bl.inbound _ ht
  obtain ⟨_, hn', w'⟩ := bt.outbound _ hn
  exact ⟨_, hn', w.trans w'⟩

lemma woven (bt : Bloom k s g c G a t) :
    Woven (depth k) g c b t (sail g c G a b) (sail g c G a t) :=
  ⟨bl.slice, bt.slice, bl.connect bt, bt.connect bl⟩

end Bloom

/-- Seed frozen at its starting cut in a family. -/
structure Bud (k : ℕ) (s : Side) (g : ℋ GField) (c : ℋ Corr)
    (G : ℋ Loom) (a : ℋ ℝ) (g₀ : GField) (h₀ : Horizon) : Prop
    extends Around k s g c a g₀ h₀ where
  freezes : Freezes k s g c
  seed : Ev (Slice (depth k) G)
  tracks : Tracks 1 G (horLift s h₀ 0)

namespace Bud

variable {g : ℋ GField} {c : ℋ Corr} {a b : ℋ ℝ} {G : ℋ Loom}
    {g₀ : GField} {h₀ : Horizon} (S : Bud k s g c G a g₀ h₀)
include S

omit S in
lemma cv_self (a : ℋ ℝ) : Cv (a-a) 0 := by simp

variable {α v : ℋ (X 3)} {α₀ v₀ : X 3}

lemma spot (hα : Ev (α ∈ shell 3)) : Ev (Spot (G α)) := by
  evt [S.seed, hα] with sl hα
  exact sl.spot (ne_zero_of_mem_shell hα)

lemma wire (hab : Ev (0 ≤ dur s a b)) (hα : Ev (α ∈ shell 3)) :
    Ev (Wire g c a b (G α) (pushSeed g c a b G α)) := by
  evt [S.patches, S.spot hα, hab] with P hz hab
  exact P.forward hz hab

/-- The view at a finite time: direct C¹ comparison at points of the
frozen graph. Dflow preserves nonzero tangent vectors there. -/
lemma short {b₀ : ℝ} (hab : Ev (0 ≤ dur s a b)) (cb : Cv (b-a) b₀) :
    Looks s (pushSeed g c a b G) g₀ h₀ b₀ := by
  intro α hα
  obtain ⟨α₀, ht, ct⟩ := exists_cv_mem (isCompact_shell _) hα
  have hn := ne_zero_of_mem_shell ht
  have H := S.att.hbase
  have p := H.point 0 hn
  have ts := S.tracks ct hn
  have j := ts.thenPost (S.jumpJet (cv_self a) cb (S.wire hab hα) ts.val p)
  refine ⟨α₀, _, ct, j.val, p.move b₀, ?_⟩
  intro v v₀ cv hv hd
  have dv := (j.fderiv_cv le_rfl).clm_apply cv
  have F := (p.seg b₀).flows
  have eq := fderiv_chain F.diff_dflow ((H.lift_reg 0 hn).diff le_rfl) v₀
  simp only [Function.comp_def, eq] at dv
  refine ⟨1, _, Ev.all zero_lt_one, dv.congr_ev (by evt []; rw [one_smul]; rfl), ?_, ?_⟩
  · intro he
    have i := F.ddflow_symm (fderiv ℝ (horLift s h₀ 0) α₀ v₀)
    rw [he, ContinuousLinearMap.map_zero, H.dir_tangent 0 hn] at i
    exact H.lift_tan_ne 0 ht hv hd i.symm
  · rw [H.hor.diff_dflow_lift H.good _ _ hn, Function.comp_apply,
      H.hor.dflow_lift H.good _ _ hn]
    exact (H.project_tangent _ (ne_zero_of_mem_shell (H.hor.flow_mem H.good _ _ hn)) _).symm

/-- For long propagation we'll be in the horizontal regime proved
in `Records`. This is the Leg obtained by differentiating the seed. -/
def startLeg (g : GField) (c : Corr) (a : ℝ) (G : Loom) (α v : X 3) : Leg :=
  ⟨g, c, a, undo c (a, G α), fderiv ℝ (undo c) (a, G α) (0, fderiv ℝ G α v)⟩

/-- In the initial window a tangent from the seed matches a nonzero
tangent to the frozen graph (in corrected coordinates). Thus we have
a `ReadyRun`. -/
lemma run (hα : Ev (α ∈ shell 3)) (ct : Cv α α₀)
    (ht : α₀ ∈ shell 3) (cv : Cv v v₀) (hv : v₀ ≠ 0) (hd : α₀ ⬝ᵥ v₀ = 0) :
    ReadyRun s (startLeg g c a G α v) := by
  have hn := ne_zero_of_mem_shell ht
  have H := S.att.hbase
  have p := H.point 0 hn
  have ts := S.tracks ct hn
  have hz := S.spot hα
  have tan := (H.project_tangent 0 hn v₀).symm
  have hs : Ev (Spot (undo c (a, G α))) := by
    evt [S.patches, hz] with P hz
    exact P.undo_spot _ hz
  refine .of_start (S.freezes.of_le (Nat.zero_le _)) (hs.mono Spot.adm) S.cmp
    S.toAround.basic.att (cv_self a) ?_ (fun x _ => (p.move x).mem) ?_
    (tangent_nonfast S.att p tan (H.lift_tan_ne 0 ht hv hd))
  · refine (S.cv_undo (cv_self a) hz ts.val).congr_ev ?_
    evt [hs]
    exact (dir_of_freq hs.unit).symm
  · have dj := (ts.val.post ((dir_reg p.snd_ne).continuousAt_fderiv (by simp))).clm_apply
      ((ts.fderiv_cv le_rfl).clm_apply cv)
    rw [H.dir_tangent 0 hn] at dj
    refine dj.congr_ev ?_
    evt [S.patches, hz] with P hz
    exact (P.diff_undo _ hz _ _).symm

lemma leg_slope (hab : Ev (0 ≤ dur s a b)) (hα : Ev (α ∈ shell 3))
    (v : ℋ (X 3)) :
    Ev ((startLeg g c a G α v).adj b = fderiv ℝ (pushSeed g c a b G) α v) := by
  evt [S.wire hab hα, S.patches, S.seed, hα] with w P sl hα
  have d := fderiv_chain ((w.jump_reg P).diff depth_pos)
    ((sl.reg (ne_zero_of_mem_shell hα)).diff depth_pos) v
  rw [w.jump_diff P] at d
  exact d.symm

/-- The view after long propagation: positions converge to a point
on the (new) frozen graph by attraction. The differential criterion
follows by applying `ReadyRun.horizontal` from `Records`: we have
comparison on the window going into the past, so the slope vector at
cut b, normalized, has tangent limit. -/
lemma long {B : ℋ ℝ} {g₁ : GField} {h₁ : Horizon} {b₁ : ℝ}
    (hl : Long (dur s a b)) (M : Around 0 s g c B g₁ h₁) (cb : Cv (b-B) b₁) :
    Looks s (pushSeed g c a b G) g₁ h₁ b₁ := by
  intro α hα
  obtain ⟨α₀, ht, ct⟩ := exists_cv_mem (isCompact_shell _) hα
  have w := S.wire (hl 0) hα
  obtain ⟨z, _, cz⟩ := exists_cv_mem disk_compact (w.mono fun w => w.stop.disk)
  have cy : Cv (dflow g a b (undo c (a, G α))) z :=
    (M.cv_undo cb (w.mono Wire.stop) cz).congr_ev (w.mono fun w => w.follow.symm)
  have p : Point s g₁ h₁ b₁ z := ⟨M.att.hbase,
    enter M.cmp.toRayCmp M.att.hbase.hor M.att.attracts (w.mono Wire.seg) hl cb cy⟩
  refine ⟨α₀, z, ct, cz, p, ?_⟩
  intro v v₀ cv hv hd
  let l : ℋ Leg := startLeg g c a G α v
  have R : ReadyRun s l := S.run hα ct ht cv hv hd
  have ne := R.ne (t := b) (hl 0)
  obtain ⟨y, hy, dy⟩ := cv_unit ne
  have W : Window s l b B g₁ h₁ (horSet s h₁) b₁ z y (‖l.adj b‖⁻¹) :=
    ⟨R.travel, hl 0, M.att, M.cmp, cb, cy, dy⟩
  refine ⟨‖l.adj b‖⁻¹, y, by evt [ne]; positivity, dy.congr_ev ?_, hy,
    R.horizontal hl W (fun x _ => (p.move x).mem)⟩
  exact (S.leg_slope (hl 0) hα v).mono fun e => congrArg (_ • ·) e

lemma blooms_of_looks (hab : Ev (0 ≤ dur s a b))
    {g₁ : GField} {h₁ : Horizon} {b₁ : ℝ} (L : Looks s (pushSeed g c a b G) g₁ h₁ b₁) :
    Ev (Bloom k s g c G a b) := by
  have hr : Ev (Round (pushSeed g c a b G)) := by
    evt [S.seed] with sl
    exact fun θ hn => congrArg (jump g c a b) (sl.round θ hn)
  have band : Ev (∀ θ, θ ≠ 0 → pushSeed g c a b G θ ∈ bandSpot) := by
    refine Ev.forall_iff.mpr fun θ => Ev.imp_iff.mpr fun hn => ?_
    have h := hn.mono ang_mem
    obtain ⟨_, _, V⟩ := L h
    have z := V.point.band V.cv ((S.wire hab h).mono fun w => w.stop.disk)
    evt [hn, hr, z]
    rwa [← hr θ hn]
  have hp : Ev (Parametric (depth k) (pushSeed g c a b G)) := by
    evt [hr, band, S.seed, S.patches, hab] with hr band sl P hab
    exact ⟨depth_pos, hr,
      fun hn => ((P.forward (sl.spot hn) hab).jump_reg P).comp _ (sl.reg hn),
      fun hn => band _ hn⟩
  evt [S.patches, S.seed, hab, L.graphical hp] with P sl hab gp
  exact ⟨P, sl, hab, gp⟩

lemma blooms (hab : Ev (0 ≤ dur s a b)) :
    Ev (Bloom k s g c G a b) := by
  rcases long_or_cv hab with hl | ⟨t, ct⟩
  · obtain ⟨_, _, _, _, M, cb⟩ := around S.freezes S.patches b
    exact S.blooms_of_looks hab (S.long hl M.basic cb)
  · exact S.blooms_of_looks hab (S.short hab (cv_later (cv_self a) ct))

lemma short_tracks (hab : Ev (0 ≤ dur s a b)) {b₀ : ℝ} (cb : Cv (b-a) b₀) :
    Tracks 1 (sail g c G a b) (horLift s h₀ b₀) :=
  (S.short hab cb).tracks ((S.blooms hab).mono Bloom.graphical)

lemma long_tracks {B : ℋ ℝ} {g₁ : GField} {h₁ : Horizon} {b₁ : ℝ}
    (hl : Long (dur s a b)) (M : Around 0 s g c B g₁ h₁) (cb : Cv (b-B) b₁) :
    Tracks 1 (sail g c G a b) (horLift s h₁ b₁) :=
  (S.long hl M cb).tracks ((S.blooms (hl 0)).mono Bloom.graphical)

end Bud

/-! ## Uniform inputs to the bunching argument -/

/-- We can start arbitrarily far back. -/
def Cofinal (s : Side) (S : Set ℝ) : Prop :=
  ∀ T, ∃ a ∈ S, T ≤ dur s a 0

structure Start (k : ℕ) (s : Side) (g : GField) (c : Corr)
    (seed : Loom) (S : Set ℝ) : Prop where
  patch : Patch k s g c
  slice : Slice (depth k) seed
  cofinal : Cofinal s S

/-- A family with seeds available cofinally. (One seed per index,
to be recycled at each starting time in S.) -/
structure Family (k : ℕ) (s : Side) (g : ℋ GField) (c : ℋ Corr)
    (seed : ℋ Loom) (S : ℋ (Set ℝ)) : Prop where
  start : Ev (Start k s g c seed S)
  freezes : Freezes k s g c
  init ⦃a : ℋ ℝ⦄ : Ev (a ∈ S) →
    ∃ g₀ h₀, IsAttractor k s g₀ h₀ ∧ WeakCmp g c a g₀ (horSet s h₀) ∧
      Tracks 1 seed (horLift s h₀ 0)

/-- For an arrival b, we have either
* b within K time of start, with raw bounds K for that step; or
* a last step of duration 1 to K, also with raw bounds K, and such
  that the contraction coefficient for that step is small.
-/
structure Checkpoint (k : ℕ) (s : Side) (g : GField) (c : Corr) (G : Loom)
    (a b K : ℝ) : Prop extends Bloom k s g c G a b where
  step :
    (dur s a b ≤ K ∧ Rates k g c a b G (sail g c G a b) K) ∨
    (∃ x, 0 ≤ dur s a x ∧ dur s x b ∈ Icc 1 K ∧
      Rates k g c x b (sail g c G a x) (sail g c G a b) K ∧
      Cheap k g c x b (sail g c G a x) (sail g c G a b))

/-- The geometry of propagation from the seed: propagated slices are
graphs in good position; uniformly bounded steps as above are available. -/
structure Route (k : ℕ) (s : Side) (g : GField) (c : Corr)
    (seed : Loom) (S : Set ℝ) (K : ℝ) : Prop extends Start k s g c seed S where
  checkpoint : ∀ a ∈ S, ∀ b, 0 ≤ dur s a b → Checkpoint k s g c seed a b K

lemma Bud.checkpoint {g : ℋ GField} {c : ℋ Corr} {a b : ℋ ℝ} {G : ℋ Loom}
    {g₀ : GField} {h₀ : Horizon} (S : Bud k s g c G a g₀ h₀)
    {K : ℋ ℝ} (large : Long K) (hab : Ev (0 ≤ dur s a b)) :
    Ev (Checkpoint k s g c G a b K) := by
  have bl := S.blooms hab
  rcases long_or_cv hab with hl | ⟨t, ct⟩
  · obtain ⟨B, b₁, g₁, h₁, M, cb⟩ := around S.freezes S.patches b
    -- Choose the step using the *last* frozen model's bunching.
    obtain ⟨T, hT, small⟩ := frozen_small M.att
    let x : ℋ ℝ := bwd s b T
    have cx := cv_bwd s cb (cv_const : Cv T T)
    have hx := hl.bwd T
    have Z : Scene k (depth k) s g c x b (sail g c G a x) (sail g c G a b)
        B g₁ h₁ (bwd s b₁ T) b₁ :=
      ⟨M, cx, cb, by
        evt [S.blooms (hx 0), bl] with bx bl; exact bx.woven bl,
        S.long_tracks hx M.basic cx, S.long_tracks hl M.basic cb⟩
    have cheap := Z.coeff_small (small _ _ (dur_bwd ..))
    evt [bl, hx 0, large T, Z.rates large, cheap] with bl hx le rates cheap
    exact ⟨bl, Or.inr ⟨x, hx, (dur_bwd s b T).symm ▸ And.intro hT le, rates, cheap⟩⟩
  · have cb := cv_later (cv_self a) ct
    have Z : Scene k (depth k) s g c a b G (sail g c G a b)
        a g₀ h₀ 0 (fwd s 0 t) :=
      ⟨S.toAround, cv_self a, cb, bl.mono Bloom.weave, S.tracks, S.short_tracks hab cb⟩
    evt [bl, large.bounds ct, Z.rates large] with bl le rates
    exact ⟨bl, Or.inl ⟨le, rates⟩⟩

lemma finite_bound {p : ℋ (ℝ → Prop)}
    (test : ∀ x : ℋ ℝ, Long x → Ev (p x)) : ∃ C > (0 : ℝ), Ev (p C) := by
  obtain ⟨S, hS, hb⟩ := ev_follows_uniform (l := atTop)
    (fun x hx => test x (fun C => hx (eventually_ge_atTop C)))
  obtain ⟨C, hC, h⟩ := Filter.nonempty_of_mem (inter_mem (eventually_gt_atTop 0) hS)
  exact ⟨C, hC, hb.mono fun h' => h' C h⟩

namespace Family

variable {g : ℋ GField} {c : ℋ Corr} {G : ℋ Loom} {S : ℋ (Set ℝ)}
    (F : Family k s g c G S) {a b : ℋ ℝ}
include F

lemma patches : Ev (Patch k s g c) := F.start.mono Start.patch

lemma bud (ha : Ev (a ∈ S)) : ∃ g₀ h₀, Bud k s g c G a g₀ h₀ := by
  obtain ⟨g₀, h₀, att, cmp, tr⟩ := F.init ha
  exact ⟨g₀, h₀, ⟨F.patches, att, cmp⟩, F.freezes, F.start.mono Start.slice, tr⟩

lemma tracks (ha : Ev (a ∈ S)) {B : ℋ ℝ} {g₀ : GField} {h₀ : Horizon} {b₀ : ℝ}
    (hl : Long (dur s a b)) (M : Around 0 s g c B g₀ h₀) (cb : Cv (b-B) b₀) :
    Tracks 1 (sail g c G a b) (horLift s h₀ b₀) := by
  obtain ⟨_, _, D⟩ := F.bud ha
  exact D.long_tracks hl M cb

/-- Extract a single finite K so that for all the propagations and
all their steps we have that bound. In particular both arrivals at
finite and at infinite duration are covered; see `Bud.checkpoint`. -/
theorem route : ∃ K > (0 : ℝ), Ev (Route k s g c G S K) := by
  refine finite_bound fun K large => ?_
  have ok : Ev (∀ a ∈ S, ∀ b, 0 ≤ dur s a b → Checkpoint k s g c G a b K) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro a ha b
    obtain ⟨_, _, D⟩ := F.bud ha
    exact D.checkpoint large
  evt [F.start, ok] with st ok
  exact ⟨st, ok⟩

end Family

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Hor
