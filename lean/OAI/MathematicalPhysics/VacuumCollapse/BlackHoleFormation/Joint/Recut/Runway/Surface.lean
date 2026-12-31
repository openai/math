module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway.Road
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Alignment.Alignment
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Strip.Strip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CreaseVista
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Roof

/-!
# The runway surface

Given a design, prove suitability of the strips: the global
temporal-level arguments used to retain the surface and make it
acausal; the local placement transfer to control angular caps;
and the agreement between the marking-based alignment test and the
runway marks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway

set_option autoImplicit false

noncomputable section
open SmoothBranching

open Set Filter Topology
open SmoothBranching.World SmoothBranching.Glue SmoothBranching.Middle
open scoped Matrix.Norms.Elementwise

variable {B : SmoothBranching.Middle.Base} {r : Row B}

open SmoothBranching.Lor

/-!
## Reading placed charts

Local physical isometries on middle and far tiles, in the form
used by the alignment test and the runway caps.
-/

lemma dn_slice {p : V 4} {m : Mat 4 4} (h : Far.DN m p) (hp : 0 < p 0) :
    Sliced m ∧ (Cone.ofSlice m).reverse = Far.cone m p := by
  have t := (Cone.reverse_temporal ..).mpr (h.temporal_neg_Y hp)
  exact ⟨h.good.reverse.sliced t,
    (congrArg Cone.reverse (h.good.reverse.slice_eq t)).trans (Cone.reverse_reverse _)⟩

def Read (m : Met) (rev : Bool) (X : Mission) (f : V 4 → X.M) (p : V 4) : Prop :=
  Alignment.Clear m p ∧
    ∃ U, p ∈ U ∧ (Alignment.lor rev m).LocalIso X.g 1 U X.U f

private lemma read {m : Met} {rev : Bool} {X : Mission} (hx : X.Valid)
    {f : V 4 → X.M} {g : Lor (flat 4)} {U W} (hf : g.LocalIso X.g 1 U W f)
    {p : V 4} (pu : p ∈ U) (px : f p ∈ X.U)
    (h : Alignment.Clear m p)
    (eq : g.cone =ᶠ[𝓝 p] (Alignment.lor rev m).cone) :
    Read m rev X f p := by
  have m := (hf.cdAt_one pu).continuousAt.eventually (hx.isOpen.eventually_mem px)
  obtain ⟨S, s, o, ps⟩ := mem_nhds_iff.mp (((hf.isOpen.eventually_mem pu).and m).and eq)
  have hi := hf.mono o (fun _ z => (s z).1.1) (fun _ z => (s z).1.2)
  exact ⟨h, S, ps, { hi with cone := fun x z => (hi.cone x z).trans (s z).2 }⟩

namespace Row.Ok
variable (h : r.Ok) {p : V 4}
include h

public lemma canopy : r.c.Ok r.k := h.layout.canopy

public lemma high : (2 : WithTop ℕ∞) ≤ r.k := by
  exact_mod_cast (show 2 ≤ r.k from le_trans (by decide) h.layout.high)

lemma read_mid (hp : p ∈ r.c.mid.W) (hx : r.μ p ∈ r.X.U) :
    Read r.m false r.X r.μ p := by
  have vac := (h.canopy.vac p hp).self_of_nhds
  have place := h.layout.placed.mid
  refine read h.valid (place.phys.toLocalIso.of_le (le_trans (by decide) h.high))
    (place.source hp) hx ⟨vac.sliced, vac.cd.of_le h.high⟩ ?_
  rw [r.c.midTab_g]
  exact EventuallyEq.refl _ _

lemma read_far (hp : p ∈ corridor B) (hx : r.φ p ∈ r.X.U) :
    Read r.far true r.X r.φ p := by
  have hw : p ∈ r.c.far.W := ⟨hp.1, Ioc_subset_Icc_self hp.2.1, hp.2.2⟩
  have ev : ∀ᶠ z in 𝓝 p, Alignment.Clear r.far z ∧
      r.c.farTab.g.cone z = (Alignment.lor true r.far).cone z := by
    filter_upwards [h.canopy.ready.vacuum p hw,
      (continuous_apply _).continuousAt.eventually (eventually_gt_nhds hp.2.1.1)] with z hv hz
    have hd : Far.DN (r.far z) z :=
      Far.dn_smul (Far.dn_smul (hv hz).1
        (sq_pos_of_pos (inv_pos.mpr (Far.y_pos.mpr hz)))) (sq_pos_of_pos h.canopy.len_pos)
    obtain ⟨slice, eq⟩ := dn_slice hd hz
    refine ⟨⟨slice, contDiffAt_const.smul ((hv hz).2.1.of_le h.high)⟩, ?_⟩
    unfold Canopy.farTab
    rw [Far.tab_g_cone, Far.tab_g_mat h.canopy.G_pos h.canopy.len_pos hz]
    exact eq.symm
  have place := h.layout.placed.far
  exact read h.valid (place.phys.toLocalIso.of_le (le_trans (by decide) h.high))
    (place.source hw) hx ev.self_of_nhds.1 (ev.mono fun _ => And.right)

end Row.Ok

def Caps (X : Mission) (f : V 3 → X.M) (q : ℝ) (p : V 3) : Prop :=
  f p ∈ X.U ∧ CdAt (flat 3) X.M 1 f p ∧
    ∀ v : V 3, v ≠ 0 → q * ‖sp v‖ ^ 2 < bil (X.g.first (flat 3) f p) v v

lemma Read.caps [SurfaceAPI] {X : Mission} {m : Met} {rev : Bool} {e : V 4 → X.M}
    {q : ℝ} {p : V 3} {b : Bool} {ψ : ℝ → ℝ}
    (h : Read m rev X e (graph b ψ p))
    (cd : ContDiff ℝ 1 ψ)
    (tilt : Tilt q (deriv ψ (p 0)) (Far.localMetric b m (tx (ψ (p 0)) p)))
    {f : V 3 → X.M} (germ : f =ᶠ[𝓝 p] e ∘ graph b ψ) :
    Caps X f q p := by
  obtain ⟨-, _, hp, hi⟩ := h
  have hc := (cdAt_iff_contDiffAt (flat 3) (flat 4)).mpr
    ((graph.cd (b := b) cd).contDiffAt (x := p))
  have co := CdAt.comp (M := flat 3) (f := graph b ψ) p (hi.cdAt_one hp) hc
  refine ⟨germ.eq_of_nhds.symm ▸ hi.mapsTo hp,
    co.congr_of_eventuallyEq germ, fun v hv => ?_⟩
  rw [Lor.first_congr (.refl _ _) germ, hi.first_comp hc hp,
    Lor.first, Mfd.pullback, bil_pull, jac_mulVec]
  cases rev <;> exact graph.angle cd tilt hv

/-!
## Middle temporal barrier

The middle graph continues across the whole middle tile as a
temporal level (constant beyond the switch). From a point on our
wing of the graph, any nontrivial causal advance within the tile
ends above the graph, so remains on that side of the switch. Thus
we can go forward to the gate and use retention of the early far
end. This proves retention both on the graph and along the entire
vertical shafts sufficiently far out.
-/

private lemma step [PathTheory] {M : Mfd 4} {g : Lor M} {U S : Set M} {x : M}
    (hg : g.GoodOn U) (hu : U ∈ 𝓝 x) (hs : S ∈ g.after x) :
    ∃ z, z ≠ x ∧ g.Causal S x z := by
  rw [← reverse_before] at hs
  obtain ⟨W, hw, sub⟩ := before_causal hs
  have good := hg.mono (inter_subset_left (t := W))
  obtain ⟨y, a⟩ := (good.frequent_chron (inter_mem hu hw)).1.exists
  obtain ⟨z, hz, b, _⟩ := a.exists_right_ne good
  exact ⟨z, hz, (sub ((b.causal good).reverse.mono inter_subset_right)).of_reverse⟩

namespace Design

def clock (P : Design) (p : V 4) := p 0 - P.u (Far.t p)

variable [Wedges] {P : Design}

lemma clock_graph (P : Design) (x) : P.clock (P.gm x) = 0 := by
  simp [clock, gm]

lemma Ok.q_pos (h : P.Ok B) : 0 < P.q :=
  inv_pos.mpr (sq_pos_of_pos (mul_pos h.cost h.band.pos))

lemma Ok.deriv_early (h : P.Ok B) {t} (ht : t < P.e) :
    deriv P.u t = 0 := by
  have e : P.u =ᶠ[𝓝 t] fun _ => 0 :=
    (eventually_lt_nhds ht).mono fun _ lt => h.ramps.early lt.le
  rw [e.deriv_eq, deriv_const]

namespace Clear

variable (h : P.Clear r) {p q : V 4}
include h

lemma temporal : (ofSlice r.m).TemporalOn P.clock r.c.mid.W := by
  intro p hp
  have hc := h.row.layout.canopy
  have z := hc.nonzero p hp
  have ct := Far.contDiffAt_t (k := 1) z
  have cu := h.ramps.cd_u.contDiffAt (x := Far.t p)
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr
    ((contDiff_apply ..).contDiffAt.sub (cu.comp p ct)), ?_⟩
  intro v hv hn
  rw [jac_mulVec]
  change 0 < fderiv ℝ P.clock p v
  have d := (hasFDerivAt_apply (𝕜 := ℝ) 0 p).sub
    ((cu.differentiableAt one_ne_zero).hasDerivAt.hasFDerivAt.comp p
      (ct.differentiableAt one_ne_zero).hasFDerivAt)
  change HasFDerivAt P.clock _ p at d
  rw [d.fderiv]
  change 0 < v 0 - fderiv ℝ Far.t p v * deriv P.u (Far.t p)
  rw [mul_comm, sub_pos]
  have pos := (hc.sliced hp).causal_pos hv hn
  rcases lt_or_ge (Far.t p) P.e with lt|ge
  · rwa [h.deriv_early lt, zero_mul]
  rcases lt_or_ge P.s (Far.t p) with lt|le
  · have e : P.u =ᶠ[𝓝 (Far.t p)] fun _ => 1 :=
      (eventually_gt_nhds lt).mono fun _ lt => h.ramps.seam_u lt.le
    rwa [e.deriv_eq, deriv_const, zero_mul]
  obtain ⟨b, x, rfl, bx⟩ := Far.stereo_cover z
  rw [Far.t_stereo] at ge le
  exact Tilt.clock h.q_pos.le (h.ramps.slope_u _)
    (h.mid b x hp.1 ⟨ge, le⟩ (bx.trans (by norm_num))) pos
    ((hc.sliced hp).causal_iff.mp hv).1

lemma physical (ha : p 0 ∈ Icc 0 1) (hz : sp p ≠ 0) (ht : Far.t p < P.s) :
    p ∈ r.c.mid.P :=
  ⟨ha, (h.labels (sp p) hz ht.le).1⟩

lemma gate {z} (hz : z ≠ 0) (ht : L z < P.s) :
    r.μ (tx 1 z) = r.φ (tx B.G z) := by
  have hz' : r.c.side (tx 1 z) ≤ r.c.last := by
    change B.A (sp _) ≤ B.last
    rw [sp_tx]
    exact (h.labels z hz ht.le).1.le
  have join := (h.row.layout.canopy.joins z hz').gate.self_of_nhds
  change _ = tx B.G (B.Z z) at join
  rw [(h.labels z hz ht.le).2.1] at join
  rw [← join]
  exact h.row.layout.placed.match_eq ⟨rfl, hz'⟩

lemma seam (ha : p 0 = 1) (hz : sp p ≠ 0) (ht : Far.t p < P.s) :
    r.μ p = r.φ (tx B.G (sp p)) ∧ tx B.G (sp p) ∈ corridor B := by
  constructor
  · rw [← h.gate hz ht, ← ha, tx_sp]
  · exact ⟨by simpa, ⟨h.row.layout.canopy.G_pos, le_rfl⟩,
      by rw [t_eq_L, sp_tx]
         exact (lt_trans ht (h.ramps.right.trans h.ground.wedges.early)).le⟩

variable [PushAPI] [PathTheory]

lemma tick (a : r.c.midTab.h.Causal r.c.mid.W p q) (ne : p ≠ q) :
    P.clock p < P.clock q := by
  obtain ⟨_, hu, sub, -⟩ := h.row.layout.canopy.mid_margin
  exact a.temporal_lt (hu.good.mono sub) h.temporal ne

/-- A causal advance from the upper wing stays out there. -/
lemma stays (a : r.c.midTab.h.Causal r.c.mid.W p q)
    (ht : Far.t p < P.s) (hc : 0 ≤ P.clock p) : Far.t q < P.s := by
  rcases eq_or_ne p q with rfl|ne
  · exact ht
  by_contra! ge
  have := sub_pos.mp (hc.trans_lt (h.tick a ne))
  rw [h.ramps.seam_u ge] at this
  exact this.not_ge a.right_mem.1.2

lemma holds [LimitAPI] (ha : p 0 ∈ Icc 0 1) (hz : sp p ≠ 0)
    (ht : Far.t p < P.s) (hc : 0 ≤ P.clock p) : r.μ p ∈ r.X.U := by
  have hp := h.physical ha hz ht
  have hw := r.c.mid_DW hp
  have c := h.row.layout.canopy
  obtain ⟨_, hu, sub, -⟩ := c.mid_margin
  obtain ⟨q, hq, a, last⟩ := (hu.good.mono sub).exists_latest
    c.closed_mid.isLocallyClosed hw
    (fun _ ray => (c.mid_sweep.noRay _ ray).elim) c.closed_mid hw
  have qz := c.nonzero q hq
  have qt := h.stays a ht hc
  have qe : q ∈ r.c.mid.exit := by
    by_contra hn
    obtain ⟨z, ne, b⟩ := step hu.good (hu.isOpen.mem_nhds (sub hq))
      (c.mid_ok.next q ⟨h.physical hq.1 qz qt, hn⟩)
    exact ne (last z b.right_mem b)
  have qm : r.μ q ∈ r.X.U := by
    obtain ⟨e, f⟩ := h.seam qe.1 qz qt
    rw [e]
    refine h.early _ f.1 f.2.1 ?_
    rw [t_eq_L, sp_tx]
    exact qt.trans h.ramps.right
  refine ⟨r.w.past_preC ?_ qm.1, (h.row.layout.mid_P hw).mpr hp⟩
  have patch := h.row.layout.placed.mid
  exact patch.iso.map_causal' patch.source (fun x hx => ⟨.inner, x, hx, rfl⟩) a

end Clear
end Design

/-!
## Runway surface

First-order control and retention on the bands, with the seam
switch taking place on an overlap throughout which both graph
pieces lie on the seam itself.
-/

namespace Design

variable [Wedges] {P : Design} {x : V 3}

lemma Ok.domain (h : P.Ok B) (hx : x ∈ P.band.domain) :
    x 0 ≤ B.last ∧ ‖sp x‖ ≤ 2 := by
  obtain ⟨i, t, a⟩ := hx
  exact ⟨t.trans (h.band.starts i).2.le, h.band.bound i _ a⟩

lemma Ok.gf_mem (h : P.Ok B) (hx : x ∈ P.band.domain) :
    P.gf x ∈ corridor B :=
  ⟨graph.sp_ne _ _ _, h.ramps.val_Y _,
    by rw [gf, graph.t]; exact (h.domain hx).1⟩

lemma Ok.path_mark (h : P.Ok B) (hx : x ∈ P.band.marks) :
    P.path r x = r.φ (P.band.start x) := by
  obtain ⟨i, t, -⟩ := hx
  have ht := (h.band.starts i).1.trans t.ge
  rw [path, ite_eq_right (h.ramps.right.trans_le ht).not_gt, gf, graph, h.ramps.late ht]
  rfl

namespace Clear

variable (h : P.Clear r)
include h

lemma gm_mem (ht : x 0 < P.s) : P.gm x ∈ r.c.mid.W :=
  r.c.mid_DW (h.physical (h.ramps.val_u _) (graph.sp_ne _ _ _)
    (by rw [gm, graph.t]; exact ht))

lemma far_germ (ht : P.s ≤ x 0) :
    P.path r =ᶠ[𝓝 x] r.φ ∘ P.gf := by
  rcases ht.lt_or_eq with lt|eq
  · filter_upwards [(continuous_apply _).continuousAt.eventually
      (eventually_gt_nhds lt)] with y hy
    exact ite_eq_right hy.not_gt
  filter_upwards [(continuous_apply 0).continuousAt.eventually
    (show ∀ᶠ t in 𝓝 (x 0), P.Y t = B.G ∧ P.u t = 1 from eq ▸ h.ramps.overlap)]
    with y hy
  unfold path
  split_ifs with lt
  · rw [(h.seam (p := P.gm y) hy.2 (graph.sp_ne _ _ _)
      (by rw [gm, graph.t]; exact lt)).1, ← hy.1]
    rfl
  · rfl

lemma tail_path (ht : x 0 ≤ P.e) :
    ∃ z, rad z = Real.exp (-x 0) ∧ P.path r x = r.X.σ z := by
  have lt := ht.trans_lt h.ramps.left
  refine ⟨sp (P.gm x), Far.rad_stereo .., ?_⟩
  have z := (h.labels (sp (P.gm x)) (graph.sp_ne _ _ _)
    (by rw [← t_eq_L, gm, graph.t]; exact lt.le)).2.2
  rw [path, ite_eq_left lt]
  have e : P.gm x 0 = 0 := h.ramps.early ht
  refine Eq.trans ?_ (h.row.layout.mark_σ z).eq_of_nhds
  change _ = r.μ (tx 0 _)
  rw [← e, tx_sp]

lemma caps [Lor.PathTheory] [Lor.PushAPI] [Lor.LimitAPI] [SurfaceAPI]
    (hx : x ∈ P.band.domain) : Caps r.X (P.path r) P.q x := by
  obtain ⟨t, a⟩ := h.domain hx
  rcases lt_or_ge (x 0) P.s with ht|ht
  · have hm := h.holds (h.gm_mem ht).1 (graph.sp_ne _ _ _)
      (by rw [gm, graph.t]; exact ht) (P.clock_graph x).ge
    refine (h.row.read_mid (h.gm_mem ht) hm).caps h.ramps.cd_u ?_ ?_
    · rcases lt_or_ge (x 0) P.e with lt|ge
      · rw [h.deriv_early lt]
        exact h.tail _ _ (h.ramps.early lt.le) lt a
      · exact h.mid _ (tx _ x) (h.ramps.val_u _) ⟨ge, ht.le⟩ a _ (h.ramps.slope_u _)
    · exact ((continuous_apply _).continuousAt.eventually (eventually_lt_nhds ht)).mono
        fun _ lt => ite_eq_left lt
  · exact (h.row.read_far (h.gf_mem hx) (h.room x hx ht)).caps h.ramps.cd_Y
      (h.far x ⟨ht, t⟩ a) (h.far_germ ht)

end Clear
end Design

/-!
## Crossings

The far graph likewise lies in a temporal level (by double-null
monotonicity). Thus the runway is acausal. To check across pieces,
a forward crossing from the middle piece would arrive at the gate so
far out as to be still on the far temporal level, and strictly
beyond the switch. Backward crossings reduce to equality at the
gate.
-/

lemma far_temporal {c : Canopy} {k} (hc : c.Ok k) [Far.FrameAPI]
    {f : ℝ → ℝ} (cd : ContDiff ℝ 1 f) (pos : ∀ t, 0 < deriv f t) :
    (show Lor (flat 4) from c.farTab.h).TemporalOn (f ∘ Far.t - Far.y) c.far.W := by
  intro x hx
  have hd := (hc.dn hx).self_of_nhds
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr
    ((cd.contDiffAt.comp x (Far.contDiffAt_t hx.1)).sub (Far.contDiffAt_y hx.1)), ?_⟩
  intro v hv ne
  rw [jac_mulVec]
  change 0 < fderiv ℝ _ x v
  rw [(((cd.differentiable one_ne_zero _).hasDerivAt.hasFDerivAt.comp x
    (Far.differentiableAt_t hx.1).hasFDerivAt).sub
      (Far.differentiableAt_y hx.1).hasFDerivAt).fderiv]
  change 0 < fderiv ℝ Far.t x v * _ - fderiv ℝ Far.y x v
  rw [Far.fderiv_t, Far.fderiv_y, sub_pos]
  rcases (hd.mono_dt v hv).eq_or_lt with e|lt
  · have t := hd.temporal v hv ne
    rw [← e, zero_mul]
    rwa [sub_dotProduct, ← e, sub_pos] at t
  · have y := hd.mono_neg_dy v hv
    rw [neg_dotProduct, neg_nonneg] at y
    exact y.trans_lt (mul_pos lt (pos _))

lemma corridor_sub (r : Row B) : corridor B ⊆ r.c.far.W :=
  fun _ h => ⟨h.1, Ioc_subset_Icc_self h.2.1, h.2.2⟩

lemma graph_far [Wedges] {P : Design} (x) :
    P.gf x 0 = P.Y (Far.t (P.gf x)) := by simp [Design.gf]

namespace Design.Clear

variable [Wedges] {P : Design} (h : P.Clear r)
include h

variable [LowerAPI] [PathTheory] [PushAPI] [Far.FrameAPI]

lemma far_eq {p q : V 4} (hp : p ∈ corridor B) (hq : q ∈ corridor B)
    (yp : p 0 = P.Y (Far.t p)) (yq : q 0 = P.Y (Far.t q))
    (a : r.w.h.Causal r.w.W (r.φ p) (r.φ q)) : p = q := by
  have sub := corridor_sub r
  have b := h.row.layout.flat.outline.chain_ok.within_tile (i := .outer)
    a ⟨p, sub hp, rfl⟩ ⟨q, sub hq, rfl⟩
  have c := h.row.layout.placed.far.causal_of (sub hp) (sub hq) b
  by_contra ne
  obtain ⟨_, hu, s, -⟩ := h.row.canopy.far_margin
  have lt := c.temporal_lt (hu.good.mono s) (far_temporal h.row.canopy
    (Real.contDiff_exp.mul h.ramps.cd_Y) h.ramps.deriv_pos) ne
  change _ - (Real.exp (Far.t p) * p 0) < _ - (Real.exp (Far.t q) * q 0) at lt
  rw [yp, yq] at lt
  simp at lt

variable {x y : V 3}

lemma cross (hy : y ∈ P.band.domain) (tx' : x 0 < P.s) (ty : P.s ≤ y 0)
    (a : r.w.h.Causal r.w.W (r.μ (P.gm x)) (r.φ (P.gf y))) : False := by
  have hx := h.gm_mem tx'
  have fy := h.gf_mem hy
  obtain ⟨_, ⟨p, hp, rfl⟩, b, d⟩ :=
    h.row.layout.flat.outline.chain_ok.pass_exit (i := .inner) (j := .outer)
      a ⟨_, hx, rfl⟩ ⟨_, corridor_sub r fy, rfl⟩ (by decide)
  change p ∈ r.c.mid.exit at hp
  have hw := r.c.mid_exit hp
  have c := h.row.layout.placed.mid.causal_of hx hw b
  have t := h.stays c (by rwa [gm, graph.t]) (P.clock_graph _).ge
  obtain ⟨e, f⟩ := h.seam hp.1 (h.row.canopy.nonzero p hw) t
  change r.w.h.Causal _ (r.μ p) _ at d
  rw [e] at d
  have t' : Far.t (tx B.G (sp p)) < P.s := by rw [t_eq_L, sp_tx]; exact t
  rw [h.far_eq f fy (h.ramps.seam_Y t'.le).symm (graph_far _) d, gf, graph.t] at t'
  exact t'.not_ge ty

lemma acausal (hx : x ∈ P.band.domain) (hy : y ∈ P.band.domain)
    (c : r.X.g.Causal r.X.U (P.path r x) (P.path r y)) : x = y := by
  have a : r.w.h.Causal r.w.W (P.path r x) (P.path r y) := by
    rw [← h.row.layout.ready.same.causal_rel]
    exact c.mono (fun _ h => h.1.1)
  have chain := h.row.layout.flat.outline.chain_ok
  unfold path at a
  split_ifs at a with u v v
  · have b := chain.within_tile (i := .inner)
      a ⟨_, h.gm_mem u, rfl⟩ ⟨_, h.gm_mem v, rfl⟩
    have d := h.row.layout.placed.mid.causal_of (h.gm_mem u) (h.gm_mem v) b
    suffices P.gm x = P.gm y from graph.injective this
    by_contra ne
    have lt := h.tick d ne
    rw [P.clock_graph, P.clock_graph] at lt
    exact lt.false
  · exact (h.cross hy u (le_of_not_gt v) a).elim
  · have e := chain.order (i := .outer) (j := .inner)
      a ⟨_, corridor_sub r (h.gf_mem hx), rfl⟩ ⟨_, h.gm_mem v, rfl⟩ (by decide)
    exfalso
    apply h.cross hx v (le_of_not_gt u)
    rw [e]
    exact .refl a.right_mem
  · exact graph.injective
      (h.far_eq (h.gf_mem hx) (h.gf_mem hy) (graph_far _) (graph_far _) a)

end Design.Clear

/-!
## Alignment to the launch marking

Use the open far route consisting of the wedge room plus all early
columns over a spatial end. Connect the marks to arbitrary early
times at constant Y within the strips; continue within an early column
across the seam to the launch marking there. This is all planned in
reference coordinates; along run sequences the charts remain available
locally. Invoke the alignment test.
-/

namespace Design
open SmoothBranching.Extensions

variable [Wedges]

def align (P : Design) (B : SmoothBranching.Middle.Base) : Alignment.Plan where
  gate := B.G
  anchor := outside P.e
  route := P.band.room ∪ {x | x 0 ∈ Ioo 0 B.G ∧ sp x ∈ outside P.e}
  core := P.band.start '' P.band.marks
  halo := P.band.base
  mid := B.gm
  far := Far.phys B.h

lemma start_cont (P : Design) : Continuous P.band.start :=
  ((Far.contDiff_stereo (k := 1) _).continuous).comp (continuous_const.tx continuous_id)

variable {P : Design}

namespace Ok
variable (h : P.Ok B)
include h

lemma box : (P.align B).shaft ⊆ B.box 1 B.last :=
  fun _ hx => ⟨hx.1, (h.labels _ hx.2.1 (hx.2.2.trans h.ramps.left).le).1⟩

lemma way {x} (hx : x ∈ (P.align B).way) :
    x ∈ P.band.room ∨ x 0 ∈ Ioc 0 B.G ∧ sp x ∈ outside P.e := by
  rcases hx with (hx|hx)|⟨z, hz, rfl⟩
  · exact .inl hx
  · exact .inr ⟨Ioo_subset_Ioc_self hx.1, hx.2⟩
  · exact .inr ⟨⟨h.ground.geom.pos, le_rfl⟩, by rw [sp_tx]; exact hz⟩

lemma sub : (P.align B).way ⊆ corridor B := by
  intro x hx
  rcases h.way hx with hr|ha
  · obtain ⟨z, y, t⟩ := h.band.inside x hr
    exact ⟨z, Ioo_subset_Ioc_self y, t.le⟩
  · exact ⟨ha.2.1, ha.1, (((ha.2.2.trans h.ramps.left).trans h.ramps.right).trans
      h.ground.wedges.early).le⟩

lemma access : ∀ x ∈ (P.align B).core,
    (closure (connectedComponentIn (P.align B).route x) ∩ (P.align B).gatePoints).Nonempty := by
  rintro _ ⟨u, ⟨i, ut, ua⟩, rfl⟩
  let f := fun t => P.band.start (tx t (sp u))
  have c : Continuous f := P.start_cont.comp (continuous_id.tx continuous_const)
  have mem : MapsTo f (Iic (u 0)) (P.align B).route :=
    fun _ lt => Or.inl (h.band.out ⟨i, le_trans lt ut.le, by rw [sp_tx]; exact ua⟩)
  obtain ⟨t, ht⟩ := exists_lt P.e
  let z := sp (f t)
  have hz : z ∈ outside P.e := by
    refine ⟨Far.sp_stereo_ne_zero _ _, ?_⟩
    unfold z f Wedge.start
    rw [← t_eq_L, Far.t_stereo]
    exact ht
  have bridge : MapsTo (tx · z) (Ioo 0 B.G) (P.align B).route :=
    fun _ y => Or.inr ⟨y, by rw [sp_tx]; exact hz⟩
  have lt : t ≤ u 0 := ((ht.trans h.ramps.left).trans h.ramps.right).le.trans
    ((h.band.starts i).1.trans ut.ge)
  have cb : Continuous (tx · z) := continuous_id.tx continuous_const
  have cn : IsPreconnected (f '' Iic (u 0) ∪ (tx · z) '' Ioo 0 B.G) :=
    IsPreconnected.union (f t) ⟨_, lt, rfl⟩ ⟨_, h.band.scale, tx_sp (f t)⟩
      (isPreconnected_Iic.image _ c.continuousOn) (isPreconnected_Ioo.image _ cb.continuousOn)
  have mt : MapsTo (tx · z) (Ioo 0 B.G)
      (connectedComponentIn (P.align B).route (P.band.start u)) :=
    fun _ hy => cn.subset_connectedComponentIn (.inl ⟨u 0, mem_Iic.mpr le_rfl, by simp [f]⟩)
      (union_subset mem.image_subset bridge.image_subset) (.inr ⟨_, hy, rfl⟩)
  refine ⟨tx B.G z, mt.closure cb ?_, z, hz, rfl⟩
  rw [closure_Ioo h.ground.geom.pos.ne]
  exact ⟨h.ground.geom.pos.le, le_rfl⟩

lemma good : (P.align B).Good where
  anchor := outside_open _
  route := h.band.isOpen_room.union ((isOpen_Ioo.preimage (continuous_apply _)).inter
    ((outside_open _).preimage continuous_sp))
  beyond x hx := hx.elim (fun hr => (h.band.inside x hr).2.1.2) (fun ha => ha.1.2)
  compact := P.band.toBands.isCompact_marks.image P.start_cont
  cover := h.band.marks.image_subset
  halo := h.band.isOpen_base
  within := fun _ hb => Or.inl (h.band.base hb)
  path := h.access
  inward x hx := by
    obtain ⟨z, hz, rfl⟩ := hx
    have yp : 0 < tx (P.align B).gate z 0 := h.ground.geom.pos
    have hz' : sp (tx (P.align B).gate z) ∈ outside P.e := by rw [sp_tx]; exact hz
    filter_upwards [(continuous_apply _).continuousAt.eventually (eventually_gt_nhds yp),
      continuous_sp.continuousAt.eventually ((outside_open _).eventually_mem hz')]
      with y hy ha lt
    exact .inr ⟨⟨hy, lt⟩, ha⟩
  mid x hx := (h.ground.geom.vac ⟨hx.1, (h.box hx).2.trans h.ground.geom.gap⟩).mono
    fun _ v => ⟨v.sliced, v.cd⟩
  far x hx := by
    obtain ⟨_, U, T, k, hu, ht, ref⟩ := h.ground.ref
    obtain ⟨z, ⟨p, le⟩, t⟩ := h.sub hx
    have a : sp x ∈ outside T := ⟨z, t.trans_lt ht⟩
    filter_upwards [(continuous_apply _).continuousAt.eventually
      (isOpen_Ioo.eventually_mem ⟨p, le.trans_lt hu⟩),
      continuous_sp.continuousAt.eventually ((outside_open _).eventually_mem a)]
      with y hy ha
    have hp := Far.y_pos.mpr hy.1
    have dn := Far.dn_smul (ref.dn y ha.1 (Ioo_subset_Ico_self hy) ha.2)
      (sq_pos_of_pos (inv_pos.mpr hp))
    exact ⟨(dn_slice dn hy.1).1, (((Far.contDiffAt_y ha.1).inv hp.ne').pow _).smul
      ((ref.cd y ha.1 (Ioo_subset_Ico_self hy) ha.2).of_le (by exact_mod_cast k))⟩

end Ok

variable [PathTheory] [PushAPI] [LimitAPI] {R : ℕ → Row B}

lemma Clear.shaft (h : P.Clear r) {x} (hx : x ∈ (P.align B).shaft) :
    Read r.m false r.X r.μ x := by
  have t := hx.2.2.trans h.ramps.left
  refine h.row.read_mid (r.c.mid_DW (h.physical hx.1 hx.2.1 t))
    (h.holds hx.1 hx.2.1 t ?_)
  rw [clock, t_eq_L, h.ramps.early hx.2.2.le, sub_zero]
  exact hx.1.1

lemma travels (h : P.Ok B) (road : Road R) (ev : ∀ᶠ n in atTop, P.Clear (R n)) :
    Alignment.Travels (P.align B) (fun n => (R n).X) (fun n => (R n).μ)
      (fun n => (R n).φ) where
  valid := road.ok.mono fun _ hr => hr.valid
  gate z hz :=
    ((tendsto_fst.eventually ev).and (tendsto_snd.eventually
      (h.good.anchor.eventually_mem hz))).mono fun _ ⟨c, a⟩ =>
        c.gate a.1 (a.2.trans h.ramps.left)
  mark z hz :=
    ((tendsto_fst.eventually road.ok).and (tendsto_snd.eventually
      (h.good.anchor.eventually_mem hz))).mono fun _ ⟨c, a⟩ =>
        (c.layout.mark_σ (h.labels _ a.1 (a.2.trans h.ramps.left).le).2.2).eq_of_nhds
  mid := by
    refine ⟨fun n => (R n).m, fun x hx => ?_⟩
    have t := road.mid x (h.box hx)
    refine ⟨t.tendsto.mono_left (prod_mono le_rfl nhdsWithin_le_nhds),
      (t.fderiv_right (m := 0) (by decide)).tendsto.mono_left
        (prod_mono le_rfl nhdsWithin_le_nhds), ?_⟩
    filter_upwards [tendsto_fst.eventually ev,
      tendsto_snd.eventually self_mem_nhdsWithin] with q c ha
    exact c.shaft ha
  far := by
    refine ⟨fun n => (R n).far, fun x hx =>
      ⟨(road.far x (h.sub hx)).mono_left (prod_mono le_rfl (nhdsWithin_mono _ h.sub)),
      (road.far_deriv x (h.sub hx)).mono_left (prod_mono le_rfl (nhdsWithin_mono _ h.sub)),
      ?_⟩⟩
    rcases h.way hx with hr|ha
    · filter_upwards [tendsto_fst.eventually road.ok,
        tendsto_snd.eventually self_mem_nhdsWithin,
        (road.wedges.room _ x hr).filter_mono (prod_mono le_rfl nhdsWithin_le_nhds)]
        with q c w b
      exact c.read_far (h.sub w) b
    · filter_upwards [tendsto_fst.eventually ev,
        tendsto_snd.eventually self_mem_nhdsWithin,
        (tendsto_snd.mono_right nhdsWithin_le_nhds).eventually
          (continuous_sp.continuousAt.eventually ((outside_open _).eventually_mem ha.2))]
        with q c w b
      exact c.row.read_far (h.sub w)
        (c.early _ b.1 (h.sub w).2.1 ((b.2.trans h.ramps.left).trans h.ramps.right))

public theorem test [Alignment.API] (h : P.Ok B) :
    ∃ T : Test, ∀ R : ℕ → Row B, Road R → (∀ᶠ n in atTop, P.Clear (R n)) →
      ∀ᶠ n in atTop, T.hot (R n).X ⊆ (R n).dark ∧
        MapsTo (P.path (R n)) P.band.marks (T.hot (R n).X) := by
  obtain ⟨T, C, hC, sub, ok⟩ := Alignment.API.test (P.align B) h.good
  refine ⟨T, fun R road ev => ?_⟩
  have halo : ∀ᶠ n in atTop, ∀ x ∈ C, x ∈ (R n).black :=
    eventually_forall_compact hC fun x hx => road.wedges.base _ x (sub hx)
  filter_upwards [road.ok, ok (travels h road ev), halo] with n hr hn hb
  constructor
  · intro x hx
    obtain ⟨y, hy, a⟩ := hn.2 x hx
    exact hr.future _ (hb y hy) x a
  · intro x hx
    exact hn.1 ⟨_, ⟨x, hx, rfl⟩, (h.path_mark hx).symm⟩

end Design

/-! ## Strip interface -/

variable [Wedges]

lemma Design.Clear.escape {P : Design} (h : P.Clear r) (R : ℝ) :
    ∀ᶠ p in cocompact (V 3), p ∈ P.band.domain →
      ∃ z, R < ‖z‖ ∧ P.path r p = r.X.σ z := by
  obtain ⟨c, hc⟩ := (isCompact_closedBall (0 : V 3) R).bddAbove_image
    continuous_rad.continuousOn
  filter_upwards [(compact (min P.e (-c)) B.last).compl_mem_cocompact] with p hp hx
  obtain ⟨t, a⟩ := h.domain hx
  have lt := lt_min_iff.mp (lt_of_not_ge fun ge => hp ⟨⟨ge, t⟩, a⟩)
  obtain ⟨z, hz, e⟩ := h.tail_path lt.1.le
  have cz : c < rad z := by rw [hz]; linarith only [lt.2, Real.add_one_le_exp (-p 0)]
  exact ⟨z, lt_of_not_ge (fun ge => cz.not_ge
    (hc (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr ge)))), e⟩

variable [PathTheory] [PushAPI] [LimitAPI] [SurfaceAPI] [LowerAPI] [Far.FrameAPI]

public lemma Design.Clear.strip {P : Design} (h : P.Clear r) {T : Test}
    (hot : MapsTo (P.path r) P.band.marks (T.hot r.X)) :
    Strip.Good r.X T P.band.toBands (P.path r) (P.A * P.band.r) where
  maps := fun _ hx => (h.caps hx).1
  cd _ hx := (h.caps hx).2.1
  short _ hx v hv :=
    (inv_mul_lt_iff₀ (sq_pos_of_pos (mul_pos h.cost h.band.pos))).mp
      ((h.caps hx).2.2 v hv)
  acausal := h.acausal
  hot := hot
  escape := h.escape

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway
