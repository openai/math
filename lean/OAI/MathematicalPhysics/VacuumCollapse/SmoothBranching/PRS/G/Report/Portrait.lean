module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report.Reciprocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report.Variation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Proof.Table
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Proof.Transport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RSky

/-!
# Determination along Scri, to first order

Given stationary news, we work along all Scri in the tractor gauge
that identifies the marked frames.

* The tangential potential in this gauge is stationary (throughout the
  file, *stationary* means no first-order change).
* All curvature slots in the frame are stationary. For this we also use
  the transport equations along Scri and the matching at the rim.
* Passing to the late endpoint (using the reciprocal ODEs), the
  variation of the gauge there is independent of angle.

This is preparatory for radial development from that endpoint.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Coord Cartan NP NP.G Stage
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open NP.G.Proof

/-- A variation with stationary news. -/
structure Portrait (S : Stage) [Chords S] (w : S.Ix → CapWing) (R : ℝ) : Prop
    extends Story S w R where
  end_reads : ∀ᶠ i in S.ends, Reading (w i) R
  hush : ∀ z ∈ cyl, S.Still (fun i => recount (w i) R z)

variable {S : Stage} [Chords S] {R : ℝ} {z : V 4}

lemma tangStill {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : S.Ix → V 4 → E} (hf : ∀ z ∈ cyl, S.Varies f z)
    (hs : ∀ z ∈ cyl, S.Still (fun i => f i z)) (hz : z ∈ cyl) (t : Dir) :
    S.Still (fun i => tang t (f i) z) := by
  have e : S.dot f =ᶠ[𝓝[cyl] z] fun _ => 0 := eventually_mem_nhdsWithin.mono
    fun y hy => (hf _ hy).still_iff.mp (hs _ hy)
  have h : S.Has (fun i => tang t (f i) z) (tang t (S.dot f) z) := (hf _ hz).hasDv _
  rw [tang_congr hz e (d (hf _ hz).dot_cd) (differentiableAt_const _),
    tang, fderiv_const_apply, zero_apply] at h
  exact h

namespace Stage.Still

variable {m n k : ℕ} {f : S.Ix → Mat m n}

lemma pi {g : S.Ix → V n}
    (h : ∀ j, S.Still (fun i => g i j)) : S.Still g :=
  Has.pi fun j => (h j).has

lemma mat (h : ∀ j k, S.Still (fun i => f i j k)) : S.Still f :=
  Has.mat fun j k => (h j k).has

lemma elem (h : S.Still f) (j k) : S.Still (fun i => f i j k) :=
  h.has.elem j k

lemma mm {g : S.Ix → Mat n k} (h : S.Still f) (k : S.Still g) :
    S.Still (fun i => f i * g i) :=
  (h.pair k).post (contDiffAt_fst.matrix_mul contDiffAt_snd)

lemma wedge {u v : S.Ix → V 6} (h : S.Still u) (k : S.Still v) :
    S.Still (fun i => Cartan.wedge (u i) (v i)) :=
  (h.pair k).post (cd_wedge contDiffAt_fst contDiffAt_snd)

end Stage.Still

namespace Portrait

variable {w : S.Ix → CapWing} (h : Portrait S w R)
include h

lemma reads : Reading (w S.o) R := S.here h.end_reads

lemma still_time (hz : z ∈ cyl) : S.Still (fun i => pd 0 (σ (w i) R) z) := by
  simp only [frequency]
  exact Still.const.smul (h.hush _ hz)

lemma still_A (hz : z ∈ cyl) : S.Still (fun i => radA (σ (w i) R) z) :=
  tangStill (fun _ hy => (h.reg_σ (nz hy)).pd 0) (fun _ => h.still_time) hz .time

lemma still_B (hz : z ∈ cyl) : S.Still (fun i => radB (σ (w i) R) z) :=
  .neg (.pi fun j => .sum fun k =>
    (tangStill (fun _ hy => (h.reg_σ (nz hy)).pd 0) (fun _ => h.still_time) hz (.ang k)).elem k j)

variable [SecondAPI]

lemma shear_rim (hz : z ∈ cyl) (hu : z 0 = first R) :
    S.Still (fun i => σ (w i) R z) := by
  apply Still.of_const (c := σ (w S.o) R z)
  filter_upwards [h.end_reads] with i hi
  simp only [σ, surface, Function.comp_apply, fixed_unit hz,
    (hi.rim_local h.toPlate (nz hz) hu).self_of_nhds.crease_eq]

lemma shear (hz : z ∈ cyl) : S.Still (fun i => σ (w i) R z) := by
  have neat t : tx t (sp z) ∈ cyl := tx_mem_cyl.mpr hz
  let f := S.dot (fun i => σ (w i) R)
  have df t : HasDerivAt (fun t => f (tx t (sp z))) 0 t := by
    have g := h.reg_σ (nz (neat t))
    have e : pd 0 f (tx t (sp z)) = 0 :=
      (g.has_pd 0).unique (h.still_time (neat t))
    rw [← e]
    exact hasDerivAt_tx_left (d g.dot_cd)
  apply (h.reg_σ (nz hz)).still_iff.mpr
  rw [← tx_sp z]
  exact (constancy df (z 0) (first R)).trans
    ((h.reg_σ (nz (neat _))).still_iff.mp (h.shear_rim (neat _) rfl))

lemma still_div (hz : z ∈ cyl) : S.Still (fun i => divT (σ (w i) R) z) :=
  .pi fun j => .sum fun k =>
    (tangStill (fun _ hy => h.reg_σ (nz hy)) (fun _ => h.shear) hz (.ang k)).elem k j

lemma still_mag (hz : z ∈ cyl) : S.Still (fun i => mag (σ (w i) R) z) := by
  have v y (hy : y ∈ cyl) : S.Varies (fun i => divT (σ (w i) R)) y :=
    .pi fun j => .sum fun k => ((h.reg_σ (nz hy)).ang k).elem k j
  have e j k : S.Still (fun i =>
      -(da j (divT (σ (w i) R)) z k + sp z k * divT (σ (w i) R) z j) +
        ∑ l, σ (w i) R z k l * pd 0 (σ (w i) R) z j l) :=
    .add (.neg (((tangStill v (fun _ => h.still_div) hz (.ang j)).app k).add
      (.mul .const ((h.still_div hz).app j))))
      (.sum fun l => ((h.shear hz).elem k l).mul ((h.still_time hz).elem j l))
  exact .mat fun j k => (e j k).sub (e k j)

lemma still_adjust (hz : z ∈ cyl) (v : CapWing) (j) :
    S.Still (fun i => adjust (w i) v R z j) :=
  .sub (.add .const (.sub (.sub
    (.sum fun k => ((h.still_time hz).elem j k).smul .const)
    (.sum fun k => ((h.shear hz).elem j k).smul .const))
    (((h.still_div hz).app j).smul .const))) .const

end Portrait

/-! ## All angles give the same derivative at the tip -/

namespace Portrait

open Late

def beacon (w : S.Ix → CapWing) (R : ℝ) (i) := target (w i) (w S.o) R

def discrepancy (w : S.Ix → CapWing) (R : ℝ) (j) (i) (z) :=
  da j (beacon w R i) z + edge (w S.o) R z j * beacon w R i z - beacon w R i z * edge (w i) R z j

variable {w : S.Ix → CapWing} (h : Portrait S w R)
include h

lemma series : Series S w R := ⟨h.toStory, h.reads⟩

variable [GeometryAPI]

lemma v_beacon (hz : z ∈ lit) : S.Varies (beacon w R) z :=
  target_var h.series (freeze S h.reads) hz

lemma v_discrepancy (hz : z ∈ lit) (j) : S.Varies (discrepancy w R j) z :=
  let vb := h.v_beacon hz
  let e := h.series.reg_edge hz j
  ((vb.ang j).add ((Varies.fix e.cd).mm vb)).sub (vb.mm e)

variable [GAPI]

lemma discrepancy_pos (hz : z ∈ cyl) (hp : 0 < z 0) (j)
    {i} (hi : Reading (w i) R) :
    discrepancy w R j i z =
      (axisE (w S.o) R (Late.flip z) j - adjust (w i) (w S.o) R (Late.flip z) j) *
        beacon w R i z := by
  have ho := hi.optics h.reads (flip_mem hz)
  rw [discrepancy, beacon, da_flip hz hp (target_cd hi h.reads ⟨hz, hp.le⟩) ho.cd
    (fun _ => target_pos hi h.reads)]
  rw [target_pos hi h.reads hz hp, edge_pos h.reads hz hp, edge_pos hi hz hp, ← ho.tilt, sub_mul]
  abel

variable [SecondAPI]

lemma stationary (hz : z ∈ lit) (j) :
    S.Still (fun i => discrepancy w R j i z) := by
  have v := h.v_discrepancy hz j
  apply v.still_iff.mpr
  refine tendsto_nhds_unique_of_frequently_eq v.dot_cd.continuousAt tendsto_const_nhds
    (pass hz fun y hy hp => ?_)
  have a : y ∈ lit := ⟨hy, hp.le⟩
  apply (h.v_discrepancy a j).still_iff.mp
  have hd : S.Still (fun i =>
      axisE (w S.o) R (Late.flip y) j - adjust (w i) (w S.o) R (Late.flip y) j) :=
    .sub .const (h.still_adjust (flip_mem hy) _ _)
  have g := hd.has.mm (h.v_beacon a).has
  rw [show axisE (w S.o) R (Late.flip y) j - adjust (w S.o) (w S.o) R (Late.flip y) j = 0 by
    simp only [adjust, add_sub_cancel_right, sub_self], zero_mul, zero_mul, add_zero] at g
  exact g.congr (h.end_reads.mono fun i hi => (h.discrepancy_pos hy hp j hi).symm)

lemma da_dot (hz : z ∈ crest) (j) : da j (S.dot (beacon w R)) z = 0 :=
  (h.v_beacon (crest_lit hz)).hasDv _ |>.eq (h.stationary (crest_lit hz) j).has
    (h.end_reads.mono fun i hi => by
      change _ = discrepancy w R j i z
      rw [discrepancy, edge_tip hi hz, edge_tip h.reads hz, mul_zero, zero_mul, add_zero, sub_zero]
      rfl)

lemma dot_eq {n m} (hn : rad n = 1) (hm : rad m = 1) :
    S.dot (beacon w R) (tx 0 n) = S.dot (beacon w R) (tx 0 m) := by
  refine sky_const 0 (fun k hk => ?_) hn hm
  have hz : tx 0 k ∈ crest := ⟨tx_mem_cyl.mpr hk, rfl⟩
  exact ⟨d (h.v_beacon (crest_lit hz)).dot_cd, h.da_dot hz⟩

end Portrait

/-! ## The mixed slots -/

def conjugate (H : Mat 6 6) : Mat 6 6 →ₗ[ℝ] Mat 6 6 where
  toFun v := H * v * adj H
  map_add' := by simp only [mul_add, add_mul, implies_true]
  map_smul' := by intro _ _; rw [mul_smul_comm, smul_mul_assoc]; rfl

lemma conjugate_wedge (H : Mat 6 6) (u v : V 6) :
    conjugate H (wedge u v) = wedge (H *ᵥ u) (H *ᵥ v) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  change (_ * _ * adj H) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, wedge_mulVec, wedge_mulVec,
    pair_adj_right, pair_adj_right, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]

lemma tang_mul {f g : V 4 → Mat 6 6} (df : DifferentiableAt ℝ f z)
    (dg : DifferentiableAt ℝ g z) (s) :
    tang s (fun y => f y * g y) z = tang s f z * g z + f z * tang s g z := by
  simp only [tang, fderiv_apply_eq_sum_pd, pd_matrix_mul df dg, smul_add,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

def action (s : Dir) (a : Mat 6 6) (f : V 4 → Mat 6 6) (z) :=
  tang s f z + a * f z - f z * a

lemma conjugate_action {a b : Mat 6 6} {f H : V 4 → Mat 6 6} {s : Dir}
    (df : DifferentiableAt ℝ f z) (dh : DifferentiableAt ℝ H z)
    (ha : skew a) (hb : skew b) (he : tang s H z + b * H z = H z * a) :
    conjugate (H z) (action s a f z) =
      action s b (fun y => conjugate (H y) (f y)) z := by
  let L : Mat 6 6 →L[ℝ] Mat 6 6 := Linear.realize ⟨⟨adj, adj_add⟩, adj_smul⟩
  have d : DifferentiableAt ℝ (fun y => adj (H y)) z :=
    L.differentiableAt.comp z dh
  have e : tang s (fun y => adj (H y)) z = adj (tang s H z) := by
    change fderiv ℝ (L ∘ H) z _ = _
    rw [(L.hasFDerivAt.comp z dh.hasFDerivAt).fderiv]
    rfl
  unfold action
  simp only [conjugate, LinearMap.coe_mk, AddHom.coe_mk]
  rw [tang_mul (dh.matrix_mul df) d, tang_mul dh df, e, eq_sub_of_add_eq he,
    adj_sub, adj_mul, adj_mul, ha.adj_eq, hb.adj_eq]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]
  abel

def blocks (w : CapWing) (R) := NP.G.Proof.R (pot w) (cut w R) (normal w R)
def framed (w v : CapWing) (R) (s t) (z) := conjugate (lens w v R z) (blocks w R s t z)

def fixedPot (w v : CapWing) (R : ℝ) (z : V 4) : Dir → Mat 6 6
  | .time => axisL v R z
  | .ang i => adjust w v R z i

omit [Chords S] in
lemma Story.reg_blocks {w : S.Ix → CapWing} (h : Story S w R) (hz : z ∈ cyl) (s t) :
    S.Varies (fun i => blocks (w i) R s t) z := by
  have c := h.reg_cut (nz hz)
  have e (r) : S.Varies (fun i => arg (cut (w i) R) (normal (w i) R) r) z := by
    cases r with
    | l => exact c.pd 0
    | n => exact h.reg_normal (nz hz)
    | e i => exact c.ang i
  have u := c.andThen (Linear.reg_F (h.reg_pot (h.maps (z 0) (nz hz)).1))
  exact .sum fun i => .sum fun j =>
    (((e s).app i).mul ((e t).app j)).smul ((u.app i).app j)

def rawD (w : CapWing) (R) (d) (s t) (z) :=
  action d (NP.G.Proof.pot (pot w) (cut w R) d z) (blocks w R s t) z

def framedD (w v : CapWing) (R) (d) (s t) (z) :=
  action d (fixedPot w v R z d) (framed w v R s t) z

namespace Reading

variable {w v : CapWing} (h : Reading w R)
include h

lemma trace (hz : z ∈ cyl) :
    NP.G.Proof.Trace (stars w R) (pot w) (cut w R) (scale w R) (normal w R) (σ w R) z :=
  ⟨hz, h.nearby z⟩

section

variable [GeometryAPI] [YMAPI]

lemma slot_zero (hz : z ∈ cyl) (u) :
    evalOne (ym (pot w) (cut w R z)) u = 0 := by
  have e := (h.clear (h.maps (z 0) (nz hz)).1).law.vanishes
  rw [show ym (pot w) (cut w R z) = 0 from e]
  simp [evalOne]

lemma rawL (hz : z ∈ cyl) :
    rawD w R .time .l .n z + ∑ i, rawD w R (.ang i) .l (.e i) z = 0 := by
  have e := h.trace hz
  have l := e.currentL (h.clear (h.maps (z 0) (nz hz)).1).law.vac.normal.k
  rw [h.slot_zero hz, eq_comm, neg_eq_zero,
    smul_eq_zero_iff_right (pow_ne_zero _ e.pos.ne')] at l
  exact l

lemma rawE (hz : z ∈ cyl) (i) :
    (2 : ℝ) • rawD w R .time .n (.e i) z + rawD w R (.ang i) .l .n z +
      (∑ j, rawD w R (.ang j) (.e j) (.e i) z) -
      (2 : ℝ) • ∑ j, σ w R z i j • blocks w R .l (.e j) z = 0 := by
  have e := h.trace hz
  have l := e.currentE (h.clear (h.maps (z 0) (nz hz)).1).law.vac.normal.k i
  rw [h.slot_zero hz, eq_comm, smul_eq_zero_iff_right (pow_ne_zero _ e.pos.ne')] at l
  exact l

end

lemma skewPot (hz : z ∈ cyl) (t) : skew (NP.G.Proof.pot (pot w) (cut w R) t z) :=
  skew_evalOne _ (h.table hz).regular.good.1 _

variable [GAPI] (k : Reading v R)
include k

lemma to_framed (hz : z ∈ cyl) (r s t) :
    conjugate (lens w v R z) (rawD w R r s t z) = framedD w v R r s t z := by
  have a := h.optics k hz
  refine conjugate_action (d ((h.fixed.reg_blocks hz s t).cd)) (d a.cd)
    (h.skewPot hz r) ?_ ?_
  · cases r with
    | time => exact k.skewPot hz .time
    | ang i =>
      exact ((k.skewPot hz (.ang i)).add (GAPI.shift_skew ..)).sub (GAPI.shift_skew ..)
  · cases r with
    | time => exact a.turn
    | ang i => exact a.tilt i

lemma framed_l (hz : z ∈ cyl) (i) :
    framed w v R .l (.e i) z = goalLE (stars v R) (σ w R) i z := by
  have a := (h.optics k hz).maps
  rw [framed, blocks, (h.trace hz).le]
  simp only [goalLE, conjugate_wedge, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul,
    a.ξ, a.E, a.L]

lemma framed_e (hz : z ∈ cyl) (i j) :
    framed w v R (.e i) (.e j) z = goalEE (stars v R) (σ w R) i j z := by
  have a := (h.optics k hz).maps
  rw [framed, blocks, (h.trace hz).ee]
  simp only [goalEE, conjugate_wedge, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    a.ξ, a.E, a.L]

variable [GeometryAPI]

lemma framed_rim [SecondAPI] (hz : z ∈ cyl) (hu : z 0 = first R) (s t) :
    framed w v R s t z = blocks v R s t z := by
  have a := (h.rim_local k.toPlate (nz hz) hu).self_of_nhds
  have e r : arg (cut w R) (normal w R) r z = arg (cut v R) (normal v R) r z := by
    cases r with
    | l => exact a.path.pd_eq
    | e i => exact a.angle i
    | n => exact a.normal_eq
  simp only [framed, h.rim_lens k hz hu, conjugate, LinearMap.coe_mk, AddHom.coe_mk, one_mul,
    adj_one, mul_one, blocks, NP.G.Proof.R, field, a.curvature, e]

variable [YMAPI]

lemma law_l (hz : z ∈ cyl) :
    framedD w v R .time .l .n z =
      -∑ i, framedD w v R (.ang i) .l (.e i) z := by
  have l := congrArg (conjugate (lens w v R z)) (h.rawL hz)
  simp only [map_zero, map_add, map_sum, h.to_framed k hz] at l
  exact eq_neg_of_add_eq_zero_left l

lemma law_e (hz : z ∈ cyl) (i) :
    framedD w v R .time .n (.e i) z = (2⁻¹ : ℝ) •
      (((2 : ℝ) • ∑ j, σ w R z i j • framed w v R .l (.e j) z) -
       (∑ j, framedD w v R (.ang j) (.e j) (.e i) z) -
       framedD w v R (.ang i) .l .n z) := by
  have l := congrArg (conjugate (lens w v R z)) (h.rawE hz i)
  simp only [map_zero, map_add, map_sum, map_sub, map_smul, h.to_framed k hz] at l
  apply smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0)
  beta_reduce
  rw [smul_inv_smul₀ (by norm_num), eq_sub_iff_add_eq, eq_sub_iff_add_eq]
  exact sub_eq_zero.mp l

end Reading

namespace Portrait

variable {w : S.Ix → CapWing} (h : Portrait S w R)
include h

def Stable (w : S.Ix → CapWing) (R) (s t) :=
  ∀ z ∈ cyl, S.Still (fun i => framed (w i) (w S.o) R s t z)

lemma v_lens (hz : z ∈ cyl) :
    S.Varies (fun i => lens (w i) (w S.o) R) z :=
  reg_lens h.toStory (.static S h.toPlate) (nz hz)

lemma v_frame (hz : z ∈ cyl) (s t) :
    S.Varies (fun i => framed (w i) (w S.o) R s t) z :=
  let l := h.v_lens hz
  (l.mm (h.reg_blocks hz s t)).mm (l.post (cd_adj contDiffAt_id))

variable [SecondAPI]

lemma stable_D {s t} (a : Stable w R s t) (hz : z ∈ cyl) (j) :
    S.Still (fun i => framedD (w i) (w S.o) R (.ang j) s t z) :=
  let u := tangStill (fun _ hy => h.v_frame hy s t) a hz (.ang j)
  let e := h.still_adjust hz (w S.o) j
  (u.add (e.mm (a z hz))).sub ((a z hz).mm e)

variable [GAPI]

omit [SecondAPI] in
lemma stable_l (j) : Stable w R .l (.e j) := by
  intro z hz
  have k : S.Still (fun i => goalLE (stars (w S.o) R) (σ (w i) R) j z) :=
    .wedge .const (.add (.sum fun m => ((h.still_A hz).elem j m).smul .const)
      (((h.still_B hz).app j).smul .const))
  exact k.agree (h.end_reads.mono fun i hi => (hi.framed_l h.reads hz j).symm)

lemma stable_e (j k) : Stable w R (.e j) (.e k) := by
  intro z hz
  have e : S.Still (fun i => goalEE (stars (w S.o) R) (σ (w i) R) j k z) :=
    .wedge .const (.add (.sub (((h.still_B hz).app j).smul .const)
      (((h.still_B hz).app k).smul .const)) (((h.still_mag hz).elem j k).smul .const))
  exact e.agree (h.end_reads.mono fun i hi => (hi.framed_e h.reads hz j k).symm)

variable [GeometryAPI]

lemma stable_of {s t}
    (he : ∀ z ∈ cyl, S.Still (fun i => framedD (w i) (w S.o) R .time s t z)) :
    Stable w R s t := by
  intro z hz
  have neat u : tx u (sp z) ∈ cyl := tx_mem_cyl.mpr hz
  let c u := tx u (sp z)
  let f i := framed (w i) (w S.o) R s t
  let a := axisL (w S.o) R
  let v := fun p : ℝ × Mat 6 6 => p.2 * a (c p.1) - a (c p.1) * p.2
  rw [← tx_sp z]
  refine propagate (f := f) (c := c) (fun _ => v) isPreconnected_univ
    (fun u _ => hasDerivAt_tx_left' u (sp z)) (fun u _ => h.v_frame (neat u) s t)
    ?_ (fun _ _ => .const) ?_ (mem_univ (first R)) ?_ (mem_univ (z 0))
  · intro u _
    have m := nz (neat u)
    have d : ContDiffAt ℝ ∞ a (c u) :=
      ((h.reg_sky m).slotOne ((h.reg_cut m).pd 0)).cd
    refine .fix ?_
    have e : ContDiffAt ℝ ∞ (fun p : ℝ × Mat 6 6 => a (c p.1)) (u, f S.o (c u)) :=
      d.comp (f := fun p : ℝ × Mat 6 6 => c p.1) _ (contDiffAt_fst.tx contDiffAt_const)
    exact (contDiffAt_snd.matrix_mul e).sub (e.matrix_mul contDiffAt_snd)
  · intro u _
    refine (he _ (neat u)).agree (.of_forall fun i => ?_)
    simp only [v, sub_sub_eq_add_sub]
    rfl
  · exact .of_const (h.end_reads.mono fun i hi =>
      hi.framed_rim h.reads (neat (first R)) rfl s t)

variable [YMAPI]

lemma stable_ln : Stable w R .l .n := by
  refine h.stable_of fun z hz => ?_
  exact (Still.sum fun i => h.stable_D (h.stable_l i) hz i).neg.agree
    (h.end_reads.mono fun i hi => (hi.law_l h.reads hz).symm)

lemma stable_ne (j) : Stable w R .n (.e j) := by
  refine h.stable_of fun z hz => ?_
  have a := Still.sum fun k => ((h.shear hz).elem j k).smul (h.stable_l k z hz)
  have b := Still.sum fun k => h.stable_D (h.stable_e k j) hz k
  have c := h.stable_D h.stable_ln hz j
  exact (((Still.const (c := 2⁻¹)).smul
    ((((Still.const (c := 2)).smul a).sub b).sub c))).agree
      (h.end_reads.mono fun i hi => (hi.law_e h.reads hz j).symm)

lemma stable (s t) : Stable w R s t := by
  refine pairs _ ?_ ?_ h.stable_l h.stable_ln h.stable_ne h.stable_e s t
  · intro u v a z hz
    refine (a z hz).neg.agree (.of_forall fun i => ?_)
    simp only [framed, blocks]
    rw [R_flip, map_neg, neg_neg]
  · intro u z _
    simp only [framed, blocks, R_self, map_zero]
    exact .const

end Portrait

/-! ## Reading curvature at fixed coframe slots

We can take the view through a gauge and chart change at just
a point; at fixed coframe slots this requires **no derivatives** of
the change.
-/

open _root_.Matrix
open Linear (ev)

def panel (a : Fiber) (g : Mat 6 6) :=
  factor g • (quotientMap g * coframe a)

def view (A : Conn) (p : V 4 × Mat 6 6) (m n : V 4) :=
  let M := (panel (A p.1) p.2)⁻¹
  conjugate p.2 (ev (F A p.1) (M *ᵥ m) (M *ᵥ n))

lemma panel_det {a : Fiber} {g : Mat 6 6} (ha : Good a) (hg : IsGauge g) :
    (panel a g).det ≠ 0 := by
  rw [panel, det_smul, det_mul]
  exact mul_ne_zero (pow_ne_zero _ hg.factor_ne) (mul_ne_zero hg.det_quotientMap ha.det_coframe)

def look (w v : CapWing) (R : ℝ) (z : V 4) := (cut w R z, lens w v R z)

def tile (w : CapWing) (R : ℝ) (z : V 4) (s : Proof.Slot) :=
  coframe (pot w (cut w R z)) *ᵥ arg (cut w R) (normal w R) s z

namespace Reading
variable {w v : CapWing} (h : Reading w R)
include h

lemma tile_eq (hz : z ∈ cyl) (s) :
    middle (vec (stars w R) s z) = scale w R z • tile w R z s := by
  obtain ⟨_, e⟩ := (h.trace hz).rep s
  rw [e, middle_add, middle_smul, middle_smul, middle_X, smul_zero, add_zero, tile,
    coframe_mulVec]

lemma tile_test (hz : z ∈ cyl) (L : S.Ix → V 4 →ₗ[ℝ] Mat 6 6)
    (he : ∀ s, S.Still (fun i => L i (tile w R z s))) (m) :
    S.Still (fun i => L i m) := by
  have a := h.trace hz
  rw [← mulVec_inv_mulVec₀ a.reg.good.det_coframe m]
  rw [← a.expand ((coframe _)⁻¹ *ᵥ m)]
  simp only [mulVec_smul, mulVec_add, mulVec_sum, map_smul, map_add, map_sum]
  exact Still.const.smul (((Still.const.smul (he .l)).add (Still.const.smul (he .n))).add
    (Still.sum fun j => Still.const.smul (he (.e j))))

variable [GAPI] (k : Reading v R)
include k

lemma panel_arg (hz : z ∈ cyl) (s) :
    panel (pot w (cut w R z)) (lens w v R z) *ᵥ arg (cut w R) (normal w R) s z =
      tile v R z s := by
  have a := h.optics k hz
  have g : lens w v R z *ᵥ vec (stars w R) s z = vec (stars v R) s z := by
    cases s with
    | l => exact a.maps.L
    | e i => exact a.maps.E i
    | n => exact a.maps.N
  have ne := (k.trace hz).pos.ne'
  apply smul_right_injective _ ne
  beta_reduce
  rw [← k.tile_eq hz, ← g,
    a.gauge.middle_map ((pair_X_right _).symm.trans ((h.trace hz).vecX s)), h.tile_eq hz, mulVec_smul,
    panel, smul_mulVec, smul_smul, a.ratio, mul_div_cancel₀ _ ne, ← mulVec_mulVec]
  rfl

lemma tile_view (hz : z ∈ cyl) (s t) :
    view (pot w) (look w v R z) (tile v R z s) (tile v R z t) = framed w v R s t z := by
  have hd := panel_det (h.trace hz).reg.good (h.optics k hz).gauge
  rw [← h.panel_arg k hz, ← h.panel_arg k hz]
  simp only [view, look, inv_mulVec_mulVec₀ hd, Linear.ev_eq]
  rfl

end Reading

def view1 (A : Conn) (p : V 4 × Mat 6 6) (n : V 4) : V 4 →ₗ[ℝ] Mat 6 6 where
  toFun m := view A p m n
  map_add' := by intros; simp only [view, mulVec_add, map_add, _root_.add_apply]
  map_smul' := by
    intros
    simp only [view, mulVec_smul, map_smul, _root_.smul_apply, RingHom.id_apply]

def view2 (A : Conn) (p : V 4 × Mat 6 6) (m : V 4) : V 4 →ₗ[ℝ] Mat 6 6 where
  toFun n := view A p m n
  map_add' := by intros; simp only [view, mulVec_add, map_add]
  map_smul' := by intros; simp only [view, mulVec_smul, map_smul, RingHom.id_apply]

omit [Chords S] in
lemma view_var {A : S.Ix → Conn} {p : V 4 × Mat 6 6}
    (ha : S.Varies A p.1) (hb : Good (A S.o p.1)) (hg : IsGauge p.2) (m n) :
    S.Varies (fun i q => view (A i) q m n) p := by
  have u : S.Varies (fun _ q => q.1) p := Varies.id.fst
  have v : S.Varies (fun _ q => q.2) p := Varies.id.snd
  have P : S.Varies (fun i q => panel (A i q.1) q.2) p :=
    (v.post (cd_factor contDiffAt_id hg.factor_ne)).smul
      ((v.post (cd_quotientMap contDiffAt_id)).mm ((u.andThen ha).post (cd_coframe contDiffAt_id)))
  have e (m) := (P.mi (panel_det hb hg)).mv (.const (c := m))
  have f := u.andThen (Linear.reg_F ha)
  have c := (f.pair ((e m).pair (e n))).post
    (Linear.cd_ev contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd)
  exact (v.mm c).mm (v.post (cd_adj contDiffAt_id))

namespace Portrait

variable {w : S.Ix → CapWing} (h : Portrait S w R)
include h

lemma reg_look (hz : z ∈ cyl) : S.Varies (fun i => look (w i) (w S.o) R) z :=
  (h.reg_cut (nz hz)).pair (h.v_lens hz)

variable [GAPI] [GeometryAPI] [YMAPI] [SecondAPI]

lemma still_view (hz : z ∈ cyl) (m n) :
    S.Still (fun i => view (pot (w i)) (look (w i) (w S.o) R z) m n) := by
  let p i := look (w i) (w S.o) R z
  refine h.reads.tile_test hz (fun i => view1 (pot (w i)) (p i) n) (fun s => ?_) m
  refine h.reads.tile_test hz (fun i => view2 (pot (w i)) (p i) (tile (w S.o) R z s))
    (fun t => ?_) n
  exact (h.stable s t z hz).agree
    (h.end_reads.mono fun i hi => (hi.tile_view h.reads hz s t).symm)

lemma still_view_of (hz : z ∈ cyl) (p : S.Ix → V 4 × Mat 6 6)
    (he : p S.o = look (w S.o) (w S.o) R z)
    (hp : S.Has p (S.dot (fun i => look (w i) (w S.o) R) z))
    (m n) : S.Still (fun i => view (pot (w i)) (p i) m n) := by
  let v i y := view (pot (w i)) y m n
  have a : S.Varies v (look (w S.o) (w S.o) R z) :=
    view_var (p := look (w S.o) (w S.o) R z) (A := fun i => pot (w i))
      (h.reg_pot (h.maps (z 0) (nz hz)).1) (h.reads.trace hz).reg.good
      (h.reads.optics h.reads hz).gauge m n
  have b := ((h.reg_look hz).has.through a.sec).unique (h.still_view hz m n)
  have c := hp.through (show S.Varies v (p S.o) from he.symm ▸ a).sec
  rw [he, b] at c
  exact c

end Portrait

lemma spine_view [Cartan.GaugeAPI] {A : Conn} {y : V 4 → V 4} {g : V 4 → Mat 6 6} {x}
    (ha : Regular A 1 (y x)) (dy : ContDiffAt ℝ 2 y x) (dg : ContDiffAt ℝ 2 g x)
    (hd : (jacmat y x).det ≠ 0) (hg : ∀ᶠ u in 𝓝 x, IsGauge (g u)) (B : Conn) (i j) :
    Linear.spine B (changeGauge (Cartan.pullback A y) g) x i j =
      view A (y x, g x) (coframe (B x) *ᵥ Linear.basis i) (coframe (B x) *ᵥ Linear.basis j) := by
  have r := ha.pullback dy hd
  let D := changeGauge (Cartan.pullback A y) g
  let J := jacmat y x
  let a := F A (y x)
  have b := hg.self_of_nhds
  have c : coframe (D x) = panel (A (y x)) (g x) * J := by
    unfold D panel
    rw [coframe_changeGauge r.good.1 (dg.differentiableAt (by decide)) hg,
      coframe_pullback, smul_mul_assoc, mul_assoc]
  have e (k l) : F D x k l = conjugate (g x) (Linear.view a J k l) := by
    unfold D Linear.view
    rw [F_changeGauge (r.cd.differentiableAt (by decide)) dg b.det_ne,
      F_pullback (ha.cd.differentiableAt (by decide)) dy,
      ← b.ortho.adj_eq, mulVec_single_one, mulVec_single_one, Linear.ev_eq]
    rfl
  have q (u v) :
      ev (F D x) u v = conjugate (g x) (ev a (J *ᵥ u) (J *ᵥ v)) := by
    rw [← Linear.ev_view]
    simp only [Linear.ev_eq, evalTwo, map_sum, map_smul, e]
  change Linear.spine B D x i j = _
  have hd' : J.det ≠ 0 := hd
  unfold Linear.spine Linear.view
  rw [q, c, Matrix.mul_inv_rev]
  simp only [← mulVec_mulVec, mulVec_inv_mulVec₀ hd']
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report
