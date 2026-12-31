module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report.Measurement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.REnergyAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Leg.GeometryThread
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGlobalBarrier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame

/-!
# Straighten, all the way to the seam

Use the threading from News.Geometry, but arrange the threading time
to take a constant value on the seam. We also want it temporal for the
actual bent metric (not just the leg that shares its face). So we
arrange it affine in coordinate time over most of the bent cap.
(This is the `Middle` option of the threading construction, splicing
the two ends — tip and spatial infinity — onto the affine time.)

This gives an exact cone, all the way to its level top and its rim.
There may still be a singularity *on* that top. In particular we can
use cone energy uniqueness throughout the cone below its top.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open _root_.Set _root_.Filter Coord NP NP.Leg
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Choosing time -/

/-- Height of our cone. -/
@[expose] public def seam : ℝ := 1 / 8

public lemma seam_pos : 0 < seam := by unfold seam; norm_num

variable {l : Leg} {p : V 4}

variable {w : CapWing} {R : ℝ}

public lemma vet (h : Album w R) {p} (hp : p ∈ w.area R) (hn : p ≠ 0) :
    Sliced (w.c.g p) :=
  (h.vacuum hp hn).self_of_nhds.sliced.self_of_nhds

public lemma vertex (h : Album w R) : w.v ∈ w.face R :=
  ⟨.inl h.shape.vertex, h.shape.Ω_zero⟩

structure FitsCap (w : CapWing) (t : V 4 → ℝ) (p : V 4) : Prop where
  sync : ∀ᶠ q in 𝓝 p, (t q ≤ seam ↔ 0 ≤ q 0) ∧ (t q = seam ↔ q 0 = 0)
  oriented : p ≠ 0 → ((Cone.ofSlice (w.c.g p)).reverse).temporal (grad t p)

lemma sync_hi {t : V 4 → ℝ} (ct : ContinuousAt t p)
    (hp : 0 < p 0) (ht : t p < seam) :
    ∀ᶠ q in 𝓝 p, (t q ≤ seam ↔ 0 ≤ q 0) ∧ (t q = seam ↔ q 0 = 0) := by
  filter_upwards [ct.eventually (gt_mem_nhds ht),
    (continuous_apply 0).continuousAt.eventually (lt_mem_nhds hp)] with q h h'
  exact ⟨iff_of_true h.le h'.le, iff_of_false h.ne h'.ne'⟩

lemma sync_linear (h : Album w R) (hp : p ∈ w.K) {t : V 4 → ℝ} {a : ℝ}
    (ha : 0 < a) (he : t =ᶠ[𝓝 p] affine a) : FitsCap w t p := by
  constructor
  · filter_upwards [he] with q hq
    unfold seam
    rw [hq, affine]
    simp [mul_nonneg_iff_of_pos_left ha, ha.ne']
  · intro hn
    exact ((affine_time ha (vet h (.inl hp) hn)).congr he).temporal

lemma slot_K (e : Replay w R l) : w.K ⊆ l.K := by
  rw [e.K]; exact fun _ => Or.inl

lemma weave [Static.API] [CurvatureAPI] (h : Album w R) (e : Replay w R l) :
    ∃ k : Weave l, ∀ p ∈ w.K, FitsCap w k.t p := by
  obtain ⟨M, hM⟩ := (h.shape.compact.image (continuous_rad.comp continuous_sp)).bddAbove
  have hv : ∀ᶠ p in 𝓝 l.v, 0 < p 0 ∧ l.g p = w.c.g p := by
    rw [e.v]
    exact ((continuous_apply 0).continuousAt.eventually
      (lt_mem_nhds h.shape.time_pos)).and (e.g (vertex h))
  obtain ⟨k, a, ha, hk⟩ := e.good.weave hv M
  refine ⟨k, fun p hp => ?_⟩
  have hm := slot_K e hp
  rcases hk p hm (hM (mem_image_of_mem _ hp)) with ht | ⟨⟨hp0, hg⟩, le⟩
  · exact sync_linear h hp ha ht
  · have ct := (k.cd_t_K.filter_mono (nhds_le_nhdsSet hm)).self_of_nhds.continuousAt
    exact ⟨sync_hi ct hp0 (le.trans_lt (sub_lt_self _ (mul_pos ha hp0))),
      fun _ => by rw [← hg]; exact k.oriented p hm⟩

/-! ## The chart -/

@[expose] public section

def truncated : Set (V 4) := {x ∈ cone | x 0 ≤ seam}

/-- Cartesian chart, straight cone including its top. Every punctured
face point (with no height restriction) also matches, and the chart
works through the whole area. -/
structure Sheet (w : CapWing) (R : ℝ) where
  Z : V 4 → V 4
  Y : V 4 → V 4
  vertex : Z w.v = 0
  cdZ {p : V 4} : p ∈ w.area R → ContDiffAt ℝ ∞ Z p
  cdY {p : V 4} : p ∈ w.area R → ContDiffAt ℝ ∞ Y (Z p)
  left {p : V 4} : p ∈ w.area R → Y ∘ Z =ᶠ[𝓝 p] id
  right {p : V 4} : p ∈ w.area R → Z ∘ Y =ᶠ[𝓝 (Z p)] id

  maps : Z '' w.K = truncated
  scri : Z '' w.face R = NP.scri
  level {p : V 4} : p ∈ w.K → (Z p 0 = seam ↔ p 0 = 0)
  oriented {p : V 4} : p ∈ w.K → p ≠ 0 →
    (Cone.ofSlice (w.c.g p)).reverse.temporal (fun i => pd i (fun q => Z q 0) p)
  ruling {p : V 4} : p ∈ w.face R → ∀ v, fderiv ℝ w.c.Ω p v = 0 →
    bil (w.c.g p) (fderiv ℝ Y (Z p) (Z p)) v = 0

end

variable {x : V 4}

public lemma convex_truncated : Convex ℝ truncated := by
  have hc : Convex ℝ cone := by
    intro x hx y hy a b ha hb _
    change rad (sp _) ≤ a * x 0 + b * y 0
    rw [sp_add, sp_smul, sp_smul]
    refine (rad_add_le ..).trans ?_
    rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  exact hc.inter (convex_halfSpace_le ⟨fun _ _ => rfl, fun _ _ => rfl⟩ seam)

public lemma zero_truncated : 0 ∈ truncated :=
  ⟨show rad (sp 0) ≤ (0 : V 4) 0 by simp, seam_pos.le⟩

structure Pattern (w : CapWing) (R : ℝ) (l : Leg) (k : Weave l) : Prop extends Album w R where
  replay : Replay w R l
  fits : ∀ p ∈ w.K, FitsCap w k.t p

namespace Pattern
variable [Static.API] {k : Weave l} (h : Pattern w R l k)
include h

omit [Static.API] in
lemma body (hp : p ∈ w.area R) : p ∈ k.body :=
  .inl (by rwa [h.replay.K])

lemma basin (hp : p ∈ w.area R) : p ∈ k.c.B := k.basin (h.body hp)

omit [Static.API] in
lemma vertex_Z : k.c.Z w.v = 0 := by rw [← h.replay.v, k.c.Z_v]

lemma into (hp : p ∈ w.K) : k.c.Z p ∈ truncated := by
  have ht := (h.fits p hp).sync.self_of_nhds.1.mpr (h.bent.mp hp).2
  exact ⟨k.upper ⟨p, h.body (.inl hp), rfl⟩, (k.time (h.basin (.inl hp))).symm.trans_le ht⟩

lemma near_K (hp : p ∈ w.K) : ∀ᶠ q in 𝓝 p, k.c.Z q ∈ truncated → q ∈ w.K := by
  have hg : ∀ᶠ q in 𝓝 p, k.c.Z q ∈ cone → 0 ≤ q 0 → q ∈ w.K := by
    by_cases hn : p = w.v
    · rw [hn, ← h.replay.v]
      filter_upwards [k.tip_body, k.tip_iff] with q he hm hc ht
      exact h.bent.mpr ⟨(h.replay.K ▸ (hm.mp (he.mpr hc))), ht⟩
    filter_upwards [k.c.isOpen.mem_nhds (h.basin (.inl hp)), h.shape.local_iff hp hn]
      with q hb hh hc ht
    have hn0 := (rad_nonneg _).trans hc
    have hΩ := (k.signs_Y (k.c.to_Z hb) hn0).1.mpr hc
    rw [k.c.YZ hb, h.replay.Ω] at hΩ
    exact hh.mpr ⟨ht, hΩ⟩
  filter_upwards [hg, k.c.isOpen.mem_nhds (h.basin (.inl hp)), (h.fits p hp).sync]
    with q he hb ht hc
  exact he hc.1 (ht.1.mp ((k.time hb).trans_le hc.2))

lemma near_image (hp : p ∈ w.K) :
    ∀ᶠ x in 𝓝 (k.c.Z p), x ∈ truncated → x ∈ k.c.Z '' w.K := by
  have hb := h.basin (.inl hp)
  have hu := k.c.to_Z hb
  have ct := (k.c.dY hu).continuousAt.tendsto
  rw [k.c.YZ hb] at ct
  filter_upwards [ct.eventually (h.near_K hp), k.c.open_U.mem_nhds hu] with x he hx hc
  exact ⟨_, he (by rwa [k.c.ZY hx]), k.c.ZY hx⟩

lemma image : k.c.Z '' w.K = truncated := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩; exact h.into hp
  have hi := (h.shape.compact.image_of_continuousOn
    (fun _ hp => (k.c.dZ (h.basin (.inl hp))).continuousAt.continuousWithinAt)).isClosed
  intro x hx
  apply (Weave.constant_prop convex_truncated.isPreconnected (· ∈ k.c.Z '' w.K)
    _ zero_truncated hx).mp
  · exact ⟨_, h.shape.vertex, h.vertex_Z⟩
  intro y _
  by_cases hy : y ∈ k.c.Z '' w.K
  · obtain ⟨p, hp, rfl⟩ := hy
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h.near_image hp), self_mem_nhdsWithin]
      with _ he hm
    exact iff_of_true (he hm) ⟨_, hp, rfl⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hi.isOpen_compl.mem_nhds hy)]
    with _ he using iff_of_false he hy

lemma face : k.c.Z '' w.face R = scri := by
  rw [← h.replay.face]
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    have hn0 := (rad_nonneg _).trans (k.upper ⟨p, .inl hp.1, rfl⟩)
    have hb := k.basin (.inl hp.1)
    rw [k.scri_iff (k.c.to_Z hb) hn0, k.c.YZ hb]
    exact hp.2
  · exact fun _ hx => ⟨_, k.scri_face (k.lower hx) hx, k.c.ZY (k.sub (k.lower hx))⟩

lemma sheet : Nonempty (Sheet w R) := by
  refine ⟨{ Z := k.c.Z
            Y := k.c.Y
            vertex := h.vertex_Z
            cdZ := fun hp => k.c.cdZ (h.basin hp)
            cdY := fun hp => k.c.cdY (k.c.to_Z (h.basin hp))
            left := ?_
            right := ?_
            maps := h.image
            scri := h.face
            level := ?_
            oriented := ?_
            ruling := ?_ }⟩
  · intro p hp
    filter_upwards [k.c.isOpen.mem_nhds (h.basin hp)] with _ hq using k.c.YZ hq
  · intro p hp
    filter_upwards [k.c.open_U.mem_nhds (k.c.to_Z (h.basin hp))] with _ hx using k.c.ZY hx
  · intro p hp
    rw [← k.time (h.basin (.inl hp))]
    exact (h.fits p hp).sync.self_of_nhds.2
  · intro p hp hn
    have e : (fun q => k.c.Z q 0) =ᶠ[𝓝 p] k.t := by
      filter_upwards [k.c.isOpen.mem_nhds (h.basin (.inl hp))] with _ hq using (k.time hq).symm
    simp only [e.pd_eq]
    exact (h.fits p hp).oriented hn
  · intro p hp v hv
    have hb := h.basin hp.1
    rw [k.c.euler (k.c.to_Z hb), k.c.YZ hb, ← (h.replay.g hp).self_of_nhds]
    exact (k.ok (k.c.sub hb)).ruling (by rw [h.replay.Ω]; exact hp.2) v (by rwa [h.replay.Ω])

end Pattern

public lemma straighten [Static.API] [CurvatureAPI] (h : Authentic w R) :
    Nonempty (Sheet w R) := by
  obtain ⟨l, e⟩ := h.replay
  obtain ⟨k, hk⟩ := weave h.toAlbum e
  exact Pattern.sheet (l := l) (k := k) ⟨h.toAlbum, e, hk⟩

@[expose] public section

namespace Sheet
variable (s : Sheet w R)

def range := s.Z '' w.area R

lemma of_face (hx : x ∈ NP.scri) : x ∈ s.range := by
  obtain ⟨p, hp, rfl⟩ := s.scri.symm ▸ hx
  exact ⟨p, hp.1, rfl⟩

lemma of_truncated (hx : x ∈ truncated) : x ∈ s.range := by
  obtain ⟨p, hp, rfl⟩ := s.maps.symm ▸ hx
  exact ⟨p, .inl hp, rfl⟩

lemma in_truncated (hp : p ∈ w.K) : s.Z p ∈ truncated := by
  rw [← s.maps]; exact ⟨_, hp, rfl⟩

lemma in_scri (hp : p ∈ w.face R) : s.Z p ∈ NP.scri := by
  rw [← s.scri]; exact ⟨_, hp, rfl⟩

lemma YZ (hp : p ∈ w.area R) : s.Y (s.Z p) = p := (s.left hp).self_of_nhds

lemma Y_area (hx : x ∈ s.range) : s.Y x ∈ w.area R := by
  obtain ⟨p, hp, rfl⟩ := hx
  rwa [s.YZ hp]

lemma Y_face (hx : x ∈ NP.scri) : s.Y x ∈ w.face R := by
  obtain ⟨p, hp, rfl⟩ := s.scri.symm ▸ hx
  rwa [s.YZ hp.1]

lemma Y_K (hx : x ∈ truncated) : s.Y x ∈ w.K := by
  obtain ⟨p, hp, rfl⟩ := s.maps.symm ▸ hx
  rwa [s.YZ (.inl hp)]

lemma right' (hx : x ∈ s.range) : s.Z ∘ s.Y =ᶠ[𝓝 x] id := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact s.right hp

lemma ZY (hx : x ∈ s.range) : s.Z (s.Y x) = x := (s.right' hx).self_of_nhds

lemma cdY' (hx : x ∈ s.range) : ContDiffAt ℝ ∞ s.Y x := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact s.cdY hp

lemma Y_ne_v (hx : x ∈ s.range) (hn : x ≠ 0) : s.Y x ≠ w.v :=
  fun e => hn (by rw [← s.ZY hx, e, s.vertex])

lemma DYZ (hp : p ∈ w.area R) (v) :
    fderiv ℝ s.Y (s.Z p) (fderiv ℝ s.Z p v) = v := by
  rw [← ContinuousLinearMap.comp_apply,
    ← fderiv_comp _ (d (s.cdY hp)) (d (s.cdZ hp)), (s.left hp).fderiv_eq]
  simp

lemma DZY (hx : x ∈ s.range) (v) :
    fderiv ℝ s.Z (s.Y x) (fderiv ℝ s.Y x v) = v := by
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp _ (d (s.cdZ (s.Y_area hx)))
    (d (s.cdY' hx)), (s.right' hx).fderiv_eq]
  simp

lemma detY (hx : x ∈ s.range) : (jacmat s.Y x).det ≠ 0 := by
  have e := jacmat_comp (d (s.cdZ (s.Y_area hx))) (d (s.cdY' hx))
  rw [(s.right' hx).jacmat_eq, jacmat_id] at e
  have g := congrArg Matrix.det e
  rw [Matrix.det_one, Matrix.det_mul] at g
  exact right_ne_zero_of_mul (g.symm ▸ one_ne_zero)

/-! ## Rays -/

variable (h : Plate w R)
include h

lemma Y0 : s.Y 0 = w.v := by rw [← s.vertex, s.YZ (Report.vertex h.toAlbum).1]

lemma Z_ne (hp : p ∈ w.area R) (hn : p ≠ w.v) : s.Z p ≠ 0 :=
  fun e => hn (by rw [← s.YZ hp, e, s.Y0 h])

lemma grad_ne (hp : p ∈ w.face R) (hn : p ≠ w.v) :
    fderiv ℝ w.c.Ω p ≠ 0 := by
  intro he
  have eq : (fun i => pd i w.c.Ω p) = 0 := by ext; simp [pd, he]
  have g := (h.outflow hp hn).1
  simp [gradUp, eq] at g

lemma radial (hp : p ∈ w.face R) (hn : p ≠ w.v) :
    ∃ c : ℝ, c ≠ 0 ∧
      fderiv ℝ s.Y (s.Z p) (s.Z p) = c • gradUp w.c.g w.c.Ω p := by
  obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ w.c.Ω p u = 1 :=
    (fderiv ℝ w.c.Ω p).surjective (fun g => grad_ne h hp hn (by
      ext v; exact DFunLike.congr_fun g v)) 1
  have e : fderiv ℝ s.Y (s.Z p) (s.Z p) =
      bil (w.c.g p) (fderiv ℝ s.Y (s.Z p) (s.Z p)) u • gradUp w.c.g w.c.Ω p := by
    refine ext_bil_left (h.metric hp).det_ne fun v => ?_
    have b := s.ruling hp (v - fderiv ℝ w.c.Ω p v • u) (by simp [hu])
    rw [bil_sub_right, bil_smul_right, sub_eq_zero] at b
    rw [bil_smul_left, bil_grad (h.metric hp), b, mul_comm]
  refine ⟨_, fun hz => ?_, e⟩
  rw [hz, zero_smul] at e
  have g := s.DZY ⟨p, hp.1, rfl⟩ (s.Z p)
  rw [e, map_zero] at g
  exact s.Z_ne h hp.1 hn g.symm

lemma radial_face (hx : x ∈ NP.scri) (hn : x ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧
      fderiv ℝ s.Y x x = c • gradUp w.c.g w.c.Ω (s.Y x) := by
  have e := s.radial h (s.Y_face hx) (s.Y_ne_v (s.of_face hx) hn)
  rwa [s.ZY (s.of_face hx)] at e

end Sheet

variable {u t : ℝ}

lemma cone_nonneg (hx : x ∈ cone) : 0 ≤ x 0 := (rad_nonneg _).trans hx

lemma cone_pos (hx : x ∈ cone) (hn : x ≠ 0) : 0 < x 0 := by
  refine (cone_nonneg hx).lt_of_ne (fun e => hn ?_)
  have h : rad (sp x) = 0 := le_antisymm (e.symm ▸ hx) (rad_nonneg _)
  simp only [rad_eq_zero] at h
  exact (tx_sp x).symm.trans (by simp [← e, h])

lemma scri_scale (hx : x ∈ scri) (ht : 0 ≤ t) (hu : t * x 0 < topTime) :
    t • x ∈ scri :=
  ⟨by rw [sp_smul, rad_smul, abs_of_nonneg ht, hx.1]; rfl, hu⟩

lemma scri_down (hx : x ∈ scri) (ht : t ∈ Icc 0 1) : t • x ∈ scri :=
  scri_scale hx ht.1 ((mul_le_of_le_one_left (cone_nonneg hx.1.le) ht.2).trans_lt hx.2)

lemma truncated_down (hx : x ∈ truncated) (ht : t ∈ Icc 0 1) : t • x ∈ truncated := by
  simpa using convex_truncated hx zero_truncated ht.1 (sub_nonneg.mpr ht.2) (by ring)

namespace Sheet
variable (s : Sheet w R) {n : V 3}

def point (n : V 3) (u) := s.Z ((fullCap w R).cut u n)
def tick (n : V 3) (u) := s.point n u 0

variable (h : Plate w R)
include h

lemma boundary (hn : n ≠ 0) (u) : s.point n u ∈ NP.scri :=
  s.in_scri (h.maps u hn).1

lemma tick_pos (hn : n ≠ 0) (u) : 0 < s.tick n u :=
  cone_pos (s.boundary h hn u).1.le (s.Z_ne h (h.maps u hn).1.1 (h.maps u hn).2)

lemma Y_point (hn : n ≠ 0) (u) : s.Y (s.point n u) = (fullCap w R).cut u n :=
  s.YZ (h.maps u hn).1.1

lemma slope_point (hn : n ≠ 0) (u) :
    ∃ a : ℝ, HasDerivAt (s.point n) (a • s.point n u) u := by
  let b := fullCap w R
  let p := b.cut u n
  obtain ⟨m, ne⟩ := h.maps u hn
  obtain ⟨c, hc, eq⟩ := s.radial h m ne
  have dz : fderiv ℝ s.Z p (gradUp w.c.g w.c.Ω p) = c⁻¹ • s.point n u := by
    have g := s.DZY ⟨p, m.1, rfl⟩ (s.Z p)
    rw [s.YZ m.1, eq, map_smul] at g
    exact (eq_inv_smul_iff₀ hc).mpr g
  have hd : HasDerivAt (fun t => b.cut t n) ((b.scale u n)⁻¹ • gradUp w.c.g w.c.Ω p) u :=
    (Report.slope (b := b) (h.life u hn)).fst
  have e := (d (s.cdZ m.1)).hasFDerivAt.comp_hasDerivAt u hd
  rw [map_smul, dz, smul_smul] at e
  exact ⟨_, e⟩

lemma tick_d (hn : n ≠ 0) (u) : DifferentiableAt ℝ (s.tick n) u := by
  obtain ⟨_, hd⟩ := s.slope_point h hn u
  exact (hasDerivAt_pi.mp hd 0).differentiableAt

lemma ray_const (hn : n ≠ 0) (u t) :
    (s.tick n u)⁻¹ • s.point n u = (s.tick n t)⁻¹ • s.point n t := by
  apply constancy (f := fun u => (s.tick n u)⁻¹ • s.point n u)
  intro v
  obtain ⟨a, hd⟩ := s.slope_point h hn v
  have dt : HasDerivAt (s.tick n) (a * s.tick n v) v := hasDerivAt_pi.mp hd 0
  have hv := (s.tick_pos h hn v).ne'
  have e := (dt.inv hv).smul hd
  rw [smul_smul, ← add_smul, Pi.inv_apply,
    show _ + _ = (0 : ℝ) from ?_, zero_smul] at e
  · exact e
  · field_simp; ring

lemma ray (hn : n ≠ 0) (u t) :
    s.point n u = (s.tick n u / s.tick n t) • s.point n t := by
  rw [div_eq_mul_inv, ← smul_smul, ← s.ray_const h hn u t,
    smul_inv_smul₀ (s.tick_pos h hn u).ne']

lemma unique {n' : V 3} (hn : n ≠ 0) (hn' : n' ≠ 0) (e : s.point n u = s.point n' t) :
    u = t ∧ dir n = dir n' :=
  h.unique hn hn' (by rw [← s.Y_point h hn, ← s.Y_point h hn', e])

lemma covers (hx : x ∈ NP.scri) (hn : x ≠ 0) :
    ∃ u n, n ≠ 0 ∧ s.point n u = x := by
  obtain ⟨p, hp, rfl⟩ := s.scri.symm ▸ hx
  obtain ⟨u, n, hn0, rfl⟩ := h.covers hp (by rintro rfl; exact hn s.vertex)
  exact ⟨u, n, hn0, rfl⟩

lemma rim_tick (hn : n ≠ 0) : s.tick n (first R) = seam := by
  apply (s.level ((h.bent_cut hn).mpr le_rfl)).mpr
  rw [Plate.rim_cut, tx_zero]

lemma tick_inj (hn : n ≠ 0) : Function.Injective (s.tick n) := fun u t e =>
  (s.unique h hn hn (u := u) (t := t)
    (by rw [s.ray h hn u t, e, div_self (s.tick_pos h hn t).ne', one_smul])).1

lemma tick_anti (hn : n ≠ 0) : StrictAnti (s.tick n) := by
  have hc : Continuous (s.tick n) :=
    continuous_iff_continuousAt.mpr fun _ => (s.tick_d h hn _).continuousAt
  refine (hc.strictMono_of_inj (s.tick_inj h hn)).elim ?_ id
  intro hm
  obtain ⟨v, hv⟩ := exists_gt (first R)
  have le := (s.in_truncated ((h.bent_cut hn).mpr hv.le)).2
  exact ((hm hv).not_ge (le.trans_eq (s.rim_tick h hn).symm)).elim

lemma tick_onto (hn : n ≠ 0) (ht : t ∈ Ioo 0 topTime) : ∃ u, s.tick n u = t := by
  let x := (t / seam) • s.point n (first R)
  have e0 : x 0 = t :=
    show t / seam * s.tick n (first R) = _ by rw [s.rim_tick h hn, div_mul_cancel₀ _ seam_pos.ne']
  have hx : x ∈ NP.scri :=
    scri_scale (s.boundary h hn _) (div_pos ht.1 seam_pos).le (e0.trans_lt ht.2)
  have hx0 : x ≠ 0 := fun g => ht.1.ne (by rw [← e0, g]; rfl)
  obtain ⟨u, m, hm, e⟩ := s.covers h hx hx0
  have et : s.tick m u = t := by rw [tick, e, e0]
  have er := s.ray h hm u (first R)
  rw [s.rim_tick h hm, et, e] at er
  have edir := (s.unique h hn hm
    (smul_right_injective _ (div_pos ht.1 seam_pos).ne' er)).2
  refine ⟨u, ?_⟩
  rw [← et, tick, tick, point, point, ← cut_dir _ _ n, edir, cut_dir]

lemma tends_tick (hn : n ≠ 0) : Tendsto (s.tick n) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun _ hp => .of_forall fun _ => hp.trans (s.tick_pos h hn _), fun b hb => ?_⟩
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hb (show 0 < topTime by unfold topTime; norm_num))
  obtain ⟨u, rfl⟩ := s.tick_onto h hn ⟨ht, (lt_min_iff.mp ht').2⟩
  exact (eventually_gt_atTop u).mono fun _ hv => (s.tick_anti h hn hv).trans (lt_min_iff.mp ht').1

lemma tends_point (hn : n ≠ 0) : Tendsto (s.point n) atTop (𝓝 0) := by
  have hv := ((s.tends_tick h hn).div_const (s.tick n 0)).smul
    (tendsto_const_nhds (x := s.point n 0))
  rw [zero_div, zero_smul] at hv
  exact hv.congr fun u => (s.ray h hn u 0).symm

include s in
lemma tends_cut (hn : n ≠ 0) : Tendsto (fun u => (fullCap w R).cut u n) atTop (𝓝 w.v) := by
  rw [← s.Y0 h]
  exact ((s.cdY' (s.of_truncated zero_truncated)).continuousAt.tendsto.comp
    (s.tends_point h hn)).congr (s.Y_point h hn)

end Sheet

/-! ## Energy geometry -/

namespace Sheet
variable (s : Sheet w R)

/-- Cone with the possible singular point removed. -/
def bare : Set (V 4) := {x ∈ truncated | s.Y x ≠ 0}

lemma bare_of_lt (hx : x ∈ cone) (ht : x 0 < seam) : x ∈ s.bare := by
  have hm : x ∈ truncated := ⟨hx, ht.le⟩
  refine ⟨hm, fun e => ht.ne ?_⟩
  have g := (s.level (s.Y_K hm)).mpr (by rw [e]; rfl)
  rwa [s.ZY (s.of_truncated hm)] at g

lemma zero : 0 ∈ s.bare := s.bare_of_lt zero_truncated.1 seam_pos

lemma of_bare (hx : x ∈ s.bare) : x ∈ s.range := s.of_truncated hx.1

lemma down_lt (hx : x ∈ truncated) (ht : t ∈ Ico 0 1) : (t • x) 0 < seam :=
  (mul_le_mul_of_nonneg_left hx.2 ht.1).trans_lt (mul_lt_of_lt_one_left seam_pos ht.2)

lemma down (hx : x ∈ s.bare) (ht : t ∈ Icc 0 1) : t • x ∈ s.bare := by
  rcases ht.2.eq_or_lt with rfl|hlt
  · rwa [one_smul]
  · exact s.bare_of_lt (truncated_down hx.1 ht).1 (down_lt hx.1 ⟨ht.1, hlt⟩)

lemma in_bare (hp : p ∈ w.K) (hn : p ≠ 0) : s.Z p ∈ s.bare :=
  ⟨s.in_truncated hp, by rwa [s.YZ (.inl hp)]⟩

variable (h : Plate w R)
include h

lemma sliced (hx : x ∈ s.bare) : Sliced (pullback s.Y w.c.g x) := by
  have hr := s.of_bare hx
  apply (((vet h.toAlbum (s.Y_area hr) hx.2).good.reverse).pull (s.detY hr)).sliced
  have e : (fun y => s.Z (s.Y y) 0) =ᶠ[𝓝 x] fun y => y 0 :=
    (s.right' hr).mono fun _ hy => congrFun hy 0
  have dz := differentiableAt_pi.mp (d (s.cdZ (s.Y_area hr))) 0
  rw [← grad_proj 0 x, ← SmoothBranching.grad_congr e, grad_comp_transpose dz (d (s.cdY' hr))]
  exact (Cone.pull_temporal _ (s.detY hr)).mpr (s.oriented (s.Y_K hx.1) hx.2)

lemma metric (hx : x ∈ s.bare) : IsMetricAt ∞ (pullback s.Y w.c.g) x := by
  have hr := s.of_bare hx
  have hv := (h.vacuum (s.Y_area hr) hx.2).self_of_nhds
  have hg : IsMetricAt ∞ w.c.g (s.Y x) :=
    ⟨hv.cd_g, hv.sliced.mono fun _ h => h.isSymm, hv.sliced.self_of_nhds.det_ne⟩
  exact hg.pullback (s.cdY' hr) (s.detY hr)

lemma char (hx : x ∈ NP.scri) :
    bil (pullback s.Y w.c.g x)⁻¹ (nu x) (nu x) = 0 := by
  rcases eq_or_ne x 0 with rfl|hn
  · simp [nu, bil]
  let f := fun y => w.c.Ω (s.Y y)
  let c := pd 0 f x / x 0
  have hp := s.Y_face hx
  have hr := s.of_face hx
  have ne := s.Y_ne_v hr hn
  have dΩ := d (h.cd hp)
  have dy := d (s.cdY' hr)
  have form v : fderiv ℝ f x v = c * (nu x ⬝ᵥ v) := by
    rw [conormal hx hn (fun y hy => (s.Y_face hy).2) (dΩ.comp x dy) v]
    have e : nu x ⬝ᵥ v = x 0 * v 0 - sp x ⬝ᵥ sp v := by
      simp [nu, dotProduct, Fin.sum_univ_succ, sp, sub_eq_add_neg]
    rw [e]
  have hc : c ≠ 0 := by
    intro he
    apply grad_ne h hp ne
    ext v
    have g := form (fderiv ℝ s.Z (s.Y x) v)
    unfold f at g
    rw [fderiv_fun_comp x dΩ dy, ContinuousLinearMap.comp_apply, he, zero_mul] at g
    have eq := s.DYZ hp.1 v
    rw [s.ZY hr] at eq
    rwa [eq] at g
  have eq : grad f x = c • nu x := by
    ext
    simp [grad, pd, form]
  have hm := h.metric hp
  apply (mul_eq_zero_iff_left hc).mp
  apply (mul_eq_zero_iff_left hc).mp
  rw [← bil_smul_left, ← bil_smul_right, ← eq, grad_comp_transpose dΩ dy,
    pullback, bil_inv_pull _ (s.detY hr), ← bil_raise hm.isSymm hm.det_ne]
  exact (h.outflow hp ne).2

lemma energy : EnergyBase s.bare (pullback s.Y w.c.g) where
  sub := fun _ hx => hx.1.1
  frame := by
    refine ⟨sliceCoframe ∘ pullback s.Y w.c.g, fun x hx => ?_⟩
    have hs := s.sliced h hx
    exact ⟨hs.contDiffAt_sliceCoframe.comp x ((s.metric h hx).contDiffAt.of_le (by decide)),
      hs.det_sliceCoframe_pos.ne', hs.sliceCoframe_pull.symm⟩
  time _ hx := (s.sliced h hx).inv_neg
  char _ hx hz := s.char h ⟨hz, hx.1.2.trans_lt (by unfold seam topTime; norm_num)⟩

omit h in
lemma cutoff (g) (hx : x ∈ s.bare) (ht : x 0 < seam) : ∃ c, Cut s.bare g c ∧ 0 < c x := by
  obtain ⟨t, lt, hlt⟩ := exists_between ht
  refine Cut.exists_level (fun _ => -1) t (fun _ hy => hy.1.1) ?_ ?_ hx lt (by norm_num)
  · convert! compact_cap t using 1
    ext y
    exact ⟨fun hy => ⟨hy.1.1.1, hy.2.1⟩,
      fun hy => ⟨s.bare_of_lt hy.1 (hy.2.trans_lt hlt), hy.2, by norm_num⟩⟩
  · intro y _ hyt _
    refine ⟨?_, contDiffAt_const, fun _ _ _ _ => by simp⟩
    filter_upwards [(continuous_apply _).continuousAt.eventually
      (gt_mem_nhds (hyt.trans_lt hlt))] with _ hz hc using s.bare_of_lt hc hz

lemma radial_unique [EnergyAPI] {ι : Type} [Fintype ι] {f : V 4 → Forms.Form2 ι} {a}
    (hb : RadialBounds s.bare (pullback s.Y w.c.g) f a)
    (hx : x ∈ s.bare) : f x = 0 ∧ a x = 0 := by
  suffices (f x, a x) = (0, 0) from Prod.mk.inj this
  have hc := (hb.df x hx).continuousAt.prodMk (hb.da x hx).continuousAt
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[<] 1) (𝓝 x) := by
    have h1 : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := continuousAt_id.continuousWithinAt
    simpa using h1.smul (tendsto_const_nhds (x := x))
  apply tendsto_nhds_unique (hc.tendsto.comp ht)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ico_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
  have hm := s.down hx (Ico_subset_Icc_self ht)
  obtain ⟨_, cut, pos⟩ := s.cutoff (pullback s.Y w.c.g) hm (down_lt hx.1 ht)
  obtain ⟨zf, za⟩ := EnergyAPI.radial (s.energy h) cut hb _ hm pos
  exact (Prod.ext zf za).symm

end Sheet
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report
