module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Node
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Beams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control

/-!
# Geometry of admissible nodes and relay contacts

Applies gentle geometry in the filled chamber of a header.
See Xn2 and [V] I. Use the fake
metric throughout for contacts; actual rays relevant to the kernels
will agree with those rays by the beam safety. We also supply
the exact contact positioning operations for controller design.

* `Hall.floor`: basic geometry and local noncontacts. Provides `FloorAPI`.
* `Hall.dance`: contact positioning. In particular we can set up contacts
  targeting even countably many given late partners (one target event in
  each of multiple periods). Uses the long-contact geometry from Xn2.1.
  To ensure the target direction is ordinary, we use density from the
  beam theory and a Baire argument for the **source** node.
* `GroupReady`, `Later`: managing clearances between nodes, including
  with their echoes and across their duties.
-/

set_option autoImplicit false

/- We specialize a sequence of results in one common API context. -/

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port
  SmoothBranching.Stab.Port.Control

open Cal SmoothBranching.Geometry Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {φ : Farm} {r : ℝ} {s : Shell} {O : Set Sky}

lemma ZoneOK.dir {z : Sky} {p : V 3} (h : ZoneOK φ s O)
    (hz : z ∈ O) (ep : SmoothBranching.dir p = SmoothBranching.dir z.2) : (z.1, p) ∈ O :=
  h.of_beam hz ((h.beam hz).of_dir ep)

theorem ray_cts : Continuous Node.ray := continuous_fst.prodMk continuous_snd.fst

lemma ZoneOK.admitted_nhds [Node.Theory] (h : ZoneOK φ s O) {a : Node}
    (ha : Admitted s O a) : ∀ᶠ b in 𝓝 a, Admitted s O b := by
  filter_upwards [ha.good.near, ray_cts.continuousAt (h.isOpen.mem_nhds ha.mem)]
    with b hb hmem
  exact ⟨hb, hmem⟩

section Setup

variable [SiteCore]

structure Hall (φ : Farm) (r : ℝ) (s : Shell) (O : Set Sky) : Prop
    extends ZoneOK φ s O where
  head : Header φ r s

namespace Hall
open SmoothBranching.Extensions

variable (h : Hall φ r s O)
include h

variable {z w : Sky} {x y v : V 4} {a b : Node}

lemma nonzero (hz : z ∈ O) : z.2 ≠ 0 := (h.beam hz).sight.ne

/-! ### Timelike chords -/

private lemma tube_shell (hx : rad (sp x) ≤ φ.rho) :
    x ∈ shell 0 Sector.R :=
  ⟨rad_nonneg _, hx.trans (h.head.farm.rho_lt.le.trans (by norm_num [Sector.R]))⟩

private lemma segment_tube (hx : rad (sp x) ≤ φ.rho) (hy : rad (sp y) ≤ φ.rho)
    {u} (hu : u ∈ segment ℝ x y) : rad (sp u) ≤ φ.rho := by
  rcases hu with ⟨p, q, hp, hq, he, rfl⟩
  rw [sp_add, sp_smul, sp_smul]
  refine (rad_add_le ..).trans ?_
  rw [rad_smul, rad_smul, abs_of_nonneg hp, abs_of_nonneg hq]
  calc
    _ ≤ p * φ.rho + q * φ.rho := add_le_add
      (mul_le_mul_of_nonneg_left hx hp) (mul_le_mul_of_nonneg_left hy hq)
    _ = _ := by rw [← add_mul, he, one_mul]

variable [HeaderFace]

private def Passes (s : Shell) (x y v : V 4) : Prop :=
  ∀ u ∈ segment ℝ x y, (Cone.ofSlice (s.fi u)).time v

private lemma passes_nhds (hx : rad (sp x) ≤ φ.rho) (hy : rad (sp y) ≤ φ.rho)
    (hp : Passes s x y v) :
    ∀ᶠ p in 𝓝 (x, y, v), Passes s p.1 p.2.1 p.2.2 := by
  simp only [Passes, segment_eq_image_lineMap, forall_mem_image] at hp ⊢
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have htube := h.segment_tube hx hy (u := AffineMap.lineMap x y t)
    (by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ ht)
  have cl : ContinuousAt (fun p => AffineMap.lineMap p.1.1 p.1.2.1 p.2) ((x, y, v), t) := by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have cv : ContinuousAt (fun p => p.1.2.2) ((x, y, v), t) := by fun_prop
  have cg := (h.head.front.setting_f.cd _ (h.tube_shell htube)).continuousAt.comp_of_eq cl rfl
  exact ((cg.bil cv cv).eventually_lt continuousAt_const (hp ht).1).and
    (continuousAt_const.eventually_lt ((continuous_apply 0).continuousAt.comp cv) (hp ht).2)

private lemma earlier_of {r : ℝ} (hr : 0 < r) (e : y - x = r • v)
    (hp : Passes s x y v) : Earlier s x y := by
  have hh (u : V 4) (hu : u ∈ segment ℝ x y) :
      (Cone.ofSlice (s.fi u)).time (y - x) := by
    obtain ⟨h1, h2⟩ := hp u hu
    rw [e]
    refine ⟨?_, mul_pos hr h2⟩
    rw [bil_smul_left, bil_smul_right]
    exact mul_neg_of_pos_of_neg hr (mul_neg_of_pos_of_neg hr h1)
  exact ⟨sub_pos.mp (hh _ (left_mem_segment ..)).2, hh⟩

lemma ordered_nhds (ho : Ordered s O z w) :
    ∀ᶠ p in 𝓝 (z, w), Ordered s O p.1 p.2 := by
  have c : ContinuousAt (fun p => (p.1.1, p.2.1, p.2.1 - p.1.1)) (z, w) := by fun_prop
  filter_upwards [c.eventually (h.passes_nhds (h.tube ho.src).le (h.tube ho.dst).le
      ho.earlier.time),
    continuousAt_fst (h.isOpen.mem_nhds ho.src),
    continuousAt_snd (h.isOpen.mem_nhds ho.dst)] with p hp h₁ h₂
  exact ⟨h₁, h₂, h.earlier_of one_pos (one_smul ..).symm hp⟩

lemma wide (hx : rad (sp x) ≤ φ.rho) (hy : rad (sp y) ≤ φ.rho)
    (hlt : x 0 < y 0) (hr : rad (sp (y - x)) ≤ 1e-50 * (y 0 - x 0)) :
    Earlier s x y := by
  have ht := sub_pos.mpr hlt
  refine h.earlier_of ht (smul_inv_smul₀ ht.ne' _).symm fun u hu => ?_
  rw [← tx_sp ((y 0 - x 0)⁻¹ • _), Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    inv_mul_cancel₀ ht.ne']
  apply h.head.front.wide_f u (h.segment_tube hx hy hu)
  rwa [sp_smul, rad_smul, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht,
    mul_comm _ 1e-50]

lemma vertical (hx : rad (sp x) ≤ φ.rho) (he : sp y = sp x) (hlt : x 0 < y 0) :
    Earlier s x y :=
  h.wide hx (he.symm ▸ hx) hlt (by
    rw [sp_sub, he, sub_self, rad_zero]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hlt.le))

lemma one (hx : rad (sp x) ≤ φ.rho) (hy : rad (sp y) ≤ φ.rho)
    (ht : 1 ≤ y 0 - x 0) : Earlier s x y := by
  apply h.wide hx hy (sub_pos.mp (one_pos.trans_le ht))
  rw [sp_sub, sub_eq_add_neg]
  apply (rad_add_le ..).trans
  rw [rad_neg]
  apply (add_le_add hy hx).trans
  linarith only [ht, h.head.farm.rho_tiny]

lemma rail (hz : z ∈ O) : s.sheet.Rail s.fi Sector.R (sp z.1) :=
  h.head.front.sectors.rail _ (h.tube hz).le

variable [Lor.PathCalc]

lemma pair (ho : Ordered s O z w) : s.sheet.Pair s.fi Sector.R 1 z.1 w.1 := by
  refine ⟨h.rail ho.src, h.rail ho.dst, .inl ⟨rfl, .of_segment ?_ ho.earlier.time⟩⟩
  exact fun _ hu => h.tube_shell (h.segment_tube (h.tube ho.src).le (h.tube ho.dst).le hu)

/-! ### Partner geometry -/

variable [Sheet.ArenaAPI]

private def bend (s : Shell) (d : ℝ) (z : Sky) (y : V 4) : V 3 :=
  (partner s.fi Sector.R d z.1 y (angle z.2)).2

private lemma bend_cts {d : ℝ} (hp : s.sheet.Pair s.fi Sector.R d z.1 y) (hn : z.2 ≠ 0) :
    ContinuousAt (Function.uncurry (bend s d)) (z, y) := by
  have c := (h.head.arena_f.partner_cd 0
    (fun _ hx => (h.head.front.setting_f.cd _ hx).of_le (by decide)) hp hn).continuousAt.snd
  have u : ContinuousAt (fun p => (p.1.1, p.2, p.1.2)) (z, y) := by fun_prop
  exact c.comp_of_eq u rfl

private def Link (s : Shell) (d : ℝ) (z w : Sky) : Prop :=
  ∃ y, Incidence s.fi Sector.R d z.1 (dir z.2) y ∧
    Incidence s.fi Sector.R (-d) w.1 (dir w.2) y

omit h [SiteCore] [Lor.PathCalc] [Sheet.ArenaAPI] in
private lemma link_flip {d : ℝ} : Link s (-d) w z ↔ Link s d z w := by
  simp only [Link, neg_neg]
  exact exists_congr (fun _ => and_comm)

private lemma link {d : ℝ} (hp : s.sheet.Pair s.fi Sector.R d z.1 w.1) (hz : z.2 ≠ 0) :
    Link s d z w ↔ bend s d z w.1 = dir w.2 := by
  rw [bend, angle_eq_dir hz]
  constructor
  · rintro ⟨_, hy, hy'⟩
    rw [h.head.arena_f.partner_eq hp hy hy']
  · intro e
    obtain ⟨hy, hy'⟩ := h.head.arena_f.partner_spec hp (rad_dir hz)
    exact ⟨_, hy, e ▸ hy'⟩

private lemma bend_unit {d : ℝ} (hp : s.sheet.Pair s.fi Sector.R d z.1 y) :
    rad (bend s d z y) = 1 :=
  (h.head.arena_f.partner_spec hp (rad_angle _)).2.unit

private lemma contact (ho : Ordered s O z w) :
    Contact s z w ↔ bend s 1 z w.1 = dir w.2 :=
  h.link (h.pair ho) (h.nonzero ho.src)

lemma free_nhds (hf : Free s O z w) :
    ∀ᶠ p in 𝓝 (z, w), Free s O p.1 p.2 := by
  have c : ContinuousAt (fun p => (p.1, p.2.1)) (z, w) := by fun_prop
  have cb := (h.bend_cts (h.pair hf.toOrdered) (h.nonzero hf.src)).comp_of_eq c rfl
  have cv : ContinuousAt (fun p => p.2.2) (z, w) := by fun_prop
  have cd := (contDiffAt_dir (k := 0) (h.nonzero hf.dst)).continuousAt.comp_of_eq cv rfl
  filter_upwards [h.ordered_nhds hf.toOrdered, (cb.sub cd).eventually_ne
    (sub_ne_zero.mpr ((h.contact hf.toOrdered).not.mp hf.not_contact))] with p hp hne
  exact ⟨hp, (h.contact hp).not.mpr (sub_ne_zero.mp hne)⟩

lemma only_dir {a b : V 4} {p p' q q' : V 3} (e : dir p = dir q) (e' : dir p' = dir q')
    (hf : Free s O (a, p) (b, p')) : Free s O (a, q) (b, q') where
  src := h.toZoneOK.dir hf.src e.symm
  dst := h.toZoneOK.dir hf.dst e'.symm
  earlier := hf.earlier
  not_contact := by simpa only [Contact, e, e'] using hf.not_contact

/-! ### Echoes -/

variable (k : ℤ)

omit h [SiteCore] [Lor.PathCalc] [Sheet.ArenaAPI] in
private lemma step_mul : tx (k * s.P) (0 : V 3) = k • tx s.P 0 := by
  simpa only [smul_zero, Int.cast_smul_eq_zsmul] using tx_smul s.P (0 : V 3) (k : ℝ)

lemma periodic_i : Function.Periodic s.i (tx (k * s.P) 0) := by
  have hp : Function.Periodic s.i (tx s.P 0) := congrFun h.head.setting.periodic.metric
  rw [step_mul]
  exact hp.zsmul k

lemma periodic_f : Function.Periodic s.fi (tx (k * s.P) 0) := by
  have hp : Function.Periodic s.fi (tx s.P 0) :=
    congrFun h.head.front.setting_f.periodic.metric
  rw [step_mul]
  exact hp.zsmul k

lemma earlier_shift :
    Earlier s (x + tx (k * s.P) 0) (y + tx (k * s.P) 0) ↔ Earlier s x y := by
  have alt (a b) : Earlier s a b ↔ Passes s a b (b - a) :=
    ⟨fun hv => hv.time, fun hp => h.earlier_of one_pos (one_smul ..).symm hp⟩
  have e (t : ℝ) (q : V 4) :
      (1-t) • (x+q) + t • (y+q) = ((1-t) • x + t • y) + q := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, sub_add_cancel, one_smul]
  simp only [alt, Passes, segment_eq_image, forall_mem_image, add_sub_add_right_eq_sub,
    e, h.periodic_f k _]

lemma ordered_shift :
    Ordered s O (z.shift (k * s.P)) (w.shift (k * s.P)) ↔ Ordered s O z w :=
  ⟨fun hv => ⟨(h.shift _ k).mp hv.src, (h.shift _ k).mp hv.dst, (h.earlier_shift k).mp hv.earlier⟩,
   fun hv => ⟨(h.shift _ k).mpr hv.src, (h.shift _ k).mpr hv.dst,
     (h.earlier_shift k).mpr hv.earlier⟩⟩

variable [Sheet.BasinAPI]

lemma contact_shift :
    Contact s (z.shift (k * s.P)) (w.shift (k * s.P)) ↔ Contact s z w := by
  have e : Bichar.shift (k * s.P) s.fi = s.fi := funext (h.periodic_f k)
  rw [Contact, ← (Equiv.addRight (tx (k * s.P) (0 : V 3))).exists_congr_right]
  simp only [Equiv.coe_addRight, Sky.shift, Contact]
  apply exists_congr
  intro u
  rw [← Sheet.BasinAPI.incidence_shift, ← Sheet.BasinAPI.incidence_shift, e]

lemma free_shift :
    Free s O (z.shift (k * s.P)) (w.shift (k * s.P)) ↔ Free s O z w :=
  ⟨fun hv => ⟨(h.ordered_shift k).mp hv.toOrdered, (h.contact_shift k).not.mp hv.not_contact⟩,
   fun hv => ⟨(h.ordered_shift k).mpr hv.toOrdered, (h.contact_shift k).not.mpr hv.not_contact⟩⟩

lemma admitted_shift [Node.Theory] :
    Admitted s O (a.shift (k * s.P)) ↔ Admitted s O a :=
  let e := Node.Theory.echo (h.periodic_i k) a
  ⟨fun hv => ⟨e.good.mp hv.good, (h.shift _ k).mp hv.mem⟩,
   fun hv => ⟨e.good.mpr hv.good, (h.shift _ k).mpr hv.mem⟩⟩

/-! ### Short motions -/

private lemma passes_self (hx : rad (sp x) ≤ φ.rho) (hv : (Cone.ofSlice (s.fi x)).time v) :
    ∀ᶠ p in 𝓝 (x, x, v), Passes s p.1 p.2.1 p.2.2 :=
  h.passes_nhds hx hx (by simpa [Passes] using hv)

private lemma soon {ι : Type*} {l : Filter ι} {Z W : ι → Sky} {t : ι → ℝ}
    (hz : z ∈ O) (hZ : Tendsto Z l (𝓝 z)) (hW : Tendsto W l (𝓝 z))
    (hv : (Cone.ofSlice (s.fi z.1)).time v)
    (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < t i)
    (hsec : Tendsto (fun i => (t i)⁻¹ • ((W i).1 - (Z i).1)) l (𝓝 v)) :
    ∀ᶠ i in l, Free s O (Z i) (W i) := by
  obtain ⟨ε, hε, hshort⟩ := h.head.arena_f.short (h.rail hz) hv
  have hd := (contDiffAt_dir (k := 0) (h.nonzero hz)).continuousAt
  filter_upwards [hZ (h.isOpen.mem_nhds hz), hW (h.isOpen.mem_nhds hz), hp,
    (hZ.fst_nhds.prodMk_nhds (hW.fst_nhds.prodMk_nhds hsec)).eventually
      (h.passes_self (h.tube hz).le hv), hZ.fst_nhds (Metric.closedBall_mem_nhds _ hε),
    hsec (Metric.closedBall_mem_nhds _ hε), ht (gt_mem_nhds hε),
    ((hd.tendsto.comp hZ.snd_nhds).dist (hd.tendsto.comp hW.snd_nhds))
      (gt_mem_nhds (by simpa using hε))]
    with i hi hi' ti pass di sec te fine
  refine ⟨⟨hi, hi', h.earlier_of ti (smul_inv_smul₀ ti.ne' _).symm pass⟩, ?_⟩
  rintro ⟨u, h₁, h₂⟩
  apply not_le.mpr (show dist _ _ < ε from fine)
  apply hshort _ di _ sec _ ⟨ti, le_of_lt te⟩ _ _ _ h₁
  simpa only [smul_inv_smul₀ ti.ne', add_sub_cancel, Function.comp_apply] using h₂

variable [Node.Theory]

lemma spot_zero (ha : Admitted s O a) : a.spot s.i 0 ∈ O := by
  obtain ⟨c, hc, he⟩ := ha.good.spot_zero
  exact he.symm ▸ h.toZoneOK.dir ha.mem (dir_smul hc _)

lemma spot_cts (ha : Admitted s O a) :
    ContinuousAt (fun p => p.1.spot s.i p.2) (a, 0) :=
  (ha.good.origin.cd_spot (w := 0) (by simp)).continuousAt

lemma spot_mem (ha : Admitted s O a) :
    ∀ᶠ p : Node × Desk in 𝓝 (a, 0), p.1.spot s.i p.2 ∈ O :=
  h.spot_cts ha (h.isOpen.mem_nhds (h.spot_zero ha))

variable [BeamAPI]

lemma metric (hz : z ∈ O) : s.i z.1 = s.fi z.1 :=
  let V := h.head.beams.visionI (h.beam hz).sight
  have hr : rad (sp z.1) ≤ 0.211 := (h.tube hz).le.trans (h.head.farm.rho_lt.le.trans (by norm_num))
  ((Shell.notMem_dirty hr).mp (V.clean V.start)).self_of_nhds

lemma short (ha : Admitted s O a) :
    ∀ᶠ p : Node × Desk × Desk in 𝓝 (a, 0, 0), p.2.1.1 < p.2.2.1 →
      Free s O (p.1.spot s.i p.2.1) (p.1.spot s.i p.2.2) := by
  let l := 𝓝[{p : Node × Desk × Desk | p.2.1.1 < p.2.2.1}] (a, 0, 0)
  have hl : Tendsto (fun p => p) l (𝓝 (a, 0, 0)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun p => p.2.2.1 - p.2.1.1) l (𝓝 0) := by
    simpa using hl.snd_nhds.snd_nhds.fst_nhds.sub hl.snd_nhds.fst_nhds.fst_nhds
  have hp : ∀ᶠ p in l, 0 < p.2.2.1 - p.2.1.1 :=
    (show ∀ᶠ p in l, p.2.1.1 < p.2.2.1 from self_mem_nhdsWithin).mono fun _ => sub_pos.mpr
  have hz := h.spot_zero ha
  have ax := ha.good.origin
  have hv : (Cone.ofSlice (s.fi (a.spot s.i 0).1)).time
      (sliceNormal (s.i (a.center s.i 0))) := by
    rw [← h.metric hz]; exact ax.sliced.sliceNormal_time
  apply (eventually_nhdsWithin_iff (s := {p : Node × Desk × Desk | p.2.1.1 < p.2.2.1})).mp
  apply h.soon hz
    ((h.spot_cts ha).tendsto.comp (hl.fst_nhds.prodMk_nhds hl.snd_nhds.fst_nhds))
    ((h.spot_cts ha).tendsto.comp (hl.fst_nhds.prodMk_nhds hl.snd_nhds.snd_nhds)) hv ht hp
  let f : Node × ℝ → V 4 := fun q => q.1.center s.i q.2
  have cd : ContDiffAt ℝ 1 f (a, 0) := ax.cd_center.of_le (by simp)
  have der : fderiv ℝ f (a, 0) (0, 1) = sliceNormal (s.i (a.center s.i 0)) :=
    ((cd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      (f := Prod.mk a) 0 ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).unique
        ax.center_velocity
  rw [← der]
  simp only [Function.comp_apply, Node.spot]
  refine cd.tendsCAt.tendsto_smul_sub
    (l := l) (v := (0, 1)) (y := fun p => (p.1, p.2.1.1)) (z := fun p => (p.1, p.2.2.1))
    (c := fun p => (p.2.2.1 - p.2.1.1)⁻¹)
    (hl.fst_nhds.prodMk_nhds hl.snd_nhds.fst_nhds.fst_nhds)
    (hl.fst_nhds.prodMk_nhds hl.snd_nhds.snd_nhds.fst_nhds) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hp] with p ht'
  exact Prod.ext (by simp) (by simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul,
    inv_mul_cancel₀ ht'.ne'])

/-! ### Long-delay contact test -/

private def param (z : Sky) : ℝ × Bichar.Phase :=
  (z.t, sp z.1, dir z.2)

private def name (s : Shell) : Sky → V 3 :=
  (fun q => s.sheet.label s.fi q.1 q.2) ∘ param

private def cross (s : Shell) (z : Sky) : V 4 :=
  let t := s.sheet.hit s.fi Sector.R z.t (param z).2
  tx t (Bichar.ray s.fi z.t (param z).2 t).1

private lemma param_cts (hz : z ∈ O) : ContinuousAt param z :=
  ((continuous_apply 0).comp continuous_fst).continuousAt.prodMk
    (continuous_fst.sp.continuousAt.prodMk
      ((contDiffAt_dir (k := 0) (h.nonzero hz)).continuousAt.comp continuousAt_snd))

private lemma param_gap (hz : z ∈ O) :
    s.sheet.gap (tx z.t (param z).2.1) < 0 := by
  rw [param, Sky.t, tx_sp]
  exact (h.rail hz).vertex.gap

private lemma param_ne (hz : z ∈ O) :
    (param z).2.2 ≠ 0 := dir_eq_zero.not.mpr (h.nonzero hz)

private lemma cross_spec (hz : z ∈ O) :
    Incidence s.fi Sector.R 1 z.1 (dir z.2) (cross s z) ∧
    s.sheet.gap (cross s z) = 0 := by
  obtain ⟨h1, h2, h3, -⟩ := h.head.arena_f.hit_spec (h.param_gap hz) (h.param_ne hz)
  refine ⟨⟨rad_dir (h.nonzero hz), ?_, ?_, ?_⟩, h3⟩
  · rw [one_mul, cross, tx_zero]
    exact sub_nonneg.mpr h1.le
  · rw [cross, tx_zero]; exact h2
  · rw [cross, tx_zero, sp_tx]; rfl

private lemma cross_cts (hz : z ∈ O) :
    ContinuousAt (cross s) z := by
  have l := (h.head.arena_f.hit_spec (h.param_gap hz) (h.param_ne hz)).2.1.lives
  have ch := (h.head.arena_f.hit_cd (h.param_gap hz) (h.param_ne hz)).continuousAt.comp_of_eq
    (h.param_cts hz) rfl
  exact l.cd1_event.continuousAt.comp_of_eq
    ((h.param_cts hz).fst.prodMk ((h.param_cts hz).snd.prodMk ch)) rfl

private lemma orbit_cts {q : ℝ → V 3} (hq : s.sheet.Orbit s.fi q) : Continuous q := by
  have hv := h.head.front.setting_f.valid
  rw [← show _ = q from funext (hq.step 0)]
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have cr : ContinuousAt (Bichar.pRay s.fi 0 (s.sheet.phase 0 (q 0))) t := by
    have cc := (hv.lives 0 (q 0) t).p_cd1.continuousAt.comp_of_eq
      (x := t) (f := fun u => (0, s.sheet.phase 0 (q 0), u))
      (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)) rfl
    simpa only [Function.comp_def, Bichar.inputs] using cc
  exact ((contDiffAt_angle (k := 0) (by
    rw [← rad_pos_iff, hv.invariant, hv.rad_phase]
    exact hv.pos ..)).continuousAt.comp cr.fst)

/-- Crossing separation away from source. -/
private lemma cross_sep (hz : z ∈ O) :
    ∃ δ > (0 : ℝ), ∀ᶠ z' in 𝓝 z,
      δ ≤ dist (angle (sp (cross s z'))) (s.src ((cross s z') 0)) := by
  obtain ⟨hc, hg⟩ := h.cross_spec hz
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (dist_pos.mpr ((h.beam hz).outgoing hc hg).1)
  have ha : sp (cross s z) ≠ 0 := by
    rw [← rad_pos_iff, sub_eq_zero.mp hg]
    exact h.head.front.setting_f.valid.pos ..
  have c := h.cross_cts hz
  have ca := (contDiffAt_angle (k := 0) ha).continuousAt.comp_of_eq c.sp rfl
  have cs := (h.orbit_cts h.head.ns_f.sourcePole.orbit).continuousAt.comp
    ((continuous_apply 0).continuousAt.comp c)
  refine ⟨δ, hδ, ?_⟩
  exact (ca.dist cs).eventually (le_mem_nhds hδ')

variable [Sheet.LabelAPI]

private lemma name_cts (hz : z ∈ O) :
    ContinuousAt (name s) z := by
  have ha := h.head.arena_f
  have hr : rad (param z).2.1 ≤ Sector.R := (h.tube_shell (h.tube hz).le).2
  exact (ha.labeling.label_cd (ha.approaches z.t hr (h.param_ne hz))).continuousAt.comp_of_eq
    (h.param_cts hz) rfl

private lemma name_shift :
    name s (z.shift (k * s.P)) = name s z := by
  have hp := h.head.front.setting_f.periodic
  have hp' : Function.Periodic (fun t => s.sheet.label s.fi t (param z).2) s.P := fun t => by
    dsimp
    rw [← Sheet.BasinAPI.label_shift s.sheet s.fi s.P, hp.metric, hp.sheet]
  simpa only [name, Function.comp_apply, Sky.shift, param, Sky.t, Pi.add_apply, tx_zero,
    sp_add, sp_tx, add_zero, zsmul_eq_mul] using hp'.zsmul k z.t

private lemma name_sep (hz : z ∈ O) :
    ∃ ε > (0 : ℝ), ∀ᶠ z' in 𝓝 z, ∀ k : ℤ,
      ε < dist (name s (z'.shift (k * s.P))) (s.sink (z'.shift (k * s.P)).t) := by
  obtain ⟨ε, hε, hε'⟩ := exists_between (dist_pos.mpr (h.beam hz).incoming.2)
  have cs : Continuous (fun w : Sky => s.sink w.t) :=
    (h.orbit_cts h.head.ns_f.sinkPole.orbit).comp ((continuous_apply 0).comp continuous_fst)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [((h.name_cts hz).dist cs.continuousAt).eventually (lt_mem_nhds hε')] with w hw k
  have hp : s.sink (Sky.shift (k * s.P) w).t = s.sink w.t := by
    simpa [Sky.t, Sky.shift] using h.head.periodic_sink.zsmul k w.t
  rwa [hp, h.name_shift]

/-- Long contact partner lands in a sector at the second event;
`ε` may be taken small after fixing a neighborhood of the first event. -/
private lemma late (hz : z ∈ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 z, ∃ T : ℝ, ∀ z₁ ∈ U, ∀ z₂ ∈ O, T ≤ z₂.t - z₁.t →
      let p := bend s 1 z₁ z₂.1
      Ordered s O z₁ z₂ ∧ Sight φ s z₂.1 p ∧
      dist (s.sheet.label s.fi z₂.t (sp z₂.1, p)) (s.sink z₂.t) ≤ ε := by
  obtain ⟨δ, hδ, hsep⟩ := h.cross_sep hz
  obtain ⟨T, hT⟩ := h.head.arena_f.long_contact h.head.ns_f h.head.periodic_src
    h.head.periodic_sink (isCompact_rad_le φ.rho) h.head.front.sectors.rail hδ
    (lt_min hε (show (0:ℝ) < 0.1 by norm_num))
  refine ⟨_, hsep.and (h.isOpen.mem_nhds hz), max T 1, ?_⟩
  rintro z₁ ⟨hsep₁, h₁⟩ z₂ h₂ ht p
  have t₁ := (h.tube h₁).le
  have t₂ := (h.tube h₂).le
  have ho : Ordered s O z₁ z₂ := ⟨h₁, h₂, h.one t₁ t₂ (max_le_iff.mp ht).2⟩
  have hu : rad p = 1 := h.bend_unit (h.pair ho)
  obtain ⟨v, h₁', h₂'⟩ :=
    (h.link (w := (z₂.1, p)) (h.pair (w := z₂) ho) (h.nonzero h₁)).mpr (dir_eq hu).symm
  change Incidence _ _ _ _ (dir p) _ at h₂'
  rw [dir_eq hu] at h₂'
  obtain ⟨hc, hg⟩ := h.cross_spec h₁
  obtain ⟨hl, hs⟩ := le_min_iff.mp
    (hT _ _ t₁ t₂ (max_le_iff.mp ht).1 _ _ hc hg hsep₁ _ _ h₁' h₂')
  refine ⟨ho, ⟨t₂, ?_, ?_, fun _ hd _ hi => h.avoids h₂ hd hi⟩, hl⟩
  · rw [← rad_pos_iff, hu]
    exact one_pos
  · rw [dir_eq hu]
    apply h.head.beams.score_in t₂ hu (.inr ?_)
    rw [dist_eq_norm] at hs
    refine lt_of_le_of_lt (rad_le _) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs
      (Real.sqrt_nonneg _)) ?_)
    have hb : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    norm_num
    linarith only [hb]

lemma long (hz : z ∈ O) (hw : w ∈ O) :
    ∃ U ∈ 𝓝 z, ∃ V ∈ 𝓝 w, ∀ᶠ k : ℕ in atTop, ∀ x ∈ U, ∀ y ∈ V,
      Free s O x (y.shift (k * s.P)) := by
  have ct : Continuous Sky.t := (continuous_apply 0).comp continuous_fst
  obtain ⟨ε, hε, hn⟩ := h.name_sep hw
  obtain ⟨U, hU, T, hT⟩ := h.late hz hε
  refine ⟨_, inter_mem hU (ct.continuousAt (gt_mem_nhds (lt_add_one _))), _,
    hn.and (inter_mem (h.isOpen.mem_nhds hw)
      (ct.continuousAt (lt_mem_nhds (sub_one_lt _)))), ?_⟩
  have ct' : Tendsto (fun k : ℕ => (k:ℝ) * s.P) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const h.head.P_pos
  filter_upwards [ct' (eventually_ge_atTop (T + (z.t+1) - (w.t-1)))] with k hk
  change T + (z.t+1) - (w.t-1) ≤ (k:ℝ) * s.P at hk
  rintro x ⟨hx, hx' : x.t < z.t+1⟩ y ⟨hny, hy, hy' : w.t-1 < y.t⟩
  let q := y.shift (k * s.P)
  have hq : q ∈ O := by simpa using (h.shift y k).mpr hy
  have hh : T ≤ q.t - x.t := by
    have : q.t = y.t + k * s.P := by simp [q, Sky.t, Sky.shift]
    rw [this]
    linarith only [hk, hx', hy']
  obtain ⟨ho, -, hl⟩ := hT x hx q hq hh
  refine ⟨ho, fun hc => ?_⟩
  rw [(h.contact ho).mp hc] at hl
  have hlt : ε < dist (name s q) (s.sink q.t) := by simpa using hny k
  exact hlt.not_ge hl

theorem floor : Floor s O where
  pair := h.pair
  ordered_nhds := h.ordered_nhds
  free_nhds := h.free_nhds
  only_dir := h.only_dir
  free_shift _ _ k := h.free_shift k
  long := h.long
  spot_mem := h.spot_mem
  short := h.short

end Hall

theorem makeFloorAPI [HeaderFace] [Lor.PathCalc] [Sheet.ArenaAPI] [Sheet.BasinAPI]
    [Node.Theory] [BeamAPI] [Sheet.LabelAPI] : FloorAPI where
  floor hh hz := Hall.floor ⟨hz, hh⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.Control.makeFloorAPI

/-! ## Contact placement operations -/

/-- Admitted nodes in contact and chronological position. -/
structure Hits (s : Shell) (O : Set Sky) (a b : Node) : Prop where
  src : Admitted s O a
  dst : Admitted s O b
  earlier : Earlier s a.event b.event
  contact : Contact s a.ray b.ray

/-- Can wire to some admitted node at this event. -/
def Targets (s : Shell) (O : Set Sky) (a : Node) (x : V 4) : Prop :=
  ∃ b, Hits s O a b ∧ b.event = x

/-- Geometric resources in controller design (before any repetitions). -/
structure Dance (φ : Farm) (s : Shell) (O : Set Sky) : Prop
    extends ZoneOK φ s O, Floor s O where
  period : 0 < s.P
  periodic (k : ℤ) : Function.Periodic s.i (tx (k * s.P) 0)
  earlier_shift (k : ℤ) {x y : V 4} :
    Earlier s (x + tx (k * s.P) 0) (y + tx (k * s.P) 0) ↔ Earlier s x y
  contact_shift (k : ℤ) {z w : Sky} :
    Contact s (z.shift (k * s.P)) (w.shift (k * s.P)) ↔ Contact s z w
  vertical {x y : V 4} :
    rad (sp x) ≤ φ.rho → sp y = sp x → x 0 < y 0 → Earlier s x y
  one {x y : V 4} :
    rad (sp x) ≤ φ.rho → rad (sp y) ≤ φ.rho → 1 ≤ y 0 - x 0 → Earlier s x y
  exists_admitted {z : Sky} : z ∈ O → ∃ a, Admitted s O a ∧ a.ray = z
  forward {a b : Node} (hab : Hits s O a b) {U} (hU : U ∈ 𝓝 b) :
    ∀ᶠ p in 𝓝 (a, b.event), ∃ b' ∈ U, Hits s O p.1 b' ∧ b'.event = p.2
  backward {a b : Node} (hab : Hits s O a b) {U} (hU : U ∈ 𝓝 a) :
    ∀ᶠ p in 𝓝 (b, a.event), ∃ a' ∈ U, Hits s O a' p.1 ∧ a'.event = p.2
  elbow {a b : Node} (ha : Admitted s O a) (hb : Admitted s O b)
    (he : a.event = b.event) (hn : dir a.p ≠ dir b.p) :
    ∃ᶠ b' in 𝓝 b, Hits s O a b'
  uniq {a a' b b' : Node} (hab : Hits s O a b) (hab' : Hits s O a' b')
    (ha : a.event = a'.event) (hb : b.event = b'.event) :
    dir a.p = dir a'.p ↔ dir b.p = dir b'.p
  /-- Even for all sufficiently late copies, ordinary targets can be arranged. -/
  audience {a : Node} (ha : Admitted s O a)
    {F : Set (V 4)} (hF : F.Countable) (hm : F ⊆ Prod.fst '' O) :
    ∃ᶠ a' in 𝓝 a, Admitted s O a' ∧ ∀ x ∈ F,
      ∀ᶠ k : ℕ in atTop, Targets s O a' (x + tx (k * s.P) 0)

omit [SiteCore] in
lemma Hits.ordered {a b : Node} (h : Hits s O a b) : Ordered s O a.ray b.ray :=
  ⟨h.src.mem, h.dst.mem, h.earlier⟩

variable [HeaderFace] [Lor.PathCalc] [Sheet.ArenaAPI] [Sheet.BasinAPI]
  [Node.Theory] [BeamAPI] [Sheet.LabelAPI]

namespace Hall

variable (h : Hall φ r s O) {z w : Sky} {a b : Node}
include h

private lemma exists_admitted (hz : z ∈ O) : ∃ a, Admitted s O a ∧ a.ray = z := by
  obtain ⟨v, hv⟩ := Node.exists_valid s.i z.1 (h.nonzero hz)
  exact ⟨_, ⟨⟨hv, h.smooth hz⟩, hz⟩, rfl⟩

private lemma follow {d : ℝ} (hb : Admitted s O b) {U : Set Node} (hU : U ∈ 𝓝 b)
    {ι : Type*} {l : Filter ι} {Z : ι → Sky} {x : ι → V 4}
    (hx : Tendsto x l (𝓝 b.event))
    (hv : Tendsto (fun i => bend s d (Z i) (x i)) l (𝓝 (dir b.p))) :
    ∀ᶠ i in l, s.sheet.Pair s.fi Sector.R d (Z i).1 (x i) → (Z i).2 ≠ 0 →
      ∃ c ∈ U, Admitted s O c ∧ c.event = x i ∧ Link s d (Z i) c.ray := by
  let W : ι → Node := fun i => (x i, rad b.p • bend s d (Z i) (x i), b.2.2)
  have hw : Tendsto W l (𝓝 b) := hx.prodMk_nhds
    (((rad_smul_dir _) ▸ hv.const_smul (rad b.p)).prodMk_nhds tendsto_const_nhds)
  filter_upwards [hw hU, hw.eventually (h.admitted_nhds hb)] with i hi hi'
  intro hp hn
  refine ⟨W i, hi, hi', rfl, (h.link hp hn).mpr ?_⟩
  change bend _ _ _ (x i) = dir (rad b.p • _)
  rw [dir_smul (rad_pos_iff.mpr hb.good.p_ne), dir_eq (h.bend_unit hp)]

private lemma follow_cts {d : ℝ} (hb : Admitted s O b) {U : Set Node} (hU : U ∈ 𝓝 b)
    (hp : s.sheet.Pair s.fi Sector.R d z.1 b.event) (hn : z.2 ≠ 0)
    (hc : Link s d z b.ray)
    {ι : Type*} {l : Filter ι} {Z : ι → Sky} {x : ι → V 4}
    (hz : Tendsto Z l (𝓝 z)) (hx : Tendsto x l (𝓝 b.event)) :
    ∀ᶠ i in l, s.sheet.Pair s.fi Sector.R d (Z i).1 (x i) → (Z i).2 ≠ 0 →
      ∃ c ∈ U, Admitted s O c ∧ c.event = x i ∧ Link s d (Z i) c.ray := by
  apply h.follow hb hU hx
  have e : bend s d z b.event = dir b.p := (h.link hp hn).mp hc
  rw [← e]
  simpa only [Function.comp_def, Function.uncurry] using
    (h.bend_cts hp hn).tendsto.comp (hz.prodMk_nhds hx)

lemma forward (hab : Hits s O a b) {U} (hU : U ∈ 𝓝 b) :
    ∀ᶠ p in 𝓝 (a, b.event), ∃ b' ∈ U, Hits s O p.1 b' ∧ b'.event = p.2 := by
  have cz : Tendsto (fun p => p.1.ray) (𝓝 (a, b.event)) (𝓝 a.ray) :=
    ray_cts.continuousAt.tendsto.comp continuousAt_fst
  filter_upwards [continuousAt_fst.eventually (h.admitted_nhds hab.src),
    (cz.prodMk_nhds (continuousAt_snd.prodMk tendsto_const_nhds)).eventually
      (h.ordered_nhds hab.ordered),
    h.follow_cts hab.dst hU (h.pair hab.ordered) hab.src.good.p_ne
      hab.contact cz continuousAt_snd] with p ha ho hf
  obtain ⟨c, u, hc, e, r⟩ := hf (h.pair ho) ha.good.p_ne
  exact ⟨c, u, ⟨ha, hc, e.symm ▸ ho.earlier, r⟩, e⟩

lemma backward (hab : Hits s O a b) {U} (hU : U ∈ 𝓝 a) :
    ∀ᶠ p in 𝓝 (b, a.event), ∃ a' ∈ U, Hits s O a' p.1 ∧ a'.event = p.2 := by
  have cz : Tendsto (fun p => p.1.ray) (𝓝 (b, a.event)) (𝓝 b.ray) :=
    ray_cts.continuousAt.tendsto.comp continuousAt_fst
  filter_upwards [continuousAt_fst.eventually (h.admitted_nhds hab.dst),
    ((continuousAt_snd.prodMk tendsto_const_nhds).tendsto.prodMk_nhds cz).eventually
      (h.ordered_nhds hab.ordered),
    h.follow_cts hab.src hU (h.pair hab.ordered).symm hab.dst.good.p_ne
      (link_flip.mpr hab.contact) cz continuousAt_snd] with p hb ho hf
  obtain ⟨c, u, hc, e, r⟩ := hf (h.pair ho).symm hb.good.p_ne
  exact ⟨c, u, ⟨hc, hb, e.symm ▸ ho.earlier, link_flip.mp r⟩, e⟩

private lemma uniq_aux {d : ℝ} {y : V 4} {p : V 3}
    (hp : s.sheet.Pair s.fi Sector.R d z.1 y) (hn : z.2 ≠ 0)
    (hc : Link s d z (y, p)) :
    (partner s.fi Sector.R d z.1 y (dir z.2)).2 = dir p := by
  rw [← angle_eq_dir hn]
  exact (h.link hp hn).mp hc

lemma uniq {a' b' : Node} (hab : Hits s O a b) (hab' : Hits s O a' b')
    (ha : a.event = a'.event) (hb : b.event = b'.event) :
    dir a.p = dir a'.p ↔ dir b.p = dir b'.p := by
  constructor
  · intro e
    rw [← h.uniq_aux (h.pair hab.ordered) hab.src.good.p_ne hab.contact,
      ← h.uniq_aux (h.pair hab'.ordered) hab'.src.good.p_ne hab'.contact]
    simp only [Node.ray, ha, hb, e]
  · intro e
    rw [← h.uniq_aux (h.pair hab.ordered).symm hab.dst.good.p_ne (link_flip.mpr hab.contact),
      ← h.uniq_aux (h.pair hab'.ordered).symm hab'.dst.good.p_ne (link_flip.mpr hab'.contact)]
    simp only [Node.ray, ha, hb, e]

lemma elbow (ha : Admitted s O a) (hb : Admitted s O b)
    (he : a.event = b.event) (hn : dir a.p ≠ dir b.p) :
    ∃ᶠ b' in 𝓝 b, Hits s O a b' := by
  let x := a.event
  let v := Bichar.tang (s.fi x) (dir a.p) + Bichar.tang (s.fi x) (dir b.p)
  obtain ⟨hv, hp, hpartner⟩ := h.head.arena_f.elbow (h.rail ha.mem)
    (rad_dir ha.good.p_ne) (rad_dir hb.good.p_ne) hn
  have ht : Tendsto (fun t => x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have h0 : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := x)).add (h0.smul_const v)
  rw [frequently_iff]
  intro U hU
  have ht' : Tendsto (fun t => x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 b.event) := by
    rw [← he]
    exact ht
  have hv' : Tendsto (fun t => bend s 1 a.ray (x + t • v)) (𝓝[>] (0 : ℝ)) (𝓝 (dir b.p)) := by
    simpa only [bend, angle_eq_dir (h.nonzero ha.mem)] using! hpartner.snd_nhds
  apply (eventually_const (f := 𝓝[>] (0:ℝ))).mp
  filter_upwards [hp, self_mem_nhdsWithin,
    (tendsto_const_nhds.prodMk_nhds (ht.prodMk_nhds tendsto_const_nhds)).eventually
      (h.passes_self (h.tube ha.mem).le hv),
    h.follow hb hU ht' hv'] with t q ht0 passes step
  obtain ⟨c, u, hc, e, r⟩ := step q (h.nonzero ha.mem)
  refine ⟨c, u, ha, hc, ?_, r⟩
  rw [e]
  exact h.earlier_of ht0 (add_sub_cancel_left x _) passes

private lemma target_residual (x : V 4) :
    ∀ᶠ a in residual Node,
      (∃ᶠ b in 𝓝 a, Targets s O b x) → Targets s O a x := by
  let U := {a | Targets s O a x}
  have ho : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro a ⟨b, hab, rfl⟩
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
      (h.forward hab univ_mem)] with _ ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  have hd : Dense (U ∪ (closure U)ᶜ) := by
    intro a
    rw [closure_union]
    exact (em (a ∈ closure U)).imp_right (fun hv => subset_closure hv)
  filter_upwards [residual_of_dense_open (ho.union isClosed_closure.isOpen_compl) hd]
    with a ha hf
  exact Or.resolve_right ha (not_not.mpr (mem_closure_iff_frequently.mpr hf))

private lemma frequently_targets (ha : Admitted s O a) (hw : w ∈ O)
    (ho : Ordered s O a.ray w)
    (hs : Sight φ s w.1 (bend s 1 a.ray w.1)) :
    ∃ᶠ a' in 𝓝 a, Targets s O a' w.1 := by
  let hp := h.pair ho
  let q := bend s 1 a.ray w.1
  have hc : Link s (-1) (w.1, q) a.ray :=
    link_flip.mpr ((h.link (w := (w.1, q)) hp ha.good.p_ne).mpr (dir_eq (h.bend_unit hp)).symm)
  rw [frequently_iff]
  intro U hU
  have go := h.follow_cts (z := (w.1, q)) ha hU hp.symm hs.ne hc
    (tendsto_const_nhds.prodMk_nhds tendsto_id) tendsto_const_nhds
  obtain ⟨p, hp', hg⟩ := ((h.head.beams.frequently_beam hs).and_eventually go).exists
  obtain ⟨c, u, hc, e, r⟩ := hg hp.symm hp'.sight.ne
  obtain ⟨b, hb, eb⟩ := h.exists_admitted (h.of_beam hw hp')
  have eb₁ : b.event = w.1 := congrArg Prod.fst eb
  exact ⟨c, u, b, ⟨hc, hb, by rw [e, eb₁]; exact ho.earlier,
    by rw [eb]; exact link_flip.mp r⟩, eb₁⟩

lemma audience (ha : Admitted s O a)
    {F : Set (V 4)} (hF : F.Countable) (hm : F ⊆ Prod.fst '' O) :
    ∃ᶠ a' in 𝓝 a, Admitted s O a' ∧ ∀ x ∈ F,
      ∀ᶠ k : ℕ in atTop, Targets s O a' (x + tx (k * s.P) 0) := by
  have hd := dense_of_mem_residual <| (eventually_countable_ball hF).mpr fun x _ =>
    eventually_countable_forall.mpr fun k : ℕ => h.target_residual (x + tx (k * s.P) 0)
  refine ((mem_closure_iff_frequently.mp (hd a)).and_eventually (h.admitted_nhds ha)).mono ?_
  rintro b ⟨hr, hb⟩
  refine ⟨hb, fun x hx => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hm hx
  obtain ⟨_, hU, T, hT⟩ := h.late hb.mem one_pos
  have ct : Tendsto (fun k : ℕ => (k:ℝ) * s.P) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const h.head.P_pos
  filter_upwards [ct.eventually (eventually_ge_atTop (T + b.ray.1 0 - w.1 0))] with k hk
  have hm' : Sky.shift (k * s.P) w ∈ O := by simpa using (h.shift w k).mpr hw
  have ht : T ≤ (Sky.shift (k * s.P) w).t - b.ray.1 0 := by
    simp only [Sky.t, Sky.shift, Pi.add_apply, tx_zero] at hk ⊢
    linarith only [hk]
  obtain ⟨ho, hs, -⟩ := hT _ (mem_of_mem_nhds hU) _ hm' ht
  exact hr _ hx k (h.frequently_targets hb hm' ho hs)

theorem dance : Dance φ s O where
  toZoneOK := h.toZoneOK
  toFloor := h.floor
  period := h.head.P_pos
  periodic := h.periodic_i
  earlier_shift k := h.earlier_shift k
  contact_shift k := h.contact_shift k
  vertical := h.vertical
  one := h.one
  exists_admitted := h.exists_admitted
  forward := h.forward
  backward := h.backward
  elbow := h.elbow
  uniq := h.uniq
  audience := h.audience

/-! ### Clearance in I -/

private lemma incidence {d : ℝ} {y : V 4} (hz : z ∈ O) (hy : ReachI s z.1 z.2 y)
    (hd : 0 ≤ d * (y 0 - z.1 0)) : Incidence s.fi Sector.R d z.1 (dir z.2) y :=
  RayOn.incidence_iff.mpr
    ⟨rad_dir (h.nonzero hz), hd, rayOn_dir.mpr
      ((h.head.beams.visionI (h.beam hz).sight).fake.mp hy)⟩

lemma apart (hf : Free s O z w) {y : V 4}
    (hy : ReachI s z.1 z.2 y) (hy' : ReachI s w.1 w.2 y) : False := by
  have hx := hf.earlier
  rcases le_total (w.1 0) (y 0) with hu|hu
  · apply h.head.arena_f.not_chord (h.rail hf.src) (h.rail hf.dst) (.inl rfl)
      (h.incidence hf.src hy ?_) (h.incidence hf.dst hy' ?_) hx.time
    · simpa using hx.lt.le.trans hu
    · simpa using hu
  rcases le_total (z.1 0) (y 0) with hv|hv
  · exact hf.not_contact ⟨y, h.incidence hf.src hy (by simpa using hv),
      h.incidence hf.dst hy' (by simpa using hu)⟩
  · exact h.head.arena_f.not_chord (h.rail hf.src) (h.rail hf.dst) (.inr rfl)
      (h.incidence hf.src hy (by simpa using hv)) (h.incidence hf.dst hy' (by simpa using hu))
      hx.time

lemma clear (N : ℕ)
    (hf : ∀ k : ℕ, 0 < k → Free s O z (z.shift (k * (N * s.P)))) :
    ClearI (s.rep N) z.1 z.2 := by
  have bad (k : ℤ) (hk : 0 < k) {y : V 4} (hy : ReachI s z.1 z.2 y)
      (hy' : ReachI s z.1 z.2 (y + tx (k * (N * s.P)) 0)) : False := by
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    simp only [Int.cast_natCast] at hy'
    apply h.apart (hf k (by omega)) hy'
    simpa only [Sky.shift, Int.cast_mul, Int.cast_natCast, mul_assoc] using
      (h.head.beams.reachI_shift (k * N)).mpr hy
  intro k y hy hy'
  rw [reachI_rep] at hy
  rw [reachI_rep, Shell.rep_P] at hy'
  rcases lt_trichotomy 0 k with hk|hk|hk
  · exact (bad k hk hy hy').elim
  · exact hk.symm
  · exfalso
    apply bad _ (neg_pos.mpr hk) hy'
    rw [add_assoc, ← tx_add, Int.cast_neg, neg_mul, add_neg_cancel, add_zero,
      tx_zero_zero, add_zero]
    exact hy

end Hall

end Setup

/-! ## Managing clearances through the echoes -/

/-- Node between the period boundaries after `N` repetitions, with
a little margin. Thus even the shortest across-period pairs are in
chronological position by the wide cone property. -/
structure Ready (s : Shell) (O : Set Sky) (N : ℕ) (a : Node) : Prop
    extends Admitted s O a where
  window : a.time ∈ Ioo 1 (N * s.P - 1)

def Later (s : Shell) (O : Set Sky) (N : ℕ) (z w : Sky) : Prop :=
  ∀ k : ℕ, 0 < k → Free s O z (w.shift (k * (N * s.P)))

def Quiet (s : Shell) (O : Set Sky) (z w : Sky) : Prop :=
  Free s O z w ∨ Free s O w z

structure Apart (s : Shell) (O : Set Sky) (N : ℕ) (z w : Sky) : Prop where
  here : Quiet s O z w
  next : Later s O N z w
  prev : Later s O N w z

/-- A group of distinct ready nodes, with all pairs (including
all echoes) clear. Use with finite index type. -/
structure GroupReady (s : Shell) (O : Set Sky) (N : ℕ) {ι : Type} (a : ι → Node) : Prop where
  ready (i : ι) : Ready s O N (a i)
  later (i j : ι) : Later s O N (a i).ray (a j).ray
  quiet {i j : ι} : i ≠ j → Quiet s O (a i).ray (a j).ray

variable {z w : Sky} {N : ℕ}

lemma Quiet.symm (h : Quiet s O z w) : Quiet s O w z := Or.symm h

lemma Quiet.ne (h : Quiet s O z w) : z.t ≠ w.t :=
  h.elim (fun hv => hv.earlier.lt.ne) (fun hv => hv.earlier.lt.ne')

lemma Quiet.free (h : Quiet s O z w) (hlt : z.t < w.t) : Free s O z w :=
  h.resolve_right fun hv => hlt.not_gt hv.earlier.lt

lemma Apart.symm (h : Apart s O N z w) : Apart s O N w z := ⟨h.here.symm, h.prev, h.next⟩

lemma sky_shift_add (A B : ℝ) (z : Sky) :
    z.shift (A+B) = (z.shift A).shift B := by
  simp [Sky.shift, add_assoc, ← tx_add]

lemma sky_shift_zero (z : Sky) : z.shift 0 = z := by
  simp [Sky.shift]

lemma cts_shift (T : ℝ) : Continuous (Sky.shift T) :=
  (continuous_fst.add continuous_const).prodMk continuous_snd

lemma t_shift (z : Sky) (T : ℝ) : (z.shift T).t = z.t + T := by
  simp [Sky.shift, Sky.t]

lemma event_cts : Continuous Node.event := continuous_fst

lemma time_cts : Continuous Node.time := (continuous_apply 0).comp event_cts

lemma shift_add (A B : ℝ) (a : Node) : a.shift (A+B) = (a.shift A).shift B := by
  simp [Node.shift, Node.event, add_assoc, ← tx_add]

lemma ray_shift (a : Node) (T : ℝ) :
    (a.shift T).ray = Sky.shift T a.ray := rfl

lemma time_shift (a : Node) (T : ℝ) : (a.shift T).time = a.time + T :=
  t_shift a.ray T

namespace Dance

variable (h : Dance φ s O)
include h

lemma quiet_nhds (hq : Quiet s O z w) :
    ∀ᶠ p in 𝓝 (z, w), Quiet s O p.1 p.2 := by
  rcases hq with hq|hq
  · exact (h.free_nhds hq).mono fun _ => Or.inl
  · exact (continuous_swap.continuousAt.eventually (h.free_nhds hq)).mono fun _ => Or.inr

lemma later_nhds (hl : Later s O N z w) :
    ∀ᶠ p in 𝓝 (z, w), Later s O N p.1 p.2 := by
  rcases eq_or_ne N 0 with rfl|hN
  · have hf : Free s O z w := by simpa [sky_shift_zero] using hl 1 one_pos
    exact (h.free_nhds hf).mono fun p hp k _ => by simpa [sky_shift_zero] using hp
  have hw : w ∈ O := (h.shift w N).mp (by simpa using (hl 1 one_pos).dst)
  obtain ⟨U, hU, V, hV, hf⟩ := h.long (hl 1 one_pos).src hw
  obtain ⟨K, hK⟩ := eventually_atTop.mp hf
  have first (k : ℕ) (hk : k ∈ Ioo 0 K) :
      ∀ᶠ p in 𝓝 (z, w), Free s O p.1 (p.2.shift (k * (N * s.P))) :=
    (continuousAt_fst.prodMk ((cts_shift _).continuousAt.comp continuousAt_snd)).eventually
      (h.free_nhds (hl k hk.1))
  filter_upwards [prod_mem_nhds hU hV, (eventually_all_finite (finite_Ioo 0 K)).mpr first]
    with p hp hu k hk
  rcases lt_or_ge k K with hl|hg
  · exact hu k ⟨hk, hl⟩
  · simpa only [Nat.cast_mul, mul_assoc] using
      hK (k*N) (hg.trans (Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hN))) _ hp.1 _ hp.2

lemma apart_nhds (ha : Apart s O N z w) :
    ∀ᶠ p in 𝓝 (z, w), Apart s O N p.1 p.2 := by
  filter_upwards [h.quiet_nhds ha.here, h.later_nhds ha.next,
    continuous_swap.continuousAt.eventually (h.later_nhds ha.prev)] with p h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

lemma echoOrder {a b : Node} (ha : Ready s O N a) (hb : Ready s O N b) (k : ℕ) (hk : 0 < k) :
    Ordered s O a.ray (Sky.shift (k * (N * s.P)) b.ray) := by
  have hw : Sky.shift (k * (N * s.P)) b.ray ∈ O := by
    simpa [mul_assoc] using (h.shift b.ray (k * N)).mpr hb.mem
  refine ⟨ha.mem, hw, h.one (h.tube ha.mem).le (h.tube hw).le ?_⟩
  change 1 ≤ (Sky.shift _ b.ray).t - a.time
  rw [t_shift]
  have hmul : (N:ℝ) * s.P ≤ k * (N * s.P) :=
    le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) h.period.le) (by exact_mod_cast hk)
  change 1 ≤ b.time + _ - a.time
  linarith only [ha.window.2, hb.window.1, hmul]

variable [Node.Theory] {a b : Node}

lemma ready_nhds (ha : Ready s O N a) :
    ∀ᶠ b in 𝓝 a, Ready s O N b := by
  filter_upwards [h.admitted_nhds ha.toAdmitted, time_cts.continuousAt
    (isOpen_Ioo.mem_nhds ha.window)] with b hb hv
  exact ⟨hb, hv⟩

lemma admitted_shift (ha : Admitted s O a) (k : ℤ) :
    Admitted s O (a.shift (k * s.P)) :=
  ⟨(Node.Theory.echo (h.periodic k) _).good.mpr ha.good, (h.shift _ k).mpr ha.mem⟩

lemma hits_shift (hab : Hits s O a b) (k : ℤ) :
    Hits s O (a.shift (k * s.P)) (b.shift (k * s.P)) :=
  ⟨h.admitted_shift hab.src _, h.admitted_shift hab.dst _,
    (h.earlier_shift k).mpr hab.earlier, (h.contact_shift k).mpr hab.contact⟩

lemma targets_shift {x : V 4} (hx : Targets s O a x) (k : ℤ) :
    Targets s O (a.shift (k * s.P)) (x + tx (k * s.P) 0) := by
  obtain ⟨b, hb, rfl⟩ := hx
  exact ⟨_, h.hits_shift hb k, rfl⟩

lemma group_nhds {ι : Type} [Finite ι] {a : ι → Node}
    (hg : GroupReady s O N a) :
    ∀ᶠ c in 𝓝 a, GroupReady s O N c := by
  have ct (i j) : ContinuousAt (fun c => ((c i).ray, (c j).ray)) a :=
    ((ray_cts.comp (continuous_apply i)).prodMk (ray_cts.comp (continuous_apply j))).continuousAt
  filter_upwards [eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
      (h.ready_nhds (hg.ready i)),
    eventually_all.mpr fun i => eventually_all.mpr fun j => (ct i j).eventually
      (h.later_nhds (hg.later i j)),
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun e =>
      (ct i j).eventually (h.quiet_nhds (hg.quiet e))] with c h₁ h₂ h₃
  exact ⟨h₁, h₂, fun e => h₃ _ _ e⟩

/-- The node spot at zero has the node's ray, up to positive change
of frequency. -/
lemma free_origin (ha : Admitted s O a) (hb : Admitted s O b) {T : ℝ}
    (hf : Free s O a.ray (Sky.shift T b.ray)) :
    Free s O (a.spot s.i 0) (Sky.shift T (b.spot s.i 0)) := by
  obtain ⟨c, hc, h₁⟩ := ha.good.spot_zero
  obtain ⟨d, hd, h₂⟩ := hb.good.spot_zero
  rw [h₁, h₂]
  exact h.only_dir (dir_smul hc _).symm (dir_smul hd _).symm hf

lemma later_origin (ha : Admitted s O a) (hb : Admitted s O b)
    (hl : Later s O N a.ray b.ray) :
    Later s O N (a.spot s.i 0) (b.spot s.i 0) :=
  fun k hk => h.free_origin ha hb (hl k hk)

lemma free_at (ha : Admitted s O a) (hb : Admitted s O b)
    (hf : Free s O a.ray b.ray) :
    Free s O (a.spot s.i 0) (b.spot s.i 0) := by
  rw [← sky_shift_zero (b.spot ..)]
  exact h.free_origin ha hb (by simpa [sky_shift_zero] using hf)

lemma quiet_origin (ha : Admitted s O a) (hb : Admitted s O b)
    (hq : Quiet s O a.ray b.ray) :
    Quiet s O (a.spot s.i 0) (b.spot s.i 0) :=
  Or.imp (h.free_at ha hb) (h.free_at hb ha) hq

/-- For a ready group, positivity of delay selects a free pair
uniformly also with labels. -/
lemma patch {ι : Type} {a : ι → Node} (hg : GroupReady s O N a) (i j : ι) :
    ∀ᶠ p : Desk × Desk in 𝓝 (0, 0),
      ∀ k : ℕ,
        let z : Sky := (a i).spot s.i p.1
        let w : Sky := (a j).spot s.i p.2
        z.t < w.t + k * (N * s.P) → Free s O z (w.shift (k * (N * s.P))) := by
  have ha (i) := (hg.ready i).toAdmitted
  have c (i) := ((ha i).good.origin.cd_spot (w := 0) (by simp)).continuousAt
  have ci : ContinuousAt (fun p : Desk × Desk => (a i, p.1)) (0, 0) :=
    continuousAt_const.prodMk continuousAt_fst
  have cj : ContinuousAt (fun p : Desk × Desk => (a j, p.2)) (0, 0) :=
    continuousAt_const.prodMk continuousAt_snd
  have d := ((c i).comp_of_eq ci rfl).prodMk ((c j).comp_of_eq cj rfl)
  simp only [Function.comp_def] at d
  have pair : ∀ᶠ p : Desk × Desk in 𝓝 (0, 0),
      let z : Sky := (a i).spot s.i p.1
      let w : Sky := (a j).spot s.i p.2
      z.t < w.t → Free s O z w := by
    by_cases e : i = j
    · subst j
      have sh := h.short (ha i)
      filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually sh,
        (tendsto_const_nhds.prodMk_nhds continuous_swap.continuousAt).eventually sh]
        with p hp hp'
      intro z w hlt
      rcases lt_trichotomy p.1.1 p.2.1 with h|h|h
      · exact hp h
      · exact (hlt.ne (congrArg ((a i).stamp s.i) h)).elim
      · exact (hlt.not_gt (hp' h).earlier.lt).elim
    · exact (d.eventually (h.quiet_nhds
        (h.quiet_origin (ha i) (ha j) (hg.quiet e)))).mono fun _ hp => hp.free
  filter_upwards [pair, d.eventually (h.later_nhds
    (h.later_origin (ha i) (ha j) (hg.later i j)))] with p hp hl k
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simpa only [Nat.cast_zero, zero_mul, add_zero, sky_shift_zero] using hp
  · exact fun _ => hl k hk

lemma later_shift (hl : Later s O N z w) (k : ℤ) :
    Later s O N (z.shift (k * s.P)) (w.shift (k * s.P)) := by
  intro j hj
  rw [← sky_shift_add, add_comm _ ((j:ℝ) * _), sky_shift_add]
  exact (h.free_shift _ _ k).mpr (hl j hj)

lemma quiet_shift (hq : Quiet s O z w) (k : ℤ) :
    Quiet s O (z.shift (k * s.P)) (w.shift (k * s.P)) :=
  Or.imp (h.free_shift _ _ k).mpr (h.free_shift _ _ k).mpr hq

private lemma echoPairNat {ι : Type} {a : ι → Node} (hg : GroupReady s O N a)
    (i j : ι) {k l : ℤ} (hk : k ≤ l)
    (hlt : (Sky.shift (k * (N * s.P)) (a i).ray).t ≠ (Sky.shift (l * (N * s.P)) (a j).ray).t) :
    Quiet s O (Sky.shift (k * (N * s.P)) (a i).ray)
      (Sky.shift (l * (N * s.P)) (a j).ray) := by
  rcases eq_or_lt_of_le hk with rfl | hk
  · simpa only [Int.cast_mul, Int.cast_natCast, mul_assoc] using
      h.quiet_shift (hg.quiet (show i ≠ j by rintro rfl; exact hlt rfl)) (k * N)
  · obtain ⟨m, he⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hk.le)
    have e : (l:ℝ) = (m:ℝ) + k := by exact_mod_cast sub_eq_iff_eq_add.mp he
    rw [e, add_mul, sky_shift_add]
    simpa [mul_assoc] using h.quiet_shift (.inl (hg.later i j m (by omega))) (k*N)

/-- All chronological pairs of occurrences are free. -/
lemma echoPair {ι : Type} {a : ι → Node} (hg : GroupReady s O N a)
    (i j : ι) (k l : ℤ)
    (hlt : (Sky.shift (k * (N * s.P)) (a i).ray).t < (Sky.shift (l * (N * s.P)) (a j).ray).t) :
    Free s O (Sky.shift (k * (N * s.P)) (a i).ray)
      (Sky.shift (l * (N * s.P)) (a j).ray) := by
  rcases le_total k l with hk|hk
  · exact (h.echoPairNat hg i j hk hlt.ne).free hlt
  · exact (h.echoPairNat hg j i hk hlt.ne').symm.free hlt

lemma eventually_later (hz : z ∈ O) (hw : w ∈ O) :
    ∀ᶠ N : ℕ in atTop, Later s O N z w := by
  obtain ⟨_, hU, _, hV, hf⟩ := h.long hz hw
  obtain ⟨K, hK⟩ := eventually_atTop.mp hf
  filter_upwards [eventually_ge_atTop K] with N hN k hk
  simpa [mul_assoc] using hK (k * N) (hN.trans (Nat.le_mul_of_pos_left N hk))
    z (mem_of_mem_nhds hU) w (mem_of_mem_nhds hV)

end Dance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control
