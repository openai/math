module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Welcome
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.KitChart
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.KitSeam
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.KitSouth
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.CutBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Towards a single smooth Scri chart
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter SmoothBranching.Glue SmoothBranching.NP Pulse.Old
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-!
## Which side of the cut contains a point of the mark

Pull back the slab membership test to each line varying the AP time
and staying on Scri with fixed AP angle. Calibration makes the cut
test exact near the joining time; membership is locally constant at
all other times.
-/

section

variable {k : ℕ∞ω}

public lemma scri_lo {c : Cut} (hc : c.Regular k) {q}
    (hw : W q = 0) (ht : q 0 = c.v) : q ∈ c.lo := by
  have hlt : W q < 2 := by rw [hw]; norm_num
  obtain ⟨h₀, h₁, -⟩ := hc.bounds (rad_N hlt)
  exact ⟨⟨ht, hlt, hw.ge, hw.le.trans (h₀.trans h₁).le⟩, hw.le.trans h₀.le⟩

namespace Crossmark

lemma globally {v : ℝ} (P : ℝ → Prop)
    (hv : ∀ᶠ t in 𝓝 v, P t ↔ t ≤ v)
    (away : ∀ t, t ≠ v → ∀ᶠ s in 𝓝 t, P s ↔ P t) (t) : P t ↔ t ≤ v := by
  let S := {t | P t ↔ t ≤ v}
  have hm : v ∈ S := hv.self_of_nhds
  have loc x : ∀ᶠ s in 𝓝 x, s ∈ S ↔ x ∈ S := by
    rcases lt_trichotomy x v with h | rfl | h
    · filter_upwards [away x h.ne, gt_mem_nhds h] with s he hs
      exact iff_congr he (iff_of_true hs.le h.le)
    · exact hv.mono fun _ hs => iff_of_true hs hm
    · filter_upwards [away x h.ne', lt_mem_nhds h] with s he hs
      exact iff_congr he (iff_of_false hs.not_ge h.not_ge)
  have cl : IsClopen S :=
    And.symm ⟨isOpen_iff_mem_nhds.mpr fun _ hx => (loc _).mono fun _ e => e.mpr hx,
      isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun _ hx => (loc _).mono fun _ e => e.not.mpr hx)⟩
  change t ∈ S
  rw [cl.eq_univ ⟨_, hm⟩]
  trivial

variable {b : Slab} {r : Rig} {z m : V 4 → V 4}

public lemma time_on_cut (hm : Crossmark b z m) (he : b.Early k r)
    {p} (hp : p ∈ cyl) (hz : z p ∈ b.past.K) (hf : b.past.f (z p) = 0) :
    m p 0 = b.v := by
  obtain ⟨q, hq, eq⟩ := he.cut.surjOn (show z p ∈ {q ∈ b.past.K | b.past.f q = 0} from ⟨hz, hf⟩)
  have hw : W q = 0 :=
    (he.scri_cut hq).self_of_nhds.2.mp (eq.symm ▸ (hm.parametrizes.bij.mapsTo hp).1)
  obtain ⟨p', hp', rfl⟩ := hm.bij.surjOn (show q ∈ {q | W q = 0} from hw)
  have t := hq.1.1
  have e := (hm.seam p' hp' t).eq_of_nhdsWithin hp'
  rw [← hm.parametrizes.bij.injOn hp' hp (e.trans eq)]
  exact t

lemma path (hr : r.Good) (he : b.Early k r) (hc : b.toCut.Regular k) (hm : Crossmark b z m)
    (p : ℝ → V 4) (cp : Continuous p) (hp : ∀ t, p t ∈ cyl) (ht : ∀ t, m (p t) 0 = t)
    (t : ℝ) : z (p t) ∈ b.past.K ↔ t ≤ b.v := by
  have cz t : ContinuousAt (z ∘ p) t :=
    (hm.parametrizes.cd _ (hp t)).continuousAt.comp cp.continuousAt
  have loc t (hz : z (p t) ∈ b.past.K) :
      ∀ᶠ s in 𝓝 t, z (p s) ∈ b.past.K ↔ b.past.f (z (p s)) ≤ 0 := by
    filter_upwards [(cz t).eventually (he.local_iff hz)] with s hs
    have hs' := (hm.parametrizes.bij.mapsTo (hp s)).1
    exact hs.trans ((and_iff_right (hr.lower hs')).trans (and_iff_right (hr.F_pos _ hs').le))
  apply globally (fun t => z (p t) ∈ b.past.K) _ _ t
  · let v := b.v
    have hlo := scri_lo hc (hm.bij.mapsTo (hp v)) (ht v)
    have seam := hm.seam _ (hp v) (ht v)
    have hz : z (p v) ∈ b.past.K := by
      rw [seam.eq_of_nhdsWithin (hp v)]
      exact (he.cut.mapsTo hlo).1
    have cm : ContinuousAt (m ∘ p) v := (hm.cd _ (hp v)).continuousAt.comp cp.continuousAt
    have cv : Tendsto p (𝓝 v) (𝓝[cyl] (p v)) :=
      tendsto_nhdsWithin_iff.mpr ⟨cp.continuousAt, Eventually.of_forall hp⟩
    filter_upwards [loc v hz, cv.eventually seam, cm.eventually (he.calibration hlo)]
      with s hs hs' e
    refine hs.trans ?_
    simp only [Function.comp_apply] at e hs'
    rw [hs', e, ht, sub_nonpos]
  · intro s hs
    by_cases hz : z (p s) ∈ b.past.K
    · have hneg := lt_of_le_of_ne (he.label hz).1
        (fun e => hs ((ht s).symm.trans (hm.time_on_cut he (hp s) hz e)))
      filter_upwards [loc s hz, (cz s).eventually ((he.label hz).2.1 hneg)] with u hu hn
      exact iff_of_true (hu.mpr hn.le) hz
    · exact ((cz s).eventually (he.compact.isClosed.isOpen_compl.mem_nhds hz)).mono
        fun _ hu => iff_of_false hu hz

public theorem provide : API where
  past_iff {k b r z m} hr he hc hm {p} hp := by
    obtain ⟨i, hi, ci⟩ := hm.smooth_inv
    let q t := tx t (sp (m p))
    have hw t : W (q t) = 0 := by
      rw [W, sp_tx]
      exact hm.bij.mapsTo hp
    have inv t : i (q t) ∈ cyl ∧ m (i (q t)) = q t := by
      obtain ⟨x, hx, e⟩ := hm.bij.surjOn (show q t ∈ {q | W q = 0} from hw t)
      rw [← e, hi hx]
      exact ⟨hx, rfl⟩
    have cq : Continuous q := continuous_id.tx continuous_const
    have cp : Continuous (i ∘ q) := continuous_iff_continuousAt.mpr fun t =>
      (ci _ (hw t)).continuousAt.comp cq.continuousAt
    have t' t : m (i (q t)) 0 = t := by rw [(inv t).2]; rfl
    have e : (i ∘ q) (m p 0) = p := by
      unfold Function.comp q; rw [tx_sp, hi hp]
    have iff := path hr he hc hm _ cp (fun t => (inv t).1) t' (m p 0)
    rwa [e] at iff

end Crossmark

end

/-!
## Geometry of the past marks
-/

@[expose] public section

structure Host where
  a : Hearth
  X : Tab
  s : Seat X
  K : Set X.N
  ap : OpenPartialHomeomorph (V 4) X.N
  G : V 4 → Mat 4 4
  f : News
  σ : News
  z : V 4 → V 4
  m : V 4 → V 4
  i : V 4 → V 4
  ha : a.Valid
  ok : X.Ok 0 40 univ
  reg : X.h.Regular 1 univ
  hs : s.OK a
  meet : s.Meets a K ap
  closed : IsClosed K
  door : a.Door X K ap G
  mark : Crossmark a.b z m
  left : LeftInvOn i m cyl
  cd : ∀ q, W q = 0 → ContDiffAt ℝ ∞ i q
  prim : News.Primitive σ f
  early : ∀ p ∈ cyl, m p 0 ≤ a.b.v → News.Insignia a.f.g a.oldΩ z σ p
  late : ∀ p ∈ cyl, a.b.v ≤ m p 0 → News.Insignia G (fun q => W q / a.R) m σ p

namespace Host
variable (h : Host) {p x q : V 4}

def face := h.z ∘ h.i

lemma inverse (hw : W q = 0) : h.i q ∈ cyl ∧ h.m (h.i q) = q := by
  obtain ⟨p, hp, rfl⟩ := h.mark.bij.surjOn (show q ∈ {q | W q = 0} from hw)
  rw [h.left hp]; exact ⟨hp, rfl⟩

lemma face_scri (hw : W q = 0) : h.face q ∈ scri ∧ h.face q ≠ 0 :=
  h.mark.parametrizes.bij.mapsTo (h.inverse hw).1

lemma face_cd (hw : W q = 0) : ContDiffAt ℝ ∞ h.face q :=
  (h.mark.parametrizes.cd _ (h.inverse hw).1).comp q (h.cd _ hw)

lemma face_m (hp : p ∈ cyl) : h.face (h.m p) = h.z p := congrArg h.z (h.left hp)

lemma face_inj : InjOn h.face {q | W q = 0} := by
  intro x hx y hy e
  obtain ⟨a, m⟩ := h.inverse hx
  obtain ⟨b, n⟩ := h.inverse hy
  rw [← m, ← n, h.mark.parametrizes.bij.injOn a b e]

def seam := {q | W q = 0 ∧ q 0 = h.a.b.v}

lemma seam_lo (hq : q ∈ h.seam) : q ∈ h.a.b.lo :=
  scri_lo h.ha.shape.cut hq.1 hq.2

lemma seam_ap (hq : q ∈ h.seam) : q ∈ h.a.apFace := ⟨hq.1, hq.2.ge⟩

lemma closed_seam : IsClosed h.seam :=
  (isClosed_eq continuous_W continuous_const).inter (isClosed_eq (continuous_apply _) continuous_const)

lemma germ (hq : q ∈ h.seam) :
    ∀ᶠ r in 𝓝 q, W r = 0 → h.a.b.past.χ r = h.face r := by
  obtain ⟨hp, e⟩ := h.inverse hq.1
  have g := h.mark.seam _ hp (by rw [e]; exact hq.2)
  filter_upwards [(h.cd q hq.1).continuousAt.eventually
    (eventually_nhdsWithin_iff.mp g)] with r eq hw
  exact (congrArg _ (h.inverse hw).2).symm.trans (eq (h.inverse hw).1).symm

def A := h.a.b.past.K ∩ scri
def B := h.face '' h.a.apFace

lemma zero_A : (0 : V 4) ∈ h.A :=
  ⟨h.ha.shape.past.vertex.1, by simp, by norm_num [topTime]⟩

lemma zero_B : (0 : V 4) ∉ h.B :=
  fun ⟨_, hq, e⟩ => (h.face_scri hq.1).2 e

lemma compact_A : IsCompact h.A := by
  convert h.ha.shape.past.compact.inter_right
    (isClosed_eq (continuous_rad.comp continuous_sp) (continuous_apply 0)) using 1
  exact Set.ext fun x => and_congr_right fun hx => and_iff_left (h.ha.past_time hx)

lemma z_A (hp : p ∈ cyl) : h.z p ∈ h.A ↔ h.m p 0 ≤ h.a.b.v :=
  (and_iff_left (h.mark.parametrizes.bij.mapsTo hp).1).trans
    (Crossmark.provide.past_iff h.ha.rig h.ha.shape.past h.ha.shape.cut h.mark hp)

lemma overlap (hq : q ∈ h.a.apFace) : h.face q ∈ h.A ↔ q ∈ h.seam := by
  obtain ⟨hp, e⟩ := h.inverse hq.1
  rw [show h.face q = h.z _ from rfl, h.z_A hp, e]
  exact ⟨fun hx => ⟨hq.1, hx.antisymm hq.2⟩, fun h => h.2.le⟩

lemma cover : scri = h.A ∪ h.B := by
  refine Subset.antisymm ?_ (union_subset inter_subset_right
    (image_subset_iff.mpr fun _ hq => (h.face_scri hq.1).1))
  intro x hx
  rcases eq_or_ne x 0 with rfl | n
  · exact .inl h.zero_A
  obtain ⟨p, hp, rfl⟩ := h.mark.parametrizes.bij.surjOn ⟨hx, n⟩
  rcases le_total (h.m p 0) h.a.b.v with t | t
  · exact .inl ((h.z_A hp).mpr t)
  · exact .inr ⟨_, ⟨h.mark.bij.mapsTo hp, t⟩, h.face_m hp⟩

lemma overlap_cut (hx : x ∈ h.A) : x ∈ h.B ↔ h.a.b.past.f x = 0 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    have s := (h.overlap hq).mp hx
    rw [← (h.germ s).self_of_nhds hq.1]
    exact (h.ha.shape.past.cut.mapsTo (h.seam_lo s)).2
  · intro e
    obtain ⟨q, l, rfl⟩ := h.ha.shape.past.cut.surjOn ⟨hx.1, e⟩
    have s : q ∈ h.seam :=
      ⟨(h.ha.shape.past.scri_cut l).self_of_nhds.2.mp hx.2, l.1.1⟩
    exact ⟨_, h.seam_ap s, ((h.germ s).self_of_nhds s.1).symm⟩

lemma hit_of_K (hx : x ∈ h.A) (hk : h.s.past x ∈ h.K) : x ∈ h.B := by
  have d : h.s.past x ∈ h.s.K h.a := .inl (.inl (mem_image_of_mem _ hx.1))
  obtain ⟨q, hq, e⟩ := (Set.ext_iff.mp h.meet.inter _).mp ⟨d, hk⟩
  have l : q ∈ h.a.b.lo := by
    by_cases t : W q ≤ h.a.b.seam (N q)
    · exact ⟨hq, t⟩
    have hi : q ∈ h.a.b.hi := ⟨hq, le_of_not_ge t⟩
    have pos := h.hs.positive_future _ (h.hs.source_future
      (h.ha.shape.late.cut.mapsTo hi).1)
    have e' : h.s.future (h.a.b.late.χ q) = _ := (h.meet.hi q hi).eq_of_nhds.trans e
    rw [e', (h.hs.side_past x (h.hs.source_past hx.1)).2 hx.2] at pos
    exact (lt_irrefl _ pos).elim
  have eq := (h.hs.attached h.ha).inj_past (h.ha.shape.past.cut.mapsTo l).1 hx.1
    ((h.meet.lo q l).eq_of_nhds.trans e)
  exact (h.overlap_cut hx).mpr (eq ▸ (h.ha.shape.past.cut.mapsTo l).2)

lemma overlap_closure (hx : x ∈ h.A) (hx' : x ∈ closure h.B) : x ∈ h.B := by
  by_contra n
  obtain ⟨le, lt, -⟩ := h.ha.shape.past.label hx.1
  apply (mem_closure_iff_frequently.mp hx')
  filter_upwards [lt (lt_of_le_of_ne le ((h.overlap_cut hx).not.mp n)),
    h.ha.shape.past.local_iff hx.1] with y g b hy
  have sy : y ∈ scri := h.cover.symm ▸ Or.inr hy
  have a : y ∈ h.A := ⟨b.mpr ⟨h.ha.rig.lower sy, (h.ha.rig.F_pos _ sy).le, g.le⟩, sy⟩
  exact g.ne ((h.overlap_cut a).mp hy)

lemma pos : 0 < h.a.R := div_pos h.ha.mass h.ha.eps

lemma cozy (x) : Cozy h.X x :=
  ⟨⟨univ, trivial, h.reg⟩, Eventually.of_forall fun _ => h.ok.cd _ trivial⟩

lemma smooth_ap (hq : q ∈ h.a.apFace) :
    ∀ᶠ r in 𝓝 q, Mix.Reg ∞ (window h.X h.ap) r ∧ ContDiffAt ℝ ∞ (h.X.Ω ∘ h.ap) r := by
  filter_upwards [(h.cozy _).in_chart h.door.chart (h.door.source hq),
    (h.door.metric q hq).eventually_nhds, h.door.smooth q hq,
    (h.door.omega q hq).eventually_nhds,
    continuous_W.continuousAt.eventually (gt_mem_nhds (show W q < 2 by rw [hq.1]; norm_num))]
    with _ r g c e w
  exact ⟨⟨r.1.good, r.1.cont, c.congr_of_eventuallyEq g⟩,
    ((cd_W w).div_const _).congr_of_eventuallyEq e⟩

end Host

end

/-!
## Extending the mark across Scri: first-order conditions
-/

namespace Host
variable (h : Host) {p x q : V 4}

public lemma collar_lt (hw : W q = 0) : W q < 2 := by rw [hw]; norm_num

lemma collar_arc (hw : W q = 0) : HasDerivAt (fun w => Pulse.Old.ap (q 0) w (N q)) (inward q) 0 := by
  have d := ap_hasDerivAt (q 0) (collar_lt hw) (rad_N (collar_lt hw))
  rwa [ap_WN, hw] at d

public lemma dW (hw : W q = 0) : fderiv ℝ W q (inward q) = 1 := by
  have c := collar_lt hw
  have e : q = Pulse.Old.ap (q 0) 0 (N q) := by rw [← hw, ap_WN]
  have d := ((cd_W c).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq _ (collar_arc hw) e
  exact d.unique ((hasDerivAt_id' 0).congr_of_eventuallyEq
    ((gt_mem_nhds (by norm_num : (0 : ℝ) < 2)).mono fun _ l => W_ap _ l (rad_N c)))

public lemma dW_ne (hw : W q = 0) : fderiv ℝ W q ≠ 0 :=
  fun e => by simpa [e] using dW hw

/-- Projection setting W to zero. -/
@[expose] public def boundary (q : V 4) := Pulse.Old.ap (q 0) 0 (N q)

public lemma boundary_on (c : W q < 2) : W (boundary q) = 0 :=
  W_ap _ (by norm_num) (rad_N c)

lemma boundary_add (q : V 4) : boundary q + W q • inward q = q := by
  simp only [boundary, Pulse.Old.ap, inward, ← tx_smul, ← tx_add, mul_zero, add_zero,
    smul_neg, ← sub_eq_add_neg, ← sub_smul, sub_zero]
  exact ap_WN q

public lemma boundary_eq (hw : W q = 0) : boundary q = q := by
  simpa only [hw, zero_smul, add_zero] using boundary_add q

public lemma boundary_cd {k : ℕ∞ω} (c : W q < 2) : ContDiffAt ℝ k boundary q :=
  (contDiff_apply ℝ ℝ _).contDiffAt.tx ((contDiffAt_const (c := (2 - 0 : ℝ))).smul (cd_N c))

lemma tangent {v} (hw : W q = 0) (hv : fderiv ℝ W q v = 0) :
    ∃ g : ℝ → V 4, g 0 = q ∧ HasDerivAt g v 0 ∧ ∀ᶠ t in 𝓝 0, W (g t) = 0 := by
  let c (t : ℝ) := q + t • v
  have c0 : q = c 0 := by simp [c]
  have dc : HasDerivAt c v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
  have l := collar_lt hw
  refine ⟨boundary ∘ c, by simp [← c0, boundary_eq hw], ?_, ?_⟩
  · have a := ((cd_W l).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq _ dc c0
    have b := ((cd_inward l).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq _ dc c0
    rw [show boundary ∘ c = c - (W ∘ c) • (inward ∘ c) from
      funext fun _ => eq_sub_of_add_eq (boundary_add _)]
    simpa [hv, ← c0, hw] using dc.sub (a.smul b)
  · have t : Tendsto c (𝓝 0) (𝓝 q) := c0 ▸ dc.continuousAt
    exact ((continuous_W.continuousAt.tendsto.comp t).eventually (gt_mem_nhds l)).mono
      fun _ => boundary_on

lemma z_immersion {g : ℝ → V 4} {v}
    (dg : HasDerivAt g v 0) (hg : ∀ᶠ t in 𝓝 0, g t ∈ cyl)
    (dz : HasDerivAt (h.z ∘ g) 0 0) : v = 0 := by
  have par := h.mark.parametrizes
  obtain ⟨ψ, ⟨maps, -, φ, -, cd, left, -⟩, e⟩ := par.angle
  have dir_z p (hp : p ∈ cyl) : dir (sp (h.z p)) = ψ (sp p) := by
    obtain ⟨s, n⟩ := par.bij.mapsTo hp
    rw [e p hp, dir_smul (Disk.time s.1.le n), dir_eq (maps hp)]
  have a := hg.self_of_nhds
  obtain ⟨s, n⟩ := par.bij.mapsTo a
  have nz := rad_pos_iff.mp (s.1.symm ▸ (Disk.time s.1.le n))
  have c := (cd _ (by rw [dir_z (g 0) a]; exact maps a)).comp _ (contDiffAt_dir nz)
  have d : HasDerivAt (φ ∘ dir ∘ sp ∘ h.z ∘ g) 0 0 := by
    have k := (c.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 dz.sp
    rw [show sp (0 : V 4) = 0 from rfl, map_zero] at k
    exact k
  have vs := dg.sp.unique (d.congr_of_eventuallyEq (by
    filter_upwards [hg] with t ht
    change sp (g t) = φ (dir (sp (h.z (g t))))
    rw [dir_z _ ht]
    exact (left ht).symm))
  have ev : v = v 0 • Pi.single 0 (1 : ℝ) := by
    rw [← tx_single_zero, ← tx_smul, mul_one, smul_zero, ← vs, tx_sp]
  have z0 := (((par.cd _ a).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 dg).unique dz
  rw [ev, map_smul] at z0
  rcases smul_eq_zero.mp z0 with r | r
  · rw [ev, r, zero_smul]
  · exact ((par.decreasing _ a).ne (congrFun r 0)).elim

public structure Rise (F : V 4 → V 4) (q : V 4) : Prop where
  zero : W q = 0
  cd : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ F y
  on_face : ∀ᶠ y in 𝓝 q, W y = 0 → F y = h.face y
  rise : 0 < fderiv ℝ (Disk.gap ∘ F) q (inward q)
  clock : ∀ v, (window h.X h.ap q).causal v → v ≠ 0 → 0 < fderiv ℝ F q v 0

namespace Rise

variable {h : Host} {F : V 4 → V 4} (f : h.Rise F q)
include f

public lemma eq : F q = h.face q := f.on_face.self_of_nhds f.zero

public lemma scri : F q ∈ NP.scri ∧ F q ≠ 0 := f.eq.symm ▸ h.face_scri f.zero

public lemma cd_gap {k : ℕ∞ω} : ContDiffAt ℝ k Disk.gap (F q) :=
  Disk.cd f.scri.1 f.scri.2

lemma cd_comp : ContDiffAt ℝ 1 (Disk.gap ∘ F) q :=
  f.cd_gap.comp q (f.cd.self_of_nhds.of_le (by decide))

lemma zero_gap : ∀ᶠ y in 𝓝 q, W y = 0 → (Disk.gap ∘ F) y = 0 := by
  filter_upwards [f.on_face] with y e hy
  rw [Function.comp_apply, e hy]
  exact sub_eq_zero.mpr (h.face_scri hy).1.1.symm

lemma factor : ∃ a : ℝ, 0 < a ∧ fderiv ℝ (Disk.gap ∘ F) q = a • fderiv ℝ W q := by
  have e := Division.fderiv_eq_quot_smul (cd_W (collar_lt f.zero)) f.zero (dW_ne f.zero)
    (f.cd_comp.differentiableAt one_ne_zero) f.zero_gap
  refine ⟨_, ?_, e⟩
  simpa only [e, smul_apply, dW f.zero, smul_eq_mul, mul_one] using f.rise

public lemma side : ∀ᶠ y in 𝓝 q, (W y = 0 ↔ F y ∈ NP.scri) ∧ (0 < W y ↔ F y ∈ NP.inside) := by
  obtain ⟨a, ha, e⟩ := f.factor
  filter_upwards [Division.eventually_pos_mul (cd_W (collar_lt f.zero)) f.cd_comp
    (dW_ne f.zero) f.zero f.zero_gap ha e,
    ((continuous_apply 0).continuousAt.comp f.cd.self_of_nhds.continuousAt).eventually
      (gt_mem_nhds f.scri.1.2)]
  rintro y ⟨_, hb, he⟩ ht
  constructor
  · rw [← mul_eq_zero_iff_left hb.ne', ← he, Function.comp_apply, Disk.gap, sub_eq_zero, eq_comm]
    exact (and_iff_left ht).symm
  · rw [← mul_pos_iff_of_pos_left hb, ← he, Function.comp_apply, Disk.gap, sub_pos]
    exact (and_iff_left ht).symm

lemma kernel {v} (hv : fderiv ℝ F q v = 0) : v = 0 := by
  obtain ⟨a, ha, e⟩ := f.factor
  have df := f.cd.self_of_nhds.differentiableAt (by decide)
  have hw : fderiv ℝ W q v = 0 := by
    apply (mul_eq_zero_iff_left ha.ne').mp
    rw [← smul_eq_mul, ← smul_apply, ← e, fderiv_comp q
      (f.cd_gap.differentiableAt one_ne_zero) df, ContinuousLinearMap.comp_apply, hv, map_zero]
  obtain ⟨g, rfl, dg, hg⟩ := tangent f.zero hw
  have dz : HasDerivAt (h.face ∘ g) 0 0 := by
    rw [← hv]
    apply (df.hasFDerivAt.comp_hasDerivAt 0 dg).congr_of_eventuallyEq
    filter_upwards [hg, dg.continuousAt.eventually f.on_face] with _ hw e using (e hw).symm
  have i := ((h.cd _ f.zero).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 dg
  rw [h.z_immersion i (hg.mono (fun _ hy => (h.inverse hy).1)) dz] at i
  refine dg.unique ?_
  have dm := (h.mark.cd _ (h.inverse f.zero).1).differentiableAt (by decide)
  exact ((dm.hasFDerivAt.comp_hasDerivAt 0 i).congr_deriv (map_zero _)).congr_of_eventuallyEq
    (hg.mono fun _ hy => (h.inverse hy).2.symm)

public lemma here : ∀ᶠ y in 𝓝 q, Here (flat 4) ∞ F y := by
  have det : (jacmat F q).det ≠ 0 := by
    refine mulVec_injective_iff_det_ne.mp fun x y eq => sub_eq_zero.mp (f.kernel ?_)
    rw [← jacmat_mulVec, Matrix.mulVec_sub, eq, sub_self]
  filter_upwards [f.cd, (cdAt_flat_iff.mpr f.cd.self_of_nhds).eventually_det_ne (by decide) det]
    with _ c d using ⟨cdAt_flat_iff.mpr c, d⟩

variable {G : V 4 → V 4}

public lemma congr (e : G =ᶠ[𝓝 q] F) : h.Rise G q where
  zero := f.zero
  cd := by
    filter_upwards [e.eventually_nhds, f.cd] with _ eq c using c.congr_of_eventuallyEq eq
  on_face := by
    filter_upwards [e, f.on_face] with _ eq r hw using eq.trans (r hw)
  rise := by rw [(e.fun_comp Disk.gap).fderiv_eq]; exact f.rise
  clock := by rw [e.fderiv_eq]; exact f.clock

public lemma interpolate (g : h.Rise G q) {t : V 4 → ℝ}
    (cd : ContDiff ℝ ∞ t) (val : t q ∈ Icc 0 1) :
    h.Rise (fun y => F y + t y • (G y - F y)) q := by
  let L y := F y + t y • (G y - F y)
  have l : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ L y := by
    filter_upwards [f.cd, g.cd] with _ a b using a.add (cd.contDiffAt.smul (b.sub a))
  have e := g.eq.trans f.eq.symm
  have e' : L q = F q := by simp [L, e]
  have df := f.cd.self_of_nhds.differentiableAt (by decide)
  have dg := g.cd.self_of_nhds.differentiableAt (by decide)
  have dt := cd.contDiffAt (x := q) |>.differentiableAt (by decide)
  have d v : fderiv ℝ L q v = (1 - t q) • fderiv ℝ F q v + t q • fderiv ℝ G q v := by
    rw [(df.hasFDerivAt.fun_add (dt.hasFDerivAt.fun_smul
      (dg.hasFDerivAt.fun_sub df.hasFDerivAt))).fderiv]
    simp [e, smul_sub, sub_smul]
    abel
  change h.Rise L q
  refine ⟨f.zero, l, ?_, ?_, ?_⟩
  · filter_upwards [f.on_face, g.on_face] with _ a b hw
    simp [L, a hw, b hw]
  · have c := f.cd_gap.differentiableAt one_ne_zero
    have cg := g.cd_gap.differentiableAt one_ne_zero
    have c' : DifferentiableAt ℝ Disk.gap (L q) := e'.symm ▸ c
    have n := Mix.lerp_pos val f.rise g.rise
    rw [fderiv_comp q c df, fderiv_comp q cg dg, e] at n
    rw [fderiv_comp q c' (l.self_of_nhds.differentiableAt (by decide)), e',
      ContinuousLinearMap.comp_apply, d, map_add, map_smul, map_smul]
    exact n
  · intro v hv nv; rw [d]
    exact Mix.lerp_pos val (f.clock v hv nv) (g.clock v hv nv)

end Rise

public lemma localizes {F} (rise : ∀ q ∈ h.a.apFace, h.Rise F q) :
    Localizes F h.a.apFace := by
  intro q hq S hs
  have f := rise q hq
  have r := f.here.self_of_nhds
  rw [← r.cd.map_nhds_eq (by decide) r.det, eventually_map]
  filter_upwards [f.on_face, f.side, hs] with y e s hy z hz eq
  have g := rise z hz
  have hw := s.1.mpr (eq ▸ g.scri.1)
  rw [h.face_inj hz.1 hw (g.eq.symm.trans (eq.trans (e hw)))]
  exact hy

end Host

/-!
## Straightening along the late Scri
-/

namespace Host
variable (h : Host) {p x q : V 4}

section Slope

def cross (c : Cone 4) (p n : V 4) := bil c.g⁻¹ p n

/-- Add a multiple of the defining covector to make a time label
temporal. Used with null normal and strictly negative cross. -/
def slope (c : Cone 4) (p n : V 4) :=
  (1 + cross c p p ^ 2) / (-2 * cross c p n)

lemma slope_cd {C : V 4 → Cone 4} {P N : V 4 → V 4}
    (c : ∀ᶠ y in 𝓝 q, Mix.Reg ∞ C y)
    (a : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ P y)
    (b : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ N y)
    (neg : cross (C q) (P q) (N q) < 0) :
    ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ (fun x => slope (C x) (P x) (N x)) y := by
  have inv : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ (fun x => (C x).g⁻¹) y :=
    c.mono fun _ r => r.cd.matrix_inv r.good.det_ne
  have t := (inv.self_of_nhds.bil a.self_of_nhds b.self_of_nhds).continuousAt
  filter_upwards [inv, a, b, t.eventually (gt_mem_nhds neg)] with _ i a b n
  exact (contDiffAt_const.add ((i.bil a a).pow 2)).div
    (contDiffAt_const.mul (i.bil a b)) (mul_ne_zero (by norm_num) n.ne)

lemma tilt {c : Cone 4} (good : c.Good) {p n l w : V 4} {r : ℝ} (hr : 0 < r)
    (grad : ∀ v, n ⬝ᵥ v = r * bil c.g l v)
    (zero : n ⬝ᵥ l = 0) (neg : p ⬝ᵥ l < 0) (cw : c.causal w) (pos : 0 < n ⬝ᵥ w) :
    cross c p n < 0 ∧ 0 < slope c p n ∧ c.temporal (p + slope c p n • n) := by
  have comm := bil_comm good.inv.isSymm
  have e v : bil c.g⁻¹ v n = r * (v ⬝ᵥ l) := by
    rw [comm, bil, grad, bil_raise_right]
    exact good.det_ne
  have null : bil c.g⁻¹ n n = 0 := by rw [e, zero, mul_zero]
  have mono : c.mono n := (good.mono_or_neg null.le).resolve_right fun hn => by
    have ht := hn _ cw; rw [neg_dotProduct, neg_nonneg] at ht; exact pos.not_ge ht
  have en : bil c.g⁻¹ p n < 0 := by rw [e]; exact mul_neg_of_pos_of_neg hr neg
  have d : 0 < -2 * bil c.g⁻¹ p n := mul_pos_of_neg_of_neg (by norm_num) en
  have prod : slope c p n * (-2 * bil c.g⁻¹ p n) = 1 + (bil c.g⁻¹ p p) ^ 2 :=
    div_mul_cancel₀ _ d.ne'
  refine ⟨en, div_pos (by positivity) d, ?_⟩
  refine (good.temporal_or_neg ?_).resolve_right ?_
  · simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, null, comm n p]
    linarith only [prod, sq_nonneg (bil c.g⁻¹ p p - 1 / 2)]
  · intro hn
    have b := good.mono_bil hn.mono mono
    rw [bil_neg_left, bil_add_left, bil_smul_left, null, mul_zero, add_zero, neg_nonpos] at b
    exact en.not_ge b

end Slope

def u q := W q / h.a.R
def n (q : V 4) : V 4 := fun j => pd j h.u q
lemma dot q v : h.n q ⬝ᵥ v = fderiv ℝ h.u q v := by rw [dotProduct_comm, fderiv_apply_eq_sum_pd]; rfl

lemma u_cd (l : W q < 2) : ContDiffAt ℝ ∞ h.u q := (cd_W l).div_const _

lemma dpos (hw : W q = 0) : 0 < fderiv ℝ h.u q (inward q) := by
  rw [show h.u = h.a.R⁻¹ • W from funext (fun q => div_eq_inv_mul (W q) h.a.R),
    fderiv_const_smul_field, Pi.smul_apply, smul_apply, dW hw]
  exact mul_pos (inv_pos.mpr h.pos) one_pos

def Z := h.face ∘ boundary
def P q := jacmat h.Z q 0
lemma cd_Z (c : W q < 2) : ContDiffAt ℝ ∞ h.Z q :=
  (h.face_cd (boundary_on c)).comp _ (boundary_cd c)
lemma Z_m (hp : p ∈ cyl) : h.Z (h.m p) = h.z p := by
  rw [Z, Function.comp_apply, boundary_eq (h.mark.bij.mapsTo hp), h.face_m hp]

local notation "C" => window h.X h.ap

def weight q := slope (C q) (h.P q) (h.n q)

lemma weight_ok (hq : q ∈ h.a.apFace) :
    cross (C q) (h.P q) (h.n q) < 0 ∧ 0 < h.weight q ∧
      (C q).temporal (h.P q + h.weight q • h.n q) := by
  obtain ⟨p, hp, rfl⟩ := h.mark.bij.surjOn (show q ∈ {q | W q = 0} from hq.1)
  obtain ⟨_, _, round, -⟩ := h.late _ hp hq.2
  obtain ⟨t, w, rfl⟩ : ∃ t w, tx t w = p := ⟨_, _, tx_sp p⟩
  have cyl' (s) : tx s w ∈ cyl := by simpa [cyl] using hp
  have dm := hasDerivAt_tx_left ((h.mark.cd _ hp).differentiableAt (by decide))
  refine tilt (l := pd 0 h.m (tx t w)) (h.smooth_ap hq).self_of_nhds.1.good round.positive
    ?_ ?_ ?_ (h.door.inward _ hq) ((h.dot _ _).trans_gt (h.dpos hq.1))
  · intro v; rw [h.dot, show (C _).g = _ from (h.door.metric _ hq).eq_of_nhds]
    exact round.gradient v
  · rw [h.dot]
    have d := (h.u_cd (collar_lt hq.1)).differentiableAt (by decide)
    exact (d.hasFDerivAt.comp_hasDerivAt _ dm).unique
      ((hasDerivAt_const t 0).congr_of_eventuallyEq (Eventually.of_forall fun s =>
        show W (h.m _) / _ = 0 from div_eq_zero_iff.mpr (.inl (h.mark.bij.mapsTo (cyl' s)))))
  · have dz := hasDerivAt_tx_left ((h.mark.parametrizes.cd _ hp).differentiableAt (by decide))
    change (jacmat h.Z _ *ᵥ _) 0 < 0
    rw [jacmat_mulVec]
    have d := ((h.cd_Z (collar_lt hq.1)).differentiableAt
      (by decide)).hasFDerivAt.comp_hasDerivAt t dm
    rw [d.unique (dz.congr_of_eventuallyEq (Eventually.of_forall fun s => h.Z_m (cyl' s)))]
    exact h.mark.parametrizes.decreasing _ hp

lemma weight_cd (hq : q ∈ h.a.apFace) :
    ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ h.weight y := by
  have l := continuous_W.continuousAt.eventually (gt_mem_nhds (collar_lt hq.1))
  refine slope_cd ((h.smooth_ap hq).mono fun _ => And.left) ?_ ?_ (h.weight_ok hq).1
  · filter_upwards [l] with _ c
    exact contDiffAt_pi.mpr fun j => contDiffAt_pi.mp ((h.cd_Z c).pd j (by decide)) 0
  · filter_upwards [l] with _ c
    exact contDiffAt_pi.mpr fun j => (h.u_cd c).pd j (by decide)

def bump q := h.weight q * h.u q
def draft q := h.Z q + h.bump q • Pi.single 0 (1 : ℝ)

lemma draft_face (hw : W q = 0) : h.draft q = h.face q := by
  simp [draft, Z, boundary_eq hw, bump, u, hw]

lemma draft_gap (l : W q < 2) : Disk.gap (h.draft q) = h.bump q := by
  have e : rad (sp (h.Z q)) = h.Z q 0 := (h.face_scri (boundary_on l)).1.1
  simp [Disk.gap, draft, sp_add, sp_smul, sp_single_zero, e]

public lemma draft_rise : ∃ F, ∀ q ∈ h.a.apFace, h.Rise F q := by
  refine ⟨h.draft, fun q hq => ?_⟩
  have l := continuous_W.continuousAt.eventually (gt_mem_nhds (collar_lt hq.1))
  have w := h.weight_cd hq
  have b : HasFDerivAt h.bump (h.weight q • fderiv ℝ h.u q) q := by
    have k := (w.self_of_nhds.differentiableAt (by decide)).hasFDerivAt.fun_mul
      ((h.u_cd (collar_lt hq.1)).differentiableAt (by decide)).hasFDerivAt
    rw [show h.u q = 0 by simp [u, hq.1], zero_smul, add_zero] at k
    exact k
  refine ⟨hq.1, ?_, Eventually.of_forall fun _ => h.draft_face, ?_, ?_⟩
  · filter_upwards [l, w] with _ r c
    exact (h.cd_Z r).add ((c.mul (h.u_cd r)).smul contDiffAt_const)
  · have e : Disk.gap ∘ h.draft =ᶠ[𝓝 q] h.bump := l.mono fun _ => h.draft_gap
    rw [e.fderiv_eq, b.fderiv, smul_apply]
    exact mul_pos (h.weight_ok hq).2.1 (h.dpos hq.1)
  · intro v hv nv
    have t := (h.weight_ok hq).2.2 v hv nv
    rw [add_dotProduct, smul_dotProduct, h.dot] at t
    have d := ((h.cd_Z (collar_lt hq.1)).differentiableAt (by decide)).hasFDerivAt.add
      (b.smul_const (Pi.single 0 (1 : ℝ) : V 4))
    have k : h.P q ⬝ᵥ v = fderiv ℝ h.Z q v 0 := congrFun (jacmat_mulVec h.Z q v) 0
    rw [show fderiv ℝ h.draft q = _ from d.fderiv]
    simpa [k, ContinuousLinearMap.smulRight_apply] using t

end Host

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
