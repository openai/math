module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Optics.Transverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Supplement

/-!
# Global optical collar

We include the whole static wedge through the end at arbitrarily large
spatial radius. By properness and continuation from there the collar is
exactly one strip in our optical coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Optics

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Host Far Static
open _root_.Matrix Bichar
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {v : Kite} {k : ℕ} {F : V 4 → V 4} {w Y : V 4 → ℝ}
  {p : V 4} {G : ℝ}

/-- Wedge and compact core maps already spliced. -/
structure Both (v : Kite) (k : ℕ) (F : V 4 → V 4) (w : V 4 → ℝ) : Prop
    extends Local v k F w, Ready v k where
  on_wedge {p : V 4} : p ∈ wedge v.m v.R →
    ∀ᶠ q in 𝓝 p, F q = static v q ∧ w q = v.R

lemma Framed.congr (h : Framed v k F w p) {F' w'}
    (hf : F' =ᶠ[𝓝 p] F) (hw : w' =ᶠ[𝓝 p] w) :
    Framed v k F' w' p where
  tripod := h.tripod.congr hf
  cd := h.cd.congr_of_eventuallyEq hf
  cd_w := h.cd_w.congr_of_eventuallyEq hw
  pos := hw.eq_of_nhds.symm ▸ h.pos
  relates := by rw [hf.eq_of_nhds, hw.eq_of_nhds, ← h.relates]

lemma Ready.splice [Static.API] [Quiet.EdgeAPI] [Eikonal.API] (h : Ready v k) :
    ∃ F w, Both v k F w := by
  obtain ⟨F, w, hl⟩ := h.gauge
  have hc := closed_wedge h.future.mass h.future.radius
  have he : ∀ p ∈ S v ∩ wedge v.m v.R,
      ∀ᶠ q in 𝓝 p, F q = static v q ∧ w q = v.R :=
    fun _ hp => hl.seam hp.1 (le_antisymm hp.2.2.1 (h.K hp.1.1).1)
  obtain ⟨F', hf, hf'⟩ := joint_closed h.compact.isClosed hc
    (fun p hp => (he p hp).mono fun _ e => e.1)
  obtain ⟨w', hw, hw'⟩ := joint_closed h.compact.isClosed hc
    (fun p hp => (he p hp).mono fun _ e => e.2)
  have hwedge : ∀ p ∈ wedge v.m v.R, ∀ᶠ q in 𝓝 p, F' q = static v q ∧ w' q = v.R :=
    fun _ hp => (hf' _ hp).and (hw' _ hp)
  refine ⟨F', w', ?_, h, fun hp => hwedge _ hp⟩
  refine ⟨fun hp => ?_, fun hp hz => hwedge _ (h.seam_wedge hp hz),
    fun hp hb => ((hf _ hp).fun_comp t).trans (hl.label hp hb), fun hp hb => ?_⟩
  · filter_upwards [hl.frame hp, (hf _ hp).eventuallyEq_nhds, (hw _ hp).eventuallyEq_nhds]
      with q hq h1 h2 using hq.congr h1 h2
  · exact lt_of_eq_of_lt (congrArg t (hf _ hp).eq_of_nhds) (hl.low hp hb)

lemma Framed.sign (h : Framed v k F w p) : Sign (F p 0) (v.c.Ω p) := by
  rw [h.relates, y, ← mul_assoc]
  have hp := mul_pos h.pos (Real.exp_pos (t (F p)))
  exact ⟨(mul_pos_iff_of_pos_left hp).symm,
    by rw [← not_le, ← not_le, mul_nonneg_iff_of_pos_left hp]⟩

/-- Extension of the height to the whole host is used for gates. -/
structure Posted (v : Kite) (k : ℕ) (F : V 4 → V 4) (Y : V 4 → ℝ) : Prop where
  cd {p : V 4} : p ∈ v.W → ContDiffAt ℝ k Y p
  sign {p : V 4} : p ∈ v.W → Sign (Y p) (v.c.Ω p)
  chamber {p : V 4} : p ∈ v.L.U → ∀ᶠ q in 𝓝 p, Y q = 1
  inner {x} : tx 0 x ∈ v.K → rad x ≤ 0.9 * v.R → ∀ᶠ q in 𝓝 (tx 0 x), Y q = 1
  scri {p : V 4} : p ∈ S v → ∀ᶠ q in 𝓝 p, F q 0 = Y q
  wedge {p : V 4} : p ∈ wedge v.m v.R → ∀ᶠ q in 𝓝 p, F q 0 = Y q

namespace Both

variable [Static.API] [Quiet.EdgeAPI] (h : Both v k F w)
include h

lemma post : ∃ Y, Posted v k F Y := by
  let K := S v ∪ wedge v.m v.R
  let D := interior {p | ContDiffAt ℝ k F p ∧ Sign (F p 0) (v.c.Ω p) ∧
    (0 < p 0 ∨ 0.9 * v.R < rad (sp p))}
  have hc : IsClosed K := h.compact.isClosed.union (closed_wedge h.future.mass h.future.radius)
  have hf : Continuous (fun p : V 4 => rad (sp p)) := continuous_rad.comp continuous_sp
  have hn : 0.9 * v.R < v.R := by linarith only [h.large]
  have hd : K ⊆ D := by
    intro p hp
    apply mem_interior_iff_mem_nhds.mpr
    rcases hp with hp|hp
    · have ht : ∀ᶠ q in 𝓝 p, 0 < q 0 ∨ 0.9 * v.R < rad (sp q) := by
        rcases (h.K hp.1).1.lt_or_eq with lt|eq
        · exact ((continuous_apply _).continuousAt.eventually (lt_mem_nhds lt)).mono
            fun _ => Or.inl
        · exact (hf.continuousAt.eventually
            (lt_mem_nhds (hn.trans_le (h.scri_outer hp eq.symm)))).mono fun _ => Or.inr
      filter_upwards [h.frame hp, ht] with q hq ht
      exact ⟨hq.cd.of_le (cast_order (by omega)), hq.sign, ht⟩
    · have he : F =ᶠ[𝓝 p] static v := (h.on_wedge hp).mono fun _ e => e.1
      have hh : ContDiffAt ℝ k F p := (h.cd_static hp).congr_of_eventuallyEq he
      filter_upwards [hh.eventually (cast_ne _), he, h.shelf_sign hp,
        hf.continuousAt.eventually (lt_mem_nhds (hn.trans_le hp.1))]
        with q hq he hs hr
      exact ⟨hq, he.symm ▸ hs, Or.inr hr⟩
  have he : ∀ p ∈ v.core \ D, ∀ᶠ q in 𝓝 p, q ∉ K :=
    fun _ hp => hc.isOpen_compl.mem_nhds (fun hk => hp.2 (hd hk))
  obtain ⟨c, hc', hc01, hc1, hc0⟩ :=
    Quiet.cutoff (h.compact_core.diff isOpen_interior) he
  let Y p := c p + (1 - c p) * F p 0
  have hy0 {p} (hp : p ∈ K) : ∀ᶠ q in 𝓝 p, F q 0 = Y q :=
    ((hc0 p).resolve_left (not_not_intro hp)).mono fun q he => by simp [Y, he]
  have hy1 {p} (hp : p ∈ v.core \ D) : ∀ᶠ q in 𝓝 p, Y q = 1 :=
    (hc1 p hp).mono fun q he => by simp [Y, he]
  have hbad {p} (hp : p ∈ v.W) (hd' : p ∉ D) : p ∈ v.core \ D :=
    ⟨hp.resolve_right (fun hw => hd' (hd (Or.inr hw))), hd'⟩
  refine ⟨Y, fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hx hr => ?_,
    fun hp => hy0 (Or.inl hp), fun hp => hy0 (Or.inr hp)⟩
  · rename_i p
    by_cases hD : p ∈ D
    · have cd := (interior_subset hD).1
      have cc : ContDiffAt ℝ k c p :=
        hc'.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      exact cc.add ((contDiffAt_const.sub cc).mul (contDiffAt_pi.mp cd 0))
    · exact contDiffAt_const.congr_of_eventuallyEq (hy1 (hbad hp hD))
  · rename_i p
    by_cases hk : p ∈ K
    · rw [← (hy0 hk).self_of_nhds]
      exact (interior_subset (hd hk)).2.1
    have hpos : 0 < v.c.Ω p := by
      rcases hp with (hp|hp)|hp
      · exact lt_of_le_of_ne (h.K hp).2.1 (fun e => hk (Or.inl ⟨hp,e.symm⟩))
      · rw [(h.chamber hp).self_of_nhds.2]; exact zero_lt_one
      · exact (hk (Or.inr hp)).elim
    apply Sign.of_pos _ hpos
    by_cases hD : p ∈ D
    · have hf := (interior_subset hD).2.1.1.mpr hpos
      rcases (hc01 p).2.eq_or_lt with he|hl
      · simp [Y, he]
      exact add_pos_of_nonneg_of_pos (hc01 p).1 (mul_pos (sub_pos.mpr hl) hf)
    · rw [(hy1 (hbad hp hD)).self_of_nhds]; exact zero_lt_one
  · refine hy1 ⟨Or.inr hp, fun hd' => ?_⟩
    have hr := (interior_subset hd').2.2.resolve_left hp.1.2.2.not_gt
    linarith only [hr, hp.1.1, h.small, h.large]
  · refine hy1 ⟨Or.inl hx, fun hd' => ?_⟩
    have e := (interior_subset hd').2.2
    simp [hr.not_gt] at e

end Both

structure Face (v : Kite) (k : ℕ) (F : V 4 → V 4) (w Y : V 4 → ℝ) (p : V 4) : Prop
    extends Framed v k F w p where
  height : F p 0 = Y p
  shape : p ∈ v.W ↔ 0 ≤ F p 0 ∧ T F p ≤ v.a / 2

def Marked (v : Kite) (F : V 4 → V 4) (p : V 4) : Prop :=
  (v.h p ≤ v.a → T F =ᶠ[𝓝 p] endT v) ∧
  (v.a < v.h p → T F p < -(v.a / 2))

def collar (v : Kite) (Y : V 4 → ℝ) (G : ℝ) : Set (V 4) :=
  {p | p ∈ v.W ∧ Y p ≤ G}

def strip (v : Kite) (G : ℝ) : Set (V 4) :=
  {X | sp X ≠ 0 ∧ X 0 ∈ Icc 0 G ∧ t X ≤ v.a / 2}

structure Narrow (v : Kite) (k : ℕ) (F : V 4 → V 4) (w Y : V 4 → ℝ) (G : ℝ) : Prop
    extends Both v k F w where
  post_ok : Posted v k F Y
  width_gate : G ∈ Ioo 0 (1/10)
  face {p : V 4} : p ∈ collar v Y G → ∀ᶠ q in 𝓝 p, Face v k F w Y q
  marks {p : V 4} : p ∈ collar v Y G → p ∈ v.K → Marked v F p

namespace Both

variable (h : Both v k F w)
include h

lemma marks (hp : p ∈ S v) : ∀ᶠ q in 𝓝 p, Marked v F q := by
  rcases le_or_gt (v.h p) v.a with ha|ha
  · filter_upwards [(h.label hp ha).eventuallyEq_nhds] with q he
    refine ⟨fun _ => he, fun hl => ?_⟩
    rw [he.eq_of_nhds, endT]; linarith only [hl]
  · have hf := (h.frame hp).self_of_nhds
    filter_upwards [h.future.outside hp.1 ha,
      (cd_T hf.tripod.sp_ne hf.cd).continuousAt.eventually (gt_mem_nhds (h.low hp ha))]
      with q hq he
    exact ⟨fun hl => (hq.not_ge hl).elim, fun _ => he⟩

lemma face_in (hy : Posted v k F Y) (hp : p ∈ S v) (ht : 0 < p 0) :
    ∀ᶠ q in 𝓝 p, Face v k F w Y q := by
  filter_upwards [h.frame hp, h.marks hp, hy.scri hp, h.future.local_iff hp.1,
    (continuous_apply _).continuousAt.eventually (lt_mem_nhds ht)] with q hf hm he hk hq
  refine ⟨hf, he, ?_⟩
  have hw : q ∈ v.W ↔ q ∈ v.K := by
    refine ⟨?_, fun h => Or.inl (Or.inl h)⟩
    rintro ((h|h)|h)
    · exact h
    · exact (hq.not_ge h.1.2.2).elim
    · exact (hq.not_ge h.2.1).elim
  rw [hw, hk, and_iff_right hq.le, hf.sign.nonneg]
  refine and_congr_right fun _ => ?_
  rcases le_or_gt (v.h q) v.a with ha|ha
  · rw [(hm.1 ha).eq_of_nhds, endT, sub_le_self_iff]
  · exact iff_of_true (h.width.1.trans ha).le
      ((hm.2 ha).le.trans (by linarith only [h.width.1]))

variable [Static.API] [Quiet.EdgeAPI]

lemma face_out (hy : Posted v k F Y) (hp : p ∈ wedge v.m v.R)
    (hn : static v p 0 ≤ 1/10) :
    ∀ᶠ q in 𝓝 p, Face v k F w Y q := by
  have hf : F =ᶠ[𝓝 p] static v := (h.on_wedge hp).mono fun _ e => e.1
  have hw : w =ᶠ[𝓝 p] fun _ => v.R := (h.on_wedge hp).mono fun _ e => e.2
  have hc := h.cd_static hp (j := k + 20)
  have ht := (cd_T (h.zone hp).sp_ne hc).continuousAt
  have hn' : static v p 0 ≤ 1 := hn.trans (by norm_num)
  filter_upwards [hf.eventuallyEq_nhds, hw.eventuallyEq_nhds, h.tripod_static hp,
    h.edge_eq hp hn, hy.wedge hp, hc.eventually (cast_ne _),
    ht.eventually (gt_mem_nhds (h.toReady.low hp hn')), h.wedge_iff hp hn']
    with q hf hw hp' he hy hc ht hk
  refine ⟨Framed.congr ⟨hp'.1, hc, contDiffAt_const, h.R, he.1⟩ hf hw, hy, ?_⟩
  have hh : t (static v q) ≤ v.a / 2 := (show T _ _ < _ from ht).le.trans
    (by linarith only [h.width.1])
  rw [hk, T, Function.comp_apply, hf.eq_of_nhds, and_iff_left hh]

lemma narrow : ∃ Y G, Narrow v k F w Y G := by
  obtain ⟨Y, hy⟩ := h.post
  let D := interior {p | Face v k F w Y p ∧ Marked v F p}
  have hd : S v ⊆ D := by
    intro p hp
    have hf : ∀ᶠ q in 𝓝 p, Face v k F w Y q := by
      rcases (h.K hp.1).1.lt_or_eq with ht|ht
      · exact h.face_in hy hp ht
      · exact h.face_out hy (h.seam_wedge hp ht.symm)
          (by rw [h.seam_zero hp ht.symm]; norm_num)
    exact mem_interior_iff_mem_nhds.mpr (hf.and (h.marks hp))
  obtain ⟨a, ha, hm⟩ := (h.future.compact.diff (show IsOpen D from isOpen_interior)
    ).exists_forall_le' (f := Y)
      (fun _ hp => (hy.cd (Or.inl (Or.inl hp.1))).continuousAt.continuousWithinAt)
      (fun _ hp => (hy.sign (Or.inl (Or.inl hp.1))).1.mpr
        (lt_of_le_of_ne (h.K hp.1).2.1 fun e => hp.2 (hd ⟨hp.1, e.symm⟩)))
  obtain ⟨G, hg, hg'⟩ := exists_between (lt_min ha (show (0:ℝ) < 1/10 by norm_num))
  obtain ⟨hga, hgn⟩ := lt_min_iff.mp hg'
  have hin {p} (hk : p ∈ v.K) (hg : Y p ≤ G) : p ∈ D :=
    by_contra fun hn => (hg.trans_lt hga).not_ge (hm p ⟨hk,hn⟩)
  refine ⟨Y, G, h, hy, ⟨hg,hgn⟩, fun hp => ?_, fun hp hk => (interior_subset (hin hk hp.2)).2⟩
  rcases hp with ⟨(hk|hl)|hw, hp⟩
  · exact (show ∀ᶠ q in 𝓝 _, q ∈ D from isOpen_interior.mem_nhds (hin hk hp)).mono
      fun _ h => (interior_subset h).1
  · rw [(hy.chamber hl).self_of_nhds] at hp
    linarith only [hp, hgn]
  · apply h.face_out hy hw
    rw [← (h.on_wedge hw).self_of_nhds.1, (hy.wedge hw).self_of_nhds]
    exact hp.trans hgn.le

end Both

/-! ## Continuation of unique lifts -/

section Continuation

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

structure Cover (f : X → Z) (C : Set X) (S : Set Z) : Prop where
  charts : ∀ x ∈ C, ∃ e : OpenPartialHomeomorph X Z, ↑e = f ∧ x ∈ e.source
  exact_shape : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, y ∈ C ↔ f y ∈ S
  closed : ∀ D, IsClosed D → IsClosed (f '' (C ∩ D))

def OneLift (f : X → Z) (C : Set X) (z : Z) :=
  ∃! x, x ∈ C ∧ f x = z

namespace Cover

variable {f : X → Z} {C : Set X} {S : Set Z} (h : Cover f C S) {z : Z}
include h

private lemma lifts {x} (hx : x ∈ C) {U} (hu : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 (f x), y ∈ S → ∃ x' ∈ U, x' ∈ C ∧ f x' = y := by
  obtain ⟨e, he, hs⟩ := h.charts x hx
  rw [← show Filter.map f (𝓝 x) = 𝓝 (f x) from he ▸ e.map_nhds_eq hs, eventually_map]
  filter_upwards [hu, h.exact_shape x hx] with y hy he hS
  exact ⟨y, hy, he.mpr hS, rfl⟩

private lemma narrow {U} (ho : IsOpen U) (hu : ∀ x ∈ C, f x = z → x ∈ U) :
    ∀ᶠ y in 𝓝 z, ∀ x ∈ C, f x = y → x ∈ U := by
  have hz : z ∉ f '' (C ∩ Uᶜ) := by
    rintro ⟨x, ⟨hx, hn⟩, he⟩
    exact hn (hu _ hx he)
  filter_upwards [(h.closed _ ho.isClosed_compl).isOpen_compl.mem_nhds hz]
    with y hy x hx he
  exact by_contra fun hn => hy ⟨x, ⟨hx, hn⟩, he⟩

private lemma one_persists (hz : OneLift f C z) :
    ∀ᶠ y in 𝓝 z, y ∈ S → OneLift f C y := by
  obtain ⟨x, ⟨hx, rfl⟩, hu⟩ := hz
  obtain ⟨e, he, hs⟩ := h.charts x hx
  filter_upwards [h.narrow e.open_source (z := f x)
      (fun y hy he => (hu y ⟨hy,he⟩).symm ▸ hs),
    h.lifts hx (e.open_source.mem_nhds hs)]
    with y hy hl hS
  obtain ⟨x',hx',hh⟩ := hl hS
  exact ⟨x', hh, fun a ha => e.injOn (hy a ha.1 ha.2) hx'
    (by rw [he, ha.2, hh.2])⟩

private lemma one_closed [T2Space X]
    (hz : ∃ᶠ y in 𝓝 z, y ∈ S ∧ OneLift f C y) :
    OneLift f C z := by
  have hc := h.closed _ isClosed_univ
  rw [inter_univ] at hc
  obtain ⟨x,hx,he⟩ := hc.mem_of_frequently_of_tendsto
    (hz.mono fun _ hy => hy.2.exists) tendsto_id
  refine ⟨x, ⟨hx,he⟩, fun y hy => ?_⟩
  by_contra hne
  obtain ⟨U,V,hU,hV,hyu,hxv,hd⟩ := t2_separation hne
  have h1 := h.lifts hy.1 (hU.mem_nhds hyu)
  have h2 := h.lifts hx (hV.mem_nhds hxv)
  rw [hy.2] at h1; rw [he] at h2
  obtain ⟨_, ⟨hs,ho⟩, hl1, hl2⟩ := (hz.and_eventually (h1.and h2)).exists
  obtain ⟨a,hau,ha⟩ := hl1 hs
  obtain ⟨b,hbv,hb⟩ := hl2 hs
  exact Set.disjoint_left.mp hd hau ((ExistsUnique.unique ho ha hb).symm ▸ hbv)

lemma one [T2Space X] {K} (hc : IsPreconnected K) (hs : K ⊆ S)
    {x y} (hx : x ∈ K) (hy : y ∈ K) :
    OneLift f C x ↔ OneLift f C y := by
  refine hc.induction₂ (fun x y => OneLift f C x ↔ OneLift f C y) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy
  intro z _
  rw [eventually_nhdsWithin_iff]
  by_cases hz : OneLift f C z
  · exact (h.one_persists hz).mono fun _ he hw => iff_of_true hz (he (hs hw))
  · exact (not_frequently.mp (mt h.one_closed hz)).mono fun _ he hw =>
      iff_of_false hz (fun a => he ⟨hs hw, a⟩)

lemma chart [RegularSpace Z] [SecondCountableTopology Z] [Nonempty X]
    (h1 : ∀ z ∈ S, OneLift f C z) :
    ∃ e : OpenPartialHomeomorph X Z, ↑e = f ∧
      C ⊆ e.source ∧ S ⊆ e.target ∧ MapsTo e C S ∧ MapsTo e.symm S C := by
  choose! s hs using fun z hz => (h1 z hz).exists
  have hc : ContinuousOn s S := by
    intro z hz
    apply tendsto_nhds.mpr
    intro U hU hzu
    change ∀ᶠ y in 𝓝[S] z, s y ∈ U
    rw [eventually_nhdsWithin_iff]
    exact (h.narrow hU (z := z) (fun x hx he =>
      ((h1 z hz).unique ⟨hx,he⟩ (hs z hz)).symm ▸ hzu)).mono
      fun y hy hm => hy _ (hs y hm).1 (hs y hm).2

  obtain ⟨e,rfl,he⟩ := extend_section hc (fun z hz => (hs z hz).2)
    (fun z hz => h.charts _ (hs z hz).1)
  have hm : MapsTo e C S := fun x hx => (h.exact_shape x hx).self_of_nhds.mp hx
  refine ⟨e, rfl, fun x hx => ?_, fun z hz => ?_, hm, fun z hz => ?_⟩
  · exact ((h1 _ (hm hx)).unique (hs _ (hm hx)) ⟨hx,rfl⟩) ▸ he (hm hx)
  · rw [← (hs z hz).2]
    exact e.map_source (he hz)
  · rw [← (hs z hz).2, e.left_inv (he hz)]
    exact (hs z hz).1

end Cover

end Continuation

namespace Narrow

variable (h : Narrow v k F w Y G)
include h

lemma frame_at (hp : p ∈ collar v Y G) : Framed v k F w p :=
  (h.face hp).self_of_nhds.toFramed

lemma cont : ContinuousOn F (collar v Y G) :=
  fun _ hp => (h.frame_at hp).cd.continuousAt.continuousWithinAt

lemma ker (hp : p ∈ collar v Y G) : ∀ x, fderiv ℝ F p x = 0 → x = 0 := by
  have hd := (h.frame_at hp).tripod.det
  rw [← mulVec_injective_iff_det_ne, mulVec_injective_iff] at hd
  simpa only [jacmat_mulVec] using hd

lemma Y_eq (hp : p ∈ wedge v.m v.R) : Y p = static v p 0 := by
  rw [← (h.post_ok.wedge hp).self_of_nhds, (h.on_wedge hp).self_of_nhds.1]

variable [Static.API]

lemma closed : IsClosed (collar v Y G) :=
  ContinuousOn.preimage_isClosed_of_isClosed
    (fun _ hp => (h.post_ok.cd hp).continuousAt.continuousWithinAt)
    h.toReady.toOk.toStart.closed isClosed_Iic

/-- On the noncompact part, the image is cut out by membership
of the formal bend-inverse together with a lower radius bound. -/
private lemma wedge_image {D} (hc : IsClosed D) (hd : D ⊆ wedge v.m v.R) :
    IsClosed (F '' D) := by
  let K := {X : V 4 | v.R ≤ rad (sp X)}
  have he : F '' D = K ∩ static v ⁻¹' D := by
    ext X
    constructor
    · rintro ⟨p,hp,rfl⟩
      rw [(h.on_wedge (hd hp)).self_of_nhds.1]
      change v.R ≤ _ ∧ static v (static v p) ∈ D
      rw [static, sp_bend, bend_bend]
      exact ⟨(hd hp).1, hp⟩
    · rintro ⟨-,hp⟩
      exact ⟨_,hp, (h.on_wedge (hd hp)).self_of_nhds.1.trans (bend_bend ..)⟩
  rw [he]
  have hk : IsClosed K := isClosed_le continuous_const (continuous_rad.comp continuous_sp)
  exact ContinuousOn.preimage_isClosed_of_isClosed
    (fun _ hx => (Static.API.bend_cd _ (h.outer hx)).continuousAt.continuousWithinAt) hk hc

lemma cover : Cover F (collar v Y G) (strip v G) where
  charts _ hp := local_chart (plus_ne 20 (by decide)) (h.frame_at hp).cd (h.ker hp)
  exact_shape _ hp := by
    filter_upwards [h.face hp] with q hq
    rw [collar, strip, mem_ofPred, mem_ofPred, hq.shape, ← hq.height, mem_Icc,
      and_iff_right hq.tripod.sp_ne, T, Function.comp_apply, and_assoc, and_assoc,
      and_comm (a := t _ ≤ _)]
  closed D hd := by
    let E := collar v Y G ∩ D
    have he : collar v Y G ∩ D = v.core ∩ E ∪ wedge v.m v.R ∩ E := by
      rw [← union_inter_distrib_right]
      exact (inter_eq_self_of_subset_right (fun _ hp => hp.1.1)).symm
    have hc : IsClosed E := h.closed.inter hd
    rw [he, image_union]
    exact ((h.compact_core.inter_right hc).image_of_continuousOn
      (h.cont.mono (fun _ hp => hp.2.1))).isClosed.union
      (h.wedge_image ((closed_wedge h.future.mass h.future.radius).inter hc)
        inter_subset_left)

lemma tail_lift {X : V 4} (hx : 10 * v.R ≤ rad (sp X)) (hy : X 0 ∈ Icc 0 G) :
    static v X ∈ wedge v.m v.R ∧ static v X ∈ collar v Y G ∧ F (static v X) = X := by
  have hw := h.wedge_tail X hx
    ⟨hy.1, (hy.2.trans h.width_gate.2.le).trans (by norm_num)⟩
  have he : static v (static v X) = X := bend_bend ..
  exact ⟨hw, ⟨Or.inr hw, by rw [h.Y_eq hw, he]; exact hy.2⟩,
    (h.on_wedge hw).self_of_nhds.1.trans he⟩

lemma tail_one : ∃ r : ℝ, ∀ X : V 4, r ≤ rad (sp X) → X 0 ∈ Icc 0 G →
    OneLift F (collar v Y G) X := by
  obtain ⟨a,ha⟩ := (h.compact_core.inter_right h.closed).bddAbove_image
    ((continuous_rad.comp continuous_sp).comp_continuousOn (h.cont.mono inter_subset_right))
  refine ⟨max (10 * v.R) (a + 1), fun X hx hy =>
    ⟨_, (h.tail_lift ((le_max_left ..).trans hx) hy).2, ?_⟩⟩
  rintro p ⟨hp, rfl⟩
  rcases hp.1 with hc|hw
  · have hl : rad (sp (F p)) ≤ a := ha ⟨_, ⟨hc,hp⟩,rfl⟩
    exact ((lt_add_one a).not_ge (((le_max_right ..).trans hx).trans hl)).elim
  · rw [(h.on_wedge hw).self_of_nhds.1]
    exact (bend_bend ..).symm

/-- Exactly one lift by continuation from large radii along a half-line. -/
lemma one (X : V 4) (hx : X ∈ strip v G) : OneLift F (collar v Y G) X := by
  let r := rad (sp X)
  have hr : 0 < r := rad_pos_iff.mpr hx.1
  let c (s : ℝ) := tx (X 0) (s • dir (sp X))
  have he : c r = X := by simp [c,r]
  have hc : Continuous c := continuous_const.tx (continuous_id.smul continuous_const)
  have hcr (s : ℝ) (hs : r ≤ s) : rad (sp (c s)) = s := by
    unfold c
    rw [sp_tx, rad_smul, rad_dir hx.1, mul_one, abs_of_pos (hr.trans_le hs)]
  have hs : c '' Ici r ⊆ strip v G := by
    rintro _ ⟨s, hs, rfl⟩
    rw [strip, mem_ofPred, ← rad_pos_iff, t, hcr s hs]
    exact ⟨hr.trans_le hs, hx.2.1,
      (neg_le_neg (Real.log_le_log hr hs)).trans hx.2.2⟩
  obtain ⟨a,ha⟩ := h.tail_one
  have hma := le_max_left r a
  apply (h.cover.one (isPreconnected_Ici.image _ hc.continuousOn) hs
    (show c (max r a) ∈ _ from ⟨_,hma,rfl⟩) ⟨r,self_mem_Ici,he⟩).mp
  exact ha _ (by rw [hcr _ hma]; exact le_max_right ..) hx.2.1

end Narrow

/-! ## Changing the metric -/

structure Draft (d : Chart) (v : Kite) (k : ℕ) : Prop where
  n : Narrow v k d.Δ d.w d.Y d.G₀
  source : d.collar v ⊆ d.Δ.source
  target : d.strip v ⊆ d.Δ.target
  maps : MapsTo d.Δ (d.collar v) (d.strip v)
  inv_maps : MapsTo d.Δ.symm (d.strip v) (d.collar v)
  href (X) : d.href X =
    (d.w (d.Δ.symm X))⁻¹ ^ 2 • Coord.pullback d.Δ.symm v.c.g X

lemma Ready.draft [Static.API] [Quiet.EdgeAPI] [Eikonal.API]
    (h : Ready v k) : ∃ d, Draft d v k := by
  obtain ⟨F, w, hf⟩ := h.splice
  obtain ⟨Y, G, hn⟩ := hf.narrow
  obtain ⟨e, rfl, hs, ht, hm, hm'⟩ := hn.cover.chart hn.one
  exact ⟨⟨G, Y, e, w, fun X => (w (e.symm X))⁻¹ ^ 2 • Coord.pullback e.symm v.c.g X⟩,
    hn, hs, ht, hm, hm', fun _ => rfl⟩

namespace Draft

variable {d : Chart} {X : V 4} (h : Draft d v k)
include h

lemma cd_inv (hx : X ∈ d.strip v) :
    ContDiffAt ℝ (k + 20 : ℕ) d.Δ.symm X := by
  have hp := h.inv_maps hx
  rw [← d.Δ.right_inv (h.target hx)]
  exact cd_symm _ (plus_ne 20 (by decide)) (h.source hp)
    (h.n.frame_at hp).cd (h.n.ker hp)

lemma bridge (hp : p ∈ d.collar v) :
    ∀ᶠ q in 𝓝 p, Bridge v.c.g d.Δ q (d.w q ^ 2) (d.href (d.Δ q)) := by
  have hc := (h.n.frame_at hp).cd.continuousAt
  filter_upwards [h.n.face hp, (h.n.vacuum hp.1).self_of_nhds.sliced,
    d.Δ.open_source.mem_nhds (h.source hp),
    hc.eventually ((h.cd_inv (h.maps hp)).eventually (cast_ne _))]
    with q hf hs hq hi
  refine ⟨hf.tripod.toBase, hs, pow_pos hf.pos _, ?_⟩
  have he : d.Δ.symm ∘ d.Δ =ᶠ[𝓝 q] id := d.Δ.eventually_left_inverse hq
  rw [h.href, Coord.pullback, d.Δ.left_inv hq, smul_pull, inv_pow,
    smul_inv_smul₀ (pow_ne_zero _ hf.pos.ne'), ← pull_mul,
    ← jacmat_comp (hi.differentiableAt (plus_ne 20 (by decide))) hf.tripod.diff,
    he.jacmat_eq, jacmat_id, pull_one]

lemma physical (hp : p ∈ d.collar v) :
    v.c.physical =ᶠ[𝓝 p] Coord.pullback d.Δ (Far.phys d.href) := by
  filter_upwards [h.n.face hp, h.bridge hp] with q hf hb
  rw [Cartan.Cap.physical, hb.eq, hf.relates, Coord.pullback, Far.phys,
    _root_.mul_inv_rev, mul_pow, inv_pow (d.w q), mul_smul,
    inv_smul_smul₀ (pow_ne_zero _ hf.pos.ne'), smul_pull]

lemma dn (hx : X ∈ d.strip v) :
    ∀ᶠ x in 𝓝 X, DN (d.href x) x ∧ (x 0 = 0 → N (d.href x) x = -x) := by
  rw [← d.Δ.right_inv (h.target hx), ← d.Δ.map_nhds_eq (h.source (h.inv_maps hx)), eventually_map]
  filter_upwards [h.n.face (h.inv_maps hx), h.bridge (h.inv_maps hx)] with q hf hb
  have hd := hb.dn hf.tripod
  exact ⟨hd, fun hz => (hb.radial_iff hd).mp
    (hf.tripod.transU (neg_eq_zero.mpr (y_eq_zero.mpr hz)))⟩

lemma cd_ref (hx : X ∈ d.strip v) : ContDiffAt ℝ (k + 19 : ℕ) d.href X := by
  have hi := h.cd_inv hx
  have hi' := hi.of_le (cast_order (by omega : k+19 ≤ k+20))
  have hp := h.inv_maps hx
  have hv := (h.n.vacuum hp.1).self_of_nhds
  have hf := h.n.frame_at hp
  rw [funext h.href]
  exact ((((hf.cd_w.of_le (cast_order (by omega))).comp X hi').inv hf.pos.ne').pow _).smul
    (((hv.cd_g.of_le (cast_order (by omega))).comp X hi').pull (hi.jacmat le_rfl))

variable [Static.API]

lemma tail (hx : 10 * v.R ≤ rad (sp X)) (hy : X 0 ∈ Icc 0 d.G₀) :
    d.href =ᶠ[𝓝 X] Static.h v.m := by
  obtain ⟨hw,hp,he⟩ := h.n.tail_lift hx hy
  have hn : static v (static v X) 0 ≤ 1/10 := by
    rw [static, bend_bend]; exact hy.2.trans h.n.width_gate.2.le
  have hF : d.Δ =ᶠ[𝓝 (static v X)] static v :=
    (h.n.on_wedge hw).mono fun _ e => e.1
  rw [← he, ← d.Δ.map_nhds_eq (h.source hp), EventuallyEq, eventually_map]
  filter_upwards [h.bridge hp, h.n.edge_eq hw hn, hF.eventuallyEq_nhds, h.n.on_wedge hw]
    with q hb hg hf hw
  apply (pull_eq_iff hb.det).mp
  apply smul_right_injective _ hb.pos.ne'
  dsimp only
  rw [← hb.eq, hg.2, Coord.pullback, hf.jacmat_eq, hw.1, hw.2]

lemma ok [Quiet.EdgeAPI] (hr : Ref k d.href d.G₀ (v.a / 2)) :
    d.Ok v k where
  small := ⟨h.n.width_gate.1, h.n.width_gate.2.trans (by norm_num)⟩
  ref_far := hr
  tail := ⟨_, fun _ => h.tail⟩
  cd_Y := h.n.post_ok.cd
  nonneg hp := (h.n.post_ok.sign hp).nonneg.mpr (h.n.nonneg hp)
  sign := h.n.post_ok.sign
  chamber := h.n.post_ok.chamber
  inner := h.n.post_ok.inner
  shelf hp := by
    filter_upwards [h.n.post_ok.wedge hp, h.n.on_wedge hp] with q he hw
    rw [← he, hw.1]; rfl
  temporal {p} hp hy := by
    have he : -d.Y =ᶠ[𝓝 p] fun q => -d.Δ q 0 :=
      (h.n.face hp).mono fun _ hf => congrArg Neg.neg hf.height.symm
    change (Cone.ofSlice (v.c.g p)).temporal (grad (-d.Y) p)
    rw [grad_congr he]
    exact (h.bridge hp).self_of_nhds.temporal (h.n.frame_at hp).tripod
      ((h.n.face hp).self_of_nhds.height.symm ▸ hy)
  source := h.source
  target := h.target
  maps := h.maps
  maps_symm := h.inv_maps
  cd hp := (h.n.frame_at hp).cd.of_le (cast_order (by omega))
  det hp := (h.n.frame_at hp).tripod.det
  cd_symm hx := (h.cd_inv hx).of_le (cast_order (by omega))
  height hp := (h.n.face hp).mono fun _ => Face.height
  label hp hk := (Narrow.marks h.n hp hk).1
  low hp hk ha :=
    (cd_T (h.n.frame_at hp).tripod.sp_ne (h.n.frame_at hp).cd).continuousAt.eventually
      (gt_mem_nhds ((Narrow.marks h.n hp hk).2 ha))
  static {p} hp hw := by
    have hy : static v p 0 ≤ 1 := by
      rw [← h.n.Y_eq hw]; exact (hp.2.trans h.n.width_gate.2.le).trans (by norm_num)
    have ht : T d.Δ p < -(v.a / 2) := by
      rw [T, Function.comp_apply, (h.n.on_wedge hw).self_of_nhds.1]
      exact h.n.toReady.low hw hy
    filter_upwards [h.n.on_wedge hw,
      (cd_T (h.n.frame_at hp).tripod.sp_ne (h.n.frame_at hp).cd).continuousAt.eventually
        (gt_mem_nhds ht)] with q he ht
    exact ⟨he.1, ht⟩
  cd_w hp := (h.n.frame_at hp).cd_w.of_le (cast_order (by omega))
  relates hp := by
    filter_upwards [h.n.face hp, h.bridge hp] with q hf hb
    exact ⟨hf.pos, hb.eq, hf.relates⟩
  physical hp _ := h.physical hp

end Draft

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Optics
