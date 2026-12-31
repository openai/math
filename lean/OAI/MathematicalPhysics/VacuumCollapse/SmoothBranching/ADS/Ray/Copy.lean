module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.Join
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic

/-!
# Copying marker information

In the construction of the composite pieces and their transfer to the
greatest development (ADl, ADm), we only use the conformal geometry
for rays and sheets. A ray copies as a null arc: its acceleration in
the new conformal metric may be nonzero but is parallel to the ray
before reaching the wall. We also record a restriction property,
allowing us to count such rays in the causal past of their endpoints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix

variable {M N : Mfd 4} {W : Wall M} {X : Wall N} {K : Set M} {L : Set N}
  {p q : Tangent M} {k : ℕ∞ω}

lemma restrict [Lor.GeoAPI] [Lor.PathCalc] {L : Set M}
    (h : Link W K p q) (hw : W.Around k K)
    (hL : ∀ x ∈ K, W.h.Causal K x q.base → x ∈ L) : Link W L p q := by
  obtain ⟨_, hK, hr⟩ := regularAround hw
  obtain ⟨l, T, hT, γ, g, m, f, rfl, e, v⟩ := h
  have path := g.causalOn_of hr (fun _ ht => hK (m _ ht)) ordConnected_Icc
    (left_mem_Icc.mpr hT.le) l.1
  refine ⟨l, T, hT, γ, g, fun t ht => hL _ (m _ ht) ?_, f, rfl, e, v⟩
  rw [← e]
  exact path.causal_of_le (fun _ hs => m _ hs) ht.2 (Icc_subset_Icc_left ht.1)

/-! ## Conformal changes -/

/-- Connection difference on a null vector. -/
lemma connection [ConformalAPI] {g g' : M → Mat 4 4} {x : M} {v : V 4}
    (hg : M.IsMetricAt 1 g x) (hg' : M.IsMetricAt 1 g' x)
    {u : M → ℝ} (hu : CdAt M line 1 u x) (hne : u x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, g' y = u y ^ 2 • g y)
    (hv : bil (g x) v v = 0) :
    ∃ r : ℝ, M.pchrist g' x v v - M.pchrist g x v v = r • v := by
  let e := M.chart x
  have eq : e.symm (e x) = x := e.left_inv (M.mem x)
  have cd := cdAt_chart_symm (M.reg_one x) (M.mem x)
  have hc : ContDiffAt ℝ 1 (u ∘ e.symm) (e x) :=
    (cdAt_iff_contDiffAt (flat 4) line).mp
      (CdAt.comp (N := M) _ (by rwa [eq]) cd)
  have ne : (u ∘ e.symm) (e x) ≠ 0 := by rwa [Function.comp_apply, eq]
  have ee : ∀ᶠ y in 𝓝 (e x), M.inChart g' e y =
      (u ∘ e.symm) y ^ 2 • M.inChart g e y := by
    have t : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have c : ContinuousAt e.symm (e x) := cd.continuousAt
      rwa [ContinuousAt, eq] at c
    filter_upwards [t.eventually he] with y hy
    unfold Mfd.inChart Mfd.pullback
    rw [hy, Function.comp_apply, smul_pull]
  have d := hg'.coord.conformal_christApply hg.coord hc ne ee v v
  rw [Mfd.inChart_center, he.self_of_nhds, smul_bil, hv, mul_zero, zero_smul, sub_zero,
    ← add_smul] at d
  unfold Mfd.pchrist
  rw [← inv_smul_smul₀ ne (_ - _), d, ← mul_smul]
  exact ⟨_, rfl⟩

/-- Data from a copy. We expose just what is used with markers: metric
conformality, with time orientation, and the matching of wall markings
and defining functions (including the first differential there). -/
structure Transfer (W : Wall M) (X : Wall N) (k : ℕ∞ω) (U : Set M)
    (i : M → N) (u : M → ℝ) : Prop where
  source : W.Around k U
  target : X.Around k (i '' U)
  cd : ∀ x ∈ U, CdAt M N k i x
  det : ∀ x ∈ U, (jac M N i x).det ≠ 0
  pos : ∀ x ∈ U, 0 < u x
  scale : ∀ x ∈ U, CdAt M line 1 u x
  pull : ∀ x ∈ U, M.pullback N i X.h.mat x = u x ^ 2 • W.h.mat x
  orientation : ∀ x ∈ U, ∀ v,
    X.h.causal (i x) (jac M N i x *ᵥ v) ↔ W.h.causal x v
  physical : ∀ x ∈ U, X.Ω (i x) = u x * W.Ω x
  nhds : ∀ x ∈ U, 0 < W.Ω x → U ∈ 𝓝 x
  mark : ∀ x ∈ U, W.Ω x = 0 → X.mark (i x) = W.mark x
  defining : ∀ x ∈ U, W.Ω x = 0 →
    jac N line X.Ω (i x) * jac M N i x = u x • jac M line W.Ω x

variable {U : Set M} {i : M → N} {u : M → ℝ}

namespace Transfer

variable (h : Transfer W X k U i u) {x : M}
include h

lemma low : 2 ≤ k := around_low h.source
lemma one : 1 ≤ k := le_trans (by decide) h.low

lemma cd1 (hx : x ∈ U) : CdAt M N 1 i x := (h.cd x hx).of_le h.one

lemma phys (hx : x ∈ U) : 0 < X.Ω (i x) ↔ 0 < W.Ω x := by
  rw [h.physical x hx, mul_pos_iff_of_pos_left (h.pos x hx)]

lemma face (hx : x ∈ U) (he : W.Ω x = 0) : X.Ω (i x) = 0 := by
  rw [h.physical x hx, he, mul_zero]

lemma injective (hx : x ∈ U) : Function.Injective (jac M N i x).mulVec :=
  mulVec_injective_iff_det_ne.mpr (h.det x hx)

lemma conf (hx : x ∈ U) (v w : V 4) :
    bil (X.h.mat (i x)) (jac M N i x *ᵥ v) (jac M N i x *ᵥ w) =
      u x ^ 2 * bil (W.h.mat x) v w := by
  rw [← bil_pull]
  change bil (M.pullback N i X.h.mat x) v w = _
  rw [h.pull x hx, smul_bil]

lemma push_sign (hx : x ∈ U) (he : W.Ω x = 0) {v : V 4}
    (hs : (jac M line W.Ω x *ᵥ v) 0 < 0) :
    (jac N line X.Ω (i x) *ᵥ (jac M N i x *ᵥ v)) 0 < 0 := by
  rw [Matrix.mulVec_mulVec, h.defining x hx he, Matrix.smul_mulVec]
  exact mul_neg_of_pos_of_neg (h.pos x hx) hs

lemma light (hp : p.base ∈ U) :
    Light X (tangentMap M N i p) ↔ Light W p := by
  have nz : jac M N i p.base *ᵥ p.vec ≠ 0 ↔ p.vec ≠ 0 :=
    not_congr ⟨fun e => h.injective hp (e.trans (Matrix.mulVec_zero _).symm),
      fun e => by rw [e, Matrix.mulVec_zero]⟩
  simp only [Light, Lor.IsCausal, tangentMap, Lor.normSq,
    h.orientation _ hp, h.conf hp, nz,
    mul_eq_zero_iff_left (pow_ne_zero 2 (h.pos _ hp).ne')]

lemma lift (hx : x ∈ U) (r : Tangent N) (he : i x = r.base) (hl : Light X r) :
    ∃ p, p.base = x ∧ tangentMap M N i p = r ∧ Light W p := by
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_det_ne.mpr (h.det x hx) r.vec
  have e : tangentMap M N i ⟨x, v⟩ = r := Tangent.ext he hv
  exact ⟨_, rfl, e, (h.light hx).mp (e.symm ▸ hl)⟩

variable {z : cyl} {a F : cyl → M}

lemma space (hz : a z ∈ U) (ha : Space W a z) : Space X (i ∘ a) z := by
  refine ⟨(h.cd1 hz).comp z ha.cd, ?_, (h.phys hz).mpr ha.phys⟩
  unfold Lor.first Mfd.pullback
  rw [jac_comp _ (h.cd1 hz) ha.cd, pull_mul]
  change Matrix.PosDef (SmoothBranching.pull (M.pullback N i X.h.mat (a z)) _)
  rw [h.pull _ hz, smul_pull]
  obtain ⟨sym, pos⟩ := posDef_iff_bil.mp ha.posDef
  refine posDef_iff_bil.mpr ⟨sym.smul _, fun v hv => ?_⟩
  rw [smul_bil]
  exact mul_pos (pow_pos (h.pos _ hz) _) (pos hv)

/-! ## Rays -/

lemma latch {s : Stamp} (hp : p.base ∈ U) (hl : Latch W a s p) :
    Latch X (i ∘ a) s (tangentMap M N i p) := by
  have hs : a s.1 ∈ U := hl.base ▸ hp
  obtain ⟨c, hc, e⟩ := hl.momentum
  refine ⟨h.space hs hl.space, congrArg i hl.base, _,
    mul_pos (pow_pos (h.pos _ hp) 2) hc, fun v => ?_⟩
  simp only [tangentMap]
  rw [jac_comp _ (h.cd1 hs) hl.space.cd, ← hl.base, ← Matrix.mulVec_mulVec,
    h.conf hp, e, mul_neg, mul_assoc]

lemma hit {A : Set cyl} (hp : p.base ∈ U) (hr : Hit W A p) :
    Hit X A (tangentMap M N i p) :=
  ⟨h.face hp hr.1, h.push_sign hp hr.1 hr.2.1,
    show X.mark (i p.base) ∈ A from (h.mark _ hp hr.1).symm ▸ hr.2.2⟩

section

variable [ConnectAPI] [ConformalAPI]

lemma accel {c : ℝ → M} {v : ℝ → V 4} {I : Set ℝ} {t : ℝ}
    (hc : M.HasCovWithinAt W.h.mat c v (v t) 0 I t)
    (hx : c t ∈ U) (hw : M.IsMetricAt 1 W.h.mat (c t))
    (hx' : N.IsMetricAt 1 X.h.mat (i (c t)))
    (hn : bil (W.h.mat (c t)) (v t) (v t) = 0) :
    ∃ w, N.HasCovWithinAt X.h.mat (i ∘ c) (fun s => jac M N i (c s) *ᵥ v s)
      (jac M N i (c t) *ᵥ v t) w I t ∧
      (0 < W.Ω (c t) → ∃ r : ℝ, w = r • (jac M N i (c t) *ᵥ v t)) := by
  let g := M.pullback N i X.h.mat
  let w := M.pchrist g (c t) (v t) (v t) - M.pchrist W.h.mat (c t) (v t) (v t)
  have cov : M.HasCovWithinAt g c v (v t) w I t := by
    refine ⟨hc.hasVel, ?_⟩
    rw [show w - _ = 0 - M.pchrist W.h.mat (c t) (v t) (v t)
        from by unfold w; rw [sub_right_comm, sub_self]]
    exact hc.hasDeriv
  have cd := (h.cd _ hx).of_le h.low
  refine ⟨_, cov.map cd (h.det _ hx) hx' .rfl, fun hp => ?_⟩
  obtain ⟨r, e⟩ : ∃ r : ℝ, w = r • v t :=
    connection hw (hx'.pullback cd (h.det _ hx))
      (h.scale _ hx) (h.pos _ hx).ne'
      (Eventually.mono (h.nhds _ hx hp) (fun y hy => h.pull y hy)) hn
  exact ⟨r, by rw [e, Matrix.mulVec_smul]⟩

variable [ParallelAPI] [Lor.GeoAPI]

lemma link (hl : Link W K p q) (hK : K ⊆ U) (hm : MapsTo i K L) :
    Link X L (tangentMap M N i p) (tangentMap M N i q) := by
  obtain ⟨O, hU, hr⟩ := regularAround h.source
  obtain ⟨P, hP, hr'⟩ := regularAround h.target
  obtain ⟨lp, T, hT, hf, r, rp, e⟩ :=
    (link_iff_flow hr (hK.trans hU)).mp hl
  let c := W.h.pos O p
  let v (t : ℝ) := jac M N i (c t) *ᵥ (W.h.flow O p t).vec
  have cu {t : ℝ} (ht : t ∈ Icc 0 T) : c t ∈ U := hK (hf t ht).2.1
  have cp {t : ℝ} (ht : t ∈ Icc 0 T) : i (c t) ∈ P := hP (mem_image_of_mem i (cu ht))
  have light {t : ℝ} (ht : t ∈ Icc 0 T) := lp.flow hr (hf t ht).1
  have light' {t : ℝ} (ht : t ∈ Icc 0 T) := (h.light (cu ht)).mpr (light ht)
  have arc : Arc X P (i ∘ c) v 0 T := by
    refine ⟨hr', fun _ ht => cp ht, hT, ?_, fun _ ht => (light' ht).2.2,
      fun _ ht => (light' ht).2.1, ?_⟩
    · intro t ht
      exact ((h.cd1 (cu ht)).comp t ((hf t ht).1.cdAt_path_one hr)).cdWithinAt
    · have geo : W.h.GeoOn (W.h.flow O p) (Icc 0 T) :=
        (hr.geoOn_flow p).mono (fun t ht => (hf t ht).1)
      intro t ht
      obtain ⟨w, cov, av⟩ := h.accel (geo t ht) (cu ht)
        (metricOne hr (hU (cu ht))) (metricOne hr' (cp ht)) (light ht).2.1
      exact ⟨w, cov, fun hi => av ((hf t ht).2.2 hi.2)⟩
  have ph (t : ℝ) (ht : t ∈ Ico 0 T) : 0 < X.Ω (i (c t)) :=
    let ht' := Ico_subset_Icc_self ht
    (h.phys (cu ht')).mpr ((hf t ht').2.2 ht.2)
  have l : Link X L (tangentMap M N i (W.h.flow O p 0))
      (tangentMap M N i (W.h.flow O p T)) :=
    (arc.link (inter_subset_left (t := L))
      (fun t ht => ⟨cp ht, hm (hf t ht).2.1⟩) ph
      (light' (left_mem_Icc.mpr hT.le)).1).mono inter_subset_right
  rw [Lor.flow_zero, e, tangentMap_smul] at l
  exact l.rescale_end rp rfl

variable {S S' : Set Stamp} {A : Set cyl} {B : Set (V 3)}
  {e : V 3 → M} {b : cyl → M}

lemma feed (hf : Feed W K e B a S) (hK : K ⊆ U) (hm : MapsTo i K L) :
    Feed X L (i ∘ e) B (i ∘ a) S := by
  refine ⟨hm.comp hf.1, ?_⟩
  rintro r ⟨y, hy, eq⟩ lr
  obtain ⟨p, ep, rfl, lp⟩ := h.lift (hK (hf.1 hy)) r eq lr
  obtain ⟨_, l, s, hs, latch⟩ := hf.2 p ⟨y, hy, ep.symm⟩ lp
  exact ⟨_, h.link l hK hm, s, hs, h.latch (hK l.end_mem) latch⟩

lemma lit (hf : Lit W K e B A) (hK : K ⊆ U) (hm : MapsTo i K L) :
    Lit X L (i ∘ e) B A := by
  refine ⟨hm.comp hf.1, ?_⟩
  rintro r ⟨y, hy, eq⟩ lr
  obtain ⟨p, ep, rfl, lp⟩ := h.lift (hK (hf.1 hy)) r eq lr
  obtain ⟨_, l, hit⟩ := hf.2 p ⟨y, hy, ep.symm⟩ lp
  exact ⟨_, h.link l hK hm, h.hit (hK l.end_mem) hit⟩

lemma across (hf : Across W K a S b S') (hK : K ⊆ U) (hm : MapsTo i K L) :
    Across X L (i ∘ a) S (i ∘ b) S' := by
  intro s hs
  obtain ⟨_, _, p, l, s', hs', q⟩ := hf s hs
  exact ⟨_, _, h.latch (hK l.start_mem) p, h.link l hK hm, s', hs', h.latch (hK l.end_mem) q⟩

lemma shine (hf : Shine W K a S A) (hK : K ⊆ U) (hm : MapsTo i K L) :
    Shine X L (i ∘ a) S A := by
  intro s hs
  obtain ⟨_, _, p, l, q⟩ := hf s hs
  exact ⟨_, _, h.latch (hK l.start_mem) p, h.link l hK hm, h.hit (hK l.end_mem) q⟩

end

/-! ## Sheets -/

lemma push_dot (hz : F z ∈ U) (hc : CdAt cyl M 1 F z) :
    dot (i ∘ F) z = jac M N i (F z) *ᵥ dot F z := by
  rw [dot, dot, jac_comp _ (h.cd1 hz) hc, Matrix.mulVec_mulVec]

lemma ruled (hz : F z ∈ U) (hc : CdAt cyl M 1 F z) (hr : Ruled W F z) :
    Ruled X (i ∘ F) z := by
  intro v
  rw [h.push_dot hz hc, jac_comp _ (h.cd1 hz) hc, ← Matrix.mulVec_mulVec,
    Function.comp_apply, h.conf hz, hr, mul_zero]

lemma snap (hz : Snap W K k F z) (hK : K ⊆ U) (hm : MapsTo i K L) :
    Snap X L k (i ∘ F) z := by
  have cu := hK hz.mem
  have hc := hz.cd.of_le h.one
  refine ⟨hm hz.mem, (h.cd _ cu).comp z hz.cd, ?_, ?_, h.ruled cu hc hz.ruled, ?_⟩
  · intro v w e
    rw [jac_comp _ (h.cd1 cu) hc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at e
    exact hz.inj (h.injective cu e)
  · have e : phase (i ∘ F) z = tangentMap M N i (phase F z) :=
      Tangent.ext rfl (h.push_dot cu hc)
    rw [e]
    exact (h.light cu).mpr hz.light
  · intro hp
    have hp' := (h.phys cu).mp hp
    filter_upwards [hc.continuousAt.eventually (h.nhds _ cu hp'),
      hc.eventually reg_cyl M.reg_one (by decide),
      hz.germ hp'] with y hy hc hr using h.ruled hy hc hr

lemma sheet (hs : Sheet W K k F) (hK : K ⊆ U) (hm : MapsTo i K L) :
    Sheet X L k (i ∘ F) :=
  .of_snap (fun _ hz => h.snap (hs.snap hz) hK hm)
    (fun z hz => (h.phys (hK (hs.maps z (Ico_subset_Icc_self hz)))).mpr (hs.phys z hz))

variable {b : cyl → M} {d d' δ : sph 2 → ℝ} {β : cyl → cyl}

lemma cut {t : ℝ} {f : sph 2 → sph 2} (hs : Sheet W K k F)
    (hc : Cut W F t f a d) (ht : t ∈ Icc 0 1) (hf : Function.Surjective f) (hK : K ⊆ U) :
    Cut X (i ∘ F) t f (i ∘ a) d := by
  have mf (x : sph 2) := hK (hs.maps (t, x) ht)
  have ma (y : sph 2) : a (d y, y) ∈ U := by
    obtain ⟨x, rfl⟩ := hf y
    exact hc.eqn x ▸ mf x
  refine ⟨hc.cd, fun x => h.space (ma x) (hc.space x),
    fun x => congrArg i (hc.eqn x), fun x => ?_⟩
  rw [h.push_dot (mf x) ((hs.cd _ ht).of_le h.one),
    h.push_dot (ma (f x)) (hc.space _).cd, ← hc.eqn x,
    Function.comp_apply, h.conf (mf x)]
  exact mul_neg_of_pos_of_neg (pow_pos (h.pos _ (mf x)) _) (hc.sign x)

lemma dock (hs : Sheet W K k F) (hd : Dock W F β δ) (hK : K ⊆ U) :
    Dock X (i ∘ F) β δ := by
  have ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have m (x : sph 2) := hK (hs.maps (1, x) ht)
  refine ⟨fun x => h.face (m x) (hd.face x), fun x => ?_, ?_⟩
  · rw [h.push_dot (m x) ((hs.cd _ ht).of_le h.one)]
    exact h.push_sign (m x) (hd.face x) (hd.sign x)
  · rw [← hd.cut]
    exact congrArg range (funext fun x => congrArg β (h.mark _ (m x) (hd.face x)))

lemma sail (hs : Sail W K k a d b d') (hK : K ⊆ U) (hm : MapsTo i K L) :
    Sail X L k (i ∘ a) d (i ∘ b) d' := by
  obtain ⟨_, s, l, f, hf, sf, r⟩ := hs
  exact ⟨_, h.sheet s hK hm, h.cut s l ⟨le_rfl, zero_le_one⟩ Function.surjective_id hK, f,
    hf, sf, h.cut s r ⟨zero_le_one, le_rfl⟩ sf hK⟩

lemma land (hs : Land W K k a d β δ) (hK : K ⊆ U) (hm : MapsTo i K L) :
    Land X L k (i ∘ a) d β δ := by
  obtain ⟨_, s, l, r⟩ := hs
  exact ⟨_, h.sheet s hK hm, h.cut s l ⟨le_rfl, zero_le_one⟩ Function.surjective_id hK,
    h.dock s r hK⟩

end Transfer

/-! ## Provider -/

lemma transfer (h : W.Copy X k K i) :
    ∃ U u, K ⊆ U ∧ Transfer W X k U i u := by
  obtain ⟨U, T, hw, hx, hK, emb⟩ := h
  have m := emb.toImm
  obtain ⟨u, cd, conf⟩ := m.conformal hw.toBasic hx.toBasic
  have cu {x} (h : x ∈ U) := (cd.cdAt h).of_le hw.one_le
  refine ⟨U, u, hK, {
    source := ⟨U, hw, Subset.rfl⟩
    target := ⟨T, hx, (m.maps hw.toBasic).image_subset⟩
    cd := fun _ h => (m.cdNear.cdAt h).of_le (le_self_add ..)
    det := m.det
    pos := fun x h => (conf x h).1
    scale := fun _ h => cu h
    pull := fun x h => congrArg Cone.g (conf x h).2.2
    orientation := fun _ h _ => m.causal_iff hw.toBasic hx.toBasic h
    physical := fun x h => (conf x h).2.1
    nhds := fun _ h hp => mem_interior_iff_mem_nhds.mp (hw.interior_iff.mpr ⟨h, hp⟩)
    mark := fun _ h e => m.mark ⟨h, e⟩
    defining := ?_
  }⟩
  intro x h e
  have ci := m.cdAt_one h
  have cl := (hw.cdNear.cdAt h).of_le hw.one_le
  have cr := (hx.cdNear.cdAt (m.maps hw.toBasic h)).of_le hx.one_le
  have eq : X.Ω ∘ i =ᶠ[𝓝[U] x] (fun y => u y * W.Ω y) := by
    filter_upwards [self_mem_nhdsWithin] with y hy using (conf y hy).2.1
  rw [← jac_comp _ cr ci, hw.jac_congr h (cr.comp x ci) ((cu h).mul cl) eq,
    (((cu h).hasJacAt le_rfl).mul (cl.hasJacAt le_rfl)).jac,
    e, zero_smul, add_zero]

/-- Provider for ray and sheet markers. -/
public theorem makeAPI [Lor.GeoAPI] [Lor.PathCalc] [ConnectAPI] [ParallelAPI]
    [VariationAPI] [ConformalAPI] : API where
  restrict := restrict
  of_sheet := link_row
  copy_feed h c m := by
    obtain ⟨_, _, s, t⟩ := transfer c
    exact t.feed h s m
  copy_across h c m := by
    obtain ⟨_, _, s, t⟩ := transfer c
    exact t.across h s m
  copy_shine h c m := by
    obtain ⟨_, _, s, t⟩ := transfer c
    exact t.shine h s m
  copy_lit h c m := by
    obtain ⟨_, _, s, t⟩ := transfer c
    exact t.lit h s m
  copy_sail h c m := by
    obtain ⟨_, _, s, t⟩ := transfer c
    exact t.sail h s m
  copy_land h c m := by
    obtain ⟨_, _, s, t⟩ := transfer c
    exact t.land h s m
  feed_across := feed_across
  feed_shine := feed_shine
  sail_sail := sail_sail
  sail_land := sail_land

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ray.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray
