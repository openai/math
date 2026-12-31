module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.LawBridgeWeb
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Following the horizon

The times when a generator lies in the compact web (and at the correct slice
time) form a compact set by ODE continuation, possibly a priori disconnected.
`Regular.germ` computes its germ: in particular it has no positive local minimum.
This characterises it as one closed interval from the bottom section to
the top section. Thus the flow relates these two sections bijectively.
For Lipschitz control in the top direction we use transversality once more,
via the implicit function theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Pulse.Old.Web
open SmoothBranching SmoothBranching.Extensions
open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

variable {w : Web} {p : V 4} {t s : ℝ}

variable {k : ℕ∞ω} {ι : Type} {l : Filter ι}

lemma tends_ray (h : Eikonal.Solution w.G w.h p) {W : ι → Web}
    (hG : TendsCAt k l (fun i => (W i).G) w.G p)
    (hh : TendsCAt (k + 1) l (fun i => (W i).h) w.h p) :
    TendsCAt k l (fun i => (W i).ray) w.ray p := by
  have gi := hG.post (contDiffAt_id.matrix_inv h.regular.sliced.det_ne)
  have dg : TendsCAt k l (fun i => grad (W i).h) (grad w.h) p := by
    exact .pi fun j => (hh.fderiv_right le_rfl).clm_apply (tendsCAt_fixed (c := Pi.single j 1))
  have dv := (gi.prodMk dg).post (contDiffAt_fst.matrix_mulVec contDiffAt_snd)
  exact ((dv.apply 0).inv h.optical_near.self_of_nhds.2.ne).smul dv

public lemma cd_ray (h : Eikonal.Solution w.G w.h p)
    (hG : ContDiffAt ℝ k w.G p) (hh : ContDiffAt ℝ (k + 1) w.h p) :
    ContDiffAt ℝ k w.ray p :=
  (tends_ray (l := (⊤ : Filter Unit)) (W := fun _ => w) h hG.tendsCAt hh.tendsCAt).contDiffAt

public lemma ray_time (ho : Bichar.Optical w.G w.h p) : w.ray p 0 = 1 :=
  inv_mul_cancel₀ ho.2.ne

public lemma ray_tangent (ho : Bichar.Optical w.G w.h p) : fderiv ℝ w.h p (w.ray p) = 0 := by
  dsimp only [ray, Eikonal.direction]
  rw [map_smul, ← grad_dot, ← bil, ho.1, smul_zero]

public lemma good (w : Web) : w.flow.Good := odeC_good _

public abbrev run (w : Web) (p : V 4) := w.flow.flow (p 0) p

public lemma hasDerivAt (ht : w.flow.Lives (p 0) p t) :
    HasDerivAt (w.run p) (w.ray (w.run p t)) t :=
  (odeC_good _).hasDerivAt ht

lemma flat {f : ℝ → ℝ} (h : ∀ᶠ s in 𝓝 t, HasDerivAt f 0 s) :
    ∀ᶠ s in 𝓝 t, f s = f t := by
  obtain ⟨a, b, ht, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun _ hx => (h hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (h hx).deriv) hs ht

lemma level_germ (ht : w.flow.Lives (p 0) p t)
    (h : Eikonal.Solution w.G w.h (w.run p t)) (he : w.run p t 0 = t) :
    ∀ᶠ s in 𝓝 t, w.run p s 0 = s ∧ w.h (w.run p s) = w.h (w.run p t) := by
  have hc := hasDerivAt ht
  have ev := (w.good.isOpen_life (p 0) p).mem_nhds ht
  have opt := hc.continuousAt.eventually h.optical_near
  have time : ∀ᶠ s in 𝓝 t, HasDerivAt (fun r => w.run p r 0 - r) 0 s := by
    filter_upwards [ev, opt] with s hs ho
    have hd : HasDerivAt (fun r => w.run p r 0) (w.ray (w.run p s) 0) s :=
      ((ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt hs))
    rw [ray_time ho] at hd
    rw [← sub_self (1 : ℝ)]
    exact hd.sub (hasDerivAt_id' s)
  have level : ∀ᶠ s in 𝓝 t, HasDerivAt (w.h ∘ w.run p) 0 s := by
    filter_upwards [ev, opt, hc.continuousAt.eventually (h.cd.eventually (by decide))]
      with s hs ho hd
    rw [← ray_tangent ho]
    exact (hd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt hs)
  filter_upwards [flat time, flat level] with s h1 h2
  exact ⟨sub_eq_zero.mp (h1.trans (sub_eq_zero.mpr he)), h2⟩

lemma sign {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d t) (hp : 0 < d) :
    ∀ᶠ s in 𝓝 t, f s ≤ f t ↔ s ≤ t := by
  have he := hd.tendsto_slope.eventually (lt_mem_nhds hp)
  filter_upwards [eventually_nhdsWithin_iff.mp he] with s hs
  rcases eq_or_ne s t with rfl | hn
  · simp
  have hs : 0 < slope f t s := hs hn
  rw [slope_def_field, div_pos_iff] at hs
  grind

public structure Hit (w : Web) (p : V 4) (t : ℝ) : Prop where
  lives : w.flow.Lives (p 0) p t
  mem : w.run p t ∈ w.K
  time : w.run p t 0 = t

namespace Regular
variable (h : w.Regular)
include h

lemma shape (hp : p ∈ w.K) : 0 ≤ p 0 ∧ w.h p = 0 ∧ w.f p ≤ 0 :=
  (h.local_iff hp).self_of_nhds.mp hp

public lemma nonneg (hp : p ∈ w.K) : 0 ≤ p 0 := (h.shape hp).1

lemma domain (hp : p ∈ w.K) : (t, p) ∈ w.flow.domain :=
  have s := h.solution hp
  (cd_ray s (k := 1) (s.regular.cd.of_le (by decide)) s.cd).comp (t, p)
    (f := Prod.snd) contDiffAt_snd

public lemma start (hp : p ∈ w.K) : w.Hit p (p 0) := by
  have e : w.run p (p 0) = p := Evolution.flow_self ..
  exact ⟨w.good.lives_refl (h.domain hp), e.symm ▸ hp, congrArg (fun q => q 0) e⟩

lemma compact_hits : IsCompact {t | w.Hit p t} := by
  refine (h.compact.image (continuous_apply (0 : Fin 4))).of_isClosed_subset ?_
    (fun t (ht : w.Hit p t) => ⟨_, ht.mem, ht.time⟩)
  apply isClosed_of_closure_subset
  rintro t ht
  let l := 𝓝[{s | w.Hit p s}] t
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht
  have ha : Tendsto id l (𝓝 t) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ev : ∀ᶠ s in l, w.Hit p s := eventually_mem_nhdsWithin
  have hl := w.good.lives_of_frequently_isCompact (ev.mono fun _ hx => hx.lives) ha h.compact
    (fun _ => h.domain) (ev.frequently.mono fun _ hx => hx.mem)
  have hc := (w.good.continuousAt_flow hl).tendsto.comp ha
  exact ⟨hl, h.compact.isClosed.mem_of_tendsto hc (ev.mono fun _ hx => hx.mem),
    tendsto_nhds_unique_of_eventuallyEq ((continuous_apply _).continuousAt.tendsto.comp hc) ha
      (ev.mono fun _ hx => hx.time)⟩

lemma germ (ht : w.Hit p t) :
    ∀ᶠ s in 𝓝 t, w.Hit p s ↔ 0 ≤ s ∧ (w.f (w.run p t) = 0 → s ≤ t) := by
  have sh := h.shape ht.mem
  have hc := hasDerivAt ht.lives
  have ev : ∀ᶠ s in 𝓝 t, w.f (w.run p s) ≤ 0 ↔ (w.f (w.run p t) = 0 → s ≤ t) := by
    rcases sh.2.2.lt_or_eq with hf | hf
    · filter_upwards [hc.continuousAt.eventually (h.inside ht.mem hf)] with s hs
      exact iff_of_true hs.le (fun he => (hf.ne he).elim)
    obtain ⟨cd, pos⟩ := h.face ht.mem hf
    filter_upwards [sign ((cd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ hc) pos]
      with s hs
    rw [← hf]
    exact hs.trans (imp_iff_right rfl).symm
  filter_upwards [(w.good.isOpen_life _ _).mem_nhds ht.lives, ev,
    hc.continuousAt.eventually (h.local_iff ht.mem),
    level_germ ht.lives (h.solution ht.mem) ht.time] with s hl hf hm he
  rw [he.1, he.2.trans sh.2.1, hf, and_iff_right rfl] at hm
  exact ⟨fun hs => hm.mp hs.mem, fun hh => ⟨hl, hm.mpr hh, he.1⟩⟩

lemma lower (ht : w.Hit p t) (hs : s ∈ Icc 0 t) : w.Hit p s := by
  obtain ⟨x, ⟨hx, hxs⟩, hmin⟩ :=
    ((h.compact_hits (p := p)).inter_right (isClosed_Ici (a := s))).exists_isLeast ⟨t, ht, hs.2⟩
  rcases (show s ≤ x from hxs).eq_or_lt with rfl | hl
  · exact hx
  obtain ⟨y, hy, hy', he⟩ := ((frequently_lt_nhds x).and_eventually
    ((lt_mem_nhds hl).and (h.germ hx))).exists
  exact (hy.not_ge (hmin ⟨he.mpr ⟨hs.1.trans hy'.le, fun _ => hy.le⟩, hy'.le⟩)).elim

lemma pos_hit (ht : w.Hit p t) : 0 ≤ t := ht.time ▸ h.nonneg ht.mem

public lemma last_of_top (ht : w.Hit p t) (hf : w.f (w.run p t) = 0)
    (hs : w.Hit p s) : s ≤ t := by
  by_contra! hlt
  obtain ⟨y, hy, hy', he⟩ := ((frequently_gt_nhds t).and_eventually
    ((gt_mem_nhds hlt).and (h.germ ht))).exists
  exact hy.not_ge ((he.mp (h.lower hs ⟨(h.pos_hit ht).trans hy.le, hy'.le⟩)).2 hf)

public lemma segment (hp : p ∈ w.K) (ht : t ∈ Icc 0 (p 0)) : w.Hit p t :=
  h.lower (h.start hp) ht

lemma reach (hp : p ∈ w.K) :
    ∃ γ, Eikonal.Reach w.G w.h 0 p γ ∧ MapsTo γ (uIcc 0 (p 0)) w.K := by
  have hh {s} (hs : s ∈ uIcc 0 (p 0)) := h.segment hp (by rwa [uIcc_of_le (h.nonneg hp)] at hs)
  exact ⟨w.run p, ⟨Evolution.flow_self .., fun _ hs => h.solution (hh hs).mem,
    fun _ hs => (hh hs).time, fun _ hs => hasDerivAt (hh hs).lives⟩, fun _ hs => (hh hs).mem⟩

public lemma cover (hp : p ∈ w.K) :
    ∃ q ∈ w.K, w.f q = 0 ∧ p 0 ≤ q 0 ∧ w.run q (p 0) = p := by
  obtain ⟨t, ht, hmax⟩ := h.compact_hits.exists_isGreatest ⟨p 0, h.start hp⟩
  change w.Hit p t at ht
  refine ⟨_, ht.mem, ?_, (hmax (h.start hp)).trans (le_of_eq ht.time.symm), ?_⟩
  · by_contra hn
    obtain ⟨s, hs, he⟩ := ((frequently_gt_nhds t).and_eventually (h.germ ht)).exists
    exact hs.not_ge (hmax (he.mpr ⟨(h.pos_hit ht).trans hs.le, fun hf => (hn hf).elim⟩))
  · rw [run, ht.time]
    exact w.good.flow_back ht.lives

public lemma zero (hp : p ∈ w.K) : w.Hit p 0 :=
  h.segment hp ⟨le_rfl, h.nonneg hp⟩

public lemma foot_run (hp : p ∈ w.K) (ht : w.Hit p t) :
    w.foot (w.run p t) = w.foot p := by
  rw [foot, ht.time]
  exact w.good.flow_flow ht.lives (h.zero hp).lives

lemma run_from (hp : p ∈ w.K) : w.run (w.foot p) (p 0) = p ∧ w.Hit (w.foot p) (p 0) := by
  have hz := h.zero hp
  have e : w.run (w.foot p) (p 0) = p := by
    rw [run, show w.foot p 0 = 0 from hz.time]
    exact w.good.flow_back hz.lives
  refine ⟨e, ?_, by rwa [e], by rw [e]⟩
  rw [show w.foot p 0 = 0 from hz.time]
  exact hz.lives.symm

public lemma foot_bij : BijOn w.foot {p ∈ w.K | w.f p = 0} {p ∈ w.K | p 0 = 0} := by
  refine ⟨fun p hp => ⟨(h.zero hp.1).mem, (h.zero hp.1).time⟩, ?_, ?_⟩
  · rintro p ⟨hp, hf⟩ q ⟨hq, hg⟩ e
    have p' := h.run_from hp
    have q' := h.run_from hq
    rw [e] at p'
    have he := (h.last_of_top q'.2 (by rwa [q'.1]) p'.2).antisymm
      (h.last_of_top p'.2 (by rwa [p'.1]) q'.2)
    rw [he, q'.1] at p'
    exact p'.1.symm
  · rintro p ⟨hp, hz⟩
    obtain ⟨q, hq, hf, -, he⟩ := h.cover hp
    rw [hz] at he
    exact ⟨q, ⟨hq, hf⟩, he⟩

lemma tends_foot (hp : p ∈ w.K) {W : ι → Web} (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hr : ∀ q ∈ w.K, TendsCAt k l (fun i => (W i).ray) w.ray q) :
    TendsCAt k l (fun i => (W i).foot) w.foot p := by
  have ha (u) (hu : u ∈ uIcc (p 0) 0) := (hr _ (h.segment hp (by
    rwa [uIcc_comm, uIcc_of_le (h.nonneg hp)] at hu)).mem).snd' (y := u)
  have hf := ((odeC_good _).tendsCAt_flowMap (h.zero hp).lives
    (w := fun i => (W i).ray ∘ Prod.snd) (D' := fun i => (W i).flow.domain)
    (.of_forall fun i => (W i).good) hk hk'
    (fun u hu => (ha u hu).eventually_contDiffAt hk (by decide)) ha).1
  have h0 := tendsCAt_id (x := p) (l := l) (n := k)
  exact ((h0.apply 0).prodMk (h0.prodMk (tendsCAt_fixed (c := (0 : ℝ))))).andThen hf

public lemma cd_foot (hp : p ∈ w.K) (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hr : ∀ q ∈ w.K, ContDiffAt ℝ k w.ray q) :
    ContDiffAt ℝ k w.foot p :=
  (h.tends_foot (l := (⊤ : Filter Unit)) (W := fun _ => w) hp hk hk'
    (fun q hq => (hr q hq).tendsCAt)).contDiffAt

public lemma label_tangent {φ : V 4 → V 3} (hp : p ∈ w.K)
    (hf : DifferentiableAt ℝ (φ ∘ w.foot) p) :
    fderiv ℝ (φ ∘ w.foot) p (w.ray p) = 0 := by
  have hs := h.start hp
  have ev : ((φ ∘ w.foot) ∘ w.run p) =ᶠ[𝓝 (p 0)] fun _ => φ (w.foot p) := by
    filter_upwards [(w.good.isOpen_life _ _).mem_nhds hs.lives,
      level_germ hs.lives (h.solution hs.mem) hs.time] with s hl he
    simp only [Function.comp_apply, foot, he.1]
    exact congrArg φ (w.good.flow_flow hl (h.zero hp).lives)
  have e : w.run p (p 0) = p := Evolution.flow_self ..
  have hf' : DifferentiableAt ℝ (φ ∘ w.foot) (w.run p (p 0)) := by rwa [e]
  have hd := hf'.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt hs.lives)
  rw [e] at hd
  exact (hd.congr_of_eventuallyEq ev.symm).unique (hasDerivAt_const ..)

end Regular

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {g : F → G} {S : Set E} {T : Set F} {U : Set G}

/-- A change of marks, C¹ in both directions (in an extrinsic sense). -/
structure Mark (f : E → F) (S : Set E) (T : Set F) : Prop where
  bij : BijOn f S T
  cd : ∀ x ∈ S, ContDiffAt ℝ 1 f x
  inv : ∀ x ∈ S, ∃ v : F → E, ContDiffAt ℝ 1 v (f x) ∧
    ∀ᶠ y in 𝓝 x, y ∈ S → v (f y) = y

lemma Mark.comp (hg : Mark g T U) (hf : Mark f S T) : Mark (g ∘ f) S U where
  bij := hg.bij.comp hf.bij
  cd x hx := (hg.cd _ (hf.bij.mapsTo hx)).comp x (hf.cd x hx)
  inv x hx := by
    obtain ⟨v, hv, h1⟩ := hf.inv x hx
    obtain ⟨u, hu, h2⟩ := hg.inv _ (hf.bij.mapsTo hx)
    refine ⟨v ∘ u, ?_, ?_⟩
    · rw [← h2.self_of_nhds (hf.bij.mapsTo hx)] at hv
      exact hv.comp _ hu
    filter_upwards [h1, (hf.cd x hx).continuousAt.eventually h2] with y h1 h2 hy
    exact (congrArg v (h2 (hf.bij.mapsTo hy))).trans (h1 hy)

lemma bound_compact {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {a b : X → ℝ} (ha : ∀ x ∈ K, ContinuousAt a x) (hb : ∀ x ∈ K, ContinuousAt b x)
    (h0 : ∀ x, 0 ≤ b x)
    (h : ∀ x ∈ K, b x = 0 → ∃ C : ℝ, ∀ᶠ y in 𝓝 x, y ∈ K → a y ≤ C * b y) :
    ∃ C : ℝ, ∀ x ∈ K, a x ≤ C * b x := by
  refine hK.induction_on ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ hs ⟨C, H⟩ => ⟨C, fun x hx => H x (hs hx)⟩
  · rintro _ _ ⟨C, H⟩ ⟨D, L⟩
    refine ⟨max C D, ?_⟩
    rintro x (hx | hx)
    · exact (H x hx).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (h0 x))
    · exact (L x hx).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (h0 x))
  · intro x hx
    rcases (h0 x).eq_or_lt with e | hp
    · obtain ⟨C, H⟩ := h x hx e.symm
      exact ⟨_, eventually_nhdsWithin_iff.mpr H, C, fun _ hy => hy⟩
    · obtain ⟨C, hC⟩ := exists_gt (a x / b x)
      have ev := (ha x hx).eventually_lt (continuousAt_const.mul (hb x hx))
        ((div_lt_iff₀ hp).mp hC)
      exact ⟨_, mem_nhdsWithin_of_mem_nhds ev, C, fun _ hy => le_of_lt hy⟩

lemma Mark.bounds (h : Mark f S T) (hS : IsCompact S) :
    ∃ C > 0, ∀ ⦃x y⦄, x ∈ S → y ∈ S →
      dist (f x) (f y) ≤ C * dist x y ∧ dist x y ≤ C * dist (f x) (f y) := by
  have ha : ∀ p ∈ S ×ˢ S, ContinuousAt (fun p => dist (f p.1) (f p.2)) p :=
    fun p hp => ((h.cd _ hp.1).continuousAt.comp continuousAt_fst).dist
      ((h.cd _ hp.2).continuousAt.comp continuousAt_snd)
  have hb : ∀ p ∈ S ×ˢ S, ContinuousAt (fun p => dist p.1 p.2) p :=
    fun _ _ => continuousAt_fst.dist continuousAt_snd
  obtain ⟨C, H⟩ := bound_compact (hS.prod hS) ha hb (fun _ => dist_nonneg) (by
    rintro ⟨x, y⟩ hp hz
    obtain rfl : x = y := dist_eq_zero.mp hz
    obtain ⟨C, t, ht, hl⟩ := (h.cd _ hp.1).exists_lipschitzOnWith
    refine ⟨C, ?_⟩
    filter_upwards [prod_mem_nhds ht ht] with q hq _
    exact hl.dist_le_mul _ hq.1 _ hq.2)
  obtain ⟨D, L⟩ := bound_compact (hS.prod hS) hb ha (fun _ => dist_nonneg) (by
    rintro ⟨x, y⟩ hp hz
    obtain rfl : x = y := h.bij.injOn hp.1 hp.2 (dist_eq_zero.mp hz)
    obtain ⟨v, hv, he⟩ := h.inv x hp.1
    obtain ⟨D, t, ht, hl⟩ := hv.exists_lipschitzOnWith
    refine ⟨D, ?_⟩
    have ev := he.and ((h.cd x hp.1).continuousAt.eventually (eventually_mem_set.mpr ht))
    filter_upwards [prod_mem_nhds ev ev] with q hq hm
    have ht := hl.dist_le_mul _ hq.1.2 _ hq.2.2
    rwa [hq.1.1 hm.1, hq.2.1 hm.2] at ht)
  obtain ⟨M, hM⟩ := exists_gt (max 0 (max C D))
  obtain ⟨hp, hc, hd⟩ := (by simpa only [max_lt_iff] using hM : 0 < M ∧ C < M ∧ D < M)
  exact ⟨M, hp, fun x y hx hy =>
    ⟨(H (x, y) ⟨hx, hy⟩).trans (mul_le_mul_of_nonneg_right hc.le dist_nonneg),
      (L (x, y) ⟨hx, hy⟩).trans (mul_le_mul_of_nonneg_right hd.le dist_nonneg)⟩⟩
end

lemma Regular.cd_one (h : w.Regular) (hp : p ∈ w.K) : ContDiffAt ℝ 1 w.foot p :=
  h.cd_foot hp le_rfl (by decide) fun x hx =>
    cd_ray (h.solution hx) ((h.solution hx).regular.cd.of_le (by decide)) (h.solution hx).cd

lemma Regular.foot_mark (h : w.Regular) :
    Mark w.foot {p ∈ w.K | w.f p = 0} {p ∈ w.K | p 0 = 0} where
  bij := h.foot_bij
  cd _ hp := h.cd_one hp.1
  inv p hp := by
    let q := w.foot p
    let u := p 0
    obtain ⟨he, hi⟩ := h.run_from hp.1
    change w.run q u = p at he
    let L := Function.uncurry w.run
    have he' : L (q, u) = p := he
    have hl : ContDiffAt ℝ 1 L (q, u) :=
      (odeC_contDiffAt_flowMap hi.lives).comp (q, u) (f := fun a => (a.1 0, a))
        ((contDiffAt_pi.mp (show ContDiffAt ℝ 1 Prod.fst (q, u) from contDiffAt_fst) 0).prodMk
          contDiffAt_id)
    obtain ⟨hf, hpos⟩ := h.face hp.1 hp.2
    have hd : HasDerivAt (w.f ∘ w.run q) (fderiv ℝ w.f p (w.ray p)) u := by
      rw [← he] at hf ⊢
      exact (hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ (hasDerivAt hi.lives)
    rw [← he'] at hf
    -- `b` gives the time of hitting `f = 0` for initial points near the foot.
    -- For feet of nearby top points this matches their actual final time,
    -- by uniqueness (no stability assumption on the section as set needed).
    obtain ⟨_, b, hb, hbu, -, -, -, heq⟩ :=
      ((hf.comp _ hl).tendsCAt (l := (⊤ : Filter Unit))).exists_implicit le_rfl
        ((congrArg w.f he).trans hp.2) ⟨_, (hd.hasFDerivAt_equiv hpos.ne').fderiv.symm⟩
    refine ⟨fun x => w.run x (b x), ?_, ?_⟩
    · rw [← hbu] at hl
      exact hl.comp q (f := fun x => (x, b x)) (contDiffAt_id.prodMk hb.contDiffAt)
    filter_upwards [((h.cd_one hp.1).continuousAt.prodMk_nhds
      (continuous_apply (0 : Fin 4)).continuousAt).eventually heq] with y hy hym
    have e := (h.run_from hym.1).1
    have hy : y 0 = b (w.foot y) := hy ((congrArg w.f e).trans hym.2)
    rwa [← hy]

namespace Valid
variable (h : w.Valid)
include h

public lemma angle_cd (hp : p ∈ {p ∈ w.K | p 0 = 0}) :
    ContDiffAt ℝ k (dir ∘ sp) p := by
  apply ContDiffAt.comp _ (contDiffAt_dir _) contDiffAt_id.sp
  obtain ⟨sec, pos, e⟩ := h.bot
  rw [← e] at hp
  obtain ⟨n, hn, rfl⟩ := hp
  rw [id_eq, sp_tx]
  exact smul_ne_zero (pos hn).1.ne' (rad_pos_iff.mp ((show rad n = 1 from hn).symm ▸ one_pos))

lemma angle_mark : Mark (dir ∘ sp) {p ∈ w.K | p 0 = 0} {n | rad n = 1} := by
  obtain ⟨sec, pos, e⟩ := h.bot
  let v (n : V 3) := tx 0 (sec n • n)
  have ev {n} (hn : rad n = 1) : (dir ∘ sp) (v n) = n := by
    unfold v
    rw [Function.comp_apply, sp_tx, dir_smul (pos hn).1, dir_eq hn]
  let B := {p ∈ w.K | p 0 = 0}
  have aux {p} (hp : p ∈ B) : rad ((dir ∘ sp) p) = 1 ∧ v ((dir ∘ sp) p) = p := by
    change v '' _ = B at e
    rw [← e] at hp
    obtain ⟨n, hn, rfl⟩ := hp
    rw [ev hn]
    exact ⟨hn, rfl⟩
  have hi : LeftInvOn v (dir ∘ sp) B := fun _ hp => (aux hp).2
  refine ⟨⟨fun _ hp => (aux hp).1, hi.injOn, ?_⟩, fun _ => h.angle_cd, ?_⟩
  · rw [← e]
    exact fun n hn => ⟨_, ⟨_, hn, rfl⟩, ev hn⟩
  · exact fun p hp => ⟨v, contDiffAt_const.tx ((pos (aux hp).1).2.smul contDiffAt_id),
      .of_forall fun _ hq => (aux hq).2⟩

lemma sphere : SphereIso w.addr := by
  have ht : Mark w.top _ _ :=
    ⟨h.top_bij, fun _ hn => h.top_cd hn, fun _ hn => h.top_inv hn⟩
  have hm := h.angle_mark.comp (h.toRegular.foot_mark.comp ht)
  exact ⟨hm.bij, hm.bounds (isCompact_rad_eq _)⟩

lemma tends {W : ι → Web}
    (hG : ∀ p ∈ w.K, TendsCAt 2 l (fun i => (W i).G) w.G p)
    (hh : ∀ p ∈ w.K, TendsCAt 2 l (fun i => (W i).h) w.h p)
    {n} (hn : rad n = 1) (ht : TendsCAt 1 l (fun i => (W i).top) w.top n) :
    TendsCAt 1 l (fun i => (W i).addr) w.addr n := by
  have hp := h.top_bij.mapsTo hn
  have hf := h.toRegular.tends_foot (W := W) hp.1 le_rfl (by decide)
    (fun p hx => tends_ray (h.solution hx) ((hG _ hx).of_le (by decide)) (hh _ hx))
  exact (ht.andThen hf).post (h.angle_cd (h.toRegular.foot_bij.mapsTo hp))

end Valid

lemma Regular.same_foot (h : w.Regular) (hp : p ∈ w.K) {v : Web}
    (he : ∀ x ∈ w.K, w.ray =ᶠ[𝓝 x] v.ray) : v.foot p = w.foot p := by
  have hs : v.flow.Sol (w.run p) (Icc 0 (p 0)) := by
    intro t ht
    have hi := h.segment hp ht
    have e := he _ hi.mem
    constructor
    · have hd := h.domain (t := t) hi.mem
      change ContDiffAt ℝ 1 (w.ray ∘ Prod.snd) _ at hd
      exact hd.congr_of_eventuallyEq (e.symm.comp_tendsto continuousAt_snd)
    · change HasDerivWithinAt _ (v.ray _) _ _
      rw [← e.self_of_nhds]
      exact (hasDerivAt hi.lives).hasDerivWithinAt
  have hn := h.nonneg hp
  have eq := v.good.eq_of_sol isPreconnected_Icc hs (right_mem_Icc.mpr hn) (left_mem_Icc.mpr hn)
  rw [show w.run p (p 0) = p from Evolution.flow_self ..] at eq
  exact eq

public theorem provider : WebAPI where
  reach := Regular.reach
  sphere := Valid.sphere
  tends h := Valid.tends h
  extrapolate := by
    intro ι l w W h hw n x hn hx ht
    have hp := h.top_bij.mapsTo hn
    refine (h.angle_cd (k := 1) (h.toRegular.foot_bij.mapsTo hp)).continuousAt.tendsto.comp
      (f := fun i => (W i).foot ((W i).top (x i))) ?_
    apply ((h.toRegular.cd_one hp.1).continuousAt.tendsto.comp ht).congr'
    filter_upwards [hw, hx] with i hv hx
    exact hv.1.toRegular.same_foot (hv.1.top_bij.mapsTo hx).1 hv.2

end Pulse.Old.Web
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.Old.Web.provider
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
