module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker.OutwardEmitPanel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Coast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker.OutwardEmitDials
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearPhysicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.WC.SignWaveBridge
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Speaker panel construction

Connects to the stability and wellposedness theory in regular and
stationary problems. Also compares two torus implementations of the same
chamber:

* seam maps agree on valid states;
* trappings and transport agree because each trapped hop stays within
  the chamber.

Local upper regularity verifications are as in `Stab.Almanac.Crate`,
here for the period slab. The stationary verification can use
`Storm.GeometryAPI` directly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix
open Set Filter EAlg Micro Ha WJ Ultra Ground
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] {r s P : ℝ} {T : Set ℝ} {k : ℕ}

theorem hall_radius : (0.12 : ℝ) ∈ Icc 0.11 0.14 :=
  ⟨by norm_num, by norm_num⟩

theorem hall_good [PanelAPI] : hall.Good :=
  Storm.shop_good (back := false) hall_radius

theorem hall_accepts [PanelAPI] : hall.Accepts outerStencil :=
  Storm.shop_accepts (back := false) hall_radius

/-! ## On a regular period slab -/

section Cushion
open scoped FilterAll
variable {L : Hy (Ground (LC I ℝ))}

theorem Cushion.iso_w (h : Cushion r T L) :
    (mkActual L).w ≲g[Iso 200020 T] 1 :=
  h.iso.iso_clm Storm.toComplexL

theorem Cushion.per_w (h : Cushion r T L) : Ev (Per (mkActual L).w T) :=
  h.per.mono fun g t ht x m => congrArg LC.toComplex (g t ht x m)

theorem Cushion.cd_w (h : Cushion r T L) :
    Ev (Class (mkActual L).w 200000 T) :=
  let ⟨_, hi, _⟩ := h.iso_w
  hi.mono fun g => Iso_class (Iso_of_le g (by decide)) h.isOpen

theorem Cushion.hyp (h : Cushion r T L) :
    ∃ M : ℝ, Ev (∀ t ∈ T, ((mkActual L).w t).Hyp M) := by
  obtain ⟨K, hk, hg, hs⟩ := h.safe
  have hc : ContinuousOn Reduced.psym K :=
    fun _ hx => (Reduced.psym_cd (n := 0) contDiffAt_id
      (hg _ hx)).continuousAt.continuousWithinAt
  obtain ⟨M, -, hM⟩ := WC.compact_hyp (hk.image_of_continuousOn hc) (by
    rintro _ ⟨u, hu, rfl⟩
    exact (hg u hu).goodA)
  refine ⟨M, ?_⟩
  filter_upwards [hs] with _ hs t ht
  apply hM
  intro x
  obtain ⟨u, hu, e⟩ := hs t ht x
  exact ⟨u, hu, e.symm⟩

theorem Cushion.dt_w [RegAPI] (h : Cushion r T L) :
    dt (mkActual L).w ≲g[WS Machine.threshold 0 T] 1 := by
  have htri := h.iso_w.iso_tri (k := 200019) h.per_w
  have hw := htri.tri_ws (s' := Machine.threshold) (j' := 1)
    (by norm_num [Machine.threshold]) (by decide)
  exact hw.ws_dt (h.cd_w.mono fun g => g.of_le (by decide)) (.of_forall h.span)

theorem Cushion.past [PanelAPI] (h : Cushion r T L) :
    Ev (Shop.Past (mkActual L).g T hall.inner) := by
  filter_upwards [h.per, h.rim] with i hp hi
  apply past_inner
  · intro t ht x m
    change ((@L i).uncurry _).a⁻¹ = ((@L i).uncurry _).a⁻¹
    rw [uncurry_tx, uncurry_tx, hp t ht x m]
  · intro z hz he
    obtain ⟨_, hg, e, ht⟩ := hi z hz he
    have eq : (mkActual (@L i)).g z = _ := congrArg Inv.inv e
    rw [eq]
    exact psym_temporal hg ht

theorem through {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Ground E} (h : u.Class k T) (x) : ContinuousOn (fun t => u t x) T :=
  fun _ ht => (h.time ht x).continuousAt.continuousWithinAt

theorem Cushion.regular [PanelAPI] [RegAPI]
    (h : Cushion r T L) (hr : Machine.threshold ≤ r) :
    ∃ C : ℝ, Ev ((mkActual L).Regular hall r T C) := by
  have hw : (mkActual L).w ≲g[WS r 0 T] 1 := h.ws.ws_clm Storm.toComplexL
  obtain ⟨A, hA, ea⟩ := WS_evValid.bound_one.mp hw
  obtain ⟨B, -, eb⟩ := WS_evValid.bound_one.mp h.dt_w
  obtain ⟨M, em⟩ := h.hyp
  let C := max (max A B) M
  have hm : M ≤ C := le_max_right ..
  have ha : A ≤ C := le_max_of_le_left (le_max_left ..)
  have hb : B ≤ C := le_max_of_le_left (le_max_right ..)
  refine ⟨C, ?_⟩
  filter_upwards [ea, eb, em, h.cd_w, h.past] with i ea eb em hc hp
  have path : WC.PathReg T r C (mkActual (@L i)).w :=
    ⟨fun t ht => (em t ht).mono hm, fun _ ht => WS_apply (WS_valid.mono ea ha) ht, through hc⟩
  refine ⟨hr, path, ?_, hall_good, Shop.past_univ, hp, trivial,
    fun _ _ he => (by cases he),
    ⟨1, zero_lt_one, He.Damp.zero_good _⟩, le_refl 0, fun hn => (hn rfl).elim,
    Delay.regular_off (hA.le.trans ha)⟩
  have hc1 := hc.of_le (show 1 ≤ 200000 by decide)
  apply WC.PathC1.principalReg
  exact ⟨path.weaken hr le_rfl, fun _ ht => WS_apply (WS_valid.mono eb hb) ht,
    through hc1.dt, fun x _ ht => (hc1.hasDerivAt ht x).hasDerivWithinAt⟩

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Quiet (T : Set ℝ) (u : Ground E) (v : Hy (Ground E)) : Prop where
  bound : v ≲g[Iso 2 T] 1
  close : v - u ≺₀g[Iso 2 T] 1

variable {u : Ground E} {v : Hy (Ground E)} {t : Hy ℝ}

theorem Quiet.clm (h : Quiet T u v) (Q : E →L[ℝ] F) :
    Quiet T (fun t x => Q (u t x)) (fun t x => Q (v t x)) :=
  ⟨h.bound.iso_clm Q,
   (h.close.iso_clm Q).congr (.of_forall (funext fun _ => funext fun _ => map_sub Q _ _))⟩

omit [NormedSpace ℝ E] in
theorem Quiet.value (h : Quiet T u v) (ht : Ev (t ∈ T)) (x : Hy (V 3)) :
    ‖v t x - u t x‖ ≺ 1 := by
  obtain ⟨_, he, hb⟩ := h.close
  refine (Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans_strict
    (little_one_iff.mp (Budget.little_base.mp hb))
  filter_upwards [he, ht] with _ he ht
  exact Iso_eval he ht _

theorem Quiet.derivative [CompleteSpace E]
    (h : Quiet T u v) (ho : IsOpen T) (ht : Ev (t ∈ T)) (x : Hy (V 3)) :
    ‖fderiv ℝ v.uncurry (tx t x) - fderiv ℝ u.uncurry (tx t x)‖ ≺ 1 := by
  obtain ⟨_, he, hb⟩ := h.close
  obtain ⟨_, hv, -⟩ := h.bound
  refine (Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans_strict
    (little_one_iff.mp (Budget.little_base.mp hb))
  filter_upwards [hv, he, ht] with i hv he ht
  have hd := Iso_class (k := 1) hv ho
  have hc := hd.sub (Iso_class he ho)
  rw [sub_sub_cancel] at hc
  rw [← fderiv_sub ((hd _ ht _).differentiableAt (by decide))
    ((hc _ ht _).differentiableAt (by decide))]
  exact (fderiv_le_jnorm le_rfl).trans (Iso_jnorm he ho ht)

end

variable {L₀ : Ground (LC I ℝ)}

theorem Cushion.drift (h : Cushion r T L) (hs : Icc 0 P ⊆ T)
    (hc : L - L₀ ≺₀g[Iso 200020 T] 1) :
    He.Close P (mkActual L₀).w (mkActual L).w := by
  have hq : Quiet T L₀ L :=
    ⟨h.iso.iso_of_le (by decide), hc.iso_of_le (by decide)⟩
  have hw := hq.clm Storm.toComplexL
  have ha := hw.clm (ContinuousLinearMap.fst ..)
  have hb := (hw.clm (ContinuousLinearMap.snd ..)).clm (ContinuousLinearMap.fst ..)
  intro t ht x
  have ht' : Ev (t ∈ T) := ht.mono fun g => hs g
  exact ((ha.value ht' x).add (ha.derivative h.isOpen ht' x)).add (hb.value ht' x)

theorem Cushion.medium (h : Cushion r T L) (hs : Icc 0 P ⊆ T)
    (hc : L - L₀ ≺₀g[Iso 200020 T] 1) :
    He.Medium .base P (mkActual L₀).w (mkActual L).w := by
  obtain ⟨M, hM⟩ := h.hyp
  refine ⟨?_, ⟨?_, ?_⟩, .inl (h.drift hs hc)⟩
  · filter_upwards [h.cd_w, h.per_w, hM] with _ hd hp hm
    exact ⟨_, hs, h.isOpen, h.span.convex.isPreconnected, fun ht => hd _ ht,
      fun ht => hp _ ht, fun ht => ⟨_, hm _ ht⟩⟩
  · intro t ht x
    have hi := h.iso_w.iso_of_le (show 200000 + 1 ≤ 200020 by decide)
    exact hi.iso_jet (.of_forall h.isOpen) (ht.mono fun g => hs g)
  · intro t ht
    exact ⟨M, Budget.bound_base.mpr (.const _),
      filter_all _i => (¡hM) _ (hs ¡ht)⟩

theorem Cushion.congr {L' : Hy (Ground (LC I ℝ))} (h : Cushion r T L)
    (e : Ev (L = L')) : Cushion r T L' := by
  obtain ⟨K, hk, hg, hs⟩ := h.safe
  refine ⟨h.span, h.isOpen, ?_, h.iso.congr e, h.ws.congr e, ⟨K, hk, hg, ?_⟩, ?_⟩
  · filter_upwards [h.per, e] with i hp e
    rwa [← e]
  · filter_upwards [hs, e] with i hs e
    rwa [← e]
  · filter_upwards [h.rim, e] with i hr e
    rwa [← e]

theorem Cushion.upper [PanelAPI] [RegAPI] (h : Cushion r T L)
    (h₀ : (mkActual L₀).Post hall P r) (hr : s ≤ r + 1) (hs : Icc 0 P ⊆ T)
    (hc : L - L₀ ≺₀g[Iso 200020 T] 1) (hw : L - L₀ ≺₀g[WS r 0 T] 1) :
    (mkActual L₀).Upper hall P r s (mkActual L) (Icc 0 P) := by
  constructor
  · refine ⟨.of_forall ⟨rfl, rfl⟩, ⟨.of_forall ⟨rfl, fun _ => rfl⟩,
      fun i hi => ((Nat.not_lt_zero i) hi).elim, fun i hi => ((Nat.not_lt_zero i) hi).elim⟩,
      ?_⟩
    have hw' := hw.ws_mono (T' := Icc 0 P) (.of_forall fun g => hs g)
    exact hw'.ws_of_le (by linarith only [hr]) le_rfl
  · obtain ⟨C, hC⟩ := h.regular h₀.ready.choose_spec.reg
    exact ⟨C, hC.mono fun g => g.erase.mono hs⟩
  · intro i hi
    have he : Ev (L = L.advance (i * P)) := by
      filter_upwards [hi] with _ hi
      rw [add_mul, one_mul] at hi
      have hp : 0 < P := zero_lt_one.trans_le h₀.period
      have he := Icc_subset_Icc_iff (by linarith only [hp]) |>.mp hi
      have : (i : ℝ) * P = 0 := by linarith only [he.1, he.2]
      rw [this, Ground.advance_zero_time]
    exact (h.congr he).medium hs (hc.congr (he.mono fun e => congrArg (· - L₀) e))

end Cushion

/-! ## Stationary regularity -/

section

variable [Storm.GeometryAPI] {S : Speaker}

theorem valid_tuned (h : S.Valid k univ) (hk : 500000 ≤ k) (hp : 1 ≤ P)
    (hr : Machine.threshold ≤ r) (hs : r + 20 ≤ k)
    {L : Ground (LC I ℝ)}
    (hcd : L.Class (k - 2) univ) (her : L.Per univ) (ht : Function.Periodic L P)
    (ha : ∀ z : V 4, (L.uncurry z).a = Reduced.psym (S.u.uncurry z)) :
    Tuned P r (mkActual L) := by
  have hcd' : L.Class Storm.base univ := hcd.of_le (by unfold Storm.base; omega)
  have high : (Storm.topA L).Class (Storm.base + 1) univ := by
    intro t _ x
    exact (hcd.of_le (by unfold Storm.base; omega) t (mem_univ _) x).fst
  have good (t x) : GoodA (L t x).a := by
    rw [← uncurry_tx L, ha]
    exact (h.good _ (mem_univ _)).goodA
  have g (z : V 4) (hz : rad (sp z) ∈ ({0.12} : Set ℝ)) :
      Sliced ((Storm.mach L .off).g z) ∧ (Cone.ofSlice ((Storm.mach L .off).g z)).temporal
        ((-1 : ℝ) • grad (fun y => rad (sp y)) z) := by
    rw [Machine.g, Storm.mach, ha, neg_one_smul]
    exact psym_temporal (h.good _ (mem_univ _)) (h.inflow _ (mem_univ _) hz)
  have coast : Storm.Coast false 0.12 P L :=
    ⟨⟨hp, hcd', her, ht, high, good⟩, hall_radius,
      fun z hz => (g z hz).1, fun z hz => (g z hz).2⟩
  have hi : r + 1 ≤ (((k - 2 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith only [hs]
  exact ⟨coast.post_high hr hi hcd, hcd', her⟩

theorem valid_tuned_all (h : S.Valid k univ) (ht : S.Periodic P)
    (hk : 500000 ≤ k) (hp : 1 ≤ P) (hr : Machine.threshold ≤ r) (hs : r + 20 ≤ k) :
    Tuned P r S.band ∧ Tuned P r S.cb ∧ Tuned P r S.xb := by
  refine ⟨?_, ?_, ?_⟩
  · exact valid_tuned h hk hp hr hs (h.band_cd (by omega)) (h.band_per isOpen_univ)
      ht.band.lc S.band_a
  · exact valid_tuned h hk hp hr hs (h.cb_cd (by omega)) (h.cb_per isOpen_univ)
      ht.cb.lc S.cb_a
  · exact valid_tuned h hk hp hr hs (h.xb_cd (by omega)) (h.xb_per isOpen_univ)
      ht.xb.lc S.xb_a

end

/-! ## Fits -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {v : Ground E}

theorem hall_canon [ParaPhysAPI] {f : V 3 → E} (hs : 5 ≤ s) (hf : (torGauge (sob s)).mem f) :
    hall.Canon f :=
  funext fun _ => ParaPhysAPI.eqOn_extendPhys (Shop.inward_univ _) (by norm_num; exact hs)
    hf (mem_univ _)

theorem fits [ParaPhysAPI] (hT : Span T) (hs : 20 ≤ s) (hw : (Wave s T).mem v) :
    hall.FitsOn T v ↔ Supported T v := by
  refine ⟨fun h t ht => (h t ht).1.2, ?_⟩
  obtain ⟨A, hw⟩ := hw
  intro h t ht
  have hp := hw.pair t ht
  refine ⟨⟨hall_canon (s := s) (by linarith) ⟨_, hp.1⟩, h t ht⟩,
    hall_canon (s := s - 1) (by linarith) ⟨_, hp.2⟩, ?_⟩
  intro x hx
  apply (hT.uniqueDiffOn t ht).eq_deriv T ((hw.smooth.hasDerivAt ht x).hasDerivWithinAt)
  exact (hasDerivWithinAt_const _ _ (0 : E)).congr (fun _ ht => h _ ht _ hx) (h _ ht _ hx)

end

/-! ## Comparing implementations: Cauchy evolution -/

section

open Green

variable {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E} {A B : Module.End ℝ E}

theorem past_le_of_agree (ha : ∀ v, p.mem v → p.mem (A v))
    (he : ∀ v, p.mem v → A v = B v) :
    Past p A r ≤ Past p B r := by
  apply Submodule.span_mono
  rintro _ ⟨x, hx, hd, rfl⟩
  refine ⟨x, hx, ?_, rfl⟩
  have step (n : ℤ) : x n = A (x (n-1)) := sub_eq_zero.mp (congrFun hd n)
  obtain ⟨_, -, hx⟩ := hx
  have hm (n : ℤ) : p.mem (x n) := by
    induction n using Int.induction_on with
    | zero => exact ⟨_, hx _ (mem_Iic.mpr le_rfl)⟩
    | succ n ih =>
      rw [step, add_sub_cancel_right]
      exact ha _ ih
    | pred n _ => exact ⟨_, hx _ (mem_Iic.mpr (by omega))⟩
  funext n
  exact sub_eq_zero.mpr ((step n).trans (he _ (hm _)))

theorem stable_le_of_agree (he : ∀ v, p.mem v → A v = B v) :
    Stable p A r ≤ Stable p B r := by
  apply Submodule.span_mono
  rintro x ⟨C, hx⟩
  have hf (n : ℕ) : (B ^ n) x = (A ^ n) x := by
    induction n with
    | zero => rw [pow_zero, pow_zero]
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      exact (he _ ⟨_, hx n⟩).symm
  exact ⟨C, fun n => by rw [hf]; exact hx n⟩

end

theorem j2_vanish {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Ground E} (hs : Supported (Icc 0 P) u) (hc : u.Class 2 (Icc 0 P)) (hp : 0 < P) :
    Supported (Icc 0 P) u.j2 := by
  have hz (z : V 4) : WJ.j2 (0 : V 4 → E) z = 0 := by
    have e (j : Fin 4) : pd j (0 : V 4 → E) = 0 := funext fun _ => pd_zero
    refine Prod.ext (Prod.ext rfl (funext fun _ => pd_zero)) (funext fun i => funext fun j => ?_)
    change pd i (pd j (0 : V 4 → E)) z = 0
    rw [e, pd_zero]
  intro t ht x hx
  have cl := (((hc.j2 (k := 0)).time ht x).continuousAt).continuousWithinAt
    (s := Ioo 0 P)
  refine closure_minimal ?_ isClosed_singleton
    (cl.mem_closure_image (by rwa [closure_Ioo hp.ne]))
  rintro _ ⟨t, ht, rfl⟩
  have e := (hs.mono Ioo_subset_Icc_self).eventually (z := tx t x) isOpen_Ioo ht
    (by rwa [sp_tx])
  change u.j2 t x = 0
  rw [← uncurry_tx u.j2, uncurry_j2, j2_congr e, hz]

structure Matching (P r s : ℝ) (L R : Ground (LC I ℝ)) : Prop where
  left : Tuned P r (mkActual L)
  right : Tuned P s (mkActual R)
  agree (t x) : torRad x < 0.121 → L t x = R t x

variable {L R : Ground (LC I ℝ)}
variable {l : Machine I}

theorem matching (h : Tuned P r (mkActual L)) (g : Tuned P s (mkActual R))
    (e : ∀ t x, rad x < 0.121 → L t x = R t x) :
    Matching P r s L R := by
  refine ⟨h, g, fun t x hx => ?_⟩
  obtain ⟨k, -, hk⟩ := torRad_cube x
  exact ((h.per t (mem_univ _) x k).symm.trans (e _ _ (hk ▸ hx))).trans
    (g.per t (mem_univ _) x k)

theorem Matching.symm (h : Matching P r s L R) : Matching P s r R L :=
  ⟨h.right, h.left, fun _ _ hx => (h.agree _ _ hx).symm⟩

theorem Tuned.pos (h : Tuned P r l) : 0 < P := zero_lt_one.trans_le h.post.period

theorem Tuned.ready (h : Tuned P r l) : l.Ready hall r (Icc 0 P) :=
  h.post.ready.mono (subset_univ _)

theorem harmonic (L : Ground (LC I ℝ)) {u : Ground (I → ℝ)}
    (hc : u.Class 2 T) {t : ℝ} (ht : t ∈ T) (x : V 3) :
    (mkActual L).op u t x = (L t x).resid (u.j2 t x) :=
  Storm.mach_off L hc ht x

theorem Matching.sol (h : Matching P r s L R) {u : Ground (I → ℝ)}
    (hu : (mkActual L).Sol hall 20 (Icc 0 P) 0 u) :
    (mkActual R).Sol hall 20 (Icc 0 P) 0 u := by
  refine ⟨hu.wave, hu.fits, hu.smooth, fun t ht x hx => ?_⟩
  rw [harmonic _ hu.smooth ht]
  by_cases he : torRad x < 0.121
  · rw [← h.agree _ _ he, ← harmonic _ hu.smooth ht]
    exact hu.eqn t ht hx
  · have hs : Supported (Icc 0 P) u := fun _ ht => (hu.fits _ ht).1.2
    rw [j2_vanish hs hu.smooth h.left.pos _ ht _ (mem_outer.mpr (by linarith only [he])),
      ← LC.residL_apply, map_zero]
    rfl

section
variable [RunAPI]

theorem Tuned.maps (h : Tuned P r l) (x : Phase (I → ℝ)) (hx : (hall.state 32 0).mem x) :
    (hall.state 32 0).mem (l.monoMap hall P x) := by
  have hr := h.ready.choose_spec.reg
  unfold Machine.threshold at hr
  have reach : l.Reaches r 32 := .inl (by linarith)
  exact (h.ready.can reach).cycle_mem h.pos Machine.aligned_zero (by norm_num) hx

theorem Matching.cycle (h : Matching P r s L R) (x : Phase (I → ℝ))
    (hx : (hall.state 32 0).mem x) :
    (mkActual L).monoMap hall P x = (mkActual R).monoMap hall P x := by
  have hx' : (hall.state 20 0).mem x := Shop.state_mem_of_le hx (by norm_num)
  obtain ⟨u, hu, he⟩ := (h.left.ready.runs h.left.pos Machine.aligned_zero).ex hx'
    ⟨_, Shop.force_valid.zero⟩
  exact (h.left.ready.eq_cycle h.left.pos Machine.aligned_zero hu he).symm.trans
    (h.right.ready.eq_cycle h.left.pos Machine.aligned_zero (h.sol hu) he)

theorem Matching.fast (h : Matching P r s L R) (b : ℝ) :
    Green.Past (hall.state 32 0) ((mkActual L).monoMap hall P) b =
      Green.Past (hall.state 32 0) ((mkActual R).monoMap hall P) b :=
  le_antisymm (past_le_of_agree h.left.maps h.cycle) (past_le_of_agree h.right.maps h.symm.cycle)

theorem Matching.gap (h : Matching P r s L R) (b : ℝ) :
    Green.Gap (hall.state 32 0) ((mkActual L).monoMap hall P) b ↔
      Green.Gap (hall.state 32 0) ((mkActual R).monoMap hall P) b := by
  unfold Green.Gap
  rw [h.fast, le_antisymm (stable_le_of_agree h.cycle) (stable_le_of_agree h.symm.cycle)]

end

/-! ## Rays stay inside

The Post interface exposes a Past condition rather than strict inflow. A
standard scalar Gronwall argument still works for this smooth wall.
-/

section

open Bichar

theorem gronwall {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (ha : f a ≤ 0)
    (hle : ∀ t ∈ Icc a b, f t = 0 → ∃ C : ℝ, ∀ᶠ x in 𝓝 t,
      x ∈ Icc a b → 0 < f x → ∃ d, HasDerivAt f d x ∧ d ≤ C * f x) :
    f b ≤ 0 := by
  by_contra! hb
  have hk : IsCompact (Icc a b ∩ f ⁻¹' {0}) := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hab hc ⟨ha, hb.le⟩
  obtain ⟨t, ⟨ht, ht0⟩, hm⟩ := hk.exists_isMaxOn ⟨x, hx, hx0⟩ continuousOn_id
  change f t = 0 at ht0
  have ht' : t < b := lt_of_le_of_ne ht.2 (fun e => hb.ne' (e ▸ ht0))
  have hp (y) (hy : y ∈ Ioc t b) : 0 < f y := by
    by_contra! he
    have hsub : Icc y b ⊆ Icc a b := Icc_subset_Icc (ht.1.trans hy.1.le) le_rfl
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hy.2 (hc.mono hsub) ⟨he, hb.le⟩
    exact hy.1.not_ge (hz.1.trans (hm ⟨hsub hz, hz0⟩))
  obtain ⟨C, hC⟩ := hle t ht ht0
  obtain ⟨l, u, hu, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hC
  let y := min u b
  have hy : t < y := lt_min hu.2 ht'
  have hyb : y ≤ b := min_le_right ..
  let e (x) := Real.exp (-C * x)
  have hg : ContinuousOn (fun x => f x * e x) (Icc t y) :=
    (hc.mono (Icc_subset_Icc ht.1 hyb)).mul (by unfold e; fun_prop)
  have hd (z) (hz : z ∈ Ioo t y) :
      DifferentiableAt ℝ (fun x => f x * e x) z ∧ deriv (fun x => f x * e x) z ≤ 0 := by
    have hzb := hz.2.le.trans hyb
    obtain ⟨d, hd, hd'⟩ := h ⟨hu.1.trans hz.1, hz.2.trans_le (min_le_left ..)⟩
      ⟨ht.1.trans hz.1.le, hzb⟩ (hp _ ⟨hz.1, hzb⟩)
    have he : HasDerivAt e (e z * -C) z := by
      simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (-C)).exp
    refine ⟨(hd.mul he).differentiableAt, ((hd.mul he).deriv).le.trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_right hd' (show 0 ≤ e z from Real.exp_nonneg _)]
  obtain ⟨z, hz, hz'⟩ := exists_deriv_eq_slope _ hy hg
    (fun _ hz => (hd _ hz).1.differentiableWithinAt)
  rw [ht0, zero_mul, sub_zero] at hz'
  exact (hd z hz).2.not_gt (hz'.symm ▸ div_pos (mul_pos (hp _ ⟨hy, hyb⟩)
    (Real.exp_pos _)) (sub_pos.mpr hy))

def gap (i : Λ 3) (z : V 4) := rad (sp z + grid i) - 0.12

variable {i : Λ 3} {z : V 4}

theorem gap_ne (hz : 0 ≤ gap i z) : sp z + grid i ≠ 0 :=
  rad_pos_iff.mp ((by norm_num : (0:ℝ) < 0.12).trans_le (sub_nonneg.mp hz))

theorem gap_cd (hz : 0 ≤ gap i z) : ContDiffAt ℝ 2 (gap i) z :=
  ((contDiffAt_rad (gap_ne hz)).comp z (f := fun x => sp x + grid i)
    (contDiff_sp.contDiffAt.add contDiffAt_const)).sub
    contDiffAt_const

theorem gap_ct (i : Λ 3) : Continuous (gap i) :=
  (continuous_rad.comp (continuous_sp.add continuous_const)).sub continuous_const

theorem project (hz : 0 ≤ gap i z) : ∃ y, gap i y = 0 ∧ dist z y ≤ gap i z := by
  let x := sp z + grid i
  have h : rad (dir x) = 1 := rad_dir (gap_ne hz)
  refine ⟨z - gap i z • tx 0 (dir x), ?_, ?_⟩
  · unfold gap
    rw [sp_sub, sp_smul, sp_tx, sub_smul, rad_smul_dir]
    rw [sub_add_eq_add_sub, sub_sub_cancel, rad_smul, h]
    norm_num
  · rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hz, norm_tx, norm_zero]
    exact mul_le_of_le_one_right hz (max_le zero_le_one ((norm_le_rad _).trans h.le))

theorem gap_region (hz : gap i z = 0) : z ∈ Shop.region hall.inner := by
  let x := sp z + grid i
  have hx : rad x = 0.12 := sub_eq_zero.mp hz
  change sp z ∈ closure (outer 0.12)
  have ht : Tendsto (fun t : ℝ => t • x - grid i) (𝓝[>] 1) (𝓝 (sp z)) := by
    have hc : ContinuousAt (fun t : ℝ => t • x - grid i) 1 := by fun_prop
    simpa [x] using (hc.continuousWithinAt (s := Ioi 1)).tendsto
  apply mem_closure_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (show (1:ℝ) < 2 by norm_num)] with t ht
  rw [mem_outer, ← torRad_per _ i, sub_add_cancel]
  have he : rad (t • x) = t * 0.12 := by
    rw [rad_smul, hx, abs_of_pos (zero_lt_one.trans ht.1)]
  rw [(eventuallyEq_torRad (by linarith only [he, ht.2])).eq_of_nhds, he]
  linarith only [ht.1]

theorem gap_cl (hz : z ∈ Shop.region hall.inner) (i : Λ 3) : 0 ≤ gap i z := by
  have he : 0.12 ≤ torRad (sp z) := closure_minimal (fun _ hx => (mem_outer.mp hx).le)
    (isClosed_le continuous_const continuous_torRad) hz
  exact sub_nonneg.mpr (he.trans (torRad_min _ i))

variable {g : Bichar.Met}

theorem boundary (hp : Shop.Past g univ hall.inner) (hs : Sliced (g z))
    (hz : gap i z = 0) :
    ∀ v, (Cone.ofSlice (g z)).causal v → fderiv ℝ (gap i) z v ≤ 0 := by
  change {v | (Cone.ofSlice (g z)).causal v} ⊆ {v | fderiv ℝ (gap i) z v ≤ 0}
  rw [← hs.good.closure_time]
  apply closure_minimal _ (isClosed_le (ContinuousLinearMap.continuous _) continuous_const)
  intro v hv
  have hd : HasDerivAt (fun t : ℝ => z - t • v) (-v) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_sub z
  have hg := ((gap_cd hz.ge).differentiableAt (by decide)).hasFDerivAt
  have hh : HasDerivAt (fun t : ℝ => gap i (z - t • v)) (-(fderiv ℝ (gap i) z v)) 0 := by
    rw [← map_neg]
    exact HasFDerivAt.comp_hasDerivAt 0 (by simpa using hg) hd
  rw [mem_ofPred]
  apply neg_nonneg.mp
  apply ge_of_tendsto hh.tendsto_slope_zero_right
  filter_upwards [hp.step _ (gap_region hz) (mem_univ _) v hv.2 hv.1,
    self_mem_nhdsWithin] with t he ht
  simpa [hz] using mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (gap_cl he i)

def flux (i : Λ 3) (g : Bichar.Met) (q : V 4 × V 3) :=
  fderiv ℝ (gap i) q.1 (tang (g q.1) q.2)

theorem flux_estimate (hp : Shop.Past g univ hall.inner)
    (q : V 4 × V 3) (hg : Bichar.Regular g q.1) (hne : q.2 ≠ 0) (hz : gap i q.1 = 0) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 q, x.2 ≠ 0 → 0 ≤ gap i x.1 →
      flux i g x ≤ C * gap i x.1 := by
  have hc : ContDiffAt ℝ 1 (flux i g) q := by
    have hdiff := (gap_cd hz.ge).fderiv_right (show 1 + 1 ≤ _ by decide)
    have ha := hdiff.comp q contDiffAt_fst
    have hcd := (hg.cd.of_le (show 1 ≤ _ by decide)).comp q contDiffAt_fst
    have ht := (cd_tang hg.sliced hne).comp q (hcd.prodMk contDiffAt_snd)
    exact ha.clm_apply ht
  obtain ⟨K, U, hU, hl⟩ := hc.exists_lipschitzOnWith
  obtain ⟨ε, he, hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hU (continuous_fst.continuousAt.eventually hg.sliced_near))
  have hh : ∀ᶠ x in 𝓝 q, gap i x.1 + dist x q < ε :=
    (((gap_ct i).comp continuous_fst).add
      (continuous_id.dist continuous_const)).continuousAt.eventually
        (gt_mem_nhds (by simpa [hz]))
  refine ⟨K, ?_⟩
  filter_upwards [hh, hU] with x hx' hx hn hnx
  obtain ⟨y, hy, hd⟩ := project hnx
  have hd' : dist x (y, x.2) ≤ gap i x.1 := by
    rw [Prod.dist_eq]
    exact max_le hd (by simpa)
  obtain ⟨hy', hs'⟩ := hs (Metric.mem_ball.mpr
    ((dist_triangle_left (y, x.2) q x).trans_lt (by
      exact (add_le_add_left hd' _).trans_lt hx')))
  have hb : flux i g (y, x.2) ≤ 0 := boundary hp hs' hy _ (tang_causal hs' hn)
  have hu := (hl.dist_le_mul x hx _ hy').trans (mul_le_mul_of_nonneg_left hd' K.coe_nonneg)
  rw [Real.dist_eq] at hu
  linarith only [hb, (le_abs_self _).trans hu]

theorem stays (hp : Shop.Past g univ hall.inner)
    {a b : ℝ} (hab : a ≤ b) (x : ℝ → V 3) (p : ℝ → V 3)
    (hr : ∀ t ∈ Icc a b, Regular g (tx t (x t)))
    (hc : ∀ t ∈ Icc a b, ContinuousAt p t)
    (hn : ∀ t ∈ Icc a b, p t ≠ 0)
    (hd : ∀ t ∈ Icc a b, HasDerivAt (fun u => tx u (x u))
      (tang (g (tx t (x t))) (p t)) t)
    (ha : torRad (x a) ≤ 0.12) : torRad (x b) ≤ 0.12 := by
  obtain ⟨i, -, he⟩ := torRad_cube (x a)
  refine (torRad_min _ i).trans ?_
  let f t := gap i (tx t (x t))
  suffices f b ≤ 0 by simpa [f, gap] using this
  apply gronwall hab
  · intro t ht
    exact ((gap_ct i).continuousAt.comp
      (hd t ht).continuousAt).continuousWithinAt
  · simpa [f, gap, ← he]
  intro t ht hz
  obtain ⟨C, hC⟩ := flux_estimate hp (tx t (x t), p t) (hr t ht) (hn t ht) hz
  refine ⟨C, ?_⟩
  have htend := ((hd t ht).continuousAt.prodMk_nhds (hc t ht)).eventually hC
  filter_upwards [htend] with u he' hu hfu
  refine ⟨_, ?_, he' (hn u hu) hfu.le⟩
  exact ((gap_cd hfu.le).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt u (hd u hu)

end

/-! ## Comparing implementations: transport -/

open He

theorem active {z : V 3 × V 3} (hz : sky z ∈ hall.active) :
    z.2 ≠ 0 ∧ torRad z.1 ≤ 0.12 := by
  obtain ⟨hn, k, -, hk⟩ := sky_mem_inflate_iff.mp hz
  have hx := not_lt.mp (mt mem_outer.mpr hk)
  rw [torRad_per] at hx
  exact ⟨hn, hx⟩

variable [DecidableEq I]

theorem decay_of_hops {p q : ℝ → V 3 × V 3 → ℝ}
    {a b : ℝ → V 3 × V 3 → Matrix I I ℂ}
    (hp : ∀ z, z.2 ≠ 0 → hop P p (hopBack P p z) = z)
    (hq : ∀ z, z.2 ≠ 0 → hopBack P q (hop P q z) = z)
    (he : ∀ z, sky z ∈ hall.active →
      hop P q z = hop P p z ∧ pay P q b z = pay P p a z)
    (hd : Decays P q b hall.active r) :
    Decays P p a hall.active r := by
  refine ⟨hd.compact, ?_⟩
  intro z hz
  have fwd (n : ℕ) : (hop P q)^[n] z = (hop P p)^[n] z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact (he _ (hz.forward n)).1
  have bwd (n : ℕ) : (hopBack P q)^[n] z = (hopBack P p)^[n] z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := hz.back (n + 1)
      rw [Function.iterate_succ_apply'] at h
      have hh := hq _ (active h).1
      rw [(he _ h).1, hp _ (active (hz.back n)).1] at hh
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact hh
  have eq : haul P q b z = haul P p a z := by
    funext n
    induction n with
    | zero => rw [haul_zero, haul_zero]
    | succ n ih => rw [haul_succ, haul_succ, fwd, ih, (he _ (hz.forward n)).2]
  rw [← eq]
  exact hd.decay ⟨hz.nz, fun n => by rw [fwd]; exact hz.forward n,
    fun n => by rw [bwd]; exact hz.back n⟩

omit [DecidableEq I] in
theorem Tuned.region (h : Tuned P r l) :
    ∃ T, (0:ℝ) ∈ T ∧ P ∈ T ∧ WC.Region T 2 l.w := by
  obtain ⟨T, hs, hr⟩ := h.post.regular
  exact ⟨_, hs (left_mem_Icc.mpr h.pos.le), hs (right_mem_Icc.mpr h.pos.le),
    hr.of_le (by decide)⟩

omit [DecidableEq I] in
theorem Tuned.back (h : Tuned P r l) (z : V 3 × V 3) (hn : z.2 ≠ 0) :
    hop P (ham l.w) (hopBack P (ham l.w) z) = z ∧
      hopBack P (ham l.w) (hop P (ham l.w) z) = z := by
  obtain ⟨_, h0, hP, hr⟩ := h.region
  have hm := hr.hamilton (k := 1) le_rfl false
  exact ⟨hm.ray_back hP hn h0, hm.ray_back h0 hn hP⟩

omit [DecidableEq I] in
theorem Tuned.lives (h : Tuned P r (mkActual L)) (z : V 3 × V 3) (hn : z.2 ≠ 0) :
    Bichar.Lives (LC.met L.uncurry) 0 z P :=
  let ⟨_, h0, hP, hr⟩ := h.region
  hr.lives le_rfl h0 hn hP

omit [DecidableEq I] [Fintype I] in
theorem match_germ {z : V 4} (he : R.uncurry =ᶠ[𝓝 z] L.uncurry) :
    WC.MatchLC (mkActual R).w L.uncurry z := by
  have h : WC.spDual (mkActual R).w =ᶠ[𝓝 z] fun y => (L.uncurry y).a :=
    he.mono fun _ e => congrArg LC.a e
  refine ⟨h.eq_of_nhds, h.fderiv_eq, fun i => ?_⟩
  rw [← he.eq_of_nhds]
  rfl

omit [DecidableEq I] in
theorem Matching.along (h : Matching P r s L R) (z : V 3 × V 3)
    (hz : sky z ∈ hall.active) (u : ℝ) (hu : u ∈ uIcc 0 P) :
    WC.MatchLC (mkActual R).w L.uncurry (tx u (Bichar.ray (LC.met L.uncurry) 0 z u).1) := by
  obtain ⟨hn, hx⟩ := active hz
  have hl := (h.left.lives z hn).sub hu
  rw [uIcc_of_le h.left.pos.le] at hu
  have hm (t) (ht : t ∈ Icc 0 u) := hl.sub ((uIcc_of_le hu.1).symm ▸ ht)
  let c := Bichar.ray (LC.met L.uncurry) 0 z
  have ha : torRad (c u).1 ≤ 0.12 :=
    stays h.left.post.ready.choose_spec.inner hu.1 (fun t => (c t).1) (fun t => (c t).2)
      (fun t ht => (hm t ht).finish.1) (fun t ht => (hm t ht).deriv.continuousAt.snd)
      (fun t ht => (hm t ht).finish.2) (fun t ht => (hm t ht).base_deriv)
      (by simpa only [c, Bichar.ray_self])
  apply match_germ
  have he : torRad (sp (tx u (c u).1)) < 0.121 := by rw [sp_tx]; exact ha.trans_lt (by norm_num)
  filter_upwards [((continuous_torRad.comp continuous_sp).continuousAt).eventually
    (gt_mem_nhds he)] with y hy
  exact (h.agree _ _ hy).symm

theorem Matching.cold (h : Matching P r s L R) {j b : ℝ}
    (hd : (mkActual R).Cold hall P j b) :
    (mkActual L).Cold hall P j b := by
  refine decay_of_hops (fun z hn => (h.left.back z hn).1)
    (fun z hn => (h.right.back z hn).2) ?_ hd
  intro z hz
  obtain ⟨_, g0, gP, g⟩ := h.left.region
  obtain ⟨_, f0, fP, f⟩ := h.right.region
  have hl := h.left.lives z (active hz).1
  constructor
  · have a := f.ray_lc le_rfl f0 fP hl (h.along z hz)
    have c := g.ray_lc le_rfl g0 gP hl fun _ _ => match_germ .rfl
    exact a.trans c.symm
  · have a := f.amp_lc_shift le_rfl f0 fP hl (h.along z hz) j
    have c := g.amp_lc_shift le_rfl g0 gP hl (fun _ _ => match_germ .rfl) j
    exact a.trans c.symm

/-! ## Assembly -/

public theorem panelProof [PanelAPI] [ParaPhysAPI] [RegAPI] [Storm.GeometryAPI] [RunAPI] :
    Panel where
  accepts := hall_accepts
  fits := fits
  regular hr h := h.regular hr
  upper h₀ hr h := h.upper h₀ hr
  panel := valid_tuned_all
  congr h g e :=
    let a := matching h g e
    ⟨fun _ => a.gap _, fun _ => a.fast _, fun _ _ => ⟨a.symm.cold, a.cold⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Speaker.panelProof

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker
