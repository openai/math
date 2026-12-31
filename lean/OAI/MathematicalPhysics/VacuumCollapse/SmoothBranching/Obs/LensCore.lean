module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoReshape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.CausalEdgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorMatrixTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Ray conventions and velocities

Towards `LensAPI`. Basic ray facts under the hypotheses there. The two
conventions (conformal rays normalized on [0,1]; intrinsic physical
legs) correspond once the conformal endpoint property (`HasLimit`) is
verified, which we do in the rest of this file.

Velocity control (`Bend`): in suitable local coordinates the rate of
relative change of velocity is bounded by the derivative of a potential
continuous up to the edge. On a small box where this potential varies
little, a simple bootstrap (mean value inequality, `slow` below) shows
that velocity persists up to a small relative error, between *any*
two points of a ray segment in the box. Also, on a half-open interval
ending there, velocity must have a nonzero limit, and parameter length
must be finite since the same rate (with suitable constant built in)
dominates velocity norm. Transversality comes from a similar estimate
for just the defining-function velocity, or is assumed at an ordinary
regular wall.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false

open scoped RealArith

open Filter Set
open scoped Topology Matrix Matrix.Norms.Elementwise

attribute [local irreducible] CdWithinAt HasJacWithinAt

variable {N : Mfd 4} {h g : Lor N} {M B P D : Set N} {Ω : N → ℝ}
  {x y : N}

section
variable {r p : ℝ → Tangent N} {I : Set ℝ}

public section

namespace LensWith

variable (w : LensWith h g M B P D Ω)
include w

lemma subB : M ⊆ B := w.eq ▸ inter_subset_left
lemma subP : M ⊆ P := w.eq ▸ inter_subset_right
lemma subD : M ⊆ D := w.subB.trans w.sub

lemma pos (hx : x ∈ M) : 0 < Ω x :=
  ((w.local_mem _ (w.subD hx)).self_of_nhds.2).mp (w.subP hx)

lemma zero (hx : x ∈ B \ M) : Ω x = 0 := by
  rw [w.eq] at hx
  have ⟨d, p⟩ := (w.local_mem _ (w.sub hx.1)).self_of_nhds
  exact le_antisymm (le_of_not_gt (fun ho => hx.2 ⟨hx.1, p.mpr ho⟩)) (d.mp (w.sub hx.1))

lemma isOpenM : IsOpen M := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  filter_upwards [w.reg.isOpen.mem_nhds (w.subP hx), w.nhds _ (w.subB hx)] with y hp hb
  rw [w.eq]
  exact ⟨hb (w.subPD hp), hp⟩

lemma regG : g.Regular 2 M :=
  w.reg.mono w.isOpenM w.subP

lemma regP : h.Regular 2 P where
  toGoodOn := w.good.mono w.subPD
  isOpen := w.reg.isOpen
  reg₂ := w.reg.reg₂
  reg := w.reg.reg
  smooth x hx z hz := by
    have cd := (w.cd_Ω _ (w.subPD hx)).linear_target z hz
    apply ((cd.pow 2).smul (w.reg.smooth x hx z hz)).congr_of_eventuallyEq
    filter_upwards [((N.chart z).tendsto_symm hz).eventually (w.reg.isOpen.mem_nhds hx)] with y hy
    change N.inChart h.mat (N.chart z) y =
      Ω ((N.chart z).symm y) ^ 2 • N.inChart g.mat (N.chart z) y
    unfold Mfd.inChart Mfd.pullback pull
    rw [w.conf _ hy, Matrix.mul_smul, Matrix.smul_mul]

lemma regH : h.Regular 2 M := w.regP.mono w.isOpenM w.subP

omit w in
public lemma of_pre {F : Sky N} (p : F.Pre g h M B P D) :
    LensWith h g M B P D F.Ω :=
  ⟨p.eq, p.sub, p.nhds, p.ok.sub, p.ok.local_mem, p.ok.cd_Ω,
    p.ok.conformal, p.ok.same, p.reg, p.ok.good, .inl (fun x hx => by
      obtain ⟨E, he, _, fit⟩ := p.ok.edge x hx
      exact ⟨E, he, fit.Ω⟩)⟩

end LensWith

namespace Ray

lemma terminal (hr : Ray h M x y r) : Tendsto r (𝓝[<] 1) (𝓝 (r 1)) :=
  (hr.cont _ (by exact ⟨zero_le_one, le_rfl⟩)).tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))

lemma velocity (hr : Ray h M x y r) {t} (ht : t ∈ Icc 0 1) :
    HasVelWithinAt N (fun s => (r s).base) (r t).vec (Icc 0 1) t := by
  rcases lt_or_eq_of_le ht.2 with h₁ | rfl
  · refine (hr.geo.hasVelWithinAt (t := t) ⟨ht.1, h₁⟩).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h₁))) (fun _ h => ⟨h.1.1, h.2⟩)
  · let e := N.chart (r 1).base
    let c := fun t => (r t).base
    have he := N.mem (r 1).base
    have hc : ContinuousWithinAt c (Icc 0 1) 1 :=
      Tangent.continuous_base.continuousAt.comp_continuousWithinAt (hr.cont _ ht)
    refine (hasVelWithinAt_iff (N.isChart _) he).mpr ⟨hc, ?_⟩
    obtain ⟨hb, hv⟩ := (Tangent.tendsto_iff _ he).mp hr.terminal
    let S := Ioo 0 1 ∩ c ⁻¹' e.source
    have hs : S ∈ 𝓝[<] 1 :=
      inter_mem (Ioo_mem_nhdsLT zero_lt_one) (hb (e.open_source.mem_nhds he))
    have hd (u) (hu : u ∈ S) : HasDerivAt (e ∘ c) (Tangent.coord N e (r u)) u :=
      ((hr.geo.hasVelWithinAt (Ioo_subset_Ico_self hu.1)).hasVelAt
        (Ico_mem_nhds hu.1.1 hu.1.2)).chart (N.isChart _) hu.2
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (((e.continuousAt (show c 1 ∈ e.source from he)).comp_continuousWithinAt hc).mono
        (inter_subset_left.trans Ioo_subset_Icc_self)) hs
      (hv.congr' (eventually_of_mem hs fun _ hu => (hd _ hu).deriv.symm))).mono Icc_subset_Iic_self

lemma travel [Lor.PathCalc] (hr : Ray h M x y r) :
    h.CausalOn (fun t => (r t).base) (Icc 0 1) :=
  .of_hasVelWithinAt fun _ ht => ⟨_, hr.velocity ht, hr.causal _ ht⟩

lemma half (hr : Ray h M x y r) : Leg h M y (Ico 0 1) r where
  interval := ordConnected_Ico
  start := ⟨⟨le_rfl, zero_lt_one⟩, fun _ ht => ht.1⟩
  half t ht := by
    obtain ⟨u, a, b⟩ := exists_between ht.2
    exact ⟨u, ⟨ht.1.trans a.le, b⟩, a⟩
  mem := hr.mem
  geo := hr.geo
  causal _ ht := hr.causal _ (Ico_subset_Icc_self ht)
  null _ ht := hr.null _ (Ico_subset_Icc_self ht)
  nz _ ht := hr.nz _ (Ico_subset_Icc_self ht)
  finish := by
    rw [upperEnd_Ico zero_lt_one, ← hr.finish]
    exact Tangent.continuous_base.continuousAt.tendsto.comp hr.terminal

end Ray

namespace Leg

lemma lives_start (hp : Leg h M y I p) {t} (ht : t ∈ I) : h.Lives M (p 0) t :=
  hp.geo.lives_zero_start (fun _ hu => hp.mem _ hu) (hp.interval.uIcc_subset hp.start.1 ht)

lemma flow_start [Lor.GeoCore] (hp : Leg h M y I p) (hr : h.Regular 2 M)
    {t} (ht : t ∈ I) : h.flow M (p 0) t = p t :=
  hp.geo.flow_eq hr (fun _ hu => hp.mem _ hu) (hp.interval.uIcc_subset hp.start.1 ht) rfl

end Leg

lemma null_limit (hh : h.GoodOn D)
    {α : Type*} {l : Filter α} [l.NeBot] {p : α → Tangent N} {k : Tangent N}
    (hk : k.base ∈ D) (ht : Tendsto p l (𝓝 k))
    (hp : ∀ᶠ t in l, (p t).base ∈ D ∧ h.IsCausal (p t) ∧ h.normSq (p t) = 0) :
    h.IsCausal k ∧ h.normSq k = 0 := by
  have hc := hh.coneLimit hk (Tangent.continuous_base.continuousAt.tendsto.comp ht)
    (hp.mono (fun _ h => h.1))
  refine ⟨hc.causal_of_frequently (F := fun i => (p i).vec) ht
    ((hp.mono fun _ h => h.2.1).frequently), ?_⟩
  have e : Tendsto (fun t => h.normSq (p t)) l (𝓝 (h.normSq k)) :=
    (hh.continuousOn_bil_self k hk).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht, hp.mono fun _ h => h.1⟩)
  exact tendsto_nhds_unique e (tendsto_const_nhds.congr' (hp.mono fun _ h => h.2.2.symm))

/-- Extend to a ray on the closed unit interval. -/
lemma extend_to_ray [Lor.GeoAPI] (hr : h.Regular 2 M)
    (hh : h.GoodOn D) (sub : M ⊆ D)
    (hg : h.GeoOn p (Ico 0 1))
    (hm : MapsTo (fun t => (p t).base) (Ico 0 1) M)
    (hc : h.IsCausal (p 0)) (hn : h.normSq (p 0) = 0)
    (hs : (p 0).vec ≠ 0)
    {k : Tangent N} (hd : k.base ∈ D)
    (hz : k.vec ≠ 0) (hl : Tendsto p (𝓝[<] 1) (𝓝 k)) :
    ∃ r, Ray h M (p 0).base k.base r ∧ EqOn r p (Ico 0 1) ∧ r 1 = k := by
  classical
  let r := Function.update p 1 k
  have h0 : 0 ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have he : EqOn r p (Ico 0 1) := fun _ ht => Function.update_of_ne ht.2.ne _ _
  have h1 : r 1 = k := Function.update_self ..
  have nh : Ico (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ico_mem_nhdsLT zero_lt_one
  have prop (t) (ht : t ∈ Ico 0 1) : h.IsCausal (p t) ∧ h.normSq (p t) = 0 :=
    ⟨hg.isCausal hr hm (ordConnected_Ico.uIcc_subset h0 ht) hc,
      (hg.normSq hr hm (ordConnected_Ico.uIcc_subset h0 ht)).trans hn⟩
  have hend := null_limit hh hd hl (eventually_of_mem nh
    (fun t ht => ⟨sub (hm ht), prop t ht⟩))
  have prop' (t) (ht : t ∈ Icc 0 1) :
      h.IsCausal (r t) ∧ h.normSq (r t) = 0 ∧ (r t).vec ≠ 0 := by
    rcases lt_or_eq_of_le ht.2 with a | rfl
    · have ht' : t ∈ Ico 0 1 := ⟨ht.1, a⟩
      rw [he ht']
      refine ⟨(prop _ ht').1, (prop _ ht').2, ?_⟩
      have b := ordConnected_Ico.uIcc_subset h0 ht'
      rw [← hg.flow_eq hr hm b rfl]
      exact (hg.lives_zero_start hm b).flow_vec_ne_zero hr hs
    · rw [h1]
      exact ⟨hend.1, hend.2, hz⟩
  refine ⟨r, ⟨congrArg _ (he h0), congrArg _ h1, fun t ht => ?_, hg.congr he, ?_,
    fun t ht => (prop' t ht).1, fun t ht => (prop' t ht).2.1,
    fun t ht => (prop' t ht).2.2⟩, he, h1⟩
  · rw [he ht]
    exact hm ht
  · intro t ht
    rcases lt_or_eq_of_le ht.2 with a | rfl
    · refine ((hg.congr he).continuousOn t ⟨ht.1, a⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds a)]
        with u hu hu' using ⟨hu.1, hu'⟩
    · refine ContinuousWithinAt.mono ?_ Icc_subset_Iic_self
      rw [← Iio_insert, continuousWithinAt_insert_self, ContinuousWithinAt, h1]
      exact hl.congr' (eventually_of_mem nh fun _ ht => (he ht).symm)

namespace Leg

/-- Finite parameter and velocity limit. -/
@[expose] def HasLimit (I : Set ℝ) (p : ℝ → Tangent N) : Prop :=
  BddAbove I ∧ ∃ k : Tangent N, k.vec ≠ 0 ∧ Tendsto p (upperEnd I) (𝓝 k)

end Leg
end

/-! ### Synchronizing two legs -/

private def Sync (g h : Lor N) (I J : Set ℝ) (p r : ℝ → Tangent N) : Prop :=
  ∃ s : ℝ → ℝ, s '' I = J ∧ StrictMonoOn s I ∧ s 0 = 0 ∧
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ I, (r (s t)).base = (p t).base ∧
      ∀ v, obsFreq h v (r (s t)) = c * obsFreq g v (p t)

private lemma Sync.trans {k : Lor N} {q : ℝ → Tangent N} {J K : Set ℝ}
    (a : Sync g h I J p r) (b : Sync h k J K r q) : Sync g k I K p q := by
  obtain ⟨s, rfl, ms, s0, c, hc, e⟩ := a
  obtain ⟨u, rfl, mu, u0, d, hd, f⟩ := b
  refine ⟨u ∘ s, image_comp _ _ _, mu.comp ms (mapsTo_image _ _),
    by rw [Function.comp_apply, s0, u0],
    d * c, mul_pos hd hc, fun t ht => ?_⟩
  have a := f _ (mem_image_of_mem s ht)
  exact ⟨a.1.trans (e t ht).1, fun v => by
    rw [Function.comp_apply, a.2, (e t ht).2, mul_assoc]⟩

private lemma Sync.symm {J : Set ℝ} (a : Sync g h I J p r) (h0 : 0 ∈ I) :
    Sync h g J I r p := by
  obtain ⟨s, rfl, ms, s0, c, hc, e⟩ := a
  let f := Function.invFunOn s I
  have i : LeftInvOn f s I := ms.injOn.leftInvOn_invFunOn
  refine ⟨f, i.image_image, ?_, (congrArg f s0.symm).trans (i h0), c⁻¹, inv_pos.mpr hc, ?_⟩
  · rintro _ ⟨_, hx, rfl⟩ _ ⟨_, hy, rfl⟩ lt
    rw [i hx, i hy]
    exact (ms.lt_iff_lt hx hy).mp lt
  · rintro _ ⟨t, ht, rfl⟩
    rw [i ht]
    exact ⟨(e _ ht).1.symm, fun v => by rw [(e _ ht).2, inv_mul_cancel_left₀ hc.ne']⟩

variable [Lor.GeoAPI]

private lemma Leg.change [Lor.ReshapeAPI] (hp : Leg g M y I p)
    (rg : g.Regular 2 M) (rh : h.Regular 2 M)
    (Ω : N → ℝ) (cd : ∀ x ∈ M, CdAt N line 1 Ω x)
    (pos : ∀ x ∈ M, 0 < Ω x) (eq : ∀ x ∈ M, h.mat x = Ω x ^ 2 • g.mat x)
    (same : g.SameCones h) :
    ∃ J k, Leg h M y J k ∧ Sync g h I J p k ∧ k 0 = p 0 := by
  have h0 := hp.start.1
  have hb := hp.mem 0 h0
  obtain ⟨s, s0, ms, ran, ds⟩ := rg.conformal_null rh Ω cd pos eq hb (hp.null _ h0)
  let k := h.flow M (p 0)
  have incl : I ⊆ g.life M (p 0) := fun _ => hp.lives_start
  have mono := ms.mono incl
  have incl' : s '' I ⊆ h.life M (p 0) := ran ▸ image_mono incl
  have cont : ContinuousOn s I :=
    fun t ht => (ds t (incl ht)).1.continuousAt.continuousWithinAt
  have caus : h.IsCausal (p 0) := by
    rw [Lor.IsCausal, ← same.causal]
    exact hp.causal _ h0
  have nul : h.normSq (p 0) = 0 := by
    rw [Lor.normSq, eq _ hb, smul_bil, show bil _ _ _ = 0 from hp.null _ h0, mul_zero]
  let c := Ω (p 0).base ^ 2
  have hc : 0 < c := pow_pos (pos _ hb) _
  have e (t) (ht : t ∈ I) : p t = (Ω (p t).base ^ 2 / c) • k (s t) := by
    rw [← hp.flow_start rg ht]
    exact (ds t (incl ht)).2
  have b (t) (ht : t ∈ I) : (k (s t)).base = (p t).base := by
    rw [e t ht]
    rfl
  refine ⟨s '' I, k, ?_, ⟨s, rfl, mono, s0, c, hc, ?_⟩, h.flow_zero ..⟩
  · refine {
      interval := (hp.interval.isPreconnected.image _ cont).ordConnected
      start := ?_
      half := ?_
      mem := fun _ ht => Lor.mapsTo_pos (incl' ht)
      geo := (rh.geoOn_flow _).mono incl'
      causal := fun _ ht => Lor.Lives.isCausal (incl' ht) rh caus
      null := fun _ ht => (Lor.Lives.normSq_flow (incl' ht) rh).trans nul
      nz := fun _ ht => Lor.Lives.flow_vec_ne_zero (incl' ht) rh (hp.nz _ h0)
      finish := ?_ }
    · refine ⟨⟨_, h0, s0⟩, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact s0 ▸ mono.monotoneOn h0 ht (hp.start.2 ht)
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨u, hu, htu⟩ := hp.half _ ht
      exact ⟨_, mem_image_of_mem _ hu, mono ht hu htu⟩
    · rw [upperEnd_image mono.monotoneOn, tendsto_map'_iff]
      exact hp.finish.congr' ((upperEnd_mem I).mono fun t ht => (b t ht).symm)
  · intro t ht
    refine ⟨b t ht, fun v => ?_⟩
    have ve : (p t).vec = (Ω (p t).base ^ 2 / c) • (k (s t)).vec := by
      have := congrArg Tangent.vec (e t ht)
      exact this
    rw [obsFreq, obsFreq, b t ht, eq _ (hp.mem _ ht), ve, smul_bil, bil_smul_left,
      mul_neg, ← mul_assoc, mul_div_cancel₀ _ hc.ne']

/-! ### Normalizing the affine parameter -/

omit [Lor.GeoAPI] in
private lemma Leg.interval_eq (hp : Leg h M y I p) (hb : BddAbove I) :
    ∃ b, 0 < b ∧ I = Ico 0 b := by
  have lt (t) (ht : t ∈ I) : t < sSup I := by
    obtain ⟨u, hu, htu⟩ := hp.half _ ht
    exact htu.trans_le (le_csSup hb hu)
  refine ⟨_, lt 0 hp.start.1, Set.ext fun t => ⟨fun ht => ⟨hp.start.2 ht, lt t ht⟩, fun ht => ?_⟩⟩
  obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup ⟨_, hp.start.1⟩ ht.2
  exact hp.interval.out hp.start.1 hu ⟨ht.1, htu.le⟩

private lemma Leg.normalized (hp : Leg h M y I p)
    (hr : h.Regular 2 M) (hh : h.GoodOn D) (sub : M ⊆ D) (hy : y ∈ D)
    (hl : Leg.HasLimit I p) :
    ∃ r, Ray h M (p 0).base y r ∧ Sync h h I (Ico 0 1) p r := by
  obtain ⟨hbd, k, hz, ht⟩ := hl
  have := upperEnd_neBot (s := I) ⟨_, hp.start.1⟩
  have e : k.base = y := tendsto_nhds_unique
    (Tangent.continuous_base.continuousAt.tendsto.comp ht) hp.finish
  subst y
  obtain ⟨b, hb, i⟩ := hp.interval_eq hbd
  have ran : (fun t => b * t) '' Ico 0 1 = I := by
    rw [image_mul_left_Ico hb, mul_zero, mul_one, ← i]
  have m := mapsTo_iff_image_subset.mpr ran.subset
  have ms : StrictMonoOn (fun t => b * t) (Ico 0 1) :=
    fun _ _ _ _ h => mul_lt_mul_of_pos_left h hb
  rw [← ran, upperEnd_image ms.monotoneOn, upperEnd_Ico zero_lt_one, tendsto_map'_iff] at ht
  let q t := b • p (b * t)
  have lim : Tendsto q (𝓝[<] 1) (𝓝 (b • k)) := tendsto_const_nhds.smul ht
  have h0 : 0 ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have caus : h.IsCausal (q 0) := Cone.causal.smul (hp.causal _ (m h0)) hb.le
  have nul : h.normSq (q 0) = 0 := by
    simp only [Lor.normSq, q, Tangent.smul_vec, Tangent.smul_base, bil_smul_smul,
      show bil _ _ _ = 0 from hp.null _ hp.start.1, mul_zero]
  obtain ⟨r, ray, eqn, _⟩ := extend_to_ray hr hh sub (hp.geo.scale b m)
    (fun _ hu => hp.mem _ (m hu)) caus nul
    (smul_ne_zero hb.ne' (hp.nz _ (m h0))) (k := b • k) hy
    (smul_ne_zero hb.ne' hz) lim
  rw [mul_zero] at ray
  refine ⟨r, ray, Sync.symm ⟨_, ran, ms, mul_zero _, b⁻¹, inv_pos.mpr hb, ?_⟩ h0⟩
  intro t hmem
  rw [eqn hmem]
  exact ⟨rfl, fun v => by
    rw [obsFreq, obsFreq, Tangent.smul_vec, Tangent.smul_base, bil_smul_left,
      mul_neg, inv_mul_cancel_left₀ hb.ne']⟩

public lemma LensWith.covers_of_limit [Lor.ReshapeAPI] (w : LensWith h g M B P D Ω)
    (lim : ∀ y ∈ B, ∀ I p, Leg h M y I p → Leg.HasLimit I p) : Covers h g M B := by
  have cd (x) (hx : x ∈ M) : CdAt N line 1 Ω x :=
    (w.cd_Ω x (w.subD hx)).of_le (by decide)
  constructor
  · intro y I p hy hp
    obtain ⟨J, k, hk, sk, ek⟩ := hp.change w.regG w.regH Ω cd (fun _ => w.pos)
      (fun _ hx => w.conf _ (w.subP hx)) w.same
    obtain ⟨r, hr, sr⟩ := hk.normalized w.regH w.good w.subD (w.sub hy)
      (lim _ hy _ _ hk)
    rw [ek] at hr
    exact ⟨r, hr, sk.trans sr⟩
  · intro x y r _ hr
    obtain ⟨I, p, hp, sp, _⟩ := hr.half.change w.regH w.regG (fun x => (Ω x)⁻¹)
      (fun _ hx => (cd _ hx).inv (w.pos hx).ne')
      (fun _ hx => inv_pos.mpr (w.pos hx)) (fun _ hx => by
        rw [w.conf _ (w.subP hx), inv_pow,
          inv_smul_smul₀ (pow_ne_zero _ (w.pos hx).ne')]) w.same.symm
    exact ⟨I, p, hp, sp.symm hr.half.start.1⟩

end

/-!
## Velocity control in small boxes

In a double-null chart let `v` be a causal velocity.
Roughly, the Christoffel contraction `Γ(v,v)` costs

`O(|v| + |v_y|/√y)` times velocity size,

and this also holds separately for its y-component, relative to
`|v_y|`. Importantly the rate is integrable along geodesics.

We split v into a multiple of the generator X plus w. From the
Koszul formula and `H(X,·) = f dy`:

* `Γ(X,·)` is bounded (antisymmetrization removes the singular
  normal derivative of f) with vanishing y-component;
* `Γ(w,w)` is estimated simply using `|w|² ≲ |v| |v_y|`. For its
  y-component, i.e., pairing with X, the singular normal
  derivative is multiplied by two y-components.

Finally we package both the smooth and rough estimates using a local
continuous potential whose derivative dominates the rate.
-/

namespace Bend
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix
open Coord

/-! ### Elementary estimates -/

private lemma comp_bound (v : V 4) (i : Fin 4) : |v i| ≤ ‖v‖ :=
  norm_le_pi_norm v i

private lemma bil_bound {H : Mat 4 4} {u v : V 4} {a b c : ℝ}
    (ha : ‖H‖ ≤ a) (hb : ‖u‖ ≤ b) (hc : ‖v‖ ≤ c) :
    |bil H u v| ≤ 16 * a * b * c := by
  have := abs_bil_le H u v
  norm_num at this
  refine this.trans ?_
  have hb0 := (norm_nonneg _).trans hb
  have ha0 := (norm_nonneg _).trans ha
  gcongr

private lemma dual_bound {H : Mat 4 4} {v : V 4} {a b : ℝ} (hd : H.det ≠ 0)
    (ha : ‖H⁻¹‖ ≤ a) (hb : ∀ z, |bil H z v| ≤ b * ‖z‖) :
    ‖v‖ ≤ 4 * a * b := by
  have per (i : Fin 4) : ‖(H *ᵥ v) i‖ ≤ b := by
    simpa only [Real.norm_eq_abs, bil_single_left, Pi.norm_single, norm_one, mul_one]
      using hb (Pi.single i 1)
  have hu : ‖H *ᵥ v‖ ≤ b := by
    exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (per 0))).mpr per
  have := norm_mulVec_le H⁻¹ (H *ᵥ v)
  push_cast at this
  rw [inv_mulVec_mulVec₀ hd] at this
  refine this.trans ?_
  have ha0 := (norm_nonneg _).trans ha
  gcongr

private lemma ad {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x + y| ≤ a + b :=
  (abs_add_le ..).trans (add_le_add hx hy)

private lemma sb {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x - y| ≤ a + b :=
  (abs_sub ..).trans (add_le_add hx hy)

private lemma half {x a : ℝ} (hx : |x| ≤ a) :
    |2⁻¹ * x| ≤ a / 2 := by
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  rarith [hx]

private lemma christ_bound [CurvatureAPI] {H : V 4 → Mat 4 4} {x : V 4} {A D : ℝ}
    (hm : IsMetricAt 1 H x) (ha : ‖(H x)⁻¹‖ ≤ A)
    (hd : ∀ z, ‖fderiv ℝ H x z‖ ≤ D * ‖z‖) (v : V 4) :
    ‖christApply H x v v‖ ≤ 96 * A * D * ‖v‖ ^ 2 := by
  refine (dual_bound (b := 24 * D * ‖v‖ ^ 2) hm.det_ne ha ?_).trans (by rarith)
  intro z
  rw [hm.bil_christApply]
  have f := bil_bound (u := z) (v := v) (hd v) le_rfl le_rfl
  exact (half (sb (ad f f) (bil_bound (hd z) le_rfl le_rfl))).trans (by rarith)

/-! ### The rough chart -/

open Cau

private structure Rough (E : Edge h) (x : V 4) (C : ℝ) : Prop extends E.Control x C where
  metric : IsMetricAt 1 E.H x
  pos : 0 < x 1

namespace Rough

variable {E : Edge h} {a : V 4} {C : ℝ} (r : Rough E a C)
include r

local notation "dh" => fderiv ℝ E.H a
local notation "dx" => fderiv ℝ E.X a

private lemma bd : Edge.BoundsAt E.X E.H a C := r.bounds r.pos.ne'

private lemma cn : 0 ≤ C := zero_le_one.trans r.one

private lemma rules : Edge.RulesAt E.X E.k a := E.rules a r.target

private lemma dif (w z : V 4) :
    bil (dh z) (E.X a) w = dh z 1 0 * w 1 - bil (E.H a) (dx z) w ∧
      dx z 1 = 0 := by
  let p (t : ℝ) := a + t • z
  have p0 : p 0 = a := by simp only [p, zero_smul, add_zero]
  have dp : HasDerivAt p z 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add a
  have dX := r.bd.diff_X.hasFDerivAt
  have dH := r.bd.diff.hasFDerivAt
  have dXp : HasDerivAt (E.X ∘ p) (dx z) 0 :=
    (dX.comp_hasDerivAt_of_eq 0 dp p0.symm)
  have dHp : HasDerivAt (E.H ∘ p) (dh z) 0 := dH.comp_hasDerivAt_of_eq 0 dp p0.symm
  have near : ∀ᶠ t in 𝓝 (0:ℝ), p t ∈ E.chart.target :=
    dp.continuousAt.eventually (E.chart.open_target.mem_nhds (by rw [p0]; exact r.target))
  constructor
  · have d := dHp.bil dXp (hasDerivAt_const 0 w)
    have d' := (dHp.matrix_elem 1 0).mul_const (w 1)
    have i := d.unique (d'.congr_of_eventuallyEq
      (near.mono fun t ht => (E.rules _ ht).pair_X w))
    simp only [Function.comp_apply, p0, bil_zero_right, add_zero] at i
    exact eq_sub_of_add_eq i
  · exact ((hasDerivAt_pi.mp dXp) 1).unique ((hasDerivAt_const 0 _).congr_of_eventuallyEq
      (near.mono fun t ht => (E.rules _ ht).X_y))

private lemma dx_pair (w z : V 4) :
    |bil (E.H a) (dx w) z| ≤ 16 * C ^ 2 * ‖w‖ * ‖z‖ :=
  (bil_bound r.H ((dx).le_of_opNorm_le r.bd.dX w) le_rfl).trans (by rarith)

private lemma dhX (w z : V 4) :
    |bil (dh (E.X a)) w z| ≤ 16 * C ^ 2 * ‖w‖ * ‖z‖ := by
  have b := (r.bd.tang _ r.rules.X_y).trans (mul_le_mul_of_nonneg_left r.X r.cn)
  exact (bil_bound b le_rfl le_rfl).trans (by rarith)

private lemma anti (w z : V 4) :
    |dh w 1 0 * z 1 - dh z 1 0 * w 1| ≤ 2 * C ^ 2 * ‖w‖ * ‖z‖ := by
  let u := z 1 • w - w 1 • z
  have hu : u 1 = 0 := sub_eq_zero.mpr (mul_comm _ _)
  have nu : ‖u‖ ≤ 2 * ‖w‖ * ‖z‖ := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    rarith [comp_bound z 1 * norm_nonneg w, comp_bound w 1 * norm_nonneg z]
  have d : |dh u 1 0| ≤ C * ‖u‖ :=
    le_trans (dh u).norm_entry_le_entrywise_sup_norm (r.bd.tang _ hu)
  have eqn : dh w 1 0 * z 1 - dh z 1 0 * w 1 = dh u 1 0 := by
    rw [mul_comm, mul_comm _ (w 1)]
    simp only [u, map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [eqn]
  exact d.trans (by rarith [r.one * r.cn * norm_nonneg w * norm_nonneg z, nu * r.cn])

private lemma dh_comm [CurvatureAPI] (u v w : V 4) :
    bil (dh u) v w = bil (dh u) w v := by
  rw [r.metric.bil_fderiv, r.metric.bil_fderiv, r.metric.isSymm.bil_comm _ w,
    r.metric.isSymm.bil_comm v, add_comm]

private lemma mixed [CurvatureAPI] {A : ℝ} (ha : ‖(E.H a)⁻¹‖ ≤ A) (w : V 4) :
    ‖christApply E.H a (E.X a) w‖ ≤ 100 * A * C ^ 2 * ‖w‖ := by
  refine (dual_bound (b := 25 * C ^ 2 * ‖w‖) r.metric.det_ne ha ?_).trans (by rarith)
  intro z
  rw [r.metric.bil_christApply, r.dh_comm w, (r.dif z w).1, (r.dif w z).1]
  have regroup (x a b c d : ℝ) : x + (a - b) - (c - d) = x + (a - c) + (d - b) := by rarith
  rw [regroup]
  exact (half (ad (ad (r.dhX z w) (r.anti w z)) (sb (r.dx_pair z w) (r.dx_pair w z)))).trans
    (by rarith)

private lemma mixed_y [CurvatureAPI] (w : V 4) :
    christApply E.H a (E.X a) w 1 = 0 := by
  have d := (r.dif (E.X a) w).1
  have z := (r.dif (E.X a) w).2
  have p : bil (E.H a) (dx w) (E.X a) = E.f a * dx w 1 :=
    (r.metric.isSymm.bil_comm ..).trans (r.rules.pair_X _)
  rw [p, z, r.rules.X_y, mul_zero, mul_zero, sub_self] at d
  have p' (v) : bil (E.H a) (E.X a) v = E.f a * v 1 := r.rules.pair_X _
  apply (mul_eq_zero.mp _).resolve_left r.f_pos.ne'
  rw [← p', r.metric.bil_christApply, d, add_zero, sub_self, mul_zero]

local notation "S" => (√(a 1))⁻¹

private lemma sn : 0 ≤ S := (inv_pos.mpr (Real.sqrt_pos_of_pos r.pos)).le

private lemma dh_gen (w) : ‖dh w‖ ≤ C * S * ‖w‖ := by
  have b := r.bd.d w
  rw [abs_of_pos r.pos] at b
  rw [mul_right_comm]
  exact (le_mul_inv_iff₀ (Real.sqrt_pos_of_pos r.pos)).mpr ((mul_comm ..).trans_le b)

private lemma dhf (w) : |dh w 1 0 * w 1| ≤ 2 * C ^ 2 * ‖w‖ ^ 2 + C * S * |w 1| ^ 2 := by
  let z : V 4 := Pi.single 1 1
  have z1 : z 1 = 1 := Pi.single_eq_same ..
  have zn : ‖z‖ = 1 := (Pi.norm_single _).trans (norm_one)
  have b := r.anti w z
  rw [z1, mul_one, zn, mul_one] at b
  have e : |dh z 1 0 * w 1| ≤ C * S * |w 1| := by
    have b' := r.dh_gen z
    rw [zn, mul_one] at b'
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      (le_trans (dh z).norm_entry_le_entrywise_sup_norm b') (abs_nonneg _)
  have l := ad b e
  rw [sub_add_cancel] at l
  rw [abs_mul]
  rarith [l * abs_nonneg (w 1), comp_bound w 1 * norm_nonneg w * sq_nonneg C]

private lemma y_generic [CurvatureAPI] (w) :
    |christApply E.H a w w 1| ≤ 26 * C ^ 3 * ‖w‖ ^ 2 + C ^ 2 * S * |w 1| ^ 2 := by
  let Y := christApply E.H a w w 1
  have b : |E.f a * Y| ≤ 26 * C ^ 2 * ‖w‖ ^ 2 + C * S * |w 1| ^ 2 := by
    have p : bil (E.H a) (E.X a) (christApply E.H a w w) = E.f a * Y := r.rules.pair_X _
    rw [← p, r.metric.bil_christApply, (r.dif w w).1]
    have d := sb (r.dhf w) (r.dx_pair w w)
    exact (half (sb (ad d d) (r.dhX w w))).trans (by rarith)
  have b' := mul_le_mul r.inv_f b (abs_nonneg _) r.cn
  rw [abs_mul, abs_of_pos r.f_pos, inv_mul_cancel_left₀ r.f_pos.ne'] at b'
  exact b'.trans (by rarith)

private lemma screen_bound {v} (hv : E.k.causal a v) :
    ‖v - v 0 • E.X a‖ ^ 2 ≤ 4 * C * ‖v‖ * |v 1| := by
  obtain ⟨hu, hy, scr⟩ := r.causal hv
  have raw := norm_sub_le (E.screen a v) (v 1 • Edge.L)
  have nL : ‖Edge.L‖ = 1 := by simp [Edge.L, Pi.norm_single]
  rw [show E.screen a v - v 1 • Edge.L = _ from add_sub_cancel_right _ _,
    norm_smul, nL, mul_one, Real.norm_eq_abs] at raw
  refine (pow_le_pow_left₀ (norm_nonneg _) raw 2).trans ?_
  rw [← abs_of_nonpos hy] at scr
  have u : v 0 ≤ ‖v‖ := (le_abs_self _).trans (comp_bound v 0)
  rarith [sq_nonneg (‖E.screen a v‖ - |v 1|), scr,
    u * r.cn * abs_nonneg (v 1), comp_bound v 1 * abs_nonneg (v 1),
    r.one * norm_nonneg v * abs_nonneg (v 1)]

variable [CurvatureAPI]

private lemma split (v : V 4) :
    let w := v - v 0 • E.X a
    christApply E.H a v v =
      christApply E.H a w w + v 0 • christApply E.H a (E.X a) (v + w) := by
  intro w
  have e : v - w = v 0 • E.X a := sub_sub_cancel _ _
  clear_value w
  rw [← christApply_smul_left, ← e, christApply_sub_left,
    christApply_add_right, christApply_add_right, r.metric.christApply_symm v w]
  abel

private lemma full {v} (hv : E.k.causal a v) {A} (ha : ‖(E.H a)⁻¹‖ ≤ A) :
    ‖christApply E.H a v v‖ ≤
      (384 * A * C ^ 2 + 300 * A * C ^ 3) * (‖v‖ + S * |v 1|) * ‖v‖ := by
  have c := r.cn
  have an := (norm_nonneg _).trans ha
  have s := r.sn
  let w := v - v 0 • E.X a
  have b : ‖v + w‖ ≤ 3 * C * ‖v‖ := by
    have l := norm_sub_le v (v 0 • E.X a)
    rw [norm_smul, Real.norm_eq_abs] at l
    change ‖w‖ ≤ _ at l
    rarith [norm_add_le v w, l, comp_bound v 0 * c, r.X * abs_nonneg (v 0), r.one * norm_nonneg v]
  rw [r.split v]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h1 := (christ_bound r.metric ha r.dh_gen w).trans
    (mul_le_mul_of_nonneg_left (r.screen_bound hv) (by positivity))
  have h2 := (r.mixed ha (v + w)).trans
    (mul_le_mul_of_nonneg_left b (by positivity))
  exact (add_le_add h1 (mul_le_mul (comp_bound v 0) h2 (norm_nonneg _) (norm_nonneg _))).trans (by
    rarith [show 0 ≤ A * C ^ 2 * ‖v‖ ^ 2 by positivity,
      show 0 ≤ A * C ^ 3 * ‖v‖ * S * |v 1| by positivity])

private lemma transverse {v} (hv : E.k.causal a v) :
    |christApply E.H a v v 1| ≤
      (104 * C ^ 4 + C ^ 2) * (‖v‖ + S * |v 1|) * |v 1| := by
  have c := r.cn
  have s := r.sn
  let w := v - v 0 • E.X a
  have wy : w 1 = v 1 := by simp [w, r.rules.X_y]
  rw [r.split v, Pi.add_apply, Pi.smul_apply, r.mixed_y, smul_zero, add_zero]
  refine (r.y_generic w).trans ?_
  rw [wy]
  refine ((add_le_add_left
    (mul_le_mul_of_nonneg_left (r.screen_bound hv)
      (by positivity : 0 ≤ 26 * C ^ 3)) _)).trans ?_
  rarith [show 0 ≤ C ^ 4 * S * |v 1| ^ 2 by positivity,
    show 0 ≤ C ^ 2 * ‖v‖ * |v 1| by positivity]

end Rough

/-! ### Local potential -/

private structure Potential (h : Lor N) (M : Set N)
    (e : OpenPartialHomeomorph N (V 4)) (U : Set N) (φ : V 4 → ℝ)
    (transverse : Prop) : Prop where
  chart : IsChart N 2 e
  sub : U ⊆ e.source
  cont : Continuous φ
  controls (x : N) (_ : x ∈ U) (_ : x ∈ M)
      {z : ℝ → V 4} {v : V 4} {t : ℝ} :
    z t = e x → HasDerivAt z v t → (h.inChart e).causal (e x) v →
      ∃ d, HasDerivAt (φ ∘ z) d t ∧ ‖v‖ ≤ d ∧
        let a := christApply (N.inChart h.mat e) (e x) v v
        ‖a‖ ≤ d * ‖v‖ ∧ (transverse → |a 1| ≤ d * |v 1|)

private lemma local_bound {α : Type*} [TopologicalSpace α] {S : Type*}
    [SeminormedAddCommGroup S] {f : α → S} {x : α} (hf : ContinuousAt f x) :
    ∃ C, 0 < C ∧ ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ C :=
  ⟨‖f x‖ + 1, by positivity,
    (hf.norm.eventually (gt_mem_nhds (lt_add_one _))).mono (fun _ h => le_of_lt h)⟩

private lemma speed {C : V 4 → Cone 4} {x : V 4}
    (hg : (C x).Good) (hc : ContinuousAt C x) :
    ∃ A, 0 < A ∧ ∃ p, ∀ᶠ z in 𝓝 x,
      ‖(C z).g⁻¹‖ ≤ A ∧ ∀ v, (C z).causal v → ‖v‖ ≤ p ⬝ᵥ v := by
  obtain ⟨p, hp⟩ := hg.exists_temporal
  obtain ⟨r, _, hr⟩ := hp.eventually_speed
  obtain ⟨A, ha, b⟩ := local_bound
    ((Cone.continuous_g.continuousAt.comp hc).matrix_inv hg.det_ne)
  refine ⟨A, ha, r • p, ?_⟩
  filter_upwards [b, (hc.tendsto.prodMk_nhds tendsto_const_nhds).eventually hr]
    with z hz hs
  refine ⟨hz, fun v hv => ?_⟩
  rw [smul_dotProduct]
  exact hs v hv

private lemma linear_rate (p : V 4) {z : ℝ → V 4} {v t} (hz : HasDerivAt z v t) :
    HasDerivAt (fun r => p ⬝ᵥ z r) (p ⬝ᵥ v) t := by
  simpa only [zero_dotProduct, zero_add] using (hasDerivAt_const _ p).dotProduct hz

private lemma chart_speed {e : OpenPartialHomeomorph N (V 4)} (he : IsChart N 2 e)
    (hh : h.GoodOn B) (hx : x ∈ e.source) (hB : B ∈ 𝓝 x) :
    ∃ A, 0 < A ∧ ∃ p, ∀ᶠ z in 𝓝 (e x),
      ‖(N.inChart h.mat e z)⁻¹‖ ≤ A ∧ ∀ v, (h.inChart e).causal z v → ‖v‖ ≤ p ⬝ᵥ v := by
  have hc : (h.inChart e).GoodOn (e.target ∩ e.symm ⁻¹' B) :=
    hh.inChart (he.of_le (by decide)) inter_subset_left (fun _ h => h.2)
  have hs := inter_mem (e.open_target.mem_nhds (e.map_source hx)) (e.tendsto_symm hx hB)
  have eqn : N.inChart h.mat e = fun z => ((h.inChart e).cone z).g := rfl
  rw [eqn]
  exact speed (C := (h.inChart e).cone) (hc.good _ (mem_of_mem_nhds hs))
    (hc.continuousOn.continuousAt hs)

variable [CurvatureAPI]

private lemma regular {V : Set N} (hr : h.Regular 2 V) (sub : M ⊆ V) (hx : x ∈ V) :
    ∃ e U φ, U ∈ 𝓝 x ∧ Potential h M e U φ False := by
  let e := N.chart x
  have hs := N.mem x
  have he := hr.reg₂.isChart x
  obtain ⟨A, ha, p, hp⟩ := chart_speed he hr.toGoodOn hs (hr.isOpen.mem_nhds hx)
  let H := N.inChart h.mat e
  have cd : ContDiffAt ℝ 2 H (e x) := hr.smooth x hx x hs
  obtain ⟨D, hd, b⟩ := local_bound (cd.continuousAt_fderiv (by decide))
  obtain ⟨U, hU, spec⟩ := eventually_iff_exists_mem.mp
    ((e.continuousAt hs).eventually (hp.and b))
  let K := max 1 (96 * A * D)
  refine ⟨e, e.source ∩ U, fun z => K * (p ⬝ᵥ z), inter_mem (e.open_source.mem_nhds hs) hU,
    he, inter_subset_left, continuous_const.mul (continuous_const.dotProduct continuous_id), ?_⟩
  intro y hy hym z v t _ hz hv
  obtain ⟨⟨a, pv⟩, d⟩ := spec _ hy.2
  have l := pv _ hv
  have pn := (norm_nonneg _).trans l
  refine ⟨_, (linear_rate p hz).const_mul K, l.trans (le_mul_of_one_le_left pn (le_max_left ..)),
    ?_, fun f => f.elim⟩
  have hm : IsMetricAt 1 H (e y) :=
    ((hr.isMetricAt (sub hym)).of_le (by decide)).inChart he hy.1
  refine (christ_bound hm a (fun _ => (fderiv ℝ H (e y)).le_of_opNorm_le d _) v).trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg (le_max_right ..) l (by positivity) pn) (norm_nonneg _)

omit [CurvatureAPI] in
private lemma rough_rate (p : V 4) {z : ℝ → V 4} {v t}
    (hz : HasDerivAt z v t) (hp : 0 < z t 1) (hv : v 1 ≤ 0) :
    HasDerivAt (fun r => p ⬝ᵥ z r - 2 * √(z r 1))
      (p ⬝ᵥ v + (√(z t 1))⁻¹ * |v 1|) t := by
  refine ((linear_rate p hz).sub (((hasDerivAt_pi.mp hz 1).sqrt hp.ne').const_mul 2)).congr_deriv ?_
  rw [abs_of_nonpos hv, div_eq_mul_inv, mul_inv]
  rarith

variable [EdgeAPI]

private lemma edge (w : LensWith h g M B P D Ω) (E : Edge h)
    (eq : ∀ y ∈ E.chart.source, Ω y = E.chart y 1) (hx : x ∈ E.chart.source) :
    ∃ U φ, U ∈ 𝓝 x ∧ Potential h M E.chart U φ True := by
  have eqn : N.inChart h.mat E.chart = E.H := rfl
  obtain ⟨A, ha, p, hp⟩ := chart_speed E.isChart E.goodOn hx (E.chart.open_source.mem_nhds hx)
  rw [eqn] at hp
  obtain ⟨C, hc⟩ := EdgeAPI.control E _ (E.chart.map_source hx)
  obtain ⟨U, hU, spec⟩ := eventually_iff_exists_mem.mp
    ((E.chart.continuousAt hx).eventually (hp.and hc))
  let K := max 1 (max (384 * A * C ^ 2 + 300 * A * C ^ 3) (104 * C ^ 4 + C ^ 2))
  have k1 : 1 ≤ K := le_max_left ..
  have kn := zero_le_one.trans k1
  refine ⟨E.chart.source ∩ U, fun z => K * (p ⬝ᵥ z - 2 * √(z 1)),
    inter_mem (E.chart.open_source.mem_nhds hx) hU, E.isChart, inter_subset_left,
    continuous_const.mul ((continuous_const.dotProduct continuous_id).sub
      (continuous_const.mul (continuous_apply _).sqrt)), ?_⟩
  intro y hy hym z v t ez hz hv
  obtain ⟨⟨a, pv⟩, c⟩ := spec _ hy.2
  have pos : 0 < E.chart y 1 := (eq y hy.1) ▸ w.pos hym
  have r : Rough E (E.chart y) C :=
    ⟨c, eqn ▸ (((w.regH.isMetricAt hym).of_le (by decide)).inChart E.isChart hy.1), pos⟩
  have ny := (r.causal hv).2.1
  have d := (rough_rate p hz (ez.symm ▸ pos) ny).const_mul K
  rw [ez] at d
  let R := ‖v‖ + (√(E.chart y 1))⁻¹ * |v 1|
  have lv : ‖v‖ ≤ R := le_add_of_nonneg_right (by positivity)
  have rn := (norm_nonneg _).trans lv
  have ld := mul_le_mul_of_nonneg_left (add_le_add_left (pv v hv)
    ((√(E.chart y 1))⁻¹ * |v 1|)) kn
  rw [eqn]
  refine ⟨_, d, lv.trans ((le_mul_of_one_le_left rn k1).trans ld), (r.full hv a).trans ?_,
    fun _ => (r.transverse hv).trans ?_⟩
  · refine mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right ?_ rn) ld)
      (norm_nonneg _)
    exact le_sup_of_le_right (le_max_left ..)
  · refine mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right ?_ rn) ld)
      (abs_nonneg _)
    exact le_sup_of_le_right (le_max_right ..)

/-- A potential in a neighborhood of each point. -/
private lemma exists_potential (w : LensWith h g M B P D Ω) (hx : x ∈ D) :
    ∃ transverse e U φ, U ∈ 𝓝 x ∧ Potential h M e U φ transverse := by
  by_cases hx' : x ∈ P
  · exact ⟨_, regular w.regP w.subP hx'⟩
  rcases w.edge_or_regular with he | ⟨⟨_, sub, hr⟩, _⟩
  · obtain ⟨E, hs, eq⟩ := he x ⟨hx, hx'⟩
    exact ⟨_, _, edge w E eq hs⟩
  · exact ⟨_, regular hr (w.subD.trans sub) (sub hx)⟩

end Bend

/-! ## Comparing velocities -/

namespace Bend

private lemma increasing {J : Set ℝ} (hj : J.OrdConnected)
    {f : ℝ → ℝ} (hc : ContinuousOn f J)
    (h : ∀ t ∈ interior J, ∃ d, HasDerivAt f d t ∧ 0 ≤ d) :
    MonotoneOn f J := by
  apply monotoneOn_of_deriv_nonneg hj.convex hc
  · intro t ht
    obtain ⟨_, hd, _⟩ := h t ht
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨_, hd, hn⟩ := h t ht
    rwa [hd.deriv]

/-- Small swing of the potential ⇒ slow relative variation.
Take K the maximum of |v| on the interval. Scalarize with a
norm-one functional. The derivative of the scalarized v is bounded by
`K ψ'`, so velocity difference between any two points is bounded by
K times potential difference; comparing to a maximizing point hence
`K ≤ 2|v(a)|`. -/
private lemma slow {J : Set ℝ} (hj : J.OrdConnected) (compact : IsCompact J)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : ℝ → ℝ} {v : ℝ → F} (cp : ContinuousOn ψ J)
    (small : ∀ a ∈ J, ∀ b ∈ J, |ψ b - ψ a| ≤ 1 / 2)
    (cv : ContinuousOn v J)
    (h : ∀ t ∈ interior J, ∃ d w, HasDerivAt ψ d t ∧ HasDerivAt v w t ∧
      0 ≤ d ∧ ‖w‖ ≤ d * ‖v t‖)
    {a b} (ha : a ∈ J) (hb : b ∈ J) :
    ‖v b - v a‖ ≤ 2 * ‖v a‖ * |ψ b - ψ a| := by
  obtain ⟨s, hs, mx⟩ := compact.exists_isMaxOn ⟨_, ha⟩ cv.norm
  let K := ‖v s‖
  have kn : 0 ≤ K := norm_nonneg _
  have bound {x y} (hx : x ∈ J) (hy : y ∈ J) (le : x ≤ y) :
      ‖v y - v x‖ ≤ K * |ψ y - ψ x| := by
    obtain ⟨f, n, e⟩ := exists_dual_vector'' ℝ (v y - v x)
    have m : MonotoneOn (fun t => ψ t * K - f (v t)) J := by
      refine increasing hj ((cp.mul continuousOn_const).sub
        (f.continuous.comp_continuousOn cv)) ?_
      intro t ht
      obtain ⟨d, w, dp, dv, dn, dw⟩ := h t ht
      refine ⟨_, (dp.mul_const _).sub (f.hasFDerivAt.comp_hasDerivAt t dv), sub_nonneg.mpr ?_⟩
      have fw : f w ≤ ‖w‖ := by
        simpa only [one_mul] using
          (le_abs_self _).trans (f.le_of_opNorm_le n w)
      exact fw.trans (dw.trans (mul_le_mul_of_nonneg_left (mx (interior_subset ht)) dn))
    change f _ = ‖v y - v x‖ at e
    rw [← e, map_sub]
    have m' : ψ x * K - f (v x) ≤ ψ y * K - f (v y) := m hx hy le
    rarith [m', le_abs_self (ψ y - ψ x) * kn]
  have bd (t) (ht : t ∈ J) : ‖v t - v a‖ ≤ K * |ψ t - ψ a| := by
    rcases le_total a t with h | h
    · exact bound ha ht h
    · rw [norm_sub_rev, abs_sub_comm]
      exact bound ht ha h
  have k : K ≤ 2 * ‖v a‖ := by
    have tri : K - ‖v a‖ ≤ ‖v s - v a‖ := norm_sub_norm_le ..
    rarith [tri, bd s hs, small a ha s hs * kn]
  exact (bd b hb).trans (mul_le_mul_of_nonneg_right k (abs_nonneg _))

/-- Estimates along an interval, in chart coordinates. -/
private structure Controlled (J : Set ℝ) (z v : ℝ → V 4) (ψ : ℝ → ℝ) (face : Prop) : Prop where
  interval : J.OrdConnected
  pos : ContinuousOn z J
  vel : ContinuousOn v J
  pot : ContinuousOn ψ J
  small : ∀ a ∈ J, ∀ b ∈ J, |ψ b - ψ a| ≤ 1 / 2
  interior_data : ∀ t ∈ interior J, HasDerivAt z (v t) t ∧
    ∃ d w, HasDerivAt ψ d t ∧ HasDerivAt v w t ∧ ‖v t‖ ≤ d ∧
      ‖w‖ ≤ d * ‖v t‖ ∧ (face → |w 1| ≤ d * |v t 1|)

variable {J : Set ℝ} {z v : ℝ → V 4} {ψ : ℝ → ℝ} {face : Prop} {a b : ℝ}

namespace Controlled

private lemma bound (c : Controlled J z v ψ face) (ha : a ∈ J) (hb : b ∈ J) :
    ‖v b - v a‖ ≤ 2 * ‖v a‖ * |ψ b - ψ a| := by
  have s := c.interval.uIcc_subset ha hb
  refine slow ordConnected_uIcc isCompact_uIcc (c.pot.mono s)
    (fun _ ha _ hb => c.small _ (s ha) _ (s hb))
    (c.vel.mono s) ?_ left_mem_uIcc right_mem_uIcc
  intro t ht
  obtain ⟨_, d, w, dp, dv, nd, hw, _⟩ := c.interior_data t (interior_mono s ht)
  exact ⟨_, _, dp, dv, (norm_nonneg _).trans nd, hw⟩

private lemma norm_le (c : Controlled J z v ψ face) (ha : a ∈ J) (hb : b ∈ J) :
    ‖v b‖ ≤ 2 * ‖v a‖ := by
  rarith [c.bound ha hb, c.small _ ha _ hb * norm_nonneg (v a), norm_sub_norm_le (v b) (v a)]

private lemma duration (c : Controlled J z v ψ face) (ha : a ∈ J) (hb : b ∈ J) :
    |b - a| * ‖v a‖ ≤ 1 := by
  have m : MonotoneOn (fun t => ψ t - t * (‖v a‖ / 2)) J := by
    refine increasing c.interval (c.pot.sub (continuousOn_id.mul continuousOn_const)) ?_
    intro t ht
    obtain ⟨_, d, _, dp, _, nd, _⟩ := c.interior_data t ht
    exact ⟨_, dp.sub ((hasDerivAt_id' t).mul_const _), by
      rarith [c.norm_le (interior_subset ht) ha, nd]⟩
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    rarith [m ha hb h, (le_abs_self _).trans (c.small _ ha _ hb)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    rarith [m hb ha h, (le_abs_self _).trans (c.small _ hb _ ha)]

private lemma bdd (c : Controlled J z v ψ face) (ha : a ∈ J) (hn : v a ≠ 0) :
    BddAbove J := by
  refine ⟨a + 1 / ‖v a‖, fun b hb => ?_⟩
  rw [← sub_le_iff_le_add']
  exact (le_abs_self _).trans ((le_div_iff₀ (norm_pos_iff.mpr hn)).mpr (c.duration ha hb))

private lemma limit (c : Controlled J z v ψ face) (ha : a ∈ J) (hn : v a ≠ 0)
    {l : Filter ℝ} [l.NeBot] (hj : J ∈ l) {q} (hp : Tendsto ψ l (𝓝 q)) :
    ∃ w, w ≠ 0 ∧ Tendsto v l (𝓝 w) := by
  have cau : Cauchy (map v l) := by
    rw [cauchy_map_iff, tendsto_uniformity_iff_dist_tendsto_zero]
    have b : Tendsto (fun t => 2 * (2 * ‖v a‖) * |ψ t.1 - ψ t.2|) (l ×ˢ l) (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self, abs_zero, mul_zero] using
        ((hp.comp (tendsto_fst (g := l))).sub (hp.comp tendsto_snd)).abs.const_mul (2 * (2 * ‖v a‖))
    refine ⟨inferInstance, squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ b⟩
    refine eventually_of_mem (prod_mem_prod hj hj) fun t ht => ?_
    rw [dist_eq_norm]
    exact (c.bound ht.2 ht.1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (c.norm_le ha ht.2) zero_le_two) (abs_nonneg _))
  obtain ⟨w, hw⟩ := cauchy_iff_exists_le_nhds.mp cau
  change Tendsto _ _ _ at hw
  refine ⟨w, ?_, hw⟩
  rintro rfl
  have l := ge_of_tendsto (hw.norm.const_mul 2)
    (eventually_of_mem hj fun _ ht => c.norm_le ht ha)
  rw [norm_zero, mul_zero] at l
  exact (norm_pos_iff.mpr hn).not_ge l

private lemma drift (c : Controlled J z v ψ True) (ha : a ∈ J) (hb : b ∈ J) :
    |v b 1 - v a 1| ≤ |v a 1| := by
  have s := c.interval.uIcc_subset ha hb
  calc
    _ ≤ 2 * |v a 1| * |ψ b - ψ a| := by
      refine slow ordConnected_uIcc isCompact_uIcc (c.pot.mono s)
        (fun _ ha _ hb => c.small _ (s ha) _ (s hb))
        (((continuous_apply 1).comp_continuousOn c.vel).mono s)
        ?_ left_mem_uIcc right_mem_uIcc
      intro u hu
      obtain ⟨_, d, w, dp, dv, nd, _, y⟩ := c.interior_data u (interior_mono s hu)
      exact ⟨_, _, dp, hasDerivAt_pi.mp dv 1, (norm_nonneg _).trans nd, y trivial⟩
    _ ≤ _ := by rarith [c.small _ ha _ hb * abs_nonneg (v a 1)]

private lemma transverse (c : Controlled J z v ψ True) (ha : a ∈ J) (hb : b ∈ J)
    (le : a ≤ b) (drop : z b 1 < z a 1) : v b 1 < 0 := by
  by_contra! nn
  have pos (t) (ht : t ∈ J) : 0 ≤ v t 1 := by
    have bd := c.drift hb ht
    rw [abs_of_nonneg nn] at bd
    rarith [(abs_le.mp bd).1]
  exact drop.not_ge ((increasing c.interval ((continuous_apply 1).comp_continuousOn c.pos)
    (fun t ht => ⟨_, hasDerivAt_pi.mp (c.interior_data t ht).1 1,
      pos t (interior_subset ht)⟩)) ha hb le)

end Controlled

variable {e : OpenPartialHomeomorph N (V 4)} {U : Set N} {φ : V 4 → ℝ}

private def Tight (U : Set N) (φ : V 4 → ℝ) (e : OpenPartialHomeomorph N (V 4)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, |φ (e y) - φ (e x)| ≤ 1 / 2

variable [ConnectAPI]

private lemma Potential.controlled
    (P : Potential h M e U φ face) (hr : h.Regular 2 M)
    {p : ℝ → Tangent N} (hj : J.OrdConnected) (cp : ContinuousOn p J)
    (hp : h.GeoOn p (interior J))
    (mem : ∀ t ∈ interior J, (p t).base ∈ M)
    (caus : ∀ t ∈ interior J, h.IsCausal (p t))
    {S} (hs : S ⊆ U) (small : Tight S φ e) (maps : ∀ t ∈ J, (p t).base ∈ S) :
    Controlled J (fun t => e (p t).base) (fun t => Tangent.coord N e (p t))
      (fun t => φ (e (p t).base)) face := by
  have src t (ht : t ∈ J) := P.sub (hs (maps t ht))
  have cz := e.continuousOn.comp (Tangent.continuous_base.comp_continuousOn cp)
    (fun _ ht => src _ ht)
  have he := P.chart.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  refine ⟨hj, cz,
    fun t ht => ((Tangent.tendsto_iff_chart he (src t ht)).mp (cp t ht)).2,
    P.cont.comp_continuousOn cz,
    fun _ ha _ hb => small _ (maps _ ha) _ (maps _ hb), ?_⟩
  intro t ht
  have hh := src _ (interior_subset ht)
  have cv := ((h.isoEmb_chart₁ he).causal_iff hh).mpr (caus t ht)
  have f := ((ConnectAPI.hasCov_chart_iff (c := fun t => (p t).base) (t := t)
    ((hr.isMetricAt (mem t ht)).of_le (by decide)) P.chart hh).mp (hp t ht)).2
  rw [Matrix.mulVec_zero, ConnectAPI.hasCov_flat_iff, zero_sub] at f
  have dz := f.1.hasDerivAt (isOpen_interior.mem_nhds ht)
  obtain ⟨d, dp, b, g, y⟩ := P.controls _ (hs (maps _ (interior_subset ht))) (mem t ht)
    (z := e ∘ fun t => (p t).base) rfl dz cv
  refine ⟨dz, d, _, dp, f.2.hasDerivAt (isOpen_interior.mem_nhds ht), b, ?_, fun fc => ?_⟩
  · rw [norm_neg]
    exact g
  · rw [Pi.neg_apply, abs_neg]
    exact y fc

omit [ConnectAPI] in
private lemma Potential.shrink (P : Potential h M e U φ face) (hx : U ∈ 𝓝 x)
    (δ : ℝ) (d : 0 < δ) :
    ∃ S ∈ 𝓝 x, S ⊆ U ∧ Tight S φ e ∧ ∀ y ∈ S, ∀ z ∈ S, |φ (e y) - φ (e z)| ≤ δ := by
  let r := min (1/2) δ
  have cr : 0 < r / 2 := by unfold r; positivity
  have n := P.cont.continuousAt.comp (e.continuousAt (P.sub (mem_of_mem_nhds hx)))
  obtain ⟨S, hS, hs⟩ := eventually_iff_exists_mem.mp
    (n.eventually (Metric.ball_mem_nhds _ cr))
  have b (y) (hy : y ∈ U ∩ S) (z) (hz : z ∈ U ∩ S) :
      |φ (e y) - φ (e z)| ≤ r := by
    rw [← Real.dist_eq]
    exact (dist_triangle_right _ _ (φ (e x))).trans
      ((add_le_add (Metric.mem_ball.mp (hs _ hy.2)).le
        (Metric.mem_ball.mp (hs _ hz.2)).le).trans (add_halves _).le)
  exact ⟨_, inter_mem hx hS, inter_subset_left,
    fun y hy z hz => (b z hz y hy).trans (min_le_left ..),
    fun y hy z hz => (b y hy z hz).trans (min_le_right ..)⟩

public lemma hasLimit [Lor.GeoCore] [CurvatureAPI] [Cau.EdgeAPI]
    (w : LensWith h g M B P D Ω) (hy : y ∈ D)
    {I : Set ℝ} {p} (hp : Leg h M y I p) : Leg.HasLimit I p := by
  obtain ⟨q, e, U, φ, nu, K⟩ := exists_potential w hy
  obtain ⟨S, ns, su, tight, _⟩ := K.shrink nu _ zero_lt_one
  have ne : I.Nonempty := ⟨_, hp.start.1⟩
  have := upperEnd_neBot ne
  obtain ⟨a, ha, tail⟩ := (eventually_upperEnd ne).mp (hp.finish.eventually ns)
  let J := I ∩ Ici a
  have ji : J ⊆ I := inter_subset_left
  have ii := (interior_subset (s := J)).trans ji
  have c := K.controlled w.regH (hp.interval.inter ordConnected_Ici)
    (hp.geo.continuousOn.mono ji) (hp.geo.mono ii)
    (fun _ ht => hp.mem _ (ii ht)) (fun _ ht => hp.causal _ (ii ht))
    su tight (fun _ ht => tail _ ht.1 ht.2)
  have aj : a ∈ J := ⟨ha, self_mem_Ici⟩
  have h1 := K.chart.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have hn : Tangent.coord N e (p a) ≠ 0 := mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr
    (h1.det_jac_ne (K.sub (su (tail a ha le_rfl))))) (hp.nz _ ha)
  constructor
  · obtain ⟨b, hb⟩ := c.bdd aj hn
    refine ⟨b, fun t ht => ?_⟩
    rcases le_total a t with h | h
    · exact hb ⟨ht, h⟩
    · exact h.trans (hb aj)
  · have ey := K.sub (mem_of_mem_nhds nu)
    obtain ⟨v, nz, lim⟩ := c.limit aj hn (inter_mem (upperEnd_mem I) (upperEnd_ge ha))
      (K.cont.continuousAt.tendsto.comp ((e.continuousAt ey).tendsto.comp hp.finish))
    obtain ⟨u, hu⟩ := mulVec_surjective_iff_det_ne.mpr (h1.det_jac_ne ey) v
    refine ⟨⟨y, u⟩, ?_, (Tangent.tendsto_iff_chart h1 ey).mpr ⟨hp.finish, ?_⟩⟩
    · change u ≠ 0
      rintro rfl
      exact nz (hu.symm.trans (Matrix.mulVec_zero _))
    · rw [show Tangent.coord N e ⟨y, u⟩ = v from hu]
      exact lim

variable {r : ℝ → Tangent N}

private lemma Potential.on_ray (K : Potential h M e U φ face) (hh : h.Regular 2 M)
    (hr : Ray h M x y r) (hj : J.OrdConnected) (ji : J ⊆ Icc 0 1)
    {S} (hs : S ⊆ U) (small : Tight S φ e) (maps : ∀ t ∈ J, (r t).base ∈ S) :
    Controlled J (fun t => e (r t).base) (fun t => Tangent.coord N e (r t))
      (fun t => φ (e (r t).base)) face := by
  have ij : interior J ⊆ Ico 0 1 := by
    apply (interior_mono ji).trans
    rw [interior_Icc]
    exact Ioo_subset_Ico_self
  exact K.controlled hh hj (hr.cont.mono ji) (hr.geo.mono ij)
    (fun _ ht => hr.mem _ (ij ht)) (fun _ ht => hr.causal _ (ji (interior_subset ht)))
    hs small maps

variable [CurvatureAPI] [Cau.EdgeAPI]

omit [ConnectAPI] [CurvatureAPI] [Cau.EdgeAPI] in
private lemma rate (he : IsChart N 1 e) (eq : ∀ y ∈ e.source, Ω y = e y 1)
    (p : Tangent N) (hp : p.base ∈ e.source) :
    (jac N line Ω p.base *ᵥ p.vec) 0 = Tangent.coord N e p 1 := by
  rw [((hasJacAt_pi.mp ((he.cdAt hp).hasJacAt le_rfl) 1).congr_of_eventuallyEq
    (eventually_of_mem (e.open_source.mem_nhds hp) eq)).jac]
  rfl

public lemma negative (w : LensWith h g M B P D Ω)
    (hy : y ∈ B \ M) (hr : Ray h M x y r) :
    (jac N line Ω y *ᵥ (r 1).vec) 0 < 0 := by
  rcases w.edge_or_regular with he | ⟨_, he⟩
  swap
  · exact he _ _ _ hy hr
  have hd := w.sub hy.1
  obtain ⟨E, es, eq⟩ := he _ ⟨hd, fun hp => hy.2 (w.eq ▸ And.intro hy.1 hp)⟩
  obtain ⟨U, φ, nu, K⟩ := edge w E eq es
  obtain ⟨S, ns, su, tight, _⟩ := K.shrink nu _ zero_lt_one
  have ns' : S ∈ 𝓝 (r 1).base := by rwa [hr.finish]
  have tail := (eventually_upperEnd (s := Ico (0 : ℝ) 1) ⟨_, hr.half.start.1⟩).mp
    (hr.half.finish.eventually ns)
  obtain ⟨a, ha, tail⟩ := tail
  have maps t (ht : t ∈ Icc a 1) : (r t).base ∈ S := by
    rcases lt_or_eq_of_le ht.2 with u | rfl
    · exact tail _ ⟨ha.1.trans ht.1, u⟩ ht.1
    · exact mem_of_mem_nhds ns'
  have c := K.on_ray w.regH hr ordConnected_Icc (Icc_subset_Icc ha.1 le_rfl) su tight maps
  have lh := left_mem_Icc.mpr ha.2.le
  have rh := right_mem_Icc.mpr ha.2.le
  have src := fun t ht => K.sub (su (maps t ht))
  rw [← hr.finish, rate (K.chart.of_le (by decide)) eq _ (src _ rh)]
  apply c.transverse lh rh ha.2.le
  rw [← eq _ (src _ rh), ← eq _ (src _ lh), hr.finish, w.zero hy]
  exact w.pos (hr.mem _ ha)

/-! ### Local edge gauge -/

omit [ConnectAPI] [CurvatureAPI] [Cau.EdgeAPI] in
private lemma Controlled.gauge (C : Controlled J z v ψ True)
    (dv : ∀ t ∈ J, HasDerivWithinAt z (v t) J t) (ha : a ∈ J) (hb : b ∈ J) :
    |z b 1| * ‖v b‖ + |v b 1| ≤ 4 * (|z a 1| * ‖v a‖ + |v a 1|) := by
  have hi t (ht : t ∈ J) : |v t 1| ≤ 2 * |v a 1| := by
    rarith [abs_sub_abs_le_abs_sub (v t 1) (v a 1), C.drift ha ht]
  have m : |z b 1| - |z a 1| ≤ 2 * |v a 1| * |b - a| :=
    (abs_sub_abs_le_abs_sub ..).trans
      (C.interval.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht => hasDerivWithinAt_pi.mp (dv t ht) 1) hi ha hb)
  rarith [m * norm_nonneg (v b),
    abs_nonneg (z a 1) * C.norm_le ha hb, hi b hb,
    C.duration hb ha * abs_nonneg (v a 1),
    abs_sub_comm b a * (‖v b‖ * |v a 1|),
    abs_nonneg (z a 1) * norm_nonneg (v a)]

public lemma gauge {F : Sky N} (p : F.Pre g h M B P D) (hx : x ∈ D) :
    ∃ S ∈ 𝓝 x, ∃ f : Tangent N → ℝ,
      (∀ u, u.base ∈ S → u.base ∈ D → u.vec ≠ 0 → ContinuousAt f u ∧
        (f u ≤ 0 ↔ u.base ∉ P ∧ u.vec ⬝ᵥ F.dΩ u.base = 0)) ∧
      (∀ y z r, Ray h M y z r →
        ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
          (∀ t ∈ uIcc a b, (r t).base ∈ S) →
          ∀ c : ℝ, f (c • r b) ≤ 4 * f (c • r a)) := by
  by_cases hp : x ∈ P
  · refine ⟨_, p.ok.isOpen.mem_nhds hp, fun _ => 1, fun u hu _ _ =>
      ⟨continuousAt_const, iff_of_false (by norm_num) (fun h => h.1 hu)⟩,
      fun _ _ _ _ _ _ _ _ _ _ => by norm_num⟩
  have w := LensWith.of_pre p
  obtain ⟨E, he, _, fit⟩ := p.ok.edge _ ⟨hx, hp⟩
  obtain ⟨U, φ, nu, K⟩ := edge w E fit.Ω he
  obtain ⟨S, ns, su, tight, _⟩ := K.shrink nu _ zero_lt_one
  have src := su.trans K.sub
  have ch := K.chart.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  let v := Tangent.coord N E.chart
  let f u := |E.chart u.base 1| * ‖v u‖ + |v u 1|
  refine ⟨S, ns, f, ?_, ?_⟩
  · intro u hu hd hn
    have cv : ContinuousAt v u := ((Tangent.tendsto_iff_chart ch (src hu)).mp tendsto_id).2
    refine ⟨((((continuous_apply 1).continuousAt.comp ((E.chart.continuousAt
      (src hu)).comp Tangent.continuous_base.continuousAt)).abs).mul cv.norm).add
      ((continuous_apply 1).continuousAt.comp cv).abs, ?_⟩
    have hm := (w.local_mem _ hd).self_of_nhds
    have n : ‖v u‖ ≠ 0 := norm_ne_zero_iff.mpr (mulVec_ne_zero
      (mulVec_injective_iff_det_ne.mpr (ch.det_jac_ne (src hu))) hn)
    dsimp only [f]
    have dv : u.vec ⬝ᵥ F.dΩ u.base = v u 1 := (dotProduct_comm ..).trans
      (rate ch fit.Ω u (src hu))
    have hpos := hm.1.mp hd
    have le_iff_eq_of_le {x : ℝ} (hx : 0 ≤ x) : x ≤ 0 ↔ x = 0 :=
      ⟨fun h => h.antisymm hx, le_of_eq⟩
    rw [dv, hm.2, not_lt, ← fit.Ω _ (src hu), abs_of_nonneg (hm.1.mp hd),
      le_iff_eq_of_le (by positivity), add_eq_zero_iff_of_nonneg
        (by positivity) (abs_nonneg _), mul_eq_zero, or_iff_left n,
      le_iff_eq_of_le (hm.1.mp hd), abs_eq_zero]
  · intro y z r hr a ha b hb maps c
    have scale (u) : f (c • u) = |c| * f u := by
      unfold f v
      rw [Tangent.smul_base, Tangent.coord_smul, norm_smul, Real.norm_eq_abs, Pi.smul_apply,
        smul_eq_mul, abs_mul]
      rarith
    rw [scale, scale, mul_left_comm 4]
    have sub := ordConnected_Icc.uIcc_subset ha hb
    exact mul_le_mul_of_nonneg_left
      ((K.on_ray w.regH hr ordConnected_uIcc sub su tight maps).gauge
        (fun t ht => ((hr.velocity (sub ht)).mono sub).chart ch (src (maps _ ht)))
        left_mem_uIcc right_mem_uIcc) (abs_nonneg _)

public lemma persists (w : LensWith h g M B P D Ω)
    (k : Tangent N) (hk : k.base ∈ D) (Z : Set (Tangent N)) (hZ : Z ∈ 𝓝 k) :
    ∃ J ∈ 𝓝 k, ∃ U ∈ 𝓝 k.base, ∀ x y r, Ray h M x y r →
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      (∀ t ∈ uIcc a b, (r t).base ∈ U) →
      ∀ c : ℝ, c • r a ∈ J → c • r b ∈ Z := by
  obtain ⟨q, e, V, φ, hv, K⟩ := exists_potential w hk
  let f := Tangent.coord N e
  have ks := K.sub (mem_of_mem_nhds hv)
  have he := K.chart.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  let l := (𝓝 k.base).comap Tangent.base ⊓ (𝓝 (f k)).comap f
  have lt : Tendsto id l (𝓝 k) :=
    (Tangent.tendsto_iff_chart he ks).mpr
      ⟨tendsto_comap.mono_left inf_le_left, tendsto_comap.mono_left inf_le_right⟩
  obtain ⟨_, ⟨B₀, hb, b⟩, _, ⟨W, hw, u⟩, bz⟩ := mem_inf_iff.mp (lt hZ)
  obtain ⟨ε, ep, ew⟩ := Metric.mem_nhds_iff.mp hw
  have near : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 2 * ‖f k‖ * δ < ε :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul _)).eventually
      (gt_mem_nhds (by rwa [mul_zero]))
  obtain ⟨δ, small, d⟩ := (near.and self_mem_nhdsWithin).exists
  obtain ⟨S, ns, sv, tight, osc⟩ := K.shrink hv δ d
  have hf : ContinuousAt f k := ((Tangent.tendsto_iff_chart he ks).mp tendsto_id).2
  refine ⟨{z | 2 * ‖f z‖ * δ + dist (f z) (f k) < ε}, ?_, _, inter_mem ns hb, ?_⟩
  · have c : ContinuousAt (fun z => 2 * ‖f z‖ * δ + dist (f z) (f k)) k :=
      ((continuousAt_const.mul hf.norm).mul continuousAt_const).add
        (hf.dist continuousAt_const)
    exact c.eventually (gt_mem_nhds (by simpa only [dist_self, add_zero] using small))
  intro x y r hr a ha t ht maps c hc
  rw [bz]
  refine ⟨b (maps _ right_mem_uIcc).2, u (ew ?_)⟩
  have g := K.on_ray w.regH hr ordConnected_uIcc
    (ordConnected_Icc.uIcc_subset ha ht) sv tight (fun _ ht => (maps _ ht).1)
  have dif : ‖f (r t) - f (r a)‖ ≤ 2 * ‖f (r a)‖ * δ :=
    (g.bound left_mem_uIcc right_mem_uIcc).trans
      (mul_le_mul_of_nonneg_left (osc _ (maps _ right_mem_uIcc).1 _ (maps _ left_mem_uIcc).1)
        (by positivity))
  have dc : dist (f (c • r t)) (f (c • r a)) ≤ 2 * ‖f (c • r a)‖ * δ := by
    have e (z) : f (c • z) = c • f z := Tangent.coord_smul ..
    rw [e, e, dist_eq_norm, ← smul_sub, norm_smul, norm_smul]
    rarith [dif * norm_nonneg c]
  exact (dist_triangle _ _ _).trans_lt ((add_le_add_left dc _).trans_lt hc)

end Bend

public lemma LensWith.covers [ConnectAPI] [Lor.GeoAPI] [CurvatureAPI]
    [Lor.ReshapeAPI] [Cau.EdgeAPI] (w : LensWith h g M B P D Ω) :
    Covers h g M B :=
  w.covers_of_limit (fun _ hy _ _ hp => Bend.hasLimit w (w.sub hy) hp)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
