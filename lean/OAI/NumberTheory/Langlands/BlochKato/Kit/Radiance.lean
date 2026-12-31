module

public import OAI.NumberTheory.Langlands.BlochKato.Place
public import OAI.NumberTheory.Langlands.BlochKato.Radar.Projection
import OAI.NumberTheory.Langlands.BlochKato.EngineBounds
import OAI.NumberTheory.Langlands.BlochKato.Engine.Covers
import OAI.NumberTheory.Langlands.BlochKato.Kit.Basic.Staff
import OAI.NumberTheory.Langlands.Mark.Exists

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup ArithmeticIntersections.Packet
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}

/-!
## Common spectral band of a slate
-/

section

namespace Kit.Castable

variable [Fam.BasicAPI] [F.Sound] (m : K.Castable)
  {S : K.Snap A} {C : Script.Chart B A}
include m

lemma close_tame (h : S.Valid) (hc : C.Good) : (S.close C).Tame :=
  ⟨m.close h hc, _,hc.total_nonneg,hc.total_age_compact,h.near_close hc⟩

lemma cast_tame (h : S.Valid) (hc : C.Good) (z) : (S.cast C z).Tame := by
  refine ⟨m.cast h hc _,_,add_nonneg hc.total_nonneg K.deepSlot_nonneg,?_,h.near_cast hc z⟩
  rw [map_add,K.age_deepSlot,add_zero]
  exact hc.total_age_compact

end Kit.Castable

namespace Kit.Snap.Valid

variable [Fam.BasicAPI]
  {P : Plan K.remote A} {L : P.Log} {S : K.Snap A}
  (h : S.Valid) (k : K.Valid) (m : K.Castable) (hl : L.Good)
include h k m hl

lemma slate_spectral (i : P.both) {y} (hy : F.Regular y) :
    ((S.slate L).model i).spectral y = (S.close L.rel).spectral y := by
  have := k.cart.sound
  have c := hl.rel.1
  have d := (hl.axis false i.1).1
  have e := (hl.axis true i.2).1
  have a := hl.axial false i.1
  have b := hl.axial true i.2
  have s := hl.sep false i.1
  have t : (L.rel.plus (L.axis false i.1)).Apart (L.axis true i.2) := by
    refine (b.apart e (c.plus d s) ?_).symm
    rw [Script.Chart.plus_total,map_add,← hl.relative.total,← a.total]
    simp
  refine (k.affine.spectral_axis (m.close h c) (m.cast h (hl.cell i).1 _)
    ?_ ?_ (h.cast_prefix c d e s t _).1 hy).symm
  · rw [Script.Chart.plus_total]
    exact add_nonneg (add_nonneg d.total_nonneg e.total_nonneg) K.deepSlot_nonneg
  · rw [map_add,K.age_deepSlot,Script.Chart.plus_total,map_add,← a.total,← b.total]
    simp

variable [Slate.API] [Fam.AxisAPI] [Fam.RRAPI]

lemma slate_band :
    (S.slate L).Pullback (S.close L.rel).spectral (S.slate L).chi :=
  letI := k.cart.sound
  ((S.slate L).records_spectral k.affine k.score.dense (fun i => m.cast h (hl.cell i).1 _)
    (h.slate_spectral k m hl)).pull (m.decoupled h hl)

end Kit.Snap.Valid
end

/-!
## Spectral coefficient recovery as the job accuracy improves
-/

section

namespace Kit

lemma integral_dial {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    {u : ℕ → Ω → ℝ} (hu : ∀ n, Integrable (u n) μ) (hg : Integrable g μ)
    (h : ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ z ∂μ, |u n z - f z| ≤ ε * g z) :
    Tendsto (fun n => ∫ z, u n z ∂μ) atTop (𝓝 (∫ z, f z ∂μ)) := by
  have v := h 1 one_pos
  simp only [one_mul] at v
  obtain ⟨i,hi⟩ := v.exists
  refine tendsto_integral_filter_of_dominated_convergence (fun z => g z + g z + |u i z|)
    (.of_forall fun n => (hu n).1) ?_ ((hg.add hg).add (hu i).abs) ?_
  · filter_upwards [v] with n hn
    filter_upwards [hi,hn] with z hi hn
    rw [Real.norm_eq_abs]
    have fz := abs_le.mp hi
    have nz := abs_le.mp hn
    exact abs_le.mpr ⟨by linarith [neg_le_abs (u i z)],by linarith [le_abs_self (u i z)]⟩
  · obtain ⟨r,_,rpos,rzero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    choose a ha using fun j => eventually_atTop.1 (h _ (rpos j))
    filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr fun n => ae_all_iff.mpr (ha j n))]
      with z hz
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨j,hj⟩ := ((rzero.mul_const (g z)).eventually (gt_mem_nhds
      (show 0 * g z < ε by simpa using hε))).exists
    filter_upwards [eventually_ge_atTop (a j)] with n hn
    exact (Real.dist_eq ..).trans_le (hz j n hn) |>.trans_lt hj

variable [SecondCountableTopology G]
  [Fam.BasicAPI] [Fam.OrdinaryAPI] [Fam.PaintAPI] [Scope.SunAPI] [Scope.RoomAPI] [Scope.MeasAPI]
  [Fam.AxisAPI] [Fam.RRAPI] [Slate.API] [Cart.FreeAPI]

namespace Job.Valid

variable {J : K.Job A} {w : Place A}
  (h : J.Valid w) (k : K.Valid) (m : K.Castable) (eyes : K.Eyes)
include h k m eyes

lemma limit_color (rich : Age.Rich G)
    {C : Script.Chart B A} (hc : C.Good) {x} (hx : x ∈ (K.free A).dom)
    {f} (hf : B.score.Test f) :
    Tendsto (fun n =>
      ⟪((J n).close C).field (K.draw w x) - F.free.field (K.draw w x),B.score.vec f⟫)
      atTop (𝓝 (K.engine.spectral C.script f x)) := by
  have := k.cart.sound
  have r := k.radar.toCore
  have z := k.cart.draw_domain hx w
  have eq n := r.field_formula' k.score rich (m.close_tame (h.valid n) hc) hf z
  have hk : B.score.Kernel f (B.score.K f) := by
    rw [Age.Score.K, dite_eq_left hf]
    exact hf.choose_spec
  obtain ⟨Q,hQ⟩ := hk.bounded
  simp_rw [eq]
  refine integral_dial (g := fun t => (B.age C.total).sig t * dist (K.draw w x) 0 * Q)
    (fun n => ?_) ?_ ?_
  · exact (r.rel_rt.integrable_Jpt r.rel_laws (K.draw w x) ((J n).close C)).mul_bdd
      hk.continuous.aestronglyMeasurable (.of_forall hQ)
  · exact (((B.age C.total).regular.integrable).mul_const _).mul_const _
  intro ε hε
  filter_upwards [m.rel h hc hε] with n hn
  filter_upwards [hn] with t ht
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos (Age.rt_pos _)]
  have sf := (r.rel_laws.reads t).valid.sf
  have u := (sf.abs_J_right (K.draw w x) _ _).trans
    (mul_le_mul_of_nonneg_left ht dist_nonneg)
  rw [eyes.sees_rel.J] at u
  refine (mul_le_mul (mul_le_mul_of_nonneg_left u (Age.rt_pos _).le)
    (hQ t) (abs_nonneg _) ?_).trans_eq ?_
  · exact mul_nonneg (Age.rt_pos _).le ((abs_nonneg _).trans u)
  · rw [Age.sig_apply]
    ring

end Job.Valid
end Kit
end

/-!
## Stage spectral trace
-/

section

namespace Kit.Valid
open HS

variable [SecondCountableTopology G]
  [Fam.AxisAPI] [Fam.RRAPI] [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]
  [Slate.API] [Fam.SweepAPI] [StabilizeAPI] [Cart.FreeAPI]
  [Fam.BasicAPI] [Fam.OrdinaryAPI] [Fam.PaintAPI] [Scope.SunAPI] [Scope.RoomAPI] [Scope.MeasAPI]
  [TraceAPI] [Cart.WindowAPI] [SiteAPI]
  (k : K.Valid) (rich : Age.Rich G) (m : K.Mechanical)
include k rich m

theorem radiance (P : Plan K.remote A) (hp : P.Valid) :
    Trace (K.engine.obj P) (K.w P.rel) (K.engine.cost P) ∧ K.w P.rel 0 = 0 ∧
    ∀ x ∈ (K.free A).dom, K.Colors P.rel x (K.w P.rel x) := by
  have := k.cart.cone
  obtain ⟨L,hl⟩ := hp.exists_log
  obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
  obtain ⟨J,h,-⟩ := k.toBasic.exists_job p
  obtain ⟨W,z,t,l⟩ := h.play k m hl
    (fun n => (h.valid n).slate_band k m.castable hl) (m.cost h hl)
  have c x (hx : x ∈ (K.free A).dom) : K.Colors P.rel x (W x) := by
    refine k.colors_at m.eyes hx p (fun f hf => ?_)
    rw [inner_sub_left,← hl.rel.2]
    refine tendsto_nhds_unique ((l x hx (B.score.vec f)).sub_const _) ?_
    simp_rw [← inner_sub_left]
    exact (h.limit_color k m.castable m.eyes rich hl.rel.1 hx hf).mono_left UFrame.omega_le_atTop
  have e x hx := (c x hx).eq_w k.score rich
  refine ⟨TraceAPI.post LinearMap.id t (fun _ => le_rfl) ?_,
    (e _ (m.core.free_zero _)).trans z, ?_⟩
  · intro x hx y hy
    rw [e _ hx, e _ hy]
    rfl
  · intro x hx
    rw [e _ hx]
    exact c _ hx

theorem spectral {s : Script B.D A} (hs : s.Valid) :
    K.w s 0 = 0 ∧ ∀ {x}, x ∈ (K.free A).dom → ∀ {f}, B.score.Test f →
      ⟪K.w s x - K.w 0 x, B.score.vec f⟫ = K.engine.spectral s f x := by
  let a : Act K.remote A := ⟨s,0⟩
  have ha : a.plan.Valid :=
    { rel := hs.relOnly
      axis i _ := hs.axisOnly i
      relOnly := by funext i j; simp [Script.relOnly]
      axisOnly i _ := by funext j k; simp [Script.axisOnly] }
  obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
  have h := (k.radiance rich m a.plan ha).2
  rw [show a.plan.rel = s.relOnly by rfl, relOnly_w] at h
  refine ⟨h.1,fun {x} hx {f} hf => ?_⟩
  have c := h.2 x hx
  rw [relOnly_colors] at c
  rw [k.w_free rich m.eyes m.core hx p]
  exact (colors_iff m.eyes).mp c p f hf

end Kit.Valid
end

end OAI.NumberTheory.Langlands.BlochKato
