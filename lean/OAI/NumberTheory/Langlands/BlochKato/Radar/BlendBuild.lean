module

public import OAI.NumberTheory.Langlands.BlochKato.Radar.Blend
public import OAI.NumberTheory.Langlands.BlochKato.HSSlate
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.SunFlag
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.PaintBasics
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.BlochKato.Surface.AxisMaps

/-!
# Blending: construction

Use the phase law for degree edits on regular cuts (transverse
calculus), then linearity on flags and regular-trial density.
Testing on painted edits and extending in the paint tells us how
the site interaction with any other beam disintegrates into the
individual observations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section _root_.MeasureTheory _root_.Filter TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

open Topology
namespace Radar

private theorem extend_int {T Ω : Type} [PseudoMetricSpace T] [MeasurableSpace Ω]
    {μ : Measure Ω} {v : T → ℝ} {f : T → Ω → ℝ} {s : Set T} {c : Ω → ℝ}
    (hv : Continuous v) (hs : Dense s) (hc : Integrable c μ)
    (hl : ∀ᵐ z ∂μ, ∀ x y, |f x z - f y z| ≤ c z * dist x y)
    (he : ∀ x ∈ s, v x = (∫ z, f x z ∂μ) ∧ Integrable (f x) μ)
    (x) : v x = (∫ z, f x z ∂μ) ∧ Integrable (f x) μ := by
  have eq t ht := (he t ht).1
  have ig x : Integrable (f x) μ := by
    obtain ⟨u,hu,tu⟩ := mem_closure_iff_seq_limit.mp (hs x)
    have iu n := (he _ (hu n)).2
    have m : AEStronglyMeasurable (f x) μ := by
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (iu n).1) ?_
      filter_upwards [hl] with z hz
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => hz _ _) ?_
      simpa using (tendsto_iff_dist_tendsto_zero.mp tu).const_mul (c z)
    have : Integrable (f x - f (u 0)) μ :=
      (hc.mul_const _).mono' (m.sub (iu 0).1) (hl.mono fun z h => h x (u 0))
    simpa using this.add (iu 0)
  refine ⟨hs.induction eq (isClosed_eq hv ?_) x, ig x⟩
  exact (lip_integral_of_dist_bound ig hc fun x y => hl.mono fun _ h => h x y).continuous

variable [F.Sound] [Slate.API]

private theorem trial_dense : Dense {x | F.Trial x} := by
  intro x
  obtain ⟨u,h,hu,-⟩ := F.trialFacts.approx x
  exact mem_closure_of_tendsto hu (Eventually.of_forall h)

variable {R : Radar F}
variable {Ω : Type} [MeasurableSpace Ω] {g : Ω → Gauge F}
  {μ : Measure Ω} {k : Ω → ℝ} {i j : Bool}
variable [Fam.BasicAPI] [Fam.AxisAPI] [Fam.RRAPI] [Fam.OrdinaryAPI] [Fam.PaintAPI]
  [Scope.RoomAPI] [Scope.SunAPI] [Scope.MeasAPI]

private theorem edit (w : Weighs g μ k) (h : R.GaugeLaws j μ g)
    {d} (hd : 0 ≤ d) {M N : F.Model} (he : Near d M N)
    (cut : ∀ x, F.Regular x → N.axis i x = M.axis i x +
      ↑(∫ z, k z * ((g z).J x N - (g z).J x M) ∂μ)) :
    BlendEdit g μ k i d M N := by
  let A := F.axisScope d M i
  let m := B.D.deg d i
  have pos : m = 0 ∨ A.Valid :=
    (B.D.deg_nonneg hd i).eq_or_lt.imp Eq.symm (F.valid_axisScope hd M)
  let e x := m * A.J x (A.pt N)
  let v (P : F.Model) (x) := ∫ z, k z * (g z).Jpt x P ∂μ
  have split x : (∫ z, k z * ((g z).Jpt x N - (g z).Jpt x M) ∂μ) = v N x - v M x := by
    simp only [mul_sub]
    exact integral_sub (w.integrable_Jpt h ..) (w.integrable_Jpt h ..)
  have ind x (hx : F.Regular x) : e (.ind x) = v N (.ind x) - v M (.ind x) := by
    have a := (F.ord.axis_J hd he i x).symm.trans (cut x hx)
    rw [F.rr.axis_charge M i hx, ← F.ax.good_charge M i (F.rr.regular_good hx),
        ← EReal.coe_add, ← EReal.coe_add] at a
    rw [← split]
    exact add_left_cancel (EReal.coe_eq_coe_iff.mp a)
  intro x
  rw [split]
  change e x = _
  induction x using (trial_dense (F := F)).induction with
  | isClosed =>
    apply isClosed_eq _ ((w.lip_Jpt h N).continuous.sub (w.lip_Jpt h M).continuous)
    rcases pos with p|p
    · simp [e,p,continuous_const]
    · exact continuous_const.mul (p.sf.lip_J_left _).continuous
  | mem x hx =>
    obtain ⟨n,C,s,hC,hs,rfl⟩ := hx
    have ep : e (C.point s) = ∑ j, s j * (e (.ind (C.hi j)) - e (.ind (C.lo j))) := by
      rcases pos with p|p
      · simp [e,p]
      · simp only [e]
        rw [p.J_point C hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        ring
    have vp P : v P (C.point s) = ∑ j, s j * (v P (.ind (C.hi j)) - v P (.ind (C.lo j))) :=
      w.Jpt_point h P C hs
    rw [ep, vp, vp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    unfold FlagChain.hi FlagChain.lo
    rw [ind _ (hC _),ind _ (hC _)]
    ring

omit [Fam.AxisAPI] in
private theorem from_paint (w : Weighs g μ k) (h : R.GaugeLaws j μ g)
    {d} (hd : 0 ≤ d) {f : Ω → ℝ} (val : ∀ᵐ z ∂μ, (g z).val d = f z)
    (paint : ∀ y : Score2 F.Generic, y.FiniteStep → (∀ t, F.Regular (y.ge t)) →
      BlendEdit g μ k i d F.free (F.free.paint d y)) :
    Blend g μ k i d f := by
  let A := F.axisScope d F.free i
  let m := B.D.deg d i
  have pos : m = 0 ∨ 0 < m := (B.D.deg_nonneg hd i).eq_or_lt.imp_left Eq.symm
  suffices ∀ x y, (m * A.J x (A.sun y) =
      ∫ z, k z * (g z).scope.J x ((g z).scope.sun (dilate (f z) y)) ∂μ) ∧
      Integrable (fun z => k z * (g z).scope.J x ((g z).scope.sun (dilate (f z) y))) μ from
    ⟨fun x y => (this x y).1, fun x y => (this x y).2⟩
  intro x
  have co : Continuous (fun y => m * A.J x (A.sun y)) := by
    rcases pos with e|e
    · simp [e,continuous_const]
    have v : A.Valid := F.valid_axisScope hd _ e
    exact continuous_const.mul ((v.sf.lip_J_right x).continuous.comp v.sf.lip_sun.continuous)
  refine extend_int co trial_dense ((w.int d).norm.const_mul (dist x 0)) ?_ ?_
  · filter_upwards [val] with z hz
    intro y y'
    have nn : 0 ≤ (g z).val d := by simpa using (g z).val.monotone hd
    have t := (h.reads z).valid.sf
    rw [← hz, ← mul_sub, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg nn]
    rw [mul_assoc (dist x 0), mul_assoc |k z|, mul_left_comm (dist x 0)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (t.abs_J_right ..).trans
    apply mul_le_mul_of_nonneg_left _ dist_nonneg
    exact (t.sun_dist ..).trans_eq (dist_dilate _ _ nn)
  · intro y hy
    obtain ⟨fin,reg⟩ : y.FiniteStep ∧ (∀ t, F.Regular (y.ge t)) := by
      obtain ⟨_,C,s,hC,-,rfl⟩ := hy
      exact ⟨C.finiteStep_point _, fun _ => hC _⟩
    let N := F.free.paint d y
    have a t := (F.rr.regular_good (reg t)).1
    have eq : m * A.J x (A.sun y) = m * A.J x (A.pt N) := by
      rcases pos with e|e
      · rw [e,zero_mul,zero_mul]
      have e : A.pt N = A.sun y := F.pf.pt_paint (F.ord.isHeight hd _ e) fin.bounded a
      rw [e]
    have ae : (fun z => k z * ((g z).Jpt x N - (g z).Jpt x F.free)) =ᵐ[μ]
        fun z => k z * (g z).scope.J x ((g z).scope.sun (dilate (f z) y)) := by
      filter_upwards [val] with z hz
      have e : (g z).scope.pt N = (g z).scope.sun (y.scale ((g z).val d)) :=
        F.pf.global_paint (h.reads z) hd fin.bounded a
      rw [Gauge.Jpt,Gauge.Jpt, e, (h.reads z).pt_free, (h.reads z).valid.sf.J_zero_right,
        sub_zero, hz, Score2.dilate_eq]
    refine ⟨(eq.trans (paint y fin reg x)).trans (integral_congr_ae ae), ?_⟩
    apply Integrable.congr _ ae
    simp only [mul_sub]
    exact (w.integrable_Jpt h ..).sub (w.integrable_Jpt h ..)

theorem Core.blend_of_paints (h : R.Core)
    (paints : ∀ {d}, 0 ≤ d → ∀ {y : Score F.Generic}, y.FiniteStep →
      (∀ t, F.Regular (y.ge t)) → (F.free.paint d y).Admissible) :
    R.Blending := by
  have rel {M N} hm hn {f} hf he i :=
    edit (w := h.rel_weights i) h.rel_laws (B.rel_nonneg.mpr hf)
      (he : Near (B.rel f) M N) (fun x => h.rel_change hm hn hf he i)
  have nn i p {f} (hf : 0 ≤ f) : 0 ≤ B.axis i (B.prime p f) :=
    (B.axis_nonneg_iff i).mpr (by simpa using (B.prime p).monotone hf)
  have ax {M N} {i p} hp {f} hf he :=
    edit (i := i) (h.axis_weights i hp) (h.axis_laws i hp) (nn i p hf)
      (he : Near (B.axis i (B.prime p f)) M N)
      (fun x hx => by simp only [one_mul]; exact h.axis_change hp hf he hx)
  refine ⟨rel,ax,?_,?_⟩
  · intro i f hf hc
    have hd := B.rel_nonneg.mpr hf
    refine from_paint (h.rel_weights i) h.rel_laws hd (by simpa using h.rel_val (B.rel f))
      (fun y fin reg => ?_)
    have c : (B.age (B.rel f)).Compact := by simpa using hc
    have e := F.free.near_paint hd fin.bounded
    exact rel ⟨h.affine.free,_,hd,c,.refl _⟩ ⟨paints hd fin reg,_,hd,c,e⟩ hf e i
  · intro i p hp f hf
    have hd := nn i p hf
    exact from_paint (h.axis_weights i hp) (h.axis_laws i hp) hd
      (by simpa using h.axis_val i hp (B.axis i (B.prime p f)))
      (fun y fin _ => ax hp hf (F.free.near_paint hd fin.bounded))

end Radar

end OAI.NumberTheory.Langlands.BlochKato
