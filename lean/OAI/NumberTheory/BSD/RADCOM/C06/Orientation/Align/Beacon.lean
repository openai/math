module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Align.Gauge
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Disintegration
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Join
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Sheet

/-!
# The live frame

Extract an oriented scene: disintegration samples almost surely oriented
(with common β), having a lit target for gauge 1. Use a second moment
argument for diagonal tests in the initial frame, and the initial gap
constraints to find a live sample.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SF.Disintegration

open Sheet Ori MeasureTheory Filter
open scoped Quaternion

section
variable {T : Tower} {C : Sheet} [C.Linear KB] [C.Length]
  {c : Set ℕ} {F : Frame T C}

variable (h : Frame.Initial (cloud c) F)

private lemma dPos (x : Pos) (u v : ℝ) : (x.face.diag u v).Diagonal :=
  ((HMat.Diagonal.diagId _).smul _).add ((HMat.Diagonal.diagId _).smul _)

include h

private lemma diag {x : Pos} (hx : x ∈ cloud c) {u v : ℚ} (hu : 0 < u) (hv : 0 < v) :
    F.r (x.probe u v) = (u:ℝ) + (v:ℝ) := by
  rw [Pos.probe, h.diag x.kind (pos_sub hx) (by simp) (x.pd_diag hu hv) (dPos ..)]
  simp [Face.diag,Pos.face,HMat.diagonal_diagId]
  exact add_comm ..

private lemma diag_sq {x y} (w : Sw (cloud c) x y) (d : x ≠ y)
    {u v : ℚ} (hu : 0 < u) (hv : 0 < v) :
    F.r (x.probe u v + y.probe u v) = ((u:ℝ) + (v:ℝ))^2 := by
  rw [Pos.probe,Pos.probe,sub_add_sub_comm,← base_union (by simpa)]
  have pd : (x.face.diag u v + y.face.diag u v).PD (marks ({x} ∪ {y})) := by
    rw [marks_union]; exact (x.pd_diag hu hv).add_union (y.pd_diag hu hv)
  rw [h.diag x.kind (union_sub (pos_sub w.left) (pos_sub w.right))
    (by simp [w.kind]) pd ((dPos ..).add (dPos ..))]
  simp [d,Ne.symm d,Face.diag,Pos.face,HMat.diagonal_diagId]
  ring

private lemma initial_lit {i} (hi : i ∈ c) : Lit (fun r => r.pulse i i 1 F.r) := by
  have w (r : Channel) : Sw (cloud c) (r.point i 0) (r.point i 1) :=
    ⟨hi,hi,rfl⟩
  have d (r : Channel) : r.point i 0 ≠ r.point i 1 := by simp [Channel.point]
  obtain ⟨δ,hδ,g⟩ := h.gaps
  refine ⟨fun z => ?_,?_⟩
  · exact g.gap_one (w _) (d _)
  · exact hδ.trans_le (g.gap_i (w .phased) (d _) rfl)

end

private lemma ae_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ} {x : ℝ}
    (fi : Integrable f μ) (gi : Integrable g μ)
    (h : (∫ a, f a ∂μ) = x) (k : (∫ a, g a ∂μ) = x^2)
    (e : ∀ᵐ a ∂μ, g a = (f a)^2) :
    ∀ᵐ a ∂μ, f a = x := by
  have z : ∀ᵐ a ∂μ, g a - (2*x) * f a + x^2 = 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_
      ((gi.sub (fi.const_mul (2*x))).add (integrable_const (x^2)))).mp ?_
    · filter_upwards [e] with a ha
      change 0 ≤ g a - (2*x) * f a + x^2
      nlinarith [sq_nonneg (f a - x)]
    rw [integral_add' (gi.sub (fi.const_mul _)) (integrable_const _),
      integral_sub' gi (fi.const_mul _),integral_const_mul,h,k,integral_const]
    simp
    ring
  filter_upwards [z,e] with a ha he
  nlinarith [sq_nonneg (f a-x)]

variable {T : Tower} {C : Sheet} [C.Linear KB] [C.Length] [C.Ranked] [C.Tensor]
  (D : Disintegration T C)
  {F : Frame T C} {c : Set ℕ}

lemma prob (h : F.r 0 = 1) : IsProbabilityMeasure (D.label c F).law := by
  constructor
  rw [Label.law_univ,Ob.Hom.rr_one]
  change ENNReal.ofReal (F.r 0) = _
  rw [h,ENNReal.ofReal_one]

lemma pulse_mean (h : F.Ready (cloud c)) (r : Channel) {i j} (hi : i ∈ c) (hj : j ∈ c)
    (m) :
    Integrable (fun s : Sample => r.pulse i j m s.v) (D.label c F).law ∧
    (∫ s : Sample, r.pulse i j m s.v ∂(D.label c F).law) = r.pulse i j m F.r := by
  refine (r.probes i j m).ind
    (fun v => Integrable (fun s : Sample => v s.v) (D.label c F).law ∧
      (∫ s : Sample, v s.v ∂(D.label c F).law) = v F.r) ?_ ?_ ?_
  · intro W hw nn
    exact ⟨D.integrable h W, D.integral h ((Ok.of_nonneg (by rwa [marks_pair]) nn).good
      (pair_sub (show r.point i 0 ∈ cloud c from hi) (show r.point j m ∈ cloud c from hj)))⟩
  · rintro _ _ ⟨a,b⟩ ⟨u,v⟩; exact ⟨a.add u,by rw [integral_add a u,b,v]⟩
  · rintro _ _ ⟨a,b⟩ ⟨u,v⟩; exact ⟨a.sub u,by rw [integral_sub a u,b,v]⟩

lemma ae_realized (h : F.Ready (cloud c)) :
    ∀ᵐ s ∂(D.label c F).law, s.Realized T C (cloud c) :=
  mem_of_superset (D.label c F).law.support_mem_ae (fun _ => D.realized h)

lemma ae_regular [T.Laws] (h : F.Ready (cloud c)) :
    ∀ᵐ s ∂(D.label c F).law, s.Regular (cloud c) :=
  (D.ae_realized h).mono fun _ => Sample.Realized.regular

private lemma ae_bright [T.Laws] (h : Frame.Initial (cloud c) F) :
    ∀ᵐ s ∂(D.label c F).law, s.Bright (cloud c) := by
  have := D.prob (c:=c) h.one
  refine (D.ae_regular h.ready).mp ?_
  suffices e : ∀ᵐ s ∂(D.label c F).law, ∀ x ∈ cloud c, ∀ u v : ℚ, 0 < u → 0 < v →
      s.v (x.probe u v) = (u:ℝ) + (v:ℝ) from
    e.mono fun _ a b => b.bright a
  simp only [ae_all_iff]
  intro x hx u v hu hv
  let y := { x with n := x.n + 1 }
  have w : Sw (cloud c) x y := ⟨hx,hx,rfl⟩
  have d : x ≠ y := fun a => (Nat.succ_ne_self x.n) (congrArg Pos.n a.symm)
  have ok := x.ok_probe hu hv
  have gy := y.ok_probe hu hv
  have px := pos_sub hx
  have py := pos_sub w.right
  have ds : Disjoint ({x} : Finset Pos) {y} := by simpa
  refine ae_const (D.integrable h.ready _) (D.integrable h.ready _)
    ((D.integral h.ready (ok.good px)).trans (diag h hx hu hv))
    ((D.integral h.ready ((ok.add gy ds).good (union_sub px py))).trans (diag_sq h w d hu hv)) ?_
  filter_upwards [D.ae_regular h.ready] with s r
  rw [r.mult px py ds ok gy]
  have e := r.sw w (ok.good px)
  rw [swapAxes,Pos.ren_probe,Equiv.swap_apply_left] at e
  rw [e,sq]

/-- A normalized frame with oriented samples. -/
structure Scene (c : Set ℕ) (F : Frame T C) (β : ℍ) : Prop where
  ready : F.Ready (cloud c)
  one : F.r 0 = 1
  oriented : ∀ᵐ s ∂(D.label c F).law, Sample.Oriented s c β

lemma Scene.prob {D : Disintegration T C} {β} (h : D.Scene c F β) :
    IsProbabilityMeasure (D.label c F).law :=
  D.prob h.one

/-- Live scene. Pick a realized sample and reuse it as a frame. -/
lemma beacon [T.Laws] [Frame.JoinLaws T C] (seed : Seed T C) :
    ∃ (F : Frame T C) (β : ℍ), D.Scene {0} F β ∧ Lit (fun r => r.level β 1) := by
  obtain ⟨F,h⟩ := Frame.JoinLaws.initial seed
  let hi := Set.mem_singleton (0 : ℕ)
  have l := initial_lit h hi
  have z : ∀ᵐ s ∂(D.label {0} F).law, ∀ c, (Channel.plain c).pulse 0 0 1 s.v = 0 := by
    refine ae_all_iff.mpr fun c => ?_
    obtain ⟨a,b⟩ := D.pulse_mean h.ready (.plain c) hi hi 1
    exact (integral_eq_zero_iff_of_nonneg_ae
      ((D.ae_bright h).mono fun _ k => k.pulse_nonneg c hi) a).mp (b.trans (l.zero c))
  have pos : ∃ s : Sample, s.Realized T C (cloud {0}) ∧ s.Bright (cloud {0}) ∧
      Lit (fun r => r.pulse 0 0 1 s.v) := by
    by_contra np
    apply not_le.mpr l.pos
    rw [← (D.pulse_mean h.ready .phased hi hi 1).2]
    refine integral_nonpos_of_ae ?_
    filter_upwards [z,D.ae_realized h.ready,D.ae_bright h] with s zs rs bs
    exact le_of_not_gt fun p => np ⟨s,rs,bs,zs,p⟩
  obtain ⟨_,⟨G,g,rfl⟩,b,ll⟩ := pos
  obtain ⟨β,k,lit⟩ := b.orient_singleton ll
  refine ⟨G,β,⟨g.ready,g.one,?_⟩,lit⟩
  have one : (G.obj 0).rk = 1 := g.one
  rw [D.pure g,Label.law_const,Ob.Hom.rr_one,one,ENNReal.ofReal_one,one_smul]
  simpa using k

namespace Scene

variable {D} {β : ℍ}

/-- Normalized pen at every edge in an oriented scene. -/
lemma single (h : D.Scene c F β) {x : Pos} (hx : x ∈ cloud c) :
    Single x.face (F.pd {x}) where
  toPD := marks_pos x ▸ (h.ready.valid.pd (pos_sub hx))
  diag {u v} hu hv := by
    have := h.prob
    change F.r (x.probe u v) = _
    rw [← D.integral h.ready ((x.ok_probe hu hv).good (pos_sub hx)),
        integral_congr_ae (g:=fun _ => (u:ℝ)+(v:ℝ)) ?_]
    · simp
    · exact h.oriented.mono fun _ s => s.probe hx hu hv

/-- A gauge concentrated in a small neighborhood makes the pulses approximate
the targets. -/
lemma near (h : D.Scene c F β) {i j} (hi : i ∈ c) (hj : j ∈ c) (d : i ≠ j)
    (r : Channel) (ε : ℝ)
    (small : ∀ᵐ s ∂(D.label c F).law, |r.level β (Sample.gauge c i j s) - r.level β 1| ≤ ε) :
    |r.pulse i j 0 F.r - r.level β 1| ≤ ε := by
  have := h.prob
  obtain ⟨a,b⟩ := D.pulse_mean h.ready r hi hj 0
  have s : ∀ᵐ s ∂(D.label c F).law, ‖r.pulse i j 0 s.v - r.level β 1‖ ≤ ε := by
    filter_upwards [h.oriented,small] with s o e
    rwa [o.pulse r hi hj (.inl d),Real.norm_eq_abs]
  have z := norm_integral_le_of_norm_le_const s
  rw [integral_sub a (integrable_const _),b,integral_const] at z
  simpa using z

end Scene
end OAI.NumberTheory.BSD.RADCOM.SF.Disintegration
