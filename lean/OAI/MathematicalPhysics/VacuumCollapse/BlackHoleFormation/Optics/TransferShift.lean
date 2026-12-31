module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.ArrivalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.TransferTime
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac

/-!
# Shifting coordinates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics

set_option autoImplicit false
noncomputable section
@[expose] public section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Kerr
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Shifting a cylinder
-/

lemma continuous_later (s : ℝ) : Continuous (later s) :=
  (contDiff_later (k := 1) s).continuous

lemma fderiv_x_later (s : ℝ) (z : V 4) :
    fderiv ℝ x (later s z) = fderiv ℝ x z := by
  have h : fderiv ℝ (x ∘ later s) z = fderiv ℝ x (later s z) :=
    fderiv_comp_add_right (tx s 0)
  rw [← h, show x ∘ later s = x from funext (x_later s)]

lemma grad_x_later (s : ℝ) (z : V 4) :
    grad x (later s z) = grad x z := by
  funext i; rw [grad, grad, pd, pd, fderiv_x_later]

namespace Cyl
variable (c : Cyl) (s : ℝ)

lemma g_shift (z : V 4) : (c.shift s).g z = c.g (later s z) := rfl

lemma gw_shift (z : V 4) :
    Scri.gw (c.shift s).g z = Scri.gw c.g (later s z) :=
  Prod.ext rfl (fderiv_comp_add_right (tx s 0))

lemma normal_shift (z : V 4) :
    Scri.normal (c.shift s).g z = Scri.normal c.g (later s z) :=
  congrArg _ (grad_x_later s z).symm

lemma gen_shift (z : V 4) : (c.shift s).gen z = c.gen (later s z) := by
  unfold gen Scri.gen
  rw [normal_shift]

variable {c}

lemma co_shift {k M : ℕ} {z : V 4} (h : Scri.Co k M c.g (later s z)) :
    Scri.Co k M (c.shift s).g z := by
  refine ⟨h.base.comp z (contDiff_later s).contDiffAt, ?_⟩
  intro a ha eq
  let f (a : ℝ × V 3 × ℝ) := (a.1 + s, a.2)
  have hm (a) : later s (Scri.projects M a) = Scri.projects M (f a) :=
    later_polar s ..
  rw [show Scri.gw (c.shift s).g ∘ Scri.projects M =
      (Scri.gw c.g ∘ Scri.projects M) ∘ f from funext fun b =>
    (gw_shift c s _).trans (congrArg _ (hm b))]
  exact (h.power (f a) ha (by rw [← hm, eq])).comp a
    (((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffAt)

lemma Good.shift {k M : ℕ} (h : c.Good k M) (s : ℝ) :
    (c.shift s).Good k M where
  order := h.order
  pos := h.pos
  even := h.even
  closed := h.closed.preimage (continuous_id'.add continuous_const)
  up _ _ le mem := h.up (add_le_add_left le s) mem
  w_pos := h.w_pos
  w_lt := h.w_lt
  sliced_near z hz := (continuous_later s).continuousAt.eventually
    (h.sliced_near _ ((later_mem ..).mpr hz))
  smooth _ hz := co_shift s (h.smooth _ ((later_mem ..).mpr hz))
  forward z hz hx := by
    rw [normal_shift]
    exact h.forward _ ((later_mem ..).mpr hz) ((x_later ..).trans hx)
  null z hz hx := by
    rw [normal_shift, ← fderiv_x_later s z]
    exact h.null _ ((later_mem ..).mpr hz) ((x_later ..).trans hx)
  wall := h.wall.imp
    (fun g z hz hx => by
      rw [g_shift, ← grad_x_later s z]
      exact g _ ((later_mem ..).mpr hz) ((x_later ..).trans hx))
    (fun g z hz hx => by
      rw [g_shift, ← grad_x_later s z]
      exact g _ ((later_mem ..).mpr hz) ((x_later ..).trans hx))

end Cyl

/-!
## Arrival relations in shifted coordinates
-/

namespace Ray

/-- Shift the time origin later by `s`. -/
private def late (r : Ray) (s : ℝ) : Ray :=
  ⟨r.a - s, r.b - s, fun t => r.f (t + s)⟩

private lemma pos_late (r : Ray) (s t : ℝ) :
    later s ((r.late s).pos t) = r.pos (t + s) := by
  rw [pos, later, ← tx_add, add_zero]; rfl

private lemma src_late (r : Ray) (s : ℝ) : later s (r.late s).src = r.src := by
  rw [src, pos_late]
  exact congrArg _ (sub_add_cancel ..)

private lemma dst_late (r : Ray) (s : ℝ) : later s (r.late s).dst = r.dst := by
  rw [dst, pos_late]
  exact congrArg _ (sub_add_cancel ..)

end Ray

namespace Cyl

variable (c : Cyl) (s : ℝ) (S : Set (V 4)) (P Q p : V 4)

lemma shift_neg : (c.shift s).shift (-s) = c := by
  cases c
  simp only [shift, mk.injEq]
  exact ⟨funext fun z => congrArg _ (later_neg' ..), trivial, Set.ext fun t =>
    Set.mem_preimage.trans (Set.mem_preimage.trans (by rw [neg_add_cancel_right]))⟩

private lemma source_neg : later (-s) ⁻¹' (later s ⁻¹' S) = S :=
  Set.ext fun _ => Set.mem_preimage.trans (Set.mem_preimage.trans (by rw [later_neg']))

private lemma ray_late {r : Ray} (hr : c.IsRay r) :
    (c.shift s).IsRay (r.late s) := by
  have hm : MapsTo (· + s) (Icc (r.late s).a (r.late s).b) (Icc r.a r.b) :=
    fun _ h => ⟨sub_le_iff_le_add.mp h.1, le_sub_iff_add_le.mp h.2⟩
  refine ⟨sub_le_sub_right hr.le _, fun t ht => (later_mem ..).mp ?_,
    fun _ h => hr.mom_ne _ (hm h), fun t ht => ?_⟩
  · rw [Ray.pos_late]
    exact hr.maps (hm ht)
  · change HasDerivWithinAt (fun t => r.f (t + s))
      (Bichar.field (Bichar.shift s c.g) (t, r.f (t + s))) _ t
    rw [Bichar.field_shift]
    simpa only [one_smul] using! (hr.deriv _ (hm ht)).scomp t
      ((hasDerivWithinAt_id t _).add_const s) hm

private lemma ends_late {r : Ray} (hr : c.Ends r) :
    (c.shift s).Ends (r.late s) :=
  ⟨ray_late c s hr.toIsRay, sub_lt_sub_right hr.lt _, fun t h => by
      rw [← x_later s, Ray.pos_late]
      exact hr.positive _ ⟨sub_le_iff_le_add.mp h.1, lt_sub_iff_add_lt.mp h.2⟩,
    by rw [← x_later s, Ray.dst_late]; exact hr.dst⟩

private lemma wave_late (r : Ray) (t : ℝ) :
    (c.shift s).wave (r.late s) t = c.wave r (t + s) := by
  rw [wave, g_shift, Ray.pos_late]
  rfl

private lemma endCov_late (r : Ray) :
    (c.shift s).endCov (r.late s) = c.endCov r := by
  rw [endCov, weight, wave_late, gen_shift, Ray.dst_late,
    show (r.late s).b + s = r.b from sub_add_cancel ..]
  rfl

lemma Source.shift {c : Cyl} {S : Set (V 4)} (h : c.Source S) (s : ℝ) :
    (c.shift s).Source (later s ⁻¹' S) := by
  refine ⟨?_, fun _ hz => (later_mem ..).mp (h.sub hz), fun z hz => ?_⟩
  · rw [show later s ⁻¹' S = later (-s) '' S from Set.ext fun z =>
      ⟨fun hz => ⟨_, hz, later_neg ..⟩, by rintro ⟨w, h, rfl⟩; rwa [mem_preimage, later_neg']⟩]
    exact h.compact.image (continuous_later _)
  · rw [← x_later s]
    exact h.positive _ hz

variable [Lor.PathCalc]

private lemma causal_later (h : (c.shift s).Causal P Q) :
    c.Causal (later s P) (later s Q) :=
  h.map (fun _ => (later_mem ..).mpr)
    (fun _ _ => cdAt_flat_iff.mpr (contDiff_later s).contDiffAt)
    fun z _ v hv => by
      rw [jac_flat_mulVec, (hasFDerivAt_later ..).fderiv]
      exact hv

private lemma chron_later (h : (c.shift s).Chron P Q) :
    c.Chron (later s P) (later s Q) :=
  h.map (fun _ => (later_mem ..).mpr)
    (fun _ _ => cdAt_flat_iff.mpr (contDiff_later s).contDiffAt)
    fun z _ v hv => by
      rw [jac_flat_mulVec, (hasFDerivAt_later ..).fderiv]
      exact hv

lemma causal_shift : (c.shift s).Causal P Q ↔ c.Causal (later s P) (later s Q) := by
  refine ⟨causal_later c s P Q, fun h => ?_⟩
  have k := causal_later (c.shift s) (-s) (later s P) (later s Q)
  rw [shift_neg, later_neg, later_neg] at k
  exact k h

lemma chron_shift : (c.shift s).Chron P Q ↔ c.Chron (later s P) (later s Q) := by
  refine ⟨chron_later c s P Q, fun h => ?_⟩
  have k := chron_later (c.shift s) (-s) (later s P) (later s Q)
  rw [shift_neg, later_neg, later_neg] at k
  exact k h

omit [Lor.PathCalc] in
private lemma later_surj : Function.Surjective (later s) := fun y => ⟨_, later_neg' s y⟩

lemma future_shift :
    Q ∈ (c.shift s).future (later s ⁻¹' S) ↔ later s Q ∈ c.future S := by
  change (∃ z, later s z ∈ S ∧ (c.shift s).Causal z Q) ↔ ∃ z ∈ S, c.Causal z (later s Q)
  symm
  rw [(later_surj s).exists]
  simp only [causal_shift]

lemma chronFuture_shift :
    Q ∈ (c.shift s).chronFuture (later s ⁻¹' S) ↔ later s Q ∈ c.chronFuture S := by
  change (∃ z, later s z ∈ S ∧ (c.shift s).Chron z Q) ↔ ∃ z ∈ S, c.Chron z (later s Q)
  symm
  rw [(later_surj s).exists]
  simp only [chron_shift]

lemma front_shift :
    (c.shift s).Front (later s ⁻¹' S) Q ↔ c.Front S (later s Q) := by
  constructor <;> rintro ⟨hx, hf, hn⟩ <;> constructor <;>
    simp only [x_later, future_shift, chronFuture_shift] at * <;> assumption

private lemma active_late (h : c.Active S (later s Q) p) :
    (c.shift s).Active (later s ⁻¹' S) Q p := by
  obtain ⟨r, hr, hq, rfl⟩ := h
  refine ⟨r.late s, ⟨ends_late _ _ hr.toEnds, ?_, ?_⟩, ?_, endCov_late ..⟩
  · rw [mem_preimage, Ray.src_late]
    exact hr.src
  · rintro ⟨z, hz, h⟩
    have h := chron_later c s z _ h
    rw [Ray.dst_late] at h
    exact hr.not_chron ⟨_, hz, h⟩
  · rw [← later_neg s (r.late s).dst, Ray.dst_late, hq, later_neg]

lemma active_shift :
    (c.shift s).Active (later s ⁻¹' S) Q p ↔ c.Active S (later s Q) p := by
  have k := active_late (c.shift s) (-s) (later s ⁻¹' S) (later s Q) p
  rw [shift_neg, later_neg, source_neg] at k
  exact ⟨k, active_late c s S Q p⟩

lemma gap_shift :
    (c.shift s).Gap (later s ⁻¹' S) ↔ c.Gap S := by
  unfold Gap
  symm
  rw [(later_surj s).exists]
  simp only [active_shift, grad_x_later]

end Cyl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics
