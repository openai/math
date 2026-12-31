module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.RoomBuild
public import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Extending strips in rank-complete windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope

open Set

variable {L W X : Type} [CompleteLattice L] [Ranked L] [Lattice W] {R : Scope L W}
variable [Lattice X] [Ranked X] [Zero X] [BT X] {p : W → X}
variable (h : R.Valid) (hp : R.Stage p)

include h hp

private theorem strip_clip {a b c d} (hc : a ≤ c) (hs : c ≤ d) (hd : d ≤ b) {x} (hx : R.Good x) :
    p (R.strip a b x) ⊓ shift 0 d ⊔ shift 0 c = p (R.strip c d x) := by
  have hv := h.sees_strip ((hc.trans hs).trans hd) hx
  have hi := h.sees_inf hv (h.sees_base d)
  rw [← hp.base, ← hp.base, sup_comm, ← hp.inf hv (h.sees_base d), ← hp.sup (h.sees_base c) hi]
  exact (hp.toStencil.eq_iff h (h.sees_sup (h.sees_base c) hi) (h.sees_strip hs hx)).mpr
    (h.strip_clip hc hs hd hx)

private theorem strip_shift_pos {a b} (hs : a ≤ b) {x} (hx : R.Good x) {t} (ht : 0 ≤ t) :
    shift (p (R.strip a b x)) t = p (R.strip (a+t) (b+t) x) := by
  have hv := h.sees_strip hs hx
  rw [← hp.slide hv ht]
  exact (hp.toStencil.eq_iff h (h.sees_slide hv ht) (h.sees_strip (by linarith) hx)).mpr
    (h.slide_strip hs hx ht)

private theorem strip_shift {a b} (hs : a ≤ b) {x} (hx : R.Good x) (t) :
    shift (p (R.strip a b x)) t = p (R.strip (a+t) (b+t) x) := by
  rcases le_total 0 t with ht | ht
  · exact strip_shift_pos h hp hs hx ht
  have e := strip_shift_pos h hp (show a+t ≤ b+t by linarith) hx (neg_nonneg.mpr ht)
  rw [add_neg_cancel_right, add_neg_cancel_right] at e
  rw [← e, shift_shift, neg_add_cancel, shift_zero]

private theorem strip_bounds {w} (hw : 0 ≤ w) {x} (hx : R.Good x) :
    p (R.strip 0 w x) ∈ Icc 0 (shift 0 w) := by
  rw [← strip_clip h hp le_rfl hw le_rfl hx]
  exact ⟨(shift_zero _).ge.trans le_sup_right, sup_le inf_le_right (shift_mono le_rfl hw)⟩

omit h hp

/-- Rectangles based at zero. -/
structure Tiling (R : Scope L W) (p : W → X) (f : ℝ → L → X) : Prop where
  strip {x} (hx : R.Good x) (a) {w} (hw : 0 ≤ w) :
    p (R.strip a (a+w) x) = shift (f w x) a
  clip {a v w} (ha : 0 ≤ a) (hv : 0 ≤ v) (hw : a+v ≤ w) (x) :
    f w x ⊓ shift 0 (a+v) ⊔ shift 0 a = shift (f v x) a
  bounds {w} (hw : 0 ≤ w) (x) : f w x ∈ Icc 0 (shift 0 w)
  rank {w} (hw : 0 ≤ w) (x) : rk (f w x) = w * rk x
  mono {w} (hw : 0 ≤ w) : Monotone (f w)

include h hp

theorem exists_tiling [RankCC X] : ∃ f, R.Tiling p f := by
  let := Ranked.metricSpace L
  let := Ranked.metricSpace X
  have hd : Dense {x | R.Good x} := h.dense
  have gap0 {w} (hw : 0 ≤ w) {x y} (hx : R.Good x) (hy : R.Good y) :
      gap (p (R.strip 0 w x)) (p (R.strip 0 w y)) ≤ w * gap x y := by
    rw [hp.toStencil.gap h (h.sees_strip hw hx) (h.sees_strip hw hy)]
    simpa using h.strip_gap hw hx hy
  have ex w (hw : 0 ≤ w) : ∃ f : L → X, Continuous f ∧
      (∀ x, f x ∈ Icc 0 (shift 0 w)) ∧ (∀ x, R.Good x → f x = p (R.strip 0 w x)) := by
    have := (RankCC.complete (0 : X) (shift 0 w)).completeSpace_coe
    let g (x : {x | R.Good x}) : Icc (0 : X) (shift 0 w) := ⟨_,strip_bounds h hp hw x.property⟩
    have hg : LipschitzWith ⟨w,hw⟩ g := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      change rdist (g x).val (g y).val ≤ w * rdist x.val y.val
      rw [rdist, rdist, mul_add]
      exact add_le_add (gap0 hw x.property y.property) (gap0 hw y.property x.property)
    exact ⟨_, (hd.uniformContinuous_extend hg.uniformContinuous).continuous.subtype_val,
      fun _ => Subtype.property _, fun x hx => congrArg Subtype.val (hd.extend_eq hg.continuous ⟨x,hx⟩)⟩
  have : Nonempty X := ⟨0⟩
  choose! f fc fb fe using ex
  have strip {x} (hx : R.Good x) a {w} (hw : 0 ≤ w) :
      p (R.strip a (a+w) x) = shift (f w x) a := by
    rw [fe w hw x hx, strip_shift h hp hw hx, zero_add, add_comm]
  refine ⟨_, strip, ?_, fun hw => fb _ hw, ?_, ?_⟩
  · intro a v w ha hv hw
    have w0 : 0 ≤ w := (add_nonneg ha hv).trans hw
    have cs : Isometry (fun x : X => shift x a) :=
      Isometry.of_dist_eq fun _ _ => by simp [dist_eq_rdist,rdist,gap_shift_shift]
    have := RankMetric.topologicalLattice X
    refine fun x => hd.induction ?_ ?_ x
    · intro x hx
      rw [← strip hx _ hv, fe w w0 x hx]
      exact strip_clip h hp ha (le_add_of_nonneg_right hv) hw hx
    · exact isClosed_eq (((fc w w0).inf continuous_const).sup continuous_const)
        (cs.continuous.comp (fc v hv))
  · intro w hw
    refine fun x => hd.induction ?_ ?_ x
    · intro x hx
      rw [fe w hw x hx, hp.height (h.sees_strip hw hx), h.height_strip hw hx, sub_zero, zero_add]
    · exact isClosed_eq (continuous_rk.comp (fc w hw)) (continuous_const.mul continuous_rk)
  · intro w hw
    have all : ∀ x y, gap (f w x) (f w y) ≤ w * gap x y := by
      refine isClosed_property2 (denseRange_subtype_val.mpr hd) ?_ ?_
      · exact isClosed_le (continuous_gap.comp
            (((fc w hw).comp continuous_fst).prodMk ((fc w hw).comp continuous_snd)))
          (continuous_const.mul continuous_gap)
      · intro x y
        rw [fe w hw _ x.2, fe w hw _ y.2]
        exact gap0 hw x.2 y.2
    intro x y le
    simpa [gap_eq_zero.mpr le] using all x y

end Scope

end OAI.NumberTheory.Langlands.BlochKato.Section
