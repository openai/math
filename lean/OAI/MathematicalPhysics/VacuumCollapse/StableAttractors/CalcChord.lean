module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra

-- internal

/-!
# Chord bounds

Templates using the gauge segment estimates.
`Bd.segment_left` goes from an exponent-ball displacement bound to
the same bound anywhere along the segment. `Bd.wander_lip` applies
this to variation of a field under power-weight derivative bounds
(`Wander`, or `Sym` followed by `.drift`).
`Dom.iso_segment`, `unit_segment`, `one_segment`: isotropic derivative bounds in a gauge.
`Gauge.remainder_segment` is for first-order remainders.
`Dom.mvt_gap`, `Dom.mvt_end`, `Bd.mvt_gap`, `Bd.mvt_unit` for univariate calculations.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Gauge.Dom

section

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  {G : Gauge} {a : ℋ ℝ} {x y z : ℋ V}

theorem segment_left (hy : G.Dom (y-x) a) (hz : Ev (z ∈ segment ℝ x y)) :
    G.Dom (z-x) a := /-impl-/
  hy.mono_left (hz.mono fun h => norm_sub_le_of_mem_segment h)

theorem segment_right (hy : G.Dom (y-x) a) (hz : Ev (z ∈ segment ℝ y x)) :
    G.Dom (z-x) a := /-impl-/
  hy.segment_left (hz.mono fun h => (segment_symm ℝ y x) ▸ h)

end

variable {G : Gauge} {f : ℋ (ℝ → F)} {s t r : ℋ ℝ}

theorem mvt_gap
    (hf : ∀ u : ℋ ℝ, Ev (u ∈ Set.uIcc s t) →
      ∃ v : ℋ F, Ev (HasDerivAt f v u) ∧ G.Dom v r) :
    G.Dom (f t - f s) ((t-s)*r) := /-impl-/ by
  refine dom_segment' fun u hu => ?_
  obtain ⟨v, d, h⟩ := hf u (by simpa only [segment_eq_uIcc] using hu)
  refine ⟨d.mono fun e => e.differentiableAt, (refl.smul h).congr ?_⟩
  evt [d]
  rw [d.hasFDerivAt.fderiv]
  rfl

theorem mvt_end (hs : G.Dom (f s) r) (len : G.Dom (t-s) 1)
    (hf : ∀ u : ℋ ℝ, Ev (u ∈ Set.uIcc s t) →
      ∃ v : ℋ F, Ev (HasDerivAt f v u) ∧ G.Dom v r) :
    G.Dom (f t) r := /-impl-/ by
  have h : G.Dom ((t-s)*r) r := by simpa only [one_mul] using len.mul_right r
  simpa only [sub_add_cancel] using ((mvt_gap hf).trans h).add hs

end Gauge.Dom

variable {f : ℋ (E → F)} {x y z : ℋ E}

theorem Gauge.remainder_segment {P : Gauge} {L : ℋ (E →L[ℝ] F)} {s : ℋ ℝ}
    (hf : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) →
      Ev (DifferentiableAt ℝ f z) ∧ P.Dom ((fderiv ℝ f z - L) (y-x)) s) :
    P.Dom (f y - f x - L (y-x)) s := /-impl-/ by
  obtain ⟨z, hz, h⟩ := mvt_offset (L (y-x)) (fun z hz => (hf z hz).1)
  exact (hf z hz).2.mono_left h

namespace Gauge.Dom

variable {ι : Type} [Axes E ι] [Fintype ι] {G : Gauge} {s c d : ℋ ℝ}

theorem iso_segment (hd : G.Dom (y-x) d)
    (hf : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) → G.Drift 1 f z (fun _ => c) s) :
    G.Dom (f y - f x) (s * c * d) := /-impl-/ by
  simp only [mul_assoc]
  exact drift_segment hf fun i => (hd.clm (Axes.coord i)).mul_left c

theorem unit_segment (hd : G.Dom (y-x) d)
    (hf : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) → G.Drift 1 f z (fun _ => 1) s) :
    G.Dom (f y - f x) (s * d) := /-impl-/ by
  simpa only [mul_one] using hd.iso_segment hf

theorem one_segment (hd : G.Dom (y-x) d)
    (hf : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) → G.Drift 1 f z (fun _ => 1) 1) :
    G.Dom (f y - f x) d := /-impl-/ by
  simpa only [one_mul] using hd.unit_segment hf

end Gauge.Dom

namespace Scale.Bd

variable {K : Scale} {a b d : ℝ}

section
variable {V : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup V] {u v w : ℋ V}

theorem sub_diag : K.Bd a (u-u) := /-impl-/ by
  simp only [sub_self]
  exact zero

theorem sub_flip (h : K.Bd a (u-v)) : K.Bd a (v-u) := /-impl-/
  h.neg.congr (Ev.all (neg_sub ..))

theorem sub_tri (h : K.Bd a (u-v)) (h' : K.Bd a (v-w)) :
    K.Bd a (u-w) := /-impl-/
  (h.add h').congr (Ev.all (sub_add_sub_cancel ..))

end

theorem segment_left (hy : K.Bd b (y-x)) (hz : Ev (z ∈ segment ℝ x y)) :
    K.Bd b (z-x) := /-impl-/
  of_dom (hy.dom.segment_left hz)

theorem segment_right (hy : K.Bd b (y-x)) (hz : Ev (z ∈ segment ℝ y x)) :
    K.Bd b (z-x) := /-impl-/
  of_dom (hy.dom.segment_right hz)

theorem wander_segment {ι : Type} [Axes E ι] [Fintype ι] (hy : K.Bd b (y-x))
    (hf : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) →
      K.g.Drift ⊤ f z (fun _ => K.val ^ d) (K.val ^ a)) :
    K.Bd (a+d+b) (f y - f x) := /-impl-/
  of_dom_bd (Gauge.Dom.self_norm.iso_segment fun z hz => (hf z hz).lower le_top)
    (((K.pow_mag a).bd.mul (K.pow_mag d).bd).mul hy.norm)

theorem wander_lip {ι : Type} [Axes E ι] [Fintype ι] (hy : K.Bd b (y-x))
    (hf : ∀ z : ℋ E, K.Bd b (z-x) →
      K.g.Drift ⊤ f z (fun _ => K.val ^ d) (K.val ^ a)) :
    K.Bd (a+d+b) (f y - f x) := /-impl-/
  hy.wander_segment fun z hz => hf z (hy.segment_left hz)

theorem mvt_gap {f : ℋ (ℝ → F)} {s t : ℋ ℝ} (len : K.Bd a (t-s))
    (hf : ∀ u : ℋ ℝ, Ev (u ∈ Set.uIcc s t) →
      ∃ v : ℋ F, Ev (HasDerivAt f v u) ∧ K.Bd b v) :
    K.Bd (a+b) (f t - f s) := /-impl-/ by
  refine Scale.of_dom_bd (Gauge.Dom.mvt_gap ?_) (len.mul (K.pow_mag b).bd)
  intro u hu
  obtain ⟨v, d, h⟩ := hf u hu
  exact ⟨_, d, h.dom⟩

theorem mvt_unit {f : ℋ (ℝ → F)} {x : ℋ ℝ} (hx : K.Bd 0 x)
    (hd : ∀ t : ℋ ℝ, K.Bd 0 t →
      ∃ v : ℋ F, Ev (HasDerivAt f v t) ∧ K.Bd d v) :
    K.Bd d (f x - f 0) := /-impl-/ by
  have h : K.Bd 0 (x-0) := by simpa only [sub_zero]
  refine (h.mvt_gap (fun t ht => hd t ?_)).mono (zero_add _).le
  simpa only [sub_zero] using h.segment_left (by simpa only [segment_eq_uIcc] using ht)

end Scale.Bd

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
