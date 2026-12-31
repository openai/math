module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Drum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.WeylAxis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Cartesian twist in the zoom field

Through the axis and on full analytic discs; supplies the package for the T
estimates as well as the circularization used here.

For calculations as in ADS tglide (twist constants).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Cal Orbit Filter
open scoped ZoomCalc.Fast ZoomCalc.Fast.Table Matrix
section

variable [Zoom]

namespace Drum

instance : Trig K := ⟨K.cos, K.sin⟩

lemma on_axis [AxK.Theory] {x : Pt K} (h : AxK.cylrad x = 0) :
    x 1 = 0 ∧ x 2 = 0 := by
  have e := AxK.cylrad_sq x
  rw [h] at e
  constructor <;> nlinarith

lemma angle [AxK.Theory] (x : Pt K) :
    ∃ t : K, t.cos * AxK.cylrad x = x 1 ∧ t.sin * AxK.cylrad x = x 2 := by
  rcases (AxK.cylrad_nonneg x).eq_or_lt with h|h
  · obtain ⟨a, b⟩ := on_axis h.symm
    exact ⟨0, by simp [← h, a, b]⟩
  · obtain ⟨q, hq, rfl⟩ := AxK.exists_polar h
    use q 1
    rw [AxK.cylrad_polar hq, AxK.polar_eq, vec4_1, vec4_2]
    constructor <;> ring

instance [AxK.Theory] : Harmonic K where
  S_zero := K.sin_zero
  C_zero := K.cos_zero
  S_add := K.sin_add
  C_add := K.cos_add
  S_neg := K.sin_neg
  C_neg := K.cos_neg
  half := ⟨K.pi, K.cos_pi, K.sin_pi⟩
  polar a b := by
    obtain ⟨t, h⟩ := angle (vec4 0 a b 0)
    exact ⟨t, _, h⟩

instance [ElemTheory] : Winding K where
  nice_S _ := niceAt_zoom.mpr ⟨0, hol_sin _⟩
  nice_C _ := niceAt_zoom.mpr ⟨0, hol_cos _⟩
  dot_S t := by rw [dot_zoom]; exact (hasDifZ_sin t _).difZ.trans (mul_one _)
  dot_C t := by rw [dot_zoom]; exact (hasDifZ_cos t _).difZ.trans (mul_one _)

lemma torus_K (g : MetricField K) (x) : Torus g x ↔ AxK.ToricAt g x := by
  have e (t) : AxK.shiftT t x = vec4 (x 0 + t) (x 1) (x 2) (x 3) := ext4 rfl rfl rfl rfl
  constructor
  · exact fun h => ⟨fun t => by rw [e, h.time], h.axial⟩
  · intro h
    refine ⟨fun s => ?_, h.axial⟩
    have w := h.time (s-x 0)
    rwa [e, add_sub_cancel] at w

lemma south_K {g : MetricField K} {x}
    (hr : AxK.ReversibleAt g (edge x)) :
    g (edge (Flip.south.run x)) = Flip.mirror * g (edge x) * Flip.mirror := by
  have e : AxK.rev (edge x) = edge (Flip.south.run x) := by
    simp [AxK.rev, edge, Flip.south]
  rw [← e]; exact hr

end Drum

namespace Reel
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

attribute [scoped zmove] Arc.mulVecZ Arc.detZ

section

variable {X R ι : Type} [Fintype ι] [DecidableEq ι] {u : Set X} {a : X → Matrix ι ι K}

@[scoped zmove]
lemma lifts_det [Reps X R] (ha : LiftsOn a u) : LiftsOn (fun x => (a x).det) u :=
  ⟨fun x => (ha.model x).det, fun _ hx _ hr => (ha.models hx hr).det⟩

lemma lifts_inv [Reps X R] (ha : LiftsOn a u) (hd : ∀ x ∈ u, (a x).det ≠ 0) :
    LiftsOn (fun x => (a x)⁻¹) u :=
  ⟨fun x => (ha.model x)⁻¹, fun _ hx _ hr => (ha.models hx hr).inv_mat (hd _ hx)⟩

end

variable {p : ℝ}

lemma low_disc {x y : K} (hx : Low p x) (hy : y ∈ disc p x) : Low p y := by
  simpa only [add_sub_cancel] using hx.add (mem_disc.mp hy)

lemma hol_rt [ElemTheory] {x : K} (hx : Low p x) : Hol rt (disc p x) := by
  change Hol (fun y => K.sqrt |y|) _
  rcases le_total 0 x with h | h
  · refine (hol_sqrt hx).congr fun y hy => congrArg K.sqrt ?_
    have := abs_lt.mp ((mem_disc.mp hy).abs_lt hx)
    rw [abs_of_nonneg h] at this
    rw [abs_of_pos (by linarith : 0 < y)]
  · have map : Set.MapsTo Neg.neg (disc p x) (disc p (-x)) := by
      intro y hy
      rw [mem_disc, neg_sub_neg, ← neg_sub]
      exact (mem_disc.mp hy).neg
    refine ((hol_sqrt hx.neg).comp (.neg .id) map).congr fun y hy => congrArg K.sqrt ?_
    have := abs_lt.mp ((mem_disc.mp hy).abs_lt hx)
    rw [abs_of_nonpos h] at this
    exact (abs_of_neg (by linarith : y < 0)).symm

section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]
  {f : (ι → K) → κ → K} {u v : Set (ι → K)} {w : ℝ}

lemma lifts_jac [TransferTheory] [FilterTheory] (hf : LiftsOn f v)
    (hh : ∀ x ∈ u, disc w x ⊆ v ∧ Hol f (disc w x)) : LiftsOn (Jac f) u := by
  apply LiftsOn.matrix
  intro i j
  exact LiftsOn.difZ_family ((hf.apply i).comp (LiftsOn.id.snd) (fun _ h => (hh _ h.1).1 h.2))
    (fun _ hx => (hh _ hx).2.apply i) .id (.const _)

lemma hol_jac [ArcTheory] (hf : Hol f u) (hw : WideZ u) : Hol (Jac f) u :=
  fun _ ha hm i _ => (hf.apply i).hol_difZ_const hw _ ha hm

end

private lemma rows (a b c d : Pt K) :
    detRows a b c d = (Matrix.of ![a, b, c, d]).det := by
  unfold detRows
  congr 1
  ext i j
  fin_cases i <;> rfl

variable [AxK.Theory] {g : MetricField K} {u v : Set (Pt K)} {w : ℝ}

@[scoped zmove]
lemma hol_killing (i : Fin 2) : Hol (killing i) Set.univ := by
  fin_cases i
  · exact .const AxK.dt
  · exact AxK.hol_axis

@[scoped zmove]
lemma lifts_killing (i : Fin 2) : LiftsOn (killing i) u := by
  fin_cases i
  · exact .const AxK.dt
  · exact ⟨_, AxK.model_axis.mono (Set.subset_univ _)⟩

private lemma hol_jacForm [ArcTheory] (hg : Hol g u) (hw : WideZ u) (i : Fin 2) :
    Hol (jacForm g (killing i)) u := by
  have h : Hol (fun y => g y *ᵥ killing i y) u := by zmove [hg] <;> zside
  unfold jacForm
  exact fun _ ha hm j k => hol_jac h hw ha hm k j

lemma hol_Z [ArcTheory] [ElemTheory] {x} (hg : Hol g (disc w x))
    (hp : ∀ y ∈ disc w x, Price p (g y).det) (hl : Low p (g x).det) :
    Hol (Z g) (disc w x) := by
  have hm := hg.detZ.mapsTo_disc hp
  have hv : Hol (EE.Spot.vol g) (disc w x) := (hol_rt hl).comp hg.detZ hm
  have hi := hg.matrix_invZ (fun y hy => ⟨hp y hy, low_disc hl (hm hy)⟩)
  unfold Z twist
  zmove [hv, hi, hol_jacForm hg (.disc ..), rows] <;> zside

lemma lifts_Z [TransferTheory] [FilterTheory] (hg : LiftsOn g v)
    (hh : ∀ x ∈ u, disc w x ⊆ v ∧ Hol g (disc w x) ∧ (g x).det ≠ 0) :
    LiftsOn (Z g) u := by
  have hj (i) : LiftsOn (Jac (fun y => g y *ᵥ killing i y)) u := by
    apply lifts_jac (v := v) (w := w)
    · zmove [hg]
    · intro x hx
      refine ⟨(hh x hx).1, ?_⟩
      zmove [(hh x hx).2.1] <;> zside
  have hu := hg.mono (fun _ hx => (hh _ hx).1 mem_disc_self)
  have hi := lifts_inv hu (fun _ hx => (hh _ hx).2.2)
  have hv : LiftsOn (EE.Spot.vol g) u := (lifts_det hu).abs.sqrt
  unfold Z twist jacForm
  zmove [hi, hv, hj, rows]

end Reel

end

theorem axisTwistTheory [ZoomTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    [ElemTheory] [EE.Theory] [AxK.Theory] : AxisTwistTheory where
  nice := Drum.nice_dyad
  nice_Z := Drum.nice_charged
  axis_Z h := Drum.axis_charged _ (Drum.on_axis h).1 (Drum.on_axis h).2
  conserved_Z hg hv i a := by
    simp only [← Drum.torus_K] at hv
    exact congrArg (fun m => m a i) (Drum.conserved hg hv)
  lifts_Z _ := Reel.lifts_Z
  hol_Z := Reel.hol_Z

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Weyl.axisTwistTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl
