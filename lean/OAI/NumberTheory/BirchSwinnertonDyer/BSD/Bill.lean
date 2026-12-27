module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price.ArchPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Plot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.LogDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight

/-!
# From plots to prices (and back for ordinary prices)

We go from matrix entry control by the scaled plot (in the integral
arithmetic endomorphism ring) to a price bound for the arrow as a whole,
at the max gauge after archimedean evaluation.

* `W.plotA_scaled`, `plotA_ordinary`: the latter for basic budgets.
* `Budget.quick`: budget with intended scale comparable to size.
  `W.plotA_cheap`: this budget gives cheap price as well as ordinary.

Conversely, from ordinary price and source matrix control one recovers
matrix control for the basic plot: `W.ordinary_plotA`. There is also
a converse with the scaled weight bound.

The implications about cheapness and ordinary prices also work forward
on the rational ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P5

namespace Log.Budget

variable {I : Type}

def quick (u : I → ℝ) : Budget I := ⟨0, fun i => pace (u i)⟩

variable {u : I → ℝ}

theorem quick_scale (u : I → ℝ) (i) : scale ((quick u).T i) = pace (u i) :=
  max_eq_right (one_le_pace _)

theorem quick_u (u : I → ℝ) (i) : (quick u).u i = pace (u i) := by
  rw [Budget.u,quick_scale]
  change _ * (1+|(0:ℝ)|) = _
  simp

theorem quick_speed (u : I → ℝ) : Lin (quick u).u u :=
  (Lin.refl _).of_le' fun _ => by rw [quick_u]; exact le_add_of_nonneg_left zero_le_one

theorem speed_quick (u : I → ℝ) : Lin u (quick u).u :=
  (lin_pace u).congr fun _ => (quick_u ..).symm

theorem quick_sm {f : I → ℝ} :
    ScaledModerate (quick u).v (quick u).T f ↔ ExpLin u f := by
  constructor
  · rintro ⟨P,hP⟩
    refine ⟨P |0|,P.nonneg _,fun i => ?_⟩
    apply (div_le_iff₀ (pace_pos _)).mp
    have h := hP i
    dsimp only at h
    rw [quick_scale, abs_div, abs_of_pos (pace_pos _)] at h
    exact h
  · rintro ⟨c,hc,h⟩
    refine (Poly.const _ c).of_le' fun i => ?_
    rw [quick_scale, abs_div, abs_of_pos (pace_pos _)]
    exact (div_le_iff₀ (pace_pos _)).mpr (h i)

theorem quick_fits {n : I → Log.Shape} :
    (quick u).Fits n ↔ ExpLin u (fun i => Fintype.card (n i)) := quick_sm

theorem quick_le_basic (u : I → ℝ) : (quick u).Le (basic u) :=
  (light_basic u).le_iff.mpr (((basic u).v_lin.trans (speed_quick u)).poly)

private theorem cheap_of_quick
    {C : Type*} [Category* C] [Preadditive C] [P3.Vol.CostCat C]
    {X Y : I → C} {F : ∀ i, X i ⟶ Y i}
    (h : P3.Vol.ScaledWeight (quick u).v (quick u).T (fun _ => 0) F) :
    Cheap u F := by
  refine h.affordable ((lin_pace _).congr (fun i => (quick_scale ..).symm))
    ((Lin.refl _).of_le' ?_) ⟨|(0:ℝ)|,fun _ => le_rfl⟩ (.const ..)
  intro i
  rw [quick_scale]
  exact le_add_of_nonneg_left zero_le_one

end Log.Budget

namespace P3.Vol.Lat
open Log

variable {P : Probe} [P.Saturated] {I : Type} (W : Lat P)
  {b : Budget I} {u : I → ℝ}

theorem plotA_good_iff {m n : I → Log.Shape}
    {M : ∀ i, Matrix (m i) (n i) W.A} :
    W.plotA.Good b M ↔
      b.Fits m ∧ b.Fits n ∧
        Ban.ScaledEntries W.actArchA b.v b.T (fun _ => 0) M :=
  ⟨fun h => ⟨h.row,h.col,(W.plotA_tame_iff_weight).mp h.tame⟩,
   fun ⟨r,c,h⟩ => ⟨r,c,(W.plotA_tame_iff_weight).mpr h⟩⟩

section Integral

variable {X Y : I → Raw W.A} {F : ∀ i, X i ⟶ Y i}

theorem plotA_scaled (h : W.plotA.Good b (fun i => (F i).matrix)) :
    ScaledWeight b.v b.T (fun _ => 0) (fun i => (Ban.evalRaw W.actArchA).map (F i)) :=
  Ban.scaledWeight_evalRaw h.col h.row ((W.plotA_good_iff).mp h).2.2

theorem scaled_plotA
    (hX : W.plotA.Good b (fun i => (X i).proj))
    (hY : b.Fits (fun i => (Y i).shape))
    (h : ScaledWeight b.v b.T (fun _ => 0) (fun i => (Ban.evalRaw W.actArchA).map (F i))) :
    W.plotA.Good b (fun i => (F i).matrix) :=
  (W.plotA_good_iff).mpr ⟨hY,hX.row,Ban.scaledEntries_of_evalRaw hX.col
    ((W.plotA_good_iff).mp hX).2.2 h⟩

theorem plotA_ordinary (h : W.plotA.Good (.basic u) (fun i => (F i).matrix)) :
    Ordinary u F := by
  change Ordinary u (fun i => (Ban.evalRaw W.actArchA).map (F i))
  exact ordinary_iff_weight.mpr (W.plotA_scaled h)

theorem ordinary_plotA
    (hX : W.plotA.Good (.basic u) (fun i => (X i).proj))
    (hY : (Budget.basic u).Fits (fun i => (Y i).shape))
    (h : Ordinary u F) :
    W.plotA.Good (.basic u) (fun i => (F i).matrix) := by
  change Ordinary u (fun i => (Ban.evalRaw W.actArchA).map (F i)) at h
  exact W.scaled_plotA hX hY (ordinary_iff_weight.mp h)

theorem plotA_cheap (h : W.plotA.Good (.quick u) (fun i => (F i).matrix)) :
    Cheap u F := by
  change Cheap u (fun i => (Ban.evalRaw W.actArchA).map (F i))
  exact Budget.cheap_of_quick (W.plotA_scaled h)

theorem plotA_quick (h : W.plotA.Good (.quick u) (fun i => (F i).matrix)) :
    Ordinary u F ∧ Cheap u F :=
  ⟨W.plotA_ordinary (h.mono (Budget.quick_le_basic _)), W.plotA_cheap h⟩

end Integral

section Rational

variable {X Y : I → Raw W.Λ} {F : ∀ i, X i ⟶ Y i}

theorem plot_scaled (h : W.plot.Good b (fun i => (F i).matrix)) :
    ScaledWeight b.v b.T (fun _ => 0) (fun i => (Ban.evalRaw W.actArch).map (F i)) :=
  Ban.scaledWeight_evalRaw h.col h.row ((W.plot_tame_iff).mp h.tame).weight

theorem plot_ordinary (h : W.plot.Good (.basic u) (fun i => (F i).matrix)) :
    Ordinary u F := by
  change Ordinary u (fun i => (Ban.evalRaw W.actArch).map (F i))
  exact ordinary_iff_weight.mpr (W.plot_scaled h)

theorem plot_cheap (h : W.plot.Good (.quick u) (fun i => (F i).matrix)) :
    Cheap u F := by
  change Cheap u (fun i => (Ban.evalRaw W.actArch).map (F i))
  exact Budget.cheap_of_quick (W.plot_scaled h)

theorem plot_quick (h : W.plot.Good (.quick u) (fun i => (F i).matrix)) :
    Ordinary u F ∧ Cheap u F :=
  ⟨W.plot_ordinary (h.mono (Budget.quick_le_basic _)), W.plot_cheap h⟩

end Rational
end P3.Vol.Lat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
