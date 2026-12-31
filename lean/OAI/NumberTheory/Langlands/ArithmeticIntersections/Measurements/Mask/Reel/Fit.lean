module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Reel.Projection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Reel.Loom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Fit.Step

/-!
Fits of the palette. Also generic finite range baskets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Reel

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {rte : Wind.Route} {D : Stage p N (.fixed L)}
variable {X : Reel r t a rte D.c} {w : World D} {B : ℝ}

open World

lemma has_range {K : Type*} [Finite K]
    {f : ∀ k, K → Offer (D.c k).s p N L} (g : K → D.Basket)
    (he : ∀ j k, g j k = {f k j}) :
    w.Has (fun k => Set.range (f k)) ↔ ∀ j, w.Has (g j) := by
  constructor
  · exact fun h j => h.subset fun k => by
      rw [he]
      exact Set.singleton_subset_iff.mpr ⟨j,rfl⟩
  · exact fun h => (has_iSup h).subset fun k => by
      rintro _ ⟨j,rfl⟩
      exact (le_iSup g j k) (by rw [he]; rfl)

lemma Docked.row (h : X.Docked w B) (hu : D.U = Wind.mix) :
    ∀ᶠ i in Wind.top, ∀ v : World (D.row i), v.k = w.k → X.Docked v B := by
  filter_upwards [(route_rule hu).mp (World.sub h.le)] with i hi v hv
  exact ⟨rte.row i, show ∀ᶠ k in _, _ from by rw [hv]; exact hi⟩

variable [Engine] [Nontrivial N]

namespace Docked

variable (h : X.Docked w B) (hu : D.U = Wind.mix)
include h hu

lemma fit_z (i) : w.Fit (X.page.Z i) :=
  ⟨_,_,_, (h.row hu).mono fun _ hr v hv => (hr v hv).rails_z i⟩

lemma fit_u (i s j) : w.Fit (X.page.U i s j) :=
  ⟨_,_,_, (h.row hu).mono fun _ hr v hv => (hr v hv).rails_u i s j⟩

lemma fit_v (i) : w.Fit (X.page.V i) := by
  have hz : w.Fit 0 := by simpa using fit_const (w := w) 0
  have hm : w.Fit (-1) := by simpa using fit_const (w := w) (-1)
  rw [Canvas.V,sub_eq_add_neg,← neg_one_mul]
  exact (h.fit_z hu i).add (hm.mul
    (Finset.univ.sum_induction _ _ (fun _ _ => Fit.add) hz fun _ _ =>
      Finset.univ.sum_induction _ _ (fun _ _ => Fit.add) hz fun _ _ => h.fit_u hu ..))

end Docked

omit [Nontrivial N] in
lemma read_step (hu : D.U = Wind.mix) {x : Book N} {Y : FixedRaw p L} {b}
    (hy : w.Compact Y) (h : w.Has (D.varStep x Y b rte.m)) :
    w.Read x Y b :=
  (h.varStep_firm (Live.isOpen (hy.live 0)) (hu.symm ▸ rte.step)).read

end Reel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
