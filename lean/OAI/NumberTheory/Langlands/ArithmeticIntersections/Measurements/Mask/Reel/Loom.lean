module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Reel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Cloth.Rails

/-!
Strips are cloth, giving rail bounds.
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

private def form (r : Config I J W) : Loom (Run.Slot I J) where
  lo k := r.lo k.2.1
  hi k := r.hi k.2.1
  d k := r.d k.1 k.2.1 k.2.2

private def cloth (h : X.Docked w B) : Cloth (X.core D) (form r) where
  span k := r.span (rte.n k)
  name k := (X.x k).peg
  good := by
    have hg (s) : r.lo s < r.hi s ∧ (0 < r.lo s ∨ r.hi s < 0) := by
      cases s <;> simp [Config.lo,Config.hi,X.hr.near_pos,X.hr.near_lt]
    exact ⟨fun _ => (hg _).1, fun _ => (hg _).2⟩
  grows := (Config.tendsto_span X.hr).comp h.span
  fresh := .of_forall fun k => Pad.fresh_iff.mp ((X.x k).fresh 0)

private lemma pad_eq (h : X.Docked w B) (k) : (cloth h).pad k = (X.x k).strip 0 := by
  have cond (s) : 0 < r.lo s ↔ s := by
    cases s <;> simp [Config.lo,X.hr.near_pos,X.hr.far_pos.le]
  have near (z) : (form r).near z = r.near := by
    simp only [Loom.near,form,cond]
    cases z.2.1 <;> simp [Config.lo,Config.hi]
  have far (z) : (form r).far z = r.far := by
    simp only [Loom.far,form,cond]
    cases z.2.1 <;> simp [Config.lo,Config.hi]
  have port (z) : (form r).port (r.span (rte.n k)) z = Run.port r (rte.n k) 0 z := by
    rw [Loom.port,near,far]
    simp [form,cond,Run.port,Run.depth]
  rw [Cloth.pad,Loom.frame,show (cloth h).span k = r.span (rte.n k) from rfl,
    funext port]
  have e : (form r).d = Run.depth r 0 := by funext z; simp [form,Run.depth]
  rw [e]
  rfl

private lemma station_eq (h : X.Docked w B) : (cloth h).over (-B) = X.station D B := by
  apply World.ext
  funext k
  change ((cloth h).tax _ k).over _ _ = _
  rw [Cloth.tax,pad_eq,(X.x k).tax]
  rfl

variable [Engine] [Nontrivial N]

lemma Docked.rails_u (h : X.Docked w B) (i s j) :
    w.Rails (X.page.U i s j) (r.lo s) (r.hi s) (r.d i s j - B) := by
  have hr := (cloth h).rails (-B) (i,s,j)
  rw [station_eq] at hr
  rw [sub_eq_add_neg]
  exact hr.extend h.le

end Reel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
