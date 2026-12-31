module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Reel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.VerticalGoal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Crop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Rails
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Launch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Poly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldRecord

/-!
The cut oscillators project the ink to the wide band.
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

lemma Docked.scroll (h : X.Docked w B) :
    ∀ᶠ k in D.U, r.scroll a ⊆ (w.k k).stock :=
  (World.sub h.core).mono fun k hs => (X.x k).stock.ge.trans hs.stock

lemma Docked.slate (h : X.Docked w B) (j e) :
    ∀ᶠ k in D.U, Offer.record (a.site (r.w j)) e ∈ (w.k k).stock :=
  h.scroll.mono fun _ hs => hs (Config.slate_scroll j ⟨e,rfl⟩)

lemma Docked.filed (h : X.Docked w B) : Filed r a w :=
  fun j e => holds_of_stock (h.slate j e)

variable [Engine] [Nontrivial N]

lemma Docked.ink (h : X.Docked w B) (i) :
    w.Means 0 (fun _ => t.ink i) (t.image w i) := by
  classical
  let := Fintype.ofFinite L
  have ink : (fun _ => t.ink i : FixedRaw p L) =
      ∑ l, algebraMap _ _ (t.y i l) * Raw.bit (.fixed L) {l} := by
    funext k l
    simp only [Raw.bit,Casting.fixed, Finset.sum_apply, Pi.mul_apply]
    rw [Finset.sum_eq_single l]
    · simp [Tape.ink,Vertical.bit]; try rfl
    · intro j _ hj
      simp [Vertical.bit,hj.symm]
    · simp
  rw [ink,Tape.image,finsum_eq_sum_of_fintype]
  refine Means.sum _ fun l _ => ?_
  rw [PF.val_letter (X.ht.letter ..), Algebra.smul_def]
  refine (means_const _).mul (.bit (h.filed.center X.hr _) (live_bit ?_))
  obtain ⟨j,hj⟩ := X.hr.zero_mem
  have e := h.slate j {l}
  rw [hj,Apt.site_zero] at e
  exact e

lemma Docked.flight (h : X.Docked w B) (i s) :
    w.Cut 0 (fun _ => t.ink i) (r.cut i) (if s then r.far else -r.far)
      (fun k => (X.x k).right i s) := by
  refine cut_of_installed (fun k => r.flight (rte.n k) i s)
    (fun k => (X.x k).wire (i,s,none)) (.of_forall fun _ => rfl)
    ((Config.tendsto_span X.hr).comp h.span) tendsto_const_nhds ?_ ?_ ?_
  · have k := (X.hr.tendsto_speed i).comp h.span
    cases s
    · exact k.neg
    · exact k
  · exact (World.sub h.core).mono fun k hs => ((X.x k).fly i s).extend hs
  · filter_upwards [h.scroll,w.good] with k hs hg
    exact Tape.supply X.hr X.ht hs hg i

omit [Engine] [Nontrivial N] in
lemma Z_eq {c : ℕ → LocalScene p N} (X : Reel r t a rte c) (i) :
    X.page.Z i = (fun k => (X.x k).right i true) - (fun k => (X.x k).right i false) :=
  funext fun k => (X.x k).Z_eq i

lemma Docked.project (h : X.Docked w B) (i) :
    w.el (X.page.Z i) = (D.model.cuts w 0 a).proj X.hr.body (t.image w i) := by
  rw [X.Z_eq]
  exact ((h.ink i).stripe_proj (h.flight _ false).right (h.flight _ false).left
    (h.flight _ true).right (h.flight _ true).left
    _ _ _ (neg_lt_self X.hr.far_pos).le).eq

lemma Docked.rails_z (h : X.Docked w B) (i) :
    w.Rails (X.page.Z i) (-r.far) r.far (r.cut i) := by
  rw [X.Z_eq]
  have lo := h.flight i false
  have hi := h.flight i true
  have hle := (neg_lt_self X.hr.far_pos).le
  constructor
  · have e := lo.left.sub (hi.left.mono le_rfl hle)
    rw [sub_sub_sub_cancel_left] at e
    exact e
  · exact hi.right.sub (lo.right.mono le_rfl hle)

end Reel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
