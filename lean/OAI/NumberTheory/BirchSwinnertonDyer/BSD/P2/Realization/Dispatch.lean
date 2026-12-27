module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RectImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Efficiency of a dispatch

Splitting cost in real balls gives a sharp step even without descent
of the preceding arrow.
-/

namespace BSD.P2.Realization
open P3 Vol Probe Stone Privacy Subobject

variable {R : Realization}
variable {D E : R.Rect} {U T : R.B.Privacy}

variable {g : R.rectW.obj D ⟶ R.rectW.obj E}
variable {f : R.rectW.obj D ⟶ R.rectW.obj E}

lemma Dispatch.branch (d : R.Dispatch D E g f U T) (w : R.SplitWitness D E g U T) :
    R.Branch (R.readV g) (R.readV f) U T := by
  let m (h : R.rectW.obj D ⟶ R.rectW.obj E) : (R.V D).form ⟶ (R.V E).form :=
    Form.homMk (R.readMod h 0) (R.readV h).arch.hom (R.disc_readV h).symm
  refine ⟨w.separated,w.left,w.right,?_,?_⟩
  · exact R.realTest (le_of_up w.quiet_first) w.left (m f) (d.first_int w)
  · have hm := R.realTest (le_of_up w.quiet_second) w.right (m g - m f)
    rw [Functor.map_sub, Preadditive.sub_comp, Functor.map_sub, Preadditive.sub_comp] at hm
    exact hm (d.second_int w)

variable (R)

lemma digitBall_zero_eq (D : R.Rect) (r : ℝ) :
    R.digitBall D 0 r = ((R.V D).arch.ball r).preimage (R.V D).incl := by
  apply R.embed_image_injective D (CoeffMod.cyc 0)
  exact (R.digitBall_ibox ..).trans (R.V_ibox ..).symm

end BSD.P2.Realization

namespace BSD.P2.Realization
open P3 Vol Box Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real

variable (R : Realization) {ι : Type} {b : Budget ι}
variable {D E : ι → R.Rect} {U T : ι → R.B.Privacy}

variable {f : ∀ i, R.rectW.obj (D i) ⟶ R.rectW.obj (E i)}
variable {g : ∀ i, R.rectW.obj (D i) ⟶ R.rectW.obj (E i)}

theorem good_dispatch_impl (hD : Fast b D) (hE : Fast b E)
    (hg : R.plot.Good b (fun i => (g i).matrix))
    (w : ∀ i, R.SplitWitness (D i) (E i) (g i) (U i) (T i))
    (d : ∀ i, R.Dispatch (D i) (E i) (g i) (f i) (U i) (T i)) :
    R.plot.Good b (fun i => (f i).matrix) := by
  rw [R.good_iff_readV _ hD hE] at hg
  rw [R.good_iff_readV _ hD hE]
  exact .of_integral (weighted_branch (fun i => (d i).branch (w i))
    (R.moderate_vol hE) hg.weight) fun _ => R.integral_readV _

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
