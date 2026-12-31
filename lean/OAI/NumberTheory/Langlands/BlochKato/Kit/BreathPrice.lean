module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Flywheel
public import OAI.NumberTheory.Langlands.BlochKato.Cart.Waterline
public import OAI.NumberTheory.Langlands.BlochKato.Kit.ReckoningFlow
import OAI.NumberTheory.Langlands.EN.ReadLine
import OAI.NumberTheory.Langlands.CAT0ParallelSet
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.BlochKato.Cart.Temp
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Mirror identity for breath anchors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Descent Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G]
  {C : Reel G} {k : ℕ} {B : Surface (C.G k)}
  {F : Fam B.D} [Scene F] [Gates F]
  {A D : Lab finiteKit}

namespace Kit

open Langlands

variable (g : Piece A D)

/-- Two signs; agrees with reading tone on positive times. -/
def gustTone (t : ℝ) : Tone A :=
  Tone.pull g.coord (Tone.product (Tone.full D t) 0)

theorem gust_state (H : Geo finiteKit) (t : ℝ) :
    (gustTone g t).state H = readLine H g t := by
  rw [gustTone, Tone.state_pull _ _ ((Tone.good_full ..).product Tone.good_zero),
    Tone.state_product _ (Tone.good_full ..) Tone.good_zero,Tone.state_full,Tone.state_zero]
  rfl

variable {K : Kit F} (a : Place A)

theorem breathe_eq (t : ℝ) : K.breathe a g t = K.temp a (gustTone g t) := by
  rw [breathe, Cart.temp, gust_state]

variable [StabilizeAPI] [SweepAPI] (v : K.Valid)
include v

theorem draws (t : ℝ) :
    K.hom.mapScore2 (K.breathe a g t) =
      K.draw a (readLine K.X g t) := by
  rw [breathe_eq,v.temp_eval,gust_state]


include a in
theorem draw_zero_ext : K.hom.mapScore2 0 = 0 := by
  -- need placement included
  rw [← v.temp_zero a,v.temp_eval,Tone.state_zero,v.draw_zero]
theorem breathe_scale (t : ℝ) {r} (h : 0 ≤ r) :
    dilate r (K.breathe a g t) = K.breathe a g (r*t) := by
  have := v.cone
  apply K.isometry_score.injective
  rw [K.isometry_score.dilate (draw_zero_ext a v), draws g a v, draws g a v,
    ← v.draw_dilate, dilate_readLine _ _ _ h]

theorem breathe_opp (t : ℝ) :
    ConeOpposite (K.breathe a g t) (K.breathe a g (-t)) := by
  have z : K.breathe a g 0 = 0 := by
    apply K.isometry_score.injective
    rw [draws g a v,readLine_zero,v.draw_zero]
    exact (draw_zero_ext a v).symm
  have d (s t) : dist (K.breathe a g s) (K.breathe a g t) = |s-t| * √(rate K.X D) := by
    rw [← K.isometry_score.dist_eq,draws g a v,draws g a v,v.dist_draw,dist_readLine]
  refine ConeOpposite.of_dist_eq ?_ ?_
  · rw [← z,d,d]; simp
  · rw [← z,d,d,sub_zero,sub_neg_eq_add,← two_mul,abs_mul]
    norm_num; ring


variable [SiteAPI] (i : Bool) (p : B.Bad)

open Classical

variable (K) in
def puff (t : ℝ) : K.remote.Refs A :=
  K.remote.fillSide i (Pi.single p (readLine _ g t))

set_option backward.isDefEq.respectTransparency.types false in
theorem float_puff (t) :
    K.float a (K.puff g i p t) = K.beamlet (i,p) (K.breathe a g t) := by
  funext ⟨j,q⟩
  unfold float Cart.beamlet puff
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [Remote.fillSide_own,Pi.single_eq_same,Cart.image,draws g a v]
    have a := (v.far j q).tone a (gustTone g t)
    rw [gust_state,gust_state] at a
    exact a
  · rename_i h
    rw [← (v.far j q).zero a]
    congr 1
    rcases show j=i ∨ j=(!i) by cases i <;> cases j <;> simp with rfl | rfl
    · simp at h; simp [h]
    · simp

variable [Fintype B.Bad] [AxisAPI] [BasicAPI] [RRAPI]
  [OrdinaryAPI] [Scope.RoomAPI] [F.Sound]
  [Cart.WindowAPI] [Scope.SunAPI] [PaintAPI]

theorem puff_value {ι : Type} [Fintype ι] {f} (s : Pitched B f)
    {x : ι → Score2 K.Ext} {r} (h : 0 ≤ r)
    (l : ∀ j, ConeParallel (K.breathe a g 1) (K.breathe a g (-1)) (x j)) :
    K.reckoning a f x (K.puff g i p r) + K.reckoning a f x (K.puff g i p (-r)) =
      K.reckoning a f x 0 + K.reckoning a f x 0 := by
  rw [reckoning, reckoning, reckoning, float_puff g a v, float_puff g a v, v.float_zero]
  let m := lamp F (i,p)
  have iso : Isometry (K.image m) := (v.window m.nonneg m.pos).sun_ext
  refine v.meter.waterline iso (Rotate.tray s) (breathe_opp g a v r) (fun j => ?_) _
  have u := (l j).smul_ends r
  rwa [breathe_scale g a v _ h, breathe_scale g a v _ h, mul_neg,mul_one] at u

end Kit
end OAI.NumberTheory.Langlands.BlochKato
