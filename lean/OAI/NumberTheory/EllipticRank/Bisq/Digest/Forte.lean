module
public import OAI.NumberTheory.EllipticRank.Bisq.Digest.Cast
public import OAI.NumberTheory.EllipticRank.Bisq.Digest.Form
public import OAI.NumberTheory.RankCircuits.Bell.Vibration
public import OAI.NumberTheory.RankCircuits.Bell.Majority

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E : EC.Env}

open Sync Arena.Pt

namespace Pad.Sceneplays

variable {I : NSA.Obj.{0}} {p : Pad z I} {X Y : z.Z.Pt} {x y : Scene z.E → z.Z.Pt}
variable (h : p.Sceneplays X x) (k : p.Sceneplays Y y) {P} (g : MostTiles P)
include h k g

theorem majority_d {a b} (ha : topS.Mod a) (hb : topS.Mod b)
    (good : ∀ c, P (ifst c) → ((x c).d (y c)).val ^ 2 =ₐ[a] b) :
    (X.d Y).val ^ 2 =ₐ[a] b := by
  have lx : Legal x := h.legal
  have ly : Legal y := k.legal
  have s : (X.d Y ^ 2).val =ₐ[a] b := by
    rw [h.d k]
    exact g.ravg_approx _ ha hb (fun c q => by rtrop only [ha,good c q])
  rtrop

theorem majorityUITail
    (good : ∀ c, P (ifst c) → (x c).UITail (y c)) :
    X.UITail Y := by
  have lx : Legal x := h.legal
  have ly : Legal y := k.legal
  intro t n l
  suffices (X.tail Y (-t) ^ 2).val =ₐ[2] 0 by rtrop
  rw [h.tail k]
  exact g.ravg_approx _ (by trop) (by trop) (fun c q => by rtrop only [good c q n l])

end Pad.Sceneplays

namespace Relay
variable [s : Smelt z]

/-- The inverse transport sees precisely the shift in the Pot laws. -/
theorem plays_backmove (g : Move) :
    s.pad.Sceneplays ((z.motionPlay g)⁻¹ z.seed) (fun c => s.pot.shifted g (ifst c)) := by
  rw [motionPlay_apply,motion,seed,← permActor_inv,Weld.perm]
  refine plays_cast _ (fun t => bend (movePacket z.E g t) (z.penSeed (moveTile g t))) ?_
    (s.pot.shifted g) ?_
  · intro a
    have e : ifst (moveActor z.E g a) = moveTile g (ifst a) := by standardize; rfl
    rw [shuffleCast_apply,inv_inv,seedCast_apply,seen_moveActor,e,bend_eval]
  · intro t
    rw [s.twist,seed_dab]
    rfl

theorem played_d (g : Move) :
    z.seed.d (z.motionPlay g z.seed) = z.seed.d ((z.motionPlay g)⁻¹ z.seed) := by
  rw [d_comm,← ((z.motionPlay g)⁻¹).d]
  simp

theorem turn {g : Move} {F : Shape} {d : HMatrix Marker Bit ℝ}
    (r : Realizes g (blockGL F d 1)) (t : Turn F) :
    z.seed.Near gS (z.motionPlay g z.seed) := by
  unfold Arena.Pt.Near
  rw [played_d]
  suffices (z.seed.d ((z.motionPlay g)⁻¹ z.seed)).val ^ 2 =ₐ[gS.v] 0 by trop
  exact plays_seed.majority_d (plays_backmove g) r.near (by trop) (by trop)
    (fun c n => by rtrop only [s.glossy.chimes.turn r t n])

theorem ui_played (g : Move) {P} (m : MostTiles P)
    (h : ∀ b, P b → (s.pot.seed b).UI (s.pot.shifted g b)) :
    z.seed.UI (z.motionPlay g z.seed) := by
  have hp := plays_seed.majorityUITail (plays_backmove g) m (fun c t => (h _ t).pos)
  have hn := (plays_backmove g).majorityUITail plays_seed m (fun c t => (h _ t).neg)
  constructor
  · intro a p q
    rw [← ((z.motionPlay g)⁻¹).tail]
    simpa using hn p q
  · intro a p q
    rw [← ((z.motionPlay g)⁻¹).tail]
    simpa using hp p q

theorem forte : z.Forte := by
  obtain ⟨f,h⟩ := s.glossy.chimes.resonates
  have notes {x} (hx : ScoreOK 0 outer x) (j) : |x j| ≤ U := by trop only [hx.2.2.2 j]
  refine ⟨f,z.legal_motion,?_,?_,?_,?_,?_⟩
  · have t := z.box_seed.norm_sq
    rw [z.mass_Z] at t
    rw [len,d_zero]
    rtrop
  · intro g u r t
    exact turn r t
  · intro g d r
    exact turn r turn_one
  · intro x hx
    have r := strike_realizes hx
    have sum : topS.Mod (f.sum x) := by
      trop only [hx.norm,hx.1,f.sum_nonneg x,f.sum_le_sq x]
    change (z.seed.d (z.motionPlay _ z.seed)).val ^ 2 =ₐ[_] _
    rw [played_d]
    refine plays_seed.majority_d (plays_backmove _) r.near (by trop) sum (fun c n => ?_)
    trop only [(h (notes hx) r n).1]
  · intro x hx v
    have r := strike_realizes hx
    apply ui_played _ r.near
    intro b n
    exact (h (notes hx) r n).2 (by
      rwa [show (hsum fun j => |x j|) = variation x by standardize; rw [FMeasure.eval_count]; congr!])
