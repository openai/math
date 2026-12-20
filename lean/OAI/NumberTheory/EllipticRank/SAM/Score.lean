module
public import OAI.NumberTheory.EllipticRank.SAM.Reverb
public import OAI.NumberTheory.EllipticRank.SAM.Transfer
public import OAI.NumberTheory.EllipticRank.SAM.Bits

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
variable {c : Clock G} {P p B : ℝˢ} {I D J : NSA.Obj.{0}}
variable {X Z : C.Obj} {h : G.R}

/-- Slim stream of internal data. -/
structure Draw (c : Clock G) (J : NSA.Obj.{0}) where
  U : NSA.Obj.{0}
  slim : Slim c U
  read : U ⟶ᵢ J

instance (d : Draw c J) : Testable d.U := d.slim.testable
instance (d : Draw c J) : Nonempty d.U := d.slim.ne

namespace Rig
variable (r : Rig I D c X Z)

/-- Score: fill shortfall against fraction p of trace. -/
def mark (T : Draw c (Play I D)) (p : ℝˢ) (F : X.Flag) :=
  G.res p * F.tr - ravg fun z => fill (r.eval (T.read z)) F

def effort (R : Draw c (Ray I)) (F : X.Flag) :=
  ravg fun i => r.work (R.read i) F

@[legal] theorem legal_mark (T p) : Legal (r.mark T p) := by unfold mark; legal
@[legal] theorem legal_effort (R) : Legal (r.effort R) := by unfold effort; legal

open Flag

theorem effort_le (R) {F : X.Flag} (w : F.Within 0 1) : r.effort R F ≤ X.dim := by
  unfold effort; focus_sum; intro
  exact d_sq_unit w ((r.axis _).within w)

variable {r}

namespace Laser
variable (L : r.Laser P p h)
include L

theorem vol (mod : P ≼ₐ[(c.q:ℝˢ)] 1) : X.dim ≼ₐ[c.d] 1 := by
  rtrop only [X.dim_nonneg,L.dim_x,mod]

theorem mark_elastic (mod : P ≼ₐ[(c.q:ℝˢ)] 1) (T) : Elastic c (r.mark T p) where
  mid F H := by
    unfold mark
    focus_sum; intro i; rw [tr_mid]
    linarith only [fill_mid (r.eval (T.read i)) F H]
  near {F H} e := by
    have t : G.res p * F.tr =ₐ[c.d] G.res p * H.tr := by
      rw [←moment_top,←moment_top]
      change G.res p * _ - G.res p * _ ≺ₐ[c.d] 1
      rw [←mul_sub]
      rtrop only [moment_lip ⊤ F H,e,L.vol mod,L.nonneg,L.le_one]
    unfold mark
    focus_sum; intro i
    rtrop only [fill_lip (r.eval (T.read i)) F H,e,L.vol mod,t]

theorem fee_elastic (mod : P ≼ₐ[(c.q:ℝˢ)] 1) (room : Room c B)
    {w} (pose : Pose c P B w) :
    Elastic c (fun F => -r.fee w F) where
  mid F H := by
    unfold fee width
    linarith only [mid_pair F H (r.warm w),mid_pair F H (r.cold w)]
  near {F H} e := by
    have mw : (r.warm w).norm ≼ₐ[G.res c.S] 1 := by
      rtrop only [mod,L.warm_norm room pose,room.mod]
    have l := pair_lip F H (r.cold w)
    rw [←(r.axis _).norm_eq] at l
    unfold fee width
    rtrop only [pair_lip F H (r.warm w),l,mw,e]

end Laser
end Rig

/-- New trial stream via ray twist; score compared to old at returns. -/
theorem push (T : Draw c (Play I D)) (R : Draw c (Ray I))
    (mod : P ≼ₐ[(c.q:ℝˢ)] 1) (room : Room c B)
    (pose : ∀ i, Pose c P B (R.read i)) :
    ∃ W : Draw c (Play I D), ∀ {X Z : C.Obj} (r : Rig I D c X Z) {p h},
      r.Laser P p h → ∀ {F}, r.u.Oak F →
      r.mark W p F ≤ₐ[c.d] ravg fun i => r.mark T p (r.spin (R.read i) F) := by
  obtain ⟨w,e⟩ : ∃ w : (R.U ×ᵢ (T.U ×ᵢ c.Time)) ⟶ᵢ Play I D,
      ∀ i j z, w (ipair i (ipair j z)) = reverb (T.read j) (R.read i) z := by
    suffices ∃ w : (R.U ×ᵢ (T.U ×ᵢ c.Time)) ⟶ᵢ Play I D, ∀ s,
        w s = reverb (T.read (ifst (isnd s))) (R.read (ifst s)) (isnd (isnd s)) by
      obtain ⟨w,e⟩ := this; exact ⟨w, by simp [e]⟩
    standardize; exact ⟨_,fun _ => rfl⟩
  refine ⟨⟨_,R.slim.prod (T.slim.prod (tiny_N c).slim),w⟩, ?_⟩
  intro X Z r p h L F oak
  simp only [Rig.mark,r.spin_tr]
  rw [ravg_pair _]
  focus_sum; intro i
  rw [ravg_pair _]
  focus_sum; intro j
  simp only [e]
  trop only [L.pay (pose i) room (L.vol mod) oak (T.read j)]

end OAI.NumberTheory.EllipticRank.SAM
