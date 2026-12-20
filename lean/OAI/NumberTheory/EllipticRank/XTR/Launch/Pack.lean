module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Wind
public import OAI.NumberTheory.EllipticRank.XTR.Play.Build
public import OAI.NumberTheory.EllipticRank.XTR.Play.First

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

open Dither

namespace Stock

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C} {V : C.Obj}
variable {T : NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
    {pos : 0 < V.dim} (z : Stock T pos)

open Gain

open Classical in
def readSign (s : Bit) (r : Reads) := if s = plus then r else oppSet r
@[legal] theorem legal_readSign : Legal readSign := by unfold readSign; legal
@[simp] theorem readSign_plus (r) : readSign plus r = r := by simp [readSign]
@[simp] theorem readSign_minus (r) : readSign minus r = oppSet r := by simp [readSign]
theorem readSign_rev (s r) : readSign (rev s) r = oppSet (readSign s r) := by
  rcases signs s with rfl|rfl <;> simp

/-- Base waves: positive reads r; negative reads complement. -/
def call (r : Reads) (s : Bit) := z.horn (readSign s r) s

theorem seed : ∃ d : Deck z.tray.lab, d.base = z.call ∧ d.Box rawRad := by
  apply Deck.seed z.hornBay z.call (by unfold call; legal) (fun r s => z.tune_box _ _)
  intro r s
  unfold call; rw [readSign_rev]
  exact ⟨z.horn_beam .., z.tune_whole .., z.tune_whole ..⟩

@[scoped trop_unfold] abbrev fade := Q 506000002

open Notch in
private theorem shadow (x : ℝˢ) (j : ℕˢ) :
    (x - K⁻¹ * chop (hfloor (K*(x + jog j)))) ^ 2 ≤
      max (x-fade) 0 ^ 2 + max (-fade-x) 0 ^ 2 + K⁻¹ ^ 2 := by
  let u := K⁻¹ * (hfloor (K*(x+jog j)):ℝˢ)
  have d := Notch.pos (K*(x+jog j))
  have k : 0 < K := by trop
  have p : u ≤ x+jog j := by unfold u; rw [ inv_mul_le_iff₀ k]; exact d.1
  have q : x+jog j ≤ u + K⁻¹ := by
    rw [show K⁻¹ = K⁻¹ * 1 by ring]; unfold u
    rw [← mul_add, le_inv_mul_iff₀ k]; exact d.2.le
  rw [chop,mul_min_of_nonneg _ _ (by trop),mul_max_of_nonneg _ _ (by trop),mul_neg]
  change (x - min _ (max u _)) ^ 2 ≤ _
  have g : fade ≤ K⁻¹ * rawRad := by xtrop +cash
  have m : |x-u| ≤ K⁻¹ := by trop
  exact (show ∀ x u b k c : ℝˢ, b ≤ c → |x-u| ≤ k →
      (x - min c (max u (-c)))^2 ≤ max (x-b) 0 ^ 2 + max (-b-x) 0 ^ 2 + k^2 by
        intros; xtrop) _ _ _ _ _ g m

/-- Price jog, rounding, clipping. -/
theorem horn_near (r) : z.cast r ≈ᵣ[nGoal G] cool.on (z.horn r plus) := by
  have t : smoke (z.X r) fade ≺ₐ[nGoal G] 1 :=
    z.soot _ (i:=506000000) (by decide) (by decide) (by trop)
  have h : (z.cast r).d2 (cool.on (z.horn r plus)) ≤
      smoke (z.cast r) fade + (G.res' K⁻¹ (by trop))^2 := by
    unfold smoke horn tune
    pilot z.tray.lab; intro w
    rw [show G.res fade = G.res' fade (by trop) from rfl]
    unfold Flag.excess
    let L := (z.piece w).see (z.X r (ifst w))
    stage L L
    intro x; intros
    simp only [Notch.dial,Notch.pose,offset,ite_true,sub_zero,zero_add,mul_one]
    rw [← sub_eq_add_neg x fade]
    exact shadow x (notch w)
  have g : smoke (z.cast r) fade ≤ smoke (z.X r) fade := z.bounce_smoke _ _
  rtrop only [g,h,t]

@[scoped trop_trigger hnatCast] theorem reads_one (u : Pairing) :
    (HFinset.card ({u} : Reads) : ℝˢ) = 1 := by standardize; simp

variable {d : Deck z.tray.lab} (base : d.base = z.call)
include base

theorem near (r) : z.cast r ≈ᵣ[nGoal G] d.Y r plus := by
  rw [Deck.Y, base, call, readSign_plus]
  exact z.horn_near r

theorem energy (r) :
    (z.X r).energy =ₐ[nGoal G] (d.Y r plus).energy := by
  rtrop only [z.cast_energy r,(z.near base r).energy (z.cast_mild r)]

theorem soot_bound (u : Pairing) (b a : ℝˢ) (m : G.Mod a) (l : a ≤ b/2) :
    burn (d.X u plus) b ≤ₐ[nGoal G] smoke (z.X {u}) a := by
  change burn (d.Y {u} plus) b ≤ₐ[_] _
  have h : burn (z.cast {u}) b ≤ smoke (z.cast {u}) a := by
    unfold burn smoke
    pilot z.tray.lab; intro w
    rw [show G.res a = G.res' a m from rfl]
    unfold Flag.excess
    let L := (z.piece w).see (z.X {u} (ifst w))
    stage L L
    intro x; intros; dsimp [peeling,peel]; xtrop
  have g : burn (z.cast {u}) b =ₐ[nGoal G] burn (d.Y {u} plus) b :=
    ((z.near base {u}).bend (peel_soft b)).energy ((z.cast_mild {u}).bend (peel_soft b))
  have e : _ := h.trans (z.bounce_smoke _ _)
  trop only [e,g]

theorem primed : d.First := by
  constructor
  · intro r u h
    have k : Rect r (markMore r u) {u} ∅ := by
      unfold Rect
      standardize with h; intro i; by_cases e : i = u <;> simp [e,h]
    apply (z.near base _).symm.trans
    have t := (z.cast_thin k).near
    rw [cast_empty, Ray.plus_zero] at t
    exact (t.symm.mono (by rtrop)).trans ((z.near base r).add (z.near base {u}))
  · simpa using (z.near base ∅).symm
  · intro u
    change ¬ (d.Y {u} plus).energy ≺ₐ[_] _
    have k := z.energy base {u}
    rw [X,ink_singleton] at k
    rtrop only [k,z.hot (dot u)]
  · intro u
    change (d.Y {u} plus).Mild _
    xrtrop only [z.energy base {u},z.growth {u}]
  · intro r
    rw [Ray.near_zero,Gain.energy]
    xrtrop only [z.energy base r,z.growth r]
  · intro u
    have t : smoke (z.X {u}) (Q 503500002) ≺ₐ[dGoal G] 1 :=
      z.soot _ (i:=503500000) (by decide) (by decide) (by trop)
    rtrop only [t,z.soot_bound base u clip (Q 503500002) (by trop) (by trop)]
  · intro u
    have t : smoke (z.X {u}) (Q 500000002) ≺ₐ[wGoal G] 1 :=
      z.soot _ (i:=500000000) (by decide) (by decide) (by trop)
    rtrop only [t,z.soot_bound base u warm (Q 500000002) (by trop) (by trop)]
