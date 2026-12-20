module
public import OAI.NumberTheory.EllipticRank.SAM.Cast
public import OAI.NumberTheory.EllipticRank.SAM.Walk
public import OAI.NumberTheory.EllipticRank.SAM.Price

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
open Deck

variable {I J : NSA.Obj.{0}} {n : ℕˢ}

abbrev Driver (n : ℕˢ) (I J : NSA.Obj.{0}) :=
  fixed ℕ ⟶ᵢ Deck n J ⟶ᵢ Net I J

/-- Gossip run. Negligible perturbation at start. -/
abbrev Mix (c : Clock G) (j₀ : J) (p : Driver n I J)
    (F : I → V.Flag) (Y : ℕˢ → Deck n J → I → V.Flag) :=
  Cast c j₀ (fun _ _ _ i => i) (fun t x j i => p t x j i) F Y

namespace Mix

theorem run (c : Clock G) [c.Fast] (w : (n : ℝˢ) ≼ c.t)
    (j₀ : J) (p : Driver n I J) (F : I → V.Flag)
    (lF : Legal F) (bF : ∀ i, (F i).Within 0 1) (vol : V.dim ≼ₐ[c.d] 1) :
    ∃ Y, Mix c j₀ p F Y := by
  obtain ⟨a,b,e⟩ : ∃ a b : Policy n I J,
      ∀ t x j i, a t x j i = i ∧ b t x j i = p t x j i := by
    standardize; exact ⟨fun _ _ _ i => i, fun t x j i => p t x j i, fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  simpa only [(e _ _ _ _).1,(e _ _ _ _).2] using Cast.run c w j₀ a b F lF bF vol

variable {c : Clock G} {j₀ : J} {p : Driver n I J}
variable {F : I → V.Flag} {Y : ℕˢ → Deck n J → I → V.Flag}
variable [Testable I] [Nonempty I] [Testable J] [Nonempty J] [Testable (Deck n J)]
variable (m : Mix c j₀ p F Y)
include m

omit [Testable I] [Nonempty I] in
theorem law (t : ℕˢ) (tn : t < n) (q : (I → V.Flag) → (I → V.Flag) → G.R)
    (lq : Legal q) :
    ravg (fun x => q (Y 0 x) (Y (t+1) x)) =
      ravg fun x => ravg fun j =>
        q (Y 0 x) (gossip (p t (cap j₀ x t) j) (Y t x)) := by
  have ly : Legal Y := m.lic
  rw [refresh t _]; congr; funext x; congr; funext j
  rw [m.base _ x, show Y (t+1) (write x t j) = _ from funext (m.step t tn x j)]
  rfl

omit m in
/-- Looser expansion constant. -/
def Mild (c : Clock G) (V : C.Obj) (p : Net I J) : Prop :=
  ∀ (F : I → V.Flag), Legal F → (∀ i, (F i).Within 0 1) →
    variance F ≤ₐ[c.d] 1000000 * edge p F

omit m in
def rate : ℝˢ := 1 - 1 / 2000000

omit m in
theorem mild_decay {g : Net I J} (m : Mild c V g) (F : I → V.Flag)
    (l : Legal F) (b : ∀ i, (F i).Within 0 1) :
    ravg (fun j => variance (gossip (g j) F)) ≤ₐ[c.d] G.res rate * variance F := by
  have h : ravg (fun j => variance (gossip (g j) F)) ≤ variance F - edge g F / 2 := by
    unfold edge; focus_sum; intro; exact variance_gossip _ F
  rw [rate,show G.res (1-1/2000000) = 1-1/2000000 by rtrop]
  rw [sub_mul,one_mul,one_div,mul_comm _ (variance F),←div_eq_mul_inv]
  trop only [h,m F l b]

/-- If every net used is mild, exponential decay of expected variance
up to negligible. -/
theorem shrink (h : ∀ t, t < n → ∀ x, Mild c V (p t (cap j₀ x t)))
    (w : (n : ℝˢ) ≼ c.t)
    (lF : Legal F) (vol : V.dim ≼ₐ[c.d] 1) :
    ravg (fun x => variance (Y n x)) ≤ₐ[c.d] G.res (rate^n) * variance F := by
  have ly : Legal Y := m.lic
  have step t (tn : t < n) :
      ravg (fun x => variance (Y (t+1) x)) ≤ₐ[c.d]
      G.res rate * ravg (fun x => variance (Y t x)) := by
    rw [law m t tn (fun _ => variance) (by legal)]
    focus_sum; intro x
    exact mild_decay (h t tn x) _ (by legal) (m.within t x)
  have k := decay c (fun t => ravg (fun x => variance (Y t x))) rate
    (by unfold rate; norm_num) (by unfold rate; norm_num) (by trop) step
  have e : ravg (fun x => variance (Y 0 x)) =ₐ[c.d] variance F := by
    focus_sum; intro x
    unfold variance; focus_sum; intro i; focus_sum; intro j
    exact d_sq_near (m.zero _ _) (m.zero _ _)
      (by trop only [d_sq_unit (m.within 0 x i) (m.within 0 x j),vol])
  have b : 0 ≤ rate^n ∧ rate^n ≤ 1 := by
    unfold rate; standardize; norm_num
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have d := e.le.mul_left_nonneg (z := G.res (rate^n)) (by rtrop only [b]) (by rtrop only [b])
  exact k.trans d

/- Along a sample trajectory, the mean convex cost descends if the
permutations respect its indexing. -/
omit [Testable J] [Nonempty J] [Testable (Deck n J)] in
theorem cost (w : (n : ℝˢ) ≼ c.t)
    (f : I → V.Flag → G.R) (lf : Legal f)
    (cv : ∀ i X Z, f i (X.mid Z) ≤ (f i X + f i Z)/2)
    (x : Deck n J)
    (inv : ∀ t, t < n → ∀ i, f (p t (cap j₀ x t) (get j₀ x t) i) = f i) :
    ravg (fun i => f i (Y n x i)) ≤ ravg (fun i => f i (Y 0 x i)) := by
  have ly : Legal Y := m.lic
  refine Legal.descend (f := fun t => ravg (fun i => f i (Y t x i))) (by legal) (by trop) ?_
  intro t tn
  let g := p t (cap j₀ x t) (get j₀ x t)
  have k := m.step t tn x (get j₀ x t)
  rw [write_get] at k
  apply le_trans (b := (ravg (fun i => f i (Y t x i)) + ravg (fun i => f (g i) (Y t x (g i))))/2)
  · focus_sum; intro i; rw [k,inv t tn i]; exact cv ..
  rw [ravg_equiv g (fun i => f i (Y t x i)),add_self_div_two]

end Mix
end OAI.NumberTheory.EllipticRank.SAM
