module
public import OAI.NumberTheory.EllipticRank.XTR.Dither.Send

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {t : Tilt G}

variable {Ω : NSA.Obj.{0}}

abbrev Half (Ω : NSA.Obj.{0}) := Coin ×ᵢ Ω
abbrev Draw (Ω : NSA.Obj.{0}) := Half Ω ×ᵢ Ω

def src (y : Half Ω) : Prop := ifst y = std true
@[legal] theorem legal_src : Legal (src (Ω := Ω)) := by unfold src; legal

/-- Draw L/D cut for source/pad. -/
def deal (L D : Ω → V.Sub) (z : Draw Ω) : V.Sub :=
  if src (ifst z) then L (isnd z) else D (isnd (ifst z))

@[legal] theorem legal_deal : Legal (deal (Ω := Ω) (V := V)) := by unfold deal; legal

@[internal] def zip {I J K : NSA.Obj.{0}}
    (y : I ⟶ᵢ J) (x : I ⟶ᵢ K) : I ⟶ᵢ (J ×ᵢ K) :=
  ★(fun i => (y i, x i))

theorem zip_eq {I J K : NSA.Obj.{0}}
    (y : I ⟶ᵢ J) (x : I ⟶ᵢ K) (i : I) : zip y x i = ipair (y i) (x i) := by standardize; rfl

theorem ravg_coin (f : Coin → G.R) (l : Legal f) :
    ravg f = (f (std true) + f (std false))/2 := by
  let s (x : Coin) : Coin := ★(!x)
  have ls : Legal s := by unfold s; legal
  have b : Function.Bijective s := by
    apply Function.Involutive.bijective
    intro x; unfold s; standardize; simp
  suffices (ravg (fun x => f (s x)) + ravg f)/2 = (f (std true) + f (std false))/2 by
    rw [ravg_reindex s ls b l] at this
    trop only [this]
  focus_sum
  intro x
  rcases (show x = std true ∧ s x = std false ∨ x = std false ∧ s x = std true by
          unfold s; standardize; cases x <;> simp)
    with ⟨h,g⟩|⟨h,g⟩ <;> rw [g,h]
  ring

section
variable [HFinite Ω] [Testable Ω] [Nonempty Ω]

theorem deal_mean (L D : Ω → V.Sub) (f : V.Sub → G.R)
    (lL : Legal L) (lD : Legal D) (lf : Legal f) :
    ravg (fun z => f (deal L D z)) =
      ravg (fun x => f (L x) + f (D x)) /2 := by
  rw [ravg_prod (by legal), ravg_prod (by legal), ravg_coin _ (by legal)]
  have h : std false ≠ std true := by standardize; decide
  simp [deal,src,h]
  focus_sum; intro; ring

theorem stable_deal {L D : Ω → V.Sub} (lL : Legal L) (lD : Legal D) (ε : G.R)
    (m : V.dim/2 - ε ≤ ravg (fun x => (L x).dim + (D x).dim) /2)
    (b : ∀ Z, ravg (fun x => (L x ⊓ Z).dim + (D x ⊓ Z).dim) /2 ≤ Z.dim/2 + ε) :
    Stable (deal L D) ε := by
  refine ⟨by legal,?_,fun Z => ?_⟩
  · rwa [deal_mean L D Sub.dim lL lD (by legal)]
  · rw [deal_mean L D (fun A => (A ⊓ Z).dim) lL lD (by legal)]
    exact b Z
end

/-- Source/pad labels and pad randomness. -/
abbrev Tilt.Key (t : Tilt G) (Ω : NSA.Obj.{0}) := t.Hand (Half Ω)

def joinDeal (y : t.Key Ω) (L D : Ω → V.Sub) (x : t.Hand Ω) : (t.Deck V).Sub :=
  Sub.pi fun i => if src (y i) then L (x i) else D (isnd (y i))

@[legal] theorem legal_join : Legal (joinDeal (t := t) (Ω := Ω) (V := V)) := by
  unfold joinDeal; legal

variable (S P : Ω → V.Sector)
abbrev hi (F : Ω → V.Sector) (x : Ω) := (F x).hi
abbrev lo (F : Ω → V.Sector) (x : Ω) := (F x).lo

/-- Sum of costs for high-source/low-pad and low-source/high-pad. -/
def damage (A : t.Mat) (y : t.Key Ω) (x : t.Hand Ω) :=
  cost (fold V A) (joinDeal y (hi S) (lo P) x) +
  cost (fold V A) (joinDeal y (lo S) (hi P) x)

@[legal] theorem legal_hi : Legal (hi (Ω := Ω) (V := V)) := by unfold hi; legal
@[legal] theorem legal_lo : Legal (lo (Ω := Ω) (V := V)) := by unfold lo; legal
@[legal] theorem legal_damage : Legal (damage (t := t) (Ω := Ω) (V := V)) := by unfold damage; legal

def copies (y : t.Key Ω) : G.R :=
  Scale.sum fun i => if src (y i) then 1 else 0

@[internal] def invert {I : NSA.Obj.{0}} (y : I ⟶ᵢ Half Ω) : I ⟶ᵢ Half Ω :=
  ★(fun i => (!(y i).1, (y i).2))

theorem invert_bij : Function.Bijective (invert : t.Key Ω → _) := by
  apply Function.Involutive.bijective
  intro y; standardize; funext; simp

theorem copies_add_invert (y : t.Key Ω) :
    copies y + copies (invert y) = 2*t.M := by
  rw [← t.count]
  unfold copies
  focus_sum
  intro i
  have e : src (invert y i) ↔ ¬ src (y i) := by unfold src; standardize; simp
  rw [if_congr e rfl rfl]
  split_ifs <;> ring

theorem copies_bound (y : t.Key Ω) : copies y ≤ 2*t.M := by
  rw [← t.count]
  unfold copies
  focus_sum; intro; split_ifs <;> simp

private theorem below {I : NSA.Obj.{0}} [Testable I] [HFinite I] [Nonempty I] {f : I → G.R}
    (l : Legal f) {x} (h : ravg f ≤ x) : ∃ i, f i ≤ x := by
  obtain ⟨i,g⟩ := l.exists_min
  exact ⟨i, le_trans (by focus_sum; exact g) h⟩

variable [HFinite Ω] [Testable Ω] [Nonempty Ω] [Testable (t.Hand Ω)]
  [Testable (t.Key Ω)] [Testable (t.Hand (Draw Ω))]

omit [Testable Ω] in
theorem cost_split (L D : Ω → V.Sub) (lL : Legal L) (lD : Legal D) (A : t.Mat) :
    ravg (fun z : t.Hand (Draw Ω) =>
        cost (fold V A) (Sub.pi fun i => deal L D (z i))) =
      ravg (fun y => ravg (fun x => cost (fold V A) (joinDeal y L D x))) := by
  have b : Function.Bijective (fun p : t.Key Ω ×ᵢ t.Hand Ω => zip (ifst p) (isnd p)) := by
    unfold Function.Bijective Function.Injective Function.Surjective
    standardize
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ h; ext i <;> have := congrFun h i <;> simp_all
    · intro z; exact ⟨(fun i => (z i).1, fun i => (z i).2),rfl⟩
  rw [← ravg_reindex _ (by legal) b (by legal), ravg_prod (by legal)]
  simp [zip_eq,deal,joinDeal]

/-- Keep source randomness. Freeze matrix and key,
with at least half the columns marked source. -/
theorem freeze [Testable t.Mat] {ε : G.R} (lS : Legal S) (lP : Legal P)
    (s : Stable (deal (hi S) (lo P)) ε)
    (p : Stable (deal (lo S) (hi P)) ε) :
    ∃ (A : t.Mat) (y : t.Key Ω), t.M ≤ copies y ∧
      ravg (damage S P A y) ≤ 4*(8*t.B*V.dim + 10*t.M*ε) := by
  let d (A : t.Mat) (y : t.Key Ω) := ravg (damage S P A y)
  have ld : Legal d := by unfold d; legal
  let b := 8*t.B*V.dim + 10*t.M*ε
  have h : ravg (fun A => ravg (d A)) ≤ b + b := by
    unfold d damage
    simp (disch := licit) only [ravg_add]
    apply add_le_add
    · have g := s.cost_bound (t := t)
      simpa only [cost_split (hi S) (lo P) (by legal) (by legal)] using g
    · have g := p.cost_bound (t := t)
      simpa only [cost_split (lo S) (hi P) (by legal) (by legal)] using g
  obtain ⟨A,hA⟩ := below (by legal) h
  have q : ravg (fun y => d A y + d A (invert y)) ≤ 4*b := by
    rw [ravg_add (by legal) (by legal), ravg_reindex _ (by legal) invert_bij (by legal)]
    trop only [hA]
  obtain ⟨y,hy⟩ := below (by legal) q
  have n (y) : 0 ≤ d A y := by
    unfold d
    focus_sum
    exact fun _ => add_nonneg (cost_nonneg ..) (cost_nonneg ..)
  by_cases h : t.M ≤ copies y
  · exact ⟨A,y,h,(le_add_of_nonneg_right (n _)).trans hy⟩
  · exact ⟨A,invert y, by trop only [h,copies_add_invert y],
      (le_add_of_nonneg_left (n _)).trans hy⟩

end OAI.NumberTheory.RankCircuits.XTR.Dither
