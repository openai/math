module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllPilot

/-!
# Annular bounds calculus

Simple rules for widths and through-order price bounds with decay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
public section

open ZoomCalc AxK

local macro "∀shape " E:ident ", " e:term : term =>
  `(∀ [Zoom] {$E R : Type}
      [AddCommGroup $E] [Module K $E] [Prices $E] [Arcs $E] [Cart $E]
      [AddCommGroup R] [Module ℝ R] [Reps $E R] [RepsCart $E R], $e)

/-- Local jet cost, at an annular scale costing `-s`. -/
@[expose]
def AFJet [Zoom] {E : Type} [Sub E] [SMul K E] [Prices E]
    (k : ℕ) (s q : ℝ) (f : KV 4 → E) (x : KV 4) : Prop :=
  ∀ n ≤ k, ∀ v : Fin n → KV 4, Price 0 v → Price (q + n*s) (iterZ n f x v)

class AFTheory : Prop where
  extAF_mono [Zoom] {w w' : ℝ} : w ≤ w' → extAF w' ⊆ extAF w
  discAF_mono [Zoom] {w w' : ℝ} : w ≤ w' → ∀ x, discAF w' x ⊆ discAF w x
  srad_pos [Zoom] {w : ℝ} {x : KV 4} : 0 ≤ w → x ∈ extAF w → 0 < srad x
  srad_low [Zoom] {w : ℝ} {x : KV 4} : 0 ≤ w → x ∈ extAF w → Low 0 (srad x)
  exists_cost [Zoom] {w : ℝ} {x : KV 4} :
    0 ≤ w → x ∈ extAF w → ∃ s : ℝ, 0 ≤ s ∧ ExactPrice (-s) (srad x)
  discAF_eq [Zoom] {x : KV 4} {s : ℝ} :
    ExactPrice (-s) (srad x) → ∀ w, discAF w x = disc (w - s) x
  discAF_subset [Zoom] {w : ℝ} {x : KV 4} :
    0 ≤ w → x ∈ extAF w → discAF w x ⊆ extAF w
  discAF_mem [Zoom] (x : KV 4) (w : ℝ) : discAF w x ∈ nhdsZ x
  extAF_mem [Zoom] {w : ℝ} {x : KV 4} :
    0 ≤ w → x ∈ extAF w → extAF w ∈ nhdsZ x
  cost_discAF [Zoom] {x y : KV 4} {s w : ℝ} :
    ExactPrice (-s) (srad x) → 0 ≤ w → y ∈ discAF w x → ExactPrice (-s) (srad y)

  reg_mono : ∀shape E, ∀ {f : KV 4 → E} {w w' : ℝ},
    RegAF w f → w ≤ w' → RegAF w' f
  reg_congr : ∀shape E, ∀ {f g : KV 4 → E} {w : ℝ},
    RegAF w f → 0 ≤ w → Set.EqOn f g (extAF w) → RegAF w g
  reg_holAt : ∀shape E, ∀ {f : KV 4 → E} {w : ℝ} {x : KV 4},
    RegAF w f → x ∈ extAF w → HolAt f x
  reg_zero : ∀shape E, ∀ {w}, RegAF w (0 : KV 4 → E)
  reg_neg : ∀shape E, ∀ {f : KV 4 → E} {w}, RegAF w f → RegAF w (-f)
  reg_add : ∀shape E, ∀ {f g : KV 4 → E} {w}, RegAF w f → RegAF w g → RegAF w (f+g)
  reg_sub : ∀shape E, ∀ {f g : KV 4 → E} {w}, RegAF w f → RegAF w g → RegAF w (f-g)
  reg_const_smul : ∀shape E, ∀ {f : KV 4 → E} {w}, RegAF w f → ∀ c : K, RegAF w (c • f)
  reg_smul : ∀shape E, ∀ {f : KV 4 → K} {g : KV 4 → E} {w},
    RegAF w f → RegAF w g → RegAF w (fun x => f x • g x)
  reg_dif : ∀shape E, ∀ {f : KV 4 → E} {w},
    RegAF w f → 0 ≤ w → ∀ v, RegAF w (fun x => difZ f x v)

  bound_width : ∀shape E, ∀ {f : KV 4 → E} {w w' k d q},
    BoundAF w k d q f → w ≤ w' → BoundAF w' k d q f
  bound_order : ∀shape E, ∀ {f : KV 4 → E} {w k k' d q},
    BoundAF w k d q f → k' ≤ k → BoundAF w k' d q f
  bound_mono : ∀shape E, ∀ {f : KV 4 → E} {w k d q q'},
    BoundAF w k d q f → q' ≤ q → BoundAF w k d q' f
  bound_decay : ∀shape E, ∀ {f : KV 4 → E} {w k d d' q},
    BoundAF w k d q f → 0 ≤ w → d' ≤ d → BoundAF w k d' q f
  bound_congr : ∀shape E, ∀ {f g : KV 4 → E} {w k d q},
    BoundAF w k d q f → RegAF w f → 0 ≤ w →
    Set.EqOn f g (extAF w) → BoundAF w k d q g
  bound_jet : ∀shape E, ∀ {f : KV 4 → E} {w k d q} {x} {s : ℝ},
    BoundAF w k d q f → x ∈ extAF w → ExactPrice (-s) (srad x) → AFJet k s (q + d*s) f x
  bound_val : ∀shape E, ∀ {f : KV 4 → E} {w k d q} {x} {s : ℝ},
    BoundAF w k d q f → x ∈ extAF w → ExactPrice (-s) (srad x) → Price (q + d*s) (f x)
  bound_of_val : ∀shape E, ∀ {f : KV 4 → E} {w d q},
    (∀ x ∈ extAF w, ∀ s : ℝ, ExactPrice (-s) (srad x) → Price (q + d*s) (f x)) →
    BoundAF w 0 d q f
  bound_zero : ∀shape E, ∀ {w k d q}, BoundAF w k d q (0 : KV 4 → E)
  bound_neg : ∀shape E, ∀ {f : KV 4 → E} {w k d q},
    BoundAF w k d q f → RegAF w f → BoundAF w k d q (-f)
  bound_add : ∀shape E, ∀ {f g : KV 4 → E} {w k d q},
    BoundAF w k d q f → BoundAF w k d q g → RegAF w f → RegAF w g →
    BoundAF w k d q (f+g)
  bound_sub : ∀shape E, ∀ {f g : KV 4 → E} {w k d q},
    BoundAF w k d q f → BoundAF w k d q g → RegAF w f → RegAF w g →
    BoundAF w k d q (f-g)
  bound_const_smul : ∀shape E, ∀ {f : KV 4 → E} {w k d q r} {c : K},
    BoundAF w k d q f → Price r c → RegAF w f → BoundAF w k d (r+q) (c • f)
  bound_smul : ∀shape E, ∀ {f : KV 4 → K} {g : KV 4 → E} {w k d d' q q'},
    BoundAF w k d q f → BoundAF w k d' q' g → RegAF w f → RegAF w g →
    BoundAF w k (d+d') (q+q') (fun x => f x • g x)
  bound_dif : ∀shape E, ∀ {f : KV 4 → E} {w k d q} {v : KV 4},
    BoundAF w (k+1) d q f → RegAF w f → Price 0 v →
    BoundAF w k (d+1) q (fun x => difZ f x v)
  bound_more : ∀shape E, ∀ {f : KV 4 → E} {w k d q},
    BoundAF w k d q f → RegAF w f → 0 ≤ w →
      ∀ n : ℕ, BoundAF w (k+n) d (q - n*w) f

export AFTheory (extAF_mono discAF_mono srad_pos srad_low exists_cost
  discAF_eq discAF_subset discAF_mem extAF_mem cost_discAF)

alias RegAF.mono := AFTheory.reg_mono
alias RegAF.congr := AFTheory.reg_congr
alias RegAF.holAt := AFTheory.reg_holAt
alias RegAF.zero := AFTheory.reg_zero
alias RegAF.neg := AFTheory.reg_neg
alias RegAF.add := AFTheory.reg_add
alias RegAF.sub := AFTheory.reg_sub
alias RegAF.const_smul := AFTheory.reg_const_smul
alias RegAF.smul := AFTheory.reg_smul
alias RegAF.dif := AFTheory.reg_dif
alias BoundAF.width := AFTheory.bound_width
alias BoundAF.order := AFTheory.bound_order
alias BoundAF.mono := AFTheory.bound_mono
alias BoundAF.decay := AFTheory.bound_decay
alias BoundAF.congr := AFTheory.bound_congr
alias BoundAF.jet := AFTheory.bound_jet
alias BoundAF.val := AFTheory.bound_val
alias BoundAF.of_val := AFTheory.bound_of_val
alias BoundAF.zero := AFTheory.bound_zero
alias BoundAF.neg := AFTheory.bound_neg
alias BoundAF.add := AFTheory.bound_add
alias BoundAF.sub := AFTheory.bound_sub
alias BoundAF.const_smul := AFTheory.bound_const_smul
alias BoundAF.smul := AFTheory.bound_smul
alias BoundAF.dif := AFTheory.bound_dif
alias BoundAF.more := AFTheory.bound_more

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
