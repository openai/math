module
public import OAI.NumberTheory.EllipticRank.Oscillator.Wind.Epoch
public import OAI.NumberTheory.EllipticRank.Oscillator.Wind.Pool
public import OAI.NumberTheory.EllipticRank.Oscillator.Lazy.Cut

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Drift

open Disk

variable {A : Arena topS} {V : A.Obj} {f : ℝˢ → V.Pt}

/-- Cross-stationary input on the mesh (also across epochs). -/
structure Spinning (f : ℝˢ → V.Pt) : Prop where
  legal : Legal f
  finite {t u} (ht : t ≤ endTime) (hu : u ≤ endTime) (x y : Notes) :
    scl.Mod ((wind f t x.val).d (wind f u y.val)).val
  spin {t u} (ht : t ≤ endTime) (hu : u ≤ endTime) (x y z : Notes) :
    ((wind f t (x+z).val).d (wind f u (y+z).val)).val =ₐ[scl.v]
      ((wind f t x.val).d (wind f u y.val)).val

namespace Spinning
variable (s : Spinning f)

def poolAt (s : Spinning f) (t : ℕˢ) (x : Notes) : Quiet (wind f endTime 0) :=
  ⟨wind f (min t endTime) x.val, s.finite (min_le_right ..) le_rfl x 0⟩

local notation "D" => pool (wind f endTime 0)

theorem rods (t u) (x y e : Notes) :
    (D).d (s.poolAt t (x+e)) (s.poolAt u (y+e)) = (D).d (s.poolAt t x) (s.poolAt u y) := by
  have ht := min_le_right t endTime
  have hu := min_le_right u endTime
  change scl.res _ = scl.res _
  unfold poolAt; dsimp only
  rtrop [s.finite ht hu x y,s.spin ht hu x y e]

def frame (s : Spinning f) (t : ℕˢ) : (D).Curve Notes :=
  ⟨s.poolAt t,s.rods t t⟩

theorem compatible (t u) : (s.frame t).Compatible (s.frame u) := by
  intro x y a b z
  dsimp only [frame]
  rw [rods,rods]

variable [Oven V]

theorem slow {t} (ht : t < endTime) (n : Notes) (b : ℝˢ)
    (r : sizeTap t = n.val) (w : blendTap t = b)
    (p : 0 ≤ b) (q : 2*b ≤ 1) :
    (s.frame t).Lazy (s.frame (t+1)) n (scl.res b) := by
  have u : b ≤ 1 := by cash
  refine ⟨s.compatible _ _, by rtrop, fun a => pool_seg _ _ _ _ b p u ?_⟩
  change wind f _ _ = (wind f _ _).seg ((wind f _ (-n.val + a.val)).seg
    (wind f _ (n.val + a.val)) _) _
  unfold blendTap at w
  rw [min_eq_left ht.le,
    min_eq_left (by standardize with ht; omega),wind_step _ s.legal ht,r,w,
    sub_eq_add_neg, add_comm (-n.val), add_comm n.val]

def movie (s : Spinning f) : Movie D Notes where
  frame := s.frame
  tap := pitch
  doubles := pitch_repeat
  compatible := s.compatible
  legal_nudge := by
    have lf : Legal f := s.legal
    change Legal (fun a b => drop' ((wind f (min a endTime) 0).d (wind f (min b endTime) 0))
      (s.finite (min_le_right ..) (min_le_right ..) 0 0))
    legal
  legal_e := by
    have lf : Legal f := s.legal
    change Legal (fun a k =>
      drop' ((wind f (min a endTime) 0).d (wind f (min a endTime) (ruler k * mesh)))
        (s.finite (min_le_right ..) (min_le_right ..) 0 (pitch k)) ^ 2)
    legal
  prelude := by
    intro k hk j hj
    obtain ⟨a,r,w⟩ := pre k j hk hj
    rw [show (1:scl.R)/2 = scl.res (1/2) by rtrop]
    split at r
    · exact .inl ⟨by assumption,s.slow a _ _ r w (by cash) (by cash)⟩
    · exact .inr ⟨lt_of_not_ge (by assumption),s.slow a _ _ r w (by cash) (by cash)⟩
  epilogue := by
    intro k hk j hj
    obtain ⟨a,r,w⟩ := post k j hk hj
    rw [show R⁻¹ = scl.res (knob:ℝˢ)⁻¹ from
      (Scale.res_inv (by trop [bounds]) (by trop [bounds])).symm]
    exact s.slow a _ _ r w (by trop [bounds]) (by trop [bounds])
