module

public import OAI.NumberTheory.Langlands.RankHomLimit
import Mathlib.Tactic.LinearCombination

/-!
# Shortening comparison
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CompleteLattice M] [Ranked M]
  [CompleteLattice N] [Ranked N]

structure Pour (A K : N) (f : RankHom L N) (t : ℝ) : Prop where
  full : A ⊔ K = ⊤
  width (x) : rk (f x ⊔ K) = rk K + t * rk x

namespace Pour
variable (A K K' : N) (f : RankHom L N) (g : RankHom M N)

def P (x : L) := A ⊓ (f x ⊔ K)

variable {A K K' f g}
lemma mono : Monotone (P A K f) :=
  fun _ _ h => inf_le_inf_left _ (sup_le_sup (f.monotone h) le_rfl)

variable {t : ℝ} (h : Pour A K f t)
include h

lemma size (x) : rk (P A K f x) =
    rk A + rk K - rk (⊤ : N) + t*rk x := by
  have s := rk_sup_add_rk_inf A (f x ⊔ K)
  rw [show A ⊔ (f x ⊔ K) = ⊤ by rw [sup_left_comm,h.full,sup_eq_right.mpr le_top],h.width] at s
  rw [P]
  linarith only [s]

lemma meet (x y) :
    P A K f (x ⊓ y) = P A K f x ⊓ P A K f y := by
  have i : f (x ⊓ y) ⊔ K = (f x ⊔ K) ⊓ (f y ⊔ K) := by
    apply eq_of_le_of_rk_ge (le_inf
      (sup_le_sup (f.monotone inf_le_left) le_rfl)
      (sup_le_sup (f.monotone inf_le_right) le_rfl))
    have s := rk_sup_add_rk_inf (f x ⊔ K) (f y ⊔ K)
    rw [sup_sup_sup_comm,sup_idem,←map_sup,h.width,h.width,h.width] at s
    rw [h.width]
    linear_combination s - t*rk_sup_add_rk_inf x y
  rw [P,P,P,i,inf_inf_inf_comm A _ A _,inf_idem]

lemma miss (x y) : gap (P A K f x) (P A K f y) = t*gap x y := by
  rw [gap,←h.meet,h.size,h.size,gap]
  ring

omit h
variable (A K f g)
def To (x : L) (y : M) := f x ≤ (A ⊓ g y) ⊔ K


variable {A K f g}

lemma To.weaken {x x' : L} {y y' : M} (p : To A K f g x y)
    (l : x' ≤ x) (r : y ≤ y') : To A K f g x' y' :=
  (f.monotone l).trans (p.trans (sup_le_sup (inf_le_inf_left _ (g.monotone r)) le_rfl))

lemma To.join [RankCC L] {ι : Sort*} {x : ι → L} {y : M}
    (p : ∀ i, To A K f g (x i) y) : To A K f g (⨆ i, x i) y := by
  rw [To,f.map_iSup]
  exact iSup_le p

lemma To.miss {x y} (p : To A K f g x y) (K' : N) :
    gap (P A K f x) (P A K' g y) ≤ gap (A ⊓ K) (A ⊓ K') := by
  let V := P A K' g y
  have a : A ⊓ g y ≤ V := inf_le_inf_left _ le_sup_left
  have b : A ⊓ K' ≤ V := inf_le_inf_left _ le_sup_right
  have c : P A K f x ≤ V ⊔ A ⊓ K := by
    rw [inf_comm A K, ←sup_inf_assoc_of_le _ (show V ≤ A from inf_le_left)]
    exact le_inf ((inf_le_right.trans (sup_le p le_sup_right)).trans
      (sup_le_sup a le_rfl)) inf_le_left
  refine (gap_mono_left c V).trans (le_trans ?_ (gap_anti_right b _))
  rw [gap_eq,sup_comm V, sup_assoc,sup_idem, gap_eq]


variable {d : ℝ}
include h

lemma relation_transfer (k : Pour A K' g d) {x y x' y' x'' y''}
    (p : To A K f g x y) (q : To A K f g x' y') (r : To A K' g f y'' x'')
    (test : y ⊓ y' ≤ y'') :
    t*gap (x ⊓ x') x'' ≤
      2*gap (A ⊓ K) (A ⊓ K') + gap (A ⊓ K') (A ⊓ K) := by
  rw [←h.miss,h.meet]
  refine (gap_triangle _ (P A K' g y'') _).trans (add_le_add ?_ (r.miss _))
  refine (gap_anti_right (mono test) _).trans ?_
  rw [k.meet,two_mul]
  refine le_trans ?_ (add_le_add (p.miss K') (q.miss K'))
  exact (le_add_of_nonneg_left (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pour
