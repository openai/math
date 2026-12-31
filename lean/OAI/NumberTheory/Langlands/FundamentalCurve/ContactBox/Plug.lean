module

public import OAI.NumberTheory.Langlands.RankPP.RankLip
public import Mathlib.Order.Hom.BoundedLattice
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# A denominator and tight coordinate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open scoped Ac


variable {C : Ac} {X Y Z : C}

/-- Plug a smaller wire into a larger one modulo a denominator. -/
structure Plug (S : RankPP C) (X Y : C) where
  f : Mor X Y
  den : S.pred Y

namespace Plug

variable {S : RankPP C} (p : Plug S X Y)

def down (y : S.pred Y) : S.pred X := S.pre p.f (y ⊔ p.den)

def up (x : S.pred X) : S.pred Y := S.map p.f x ⊔ p.den

structure Fits : Prop where
  fills : S.map p.f ⊤ ⊔ p.den = ⊤
  ker : S.pre p.f p.den = ⊥

lemma pre_up (h : p.Fits) (x) : S.pre p.f (p.up x) = x := by
  rw [up,sup_comm,S.pre_sup_map,h.ker,bot_sup_eq]

lemma up_pre (h : p.Fits) {y} (hy : p.den ≤ y) : p.up (S.pre p.f y) = y := by
  rw [up,S.map_pre,inf_comm,inf_sup_assoc_of_le _ hy,h.fills,inf_top_eq]

lemma gap_fill (x y d : S.pred Y) : gap (x ⊔ d) (y ⊔ d) ≤ gap x y := by
  refine ((le_add_of_nonneg_right (gap_nonneg _ _)).trans (gap_sup_add_gap_inf x d y d)).trans ?_
  rw [gap_self, add_zero]

lemma gap_up (h : p.Fits) (x y) : gap (p.up x) (p.up y) = gap x y :=
  le_antisymm ((gap_fill ..).trans (S.gap_map ..)) (by
    simpa only [p.pre_up h] using S.gap_pre p.f (p.up x) (p.up y))

def lift (h : p.Fits) : LatticeHom (S.pred X) (S.pred Y) where
  toFun := p.up
  map_sup' x y := by rw [up,up,up,S.map_sup,sup_sup_sup_comm _ p.den,sup_idem]
  map_inf' x y := by
    have e := p.up_pre h (y := p.up x ⊓ p.up y) (le_inf le_sup_right le_sup_right)
    rwa [S.pre_inf,p.pre_up h,p.pre_up h] at e

lemma up_down (h : p.Fits) (y) : p.up (p.down y) = y ⊔ p.den := p.up_pre h le_sup_right

lemma mono_down : Monotone p.down := fun _ _ g => S.pre_mono _ (sup_le_sup g le_rfl)

lemma dist_down (x y) : dist (p.down x) (p.down y) ≤ dist x y := by
  refine (S.dist_pre ..).trans ?_
  exact add_le_add (gap_fill x y p.den) (gap_fill y x p.den)

-- q smaller denominator, p compresses more
lemma twice (q : Plug S Y Z) (r : Plug S X Z) (e : p.f ≫ₐ q.f = r.f)
    (d : q.up p.den = r.den) (x) :
    p.down (q.down x) = r.down x := by
  rw [down,down,down,←e,S.pre_seq,←d,up,sup_comm (S.map q.f p.den),← sup_assoc,S.pre_sup_map]

/-- Increasing system of broad images; compatible radices and denominators. -/
lemma down_le (q : Plug S X Z) (g : Mor Y Z) (e : p.f ≫ₐ g = q.f)
    (d : S.map g p.den ≤ q.den) {x y} (a : S.map g x ≤ y) :
    p.down x ≤ q.down y := by
  rw [down, down, ←e, S.pre_seq]
  apply S.pre_mono
  rw [← S.map_le_iff, S.map_sup]
  exact sup_le_sup a d

lemma down_square {V : C} (q : Plug S Z V) (a : Mor X Z) (b : Mor Y V)
    (e : p.f ≫ₐ b = a ≫ₐ q.f)
    (d : S.map b p.den ≤ q.den) {x y} (h : S.map b x ≤ y) :
    S.map a (p.down x) ≤ q.down y := by
  rw [down, down, ← S.map_le_iff, ← S.map_seq, ←e, S.map_seq]
  refine (S.map_mono _ (S.map_pre_le ..)).trans ?_
  rw [S.map_sup]
  exact sup_le_sup h d

end Plug
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
