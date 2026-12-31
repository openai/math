module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Housing
import OAI.NumberTheory.Langlands.Price.RCost

/-!
# Bridge dressing via restricted suffix rank
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

open DG _root_.CategoryTheory LatticeModifications Sweep Mountain Detect.Signal UpperHalfPlane

variable {C X : TriCat.{0}}

/-- A bow inspected through two channels. -/
def scanBow (a : Bow C) {p : X ⥤ C} {q : C ⥤ X}
    (hp : TriCat.Exact p) (hq : TriCat.Exact q) : Bow X where
  A := (p ⋙ a.A) ⋙ q
  T := (p ⋙ a.T) ⋙ q
  β := Functor.whiskerRight (Functor.whiskerLeft p a.β) q
  exactA := by intro _ _ _ _ _ h; exact hq (a.exactA (hp h))
  exactT := by intro _ _ _ _ _ h; exact hq (a.exactT (hp h))

lemma scanBow_act (a : Bow C) {p : X ⥤ C} {q : C ⥤ X}
    (hp : TriCat.Exact p) (hq : TriCat.Exact q)
    {u v : X} (f : u ⟶ v) :
    (scanBow a hp hq).act f = q.map (a.act (p.map f)) :=
  (q.map_comp _ _).symm

variable {P : ℝ → Price X} {Q : ℝ → Price C}
  {p : X ⥤ C} {q : C ⥤ X} {F : X ⥤ X}
  {r : ℝ}

/-- Insert a detour dress: the suffix rank is known to scale by `r`
for arbitrary outgoing bows at the scale of X, but we need outgoing
bows at the scale of C. Transport the measurement back to X. -/
lemma detour_rank
    (h : Scalary P F r) (t : Scalary Q (q ⋙ p) 1)
    {R : Price C} {S : Price X}
    (hp : TriCat.Exact p) (hq : R.Display S q)
    (z : ℝ) (a : Bow C) {u v : C} (f : u ⟶ v) :
    R.rk z (a.act ((q ⋙ F ⋙ p).map f)) = r * R.rk z (a.act f) := by
  have key {a₀ b : X} (g : a₀ ⟶ b) :
      S.rk z ((scanBow a hp hq.exact).act g) = R.rk z (a.act (p.map g)) := by
    rw [scanBow_act]; exact hq.rk _ _
  have h' := h.rank S z (scanBow a hp hq.exact) (q.map f)
  rw [key, key] at h'
  calc
    _ = r * R.rk z (a.act ((q ⋙ p).map f)) := h'
    _ = _ := by rw [t.rank, one_mul]

lemma detour_charge
    (h : Scalary P F r) (t : Scalary Q (q ⋙ p) 1)
    (hp : (P 1).Display (Q 1) p)
    {f : C → ℝ} (ch : IsCharge f)
    {M : ℝ} (bound : ∀ v, |f v| ≤ M * (Q 1).mass v)
    (v : C) : f ((q ⋙ F ⋙ p).obj v) = r * f v := by
  have g : IsCharge (fun u => f (p.obj u)) := by
    intro a b c e
    obtain ⟨_,_,e⟩ := e; exact ch ⟨_,_,hp.exact e⟩
  calc
    _ = r * f ((q ⋙ p).obj v) :=
      h.charge g (M := M) (fun u => (hp.mass u) ▸ bound _) _
    _ = _ := by rw [t.charge ch bound, one_mul]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
