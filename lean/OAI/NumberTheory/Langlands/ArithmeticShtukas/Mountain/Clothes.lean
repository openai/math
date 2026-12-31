module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.BeaconAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Bare

/-!
# Wearing a scalar to normalize a bow

`Scalary`: at all heights a display; scales bounded charges **and**
scales ranks of arrows even after an arbitrary suffix. Thus after a
prefix of bow operations on an arrow, one can remove a dress step
`F`, simply charging its scalar in the final path rank.

We'll get this for coherent actors of a regular action with
isomorphism even on arrows (no naturality beyond a single arrow).
The rank equality will be via additivity; more generally works for any
nonnegative additive invariant.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open CategoryTheory Detect.Signal

variable {C : TriCat.{0}}

/-- An exact change of scale, preserving the prices up to that
scale, which also acts as scalar for readings and path rank tests. -/
structure Scalary (P : ℝ → Price C) (F : C ⥤ C) (r : ℝ) : Prop where
  pos : 0 < r
  exact : TriCat.Exact F
  showAt (u) : 1 ≤ u → Show (P u) (P u) F r
  charge {f : C → ℝ} : IsCharge f → ∀ {M : ℝ},
    (∀ X, |f X| ≤ M * (P 1).mass X) → ∀ X, f (F.obj X) = r * f X
  rank (Q : Price C) (p : ℝ) (b : Bow C) {X Y : C} (f : X ⟶ Y) :
    Q.rk p (b.act (F.map f)) = r * Q.rk p (b.act f)

/-- Dress by an endofunctor *after* a raw bow. -/
@[instance_reducible]
def dress (a : Bow C) (F : C ⥤ C) (h : TriCat.Exact F) : Bow C where
  A := a.A ⋙ F
  T := a.T ⋙ F
  β := Functor.whiskerRight a.β F
  exactA := fun _ _ _ _ _ t => h (a.exactA t)
  exactT := fun _ _ _ _ _ t => h (a.exactT t)

/-- Bare source is passive with scale `s`, and any dress scale is available. -/
structure Pocket (P : ℝ → Price C) (a : Bow C) (s : ℝ) : Prop where
  source : ∃ F : C ⥤ C, Scalary P F s ∧ ∀ X, Nonempty (a.A.obj X ≅ F.obj X)
  wear : ∀ r, 0 < r → ∃ F : C ⥤ C, Scalary P F r

/-!
## Charging dresses: path ranks
-/

variable {P : ℝ → Price C}
variable {r : ℝ} {F : C ⥤ C}

-- Two small helpers as in Detect.Signal.Bulk (to keep this API lighter).
private lemma act_mul (a b : Bow C) {X Y : C} (f : X ⟶ Y) :
    (a*b).act f = b.act (a.act f) := by
  unfold Bow.act
  simp only [Bow.mul_beta, Bow.mul_A, Functor.comp_map,
    Functor.map_comp, Category.assoc]

private lemma act_id (a : Bow C) (X : C) : a.act (𝟙 X) = a.β.app X := by
  rw [Bow.act, a.A.map_id, Category.id_comp]

private lemma act_dress (a : Bow C) (e : TriCat.Exact F) {X Y : C} (f : X ⟶ Y) :
    (dress a F e).act f = F.map (a.act f) := (F.map_comp ..).symm

/-- Dress each operation and iterate. Every dress costs its scalar. -/
lemma Scalary.rank_pow (h : Scalary P F r)
    (a : Bow C) (Q : Price C) (p : ℝ) (j : ℕ)
    {X Y : C} (f : X ⟶ Y) :
    Q.rk p (((dress a F h.exact)^j).act f) =
      r^j * Q.rk p ((a^j).act f) := by
  induction j generalizing X Y with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_mul]
  | succ j ih =>
    rw [pow_succ' (dress ..), pow_succ' a, pow_succ' r,
      act_mul, act_mul, act_dress, mul_assoc]
    exact (h.rank Q p _ (a.act f)).trans (congrArg (r * ·) (ih (a.act f)))

lemma Scalary.dress_ρ (h : Scalary P F r)
    (a : Bow C) (Q : Price C) (j : ℕ) (p : ℝ) (X : C) :
    ρ Q (dress a F h.exact) j p X = r^j * ρ Q a j p X := by
  unfold ρ
  rw [← act_id, ← act_id, h.rank_pow]

lemma Scalary.obj_ρ (h : Scalary P F r)
    (a : Bow C) (Q : Price C) (j : ℕ) (p : ℝ) (X : C) :
    ρ Q a j p (F.obj X) = r * ρ Q a j p X := by
  unfold ρ
  rw [← act_id, ← act_id, ← F.map_id X, h.rank]

lemma Scalary.beam_iff (h : Scalary P F r)
    {a : Bow C} {G : Detect.Signal.Grid} {f : C → ℝ} {R c l : ℝ} :
    Beam P G (dress a F h.exact) f R c l ↔ BareBeam P G a f r R c l := by
  have key Q j p X := h.dress_ρ a Q j p X
  unfold ρ at key
  simp only [Beam, BareBeam, Estimate, key, zero_mul, add_zero, ρ, mul_assoc]

lemma Scalary.beacon_iff (h : Scalary P F r)
    {a : Bow C} {G : Detect.Signal.Grid} {f : C → ℝ} :
    Beacon P G (dress a F h.exact) f ↔ BareBeacon P G a f r := by
  simp only [Beacon, BareBeacon, h.beam_iff]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
