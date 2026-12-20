module

public import OAI.NumberTheory.EllipticRank.Inv.Route.Cargo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

variable (P)

/-- Maximum-height choice under `Cap` (not imposing honesty). -/
def credit : P.Heights :=
  fun t =>
    let a := (P.s.G : ℝ)^3 * t.shape.vol
    match t.view with
    | .inl k => min a (P.cost (.key k))
    | .inr _ => a

theorem cap : P.Cap P.credit where
  nn t := by
    have nn : 0 ≤ (P.s.G : ℝ)^3 * t.shape.vol := by pay [t.shape.vol_nonneg]
    dsimp only [credit]
    split
    · exact le_min nn (P.cost_nn _)
    · exact nn
  le t := by
    dsimp only [credit]
    split
    · exact min_le_left ..
    · exact le_rfl
  offer _ := min_le_right ..

variable {P}

/-- Either general emergency credit or direct primitive offer. -/
theorem credit_cases (t : P.C.Tok) :
    P.credit t = (P.s.G : ℝ)^3 * t.shape.vol ∨
    ∃ k, t = .seed k ∧ P.credit t = P.cost (.key k) := by
  induction t using Catalog.Tok.induction with
  | child => exact .inl rfl
  | seed k =>
    dsimp [credit]
    rcases min_choice ((P.s.G : ℝ)^3 * (Catalog.Tok.seed k).shape.vol) (P.cost (.key k)) with e|e
    · exact .inl e
    · exact .inr ⟨_,rfl,e⟩

theorem dot_credit (a : P.Cargo) :
    dot P.credit a ≤ (P.s.G : ℝ)^3 * volume a := by
  rw [volume,← dot_mul]
  exact dot_le fun _ _ => P.cap.le _

open scoped Classical

/-- Put height at credit on deficits and zero on surpluses. -/
private theorem cover (a b : P.Cargo) :
    ∃ h, P.Cap h ∧ dot P.credit (a-b) = dot h a - dot h b := by
  let h t := if t ∈ a-b then P.credit t else 0
  have le t : h t ≤ P.credit t := by unfold h; split; exact le_rfl; exact P.cap.nn _
  refine ⟨h,⟨?_,fun t => (le t).trans (P.cap.le _),
    fun k => (le _).trans (P.cap.offer k)⟩,?_⟩
  · intro t; unfold h; split; exact P.cap.nn _; exact le_rfl
  have x : dot h (a-b) = dot P.credit (a-b) := dot_congr (fun _ m => ite_eq_left m)
  have y : dot h (b-a) = 0 :=
    (dot_congr (g := fun _ => 0) (fun _ m => ite_eq_right (fun n =>
      lt_asymm (Multiset.mem_sub.mp m) (Multiset.mem_sub.mp n)))).trans
      (by rw [dot_const,smul_zero])
  have e : a - b + b = b - a + a := by
    ext
    rw [Multiset.count_add,Multiset.count_add,Multiset.count_sub,Multiset.count_sub]
    omega
  rw [eq_sub_iff_add_eq,← x,← map_add,e,map_add,y,zero_add]

namespace Book.Play

variable {B : P.Book} (r : B.Play)

/-- Cargo crediting outputs with discount, clearing denominators by `l`. -/
def out : P.Cargo :=
  P.s.l • r.unload false + (P.s.l - 1) • r.unload true

/-- Positive part, in multiplicities, of scaled demand minus discounted outputs. -/
def deficit : P.Cargo := P.s.l • r.demand - r.out

theorem covered : P.s.l • r.demand ≤ r.deficit + r.out :=
  le_tsub_add

theorem deficit_le : r.deficit ≤ P.s.l • r.demand :=
  tsub_le_self

/-- Credit cost of plugging deficit, per basket. -/
def burden := dot P.credit r.deficit / P.s.l

theorem deficit_price :
    dot P.credit r.deficit = P.s.l * r.burden := by unfold burden; pay

/-- Can use burden for basket debt when invoking threat. -/
theorem priced : ∃ h, P.Cap h ∧ r.debts h = r.burden := by
  obtain ⟨h,hc,e⟩ := cover (P.s.l • r.demand) r.out
  refine ⟨h,hc,?_⟩
  rw [r.debts_eq,burden,deficit,e,out]
  simp only [map_add,map_nsmul,nsmul_eq_mul,Nat.cast_sub (show 1 ≤ P.s.l by pay)]
  pay

theorem burden_nn : 0 ≤ r.burden :=
  div_nonneg (dot_nn (fun _ _ => P.cap.nn _)) (Nat.cast_nonneg _)

end Book.Play
end OAI.NumberTheory.EllipticRank.Inv.Palette
