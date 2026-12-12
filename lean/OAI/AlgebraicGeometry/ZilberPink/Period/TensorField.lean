module

public import OAI.AlgebraicGeometry.ZilberPink.Period.FieldVelocity
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorSize

/-!
# Field of definition through expressions
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard

private def pile (S : Set ℂ) : ℕ → ℂ → Prop
  | 0 => fun x => x ∈ S ∨ x = 0
  | d+1 => fun x => ∃ y z, pile S d y ∧ pile S d z ∧ (x = y+z ∨ x = -y)

private lemma pile_zero (S : Set ℂ) (d) : pile S d 0 := by
  induction d with
  | zero => exact Or.inr rfl
  | succ d ih => exact ⟨0,0,ih,ih,.inl (add_zero _).symm⟩

private lemma pile_mono {S : Set ℂ} {i j} (le : i ≤ j) {x} (h : pile S i x) :
    pile S j x := by
  induction j, le using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact ⟨x,0,ih,pile_zero ..,.inl (add_zero _).symm⟩

private lemma pile_lieAction {S : Set ℂ} {n : Type} [DecidableEq n] [Fintype n]
    {A : Matrix n n ℂ} (h : ∀ i j, A i j ∈ S) (e : TensorExpr) :
    ∀ i j, pile S (stock e) (lieAction e A i j) := by
  refine lieAction_induction _ pile_mono (pile_zero S) ?_ ?_ ?_ e
  · exact fun {i x} hx => ⟨x,x,hx,hx,.inr rfl⟩
  · intro i j x y hx hy
    exact ⟨x,y,pile_mono (by omega) hx,pile_mono (by omega) hy,.inl rfl⟩
  · exact fun i j => pile_mono (Nat.zero_le _) (Or.inl (h i j))

private lemma pile_range : ∀ᵂ M, ∀ (S : ★(Set ℂ)) (F : Subfield (★ ℂ)),
    (∀ z : ★ ℂ, ☆(z ∈ S) → z ∈ F) →
    ∀ {d : ★ ℕ}, Standard d → ∀ x : ★ ℂ, ☆(pile S d x) → x ∈ F := by
  eventually M =>
  intro S F h d hd
  refine Standard.induction ?_ ?_ hd
  · intro x hx
    rcases show ☆(x ∈ S) ∨ x = 0 by transfer [hx]; exact hx with hs | rfl
    · exact h x hs
    · exact F.zero_mem
  · intro d _ ih x hx
    obtain ⟨y,z,hy,hz,e⟩ : ∃ y z : ★ ℂ, ☆(pile S d y) ∧ ☆(pile S d z) ∧
        (x = y+z ∨ x = -y) := by transfer [hx]; exact hx
    rcases e with rfl | rfl
    · exact F.add_mem (ih y hy) (ih z hz)
    · exact F.neg_mem (ih y hy)

private def sources (X : SystemData) : Set ℂ :=
  {z | ∃ a r c d, z = (X.X.ω a r c).coeff d}

private lemma sources_voice (X : SystemData) (e : TensorExpr) (a r c d) :
    pile (sources X) (stock e) (((X.tensorSystem e).X.ω a r c).coeff d) := by
  change X.i.α at a
  change X.i →₀ ℕ at d
  change e.idx X.X.n at r c
  change pile _ _ (((lieAction e (X.X.ω a)).map (MvPolynomial.lcoeff ℂ d)) r c)
  rw [lieAction_map]
  refine pile_lieAction ?_ e r c
  exact fun i j => ⟨a,i,j,d,rfl⟩

lemma FormIn.tensorSystem : ∀ᵂ M, ∀ {K : Type} [Field K] {f : K →+* ★ ℂ}
    {X : InternalSystem}, FormIn f X → ∀ {e : ★ TensorExpr}, Standard ☆(stock e) →
      FormIn f (X.tensorSystem e) := by
  eventually M =>
  intro K _ f X h e he a r c d
  refine ‡pile_range ☆(sources X) f.fieldRange ?_ he _ ?_
  · intro z hz
    apply ‡FormIn.range h
    transfer [hz]
    exact hz
  · transfer; exact sources_voice ..

end OAI.AlgebraicGeometry.ZilberPink.Period
