module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Stencil.Collapse
import Mathlib.Tactic.Ring

/-!
# Independent stencil palettes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Set

variable {E : Type} [CompleteLattice E] [Ranked E]

/-- Palette of cuts for a factor, closed under finite joins/meets (and containing ⊥). -/
structure Part (E : Type) [CompleteLattice E] where
  has : E → Prop
  empty : has ⊥
  sup {x y} : has x → has y → has (x ⊔ y)
  inf {x y} : has x → has y → has (x ⊓ y)

namespace Part

def Carries (P : Part E) (S : Stencil E) := ∀ i, P.has (S.pin i)

structure Connect (P Q R : Part E) : Prop where
  left {x} : P.has x → R.has x
  right {x} : Q.has x → R.has x
  meet {x y} : P.has x → Q.has y → rk (x ⊓ y) = rk x * rk y

variable {S T : Stencil E} {P Q R : Part E}

lemma Carries.has (p : P.Carries S) (s : Set S.I) : P.has (row S.pin s) := by
  induction s, toFinite s using Set.Finite.induction_on with
  | empty => rw [row_empty]; exact P.empty
  | @insert i s _ _ ih => rw [row_insert]; exact P.sup (p i) ih

lemma Carries.push (p : P.Carries S) (c : S.Collapse T) : P.Carries T :=
  fun i => by rw [← c.pin]; exact p.has _

lemma Carries.pair (p : P.Carries S) (q : P.Carries T) (h : S.Cross T) :
    P.Carries h.pair := fun _ => P.inf (p _) (q _)

namespace Connect

lemma flip (c : P.Connect Q R) : Q.Connect P R := by
  refine ⟨c.right, c.left, fun hx hy => ?_⟩
  rw [inf_comm,c.meet hy hx,mul_comm]

variable (c : P.Connect Q R) (p : P.Carries S) (q : Q.Carries T)
include c p q

lemma pair (h : S.Cross T) : R.Carries h.pair :=
  Carries.pair (fun i => c.left (p i)) (fun i => c.right (q i)) h

lemma cross : S.Cross T where
  fst _ := Stencil.striped_scaled (fun _ _ => c.meet (p.has _) (q.has _))
  snd _ := Stencil.striped_scaled (fun _ _ => c.flip.meet (q.has _) (p.has _))

lemma wt_pair (i j) : (c.cross p q).pair.wt (i,j) = S.wt i * T.wt j := by
  change T.chip _ _ - T.chip _ _ = _
  unfold Stencil.chip
  rw [c.meet (p _) (q _), c.meet (p _) (q.has _), c.meet (p.has _) (q _),
    c.meet (p.has _) (q.has _), S.rk_pin, T.rk_pin]
  ring

lemma avg_pair (f : S.I × T.I → ℝ) :
    (c.cross p q).pair.avg f = S.avg (fun i => T.avg (fun j => f (i,j))) := by
  change ∑ k : S.I × T.I, _ = _
  rw [Fintype.sum_prod_type]
  simp only [wt_pair c p q, mul_assoc, ← Finset.mul_sum, Stencil.avg]

end Connect
end Part

end OAI.NumberTheory.Langlands.BlochKato.Sheets
