module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank.Leaf

/-!
# Finite min of dials; the block jet dial
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MvPolynomial MPoly Filter

variable {μ : Type} {u : Ultrafilter ℕ} {F : GField} {p q : Pin} {a : μ → ℝ}

variable {ι L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

private def comb (d : ι → Dial μ) (b : Dial μ) : List ι → Dial μ
| [] => b
| i :: l => (d i).min (comb d b l)

variable [Finite ι]

/-- Finite nonempty min; accepts one index explicitly to witness nonemptiness. -/
def grove (i : ι) (d : ι → Dial μ) : Dial μ :=
  letI := Fintype.ofFinite ι
  comb d (d i) Finset.univ.toList

theorem grove_bare (i : ι) (d : ι → Dial μ) (h : ∀ j, (d j).Bare) :
    (grove i d).Bare := by
  suffices s : ∀ l, (comb d (d i) l).Bare from s _
  intro l
  induction l with
  | nil => exact h i
  | cons j _ ih => exact ⟨h j,ih⟩

private theorem grove_min {B : Type} [CompleteLattice B]
    (f : Dial μ → B) (hf : ∀ d e, f (d.min e) = f d ⊓ f e)
    (i : ι) (d : ι → Dial μ) :
    f (grove i d) = ⨅ j, f (d j) := by
  let := Fintype.ofFinite ι
  refine eq_of_forall_le_iff fun x => ?_
  have h (l) : x ≤ f (comb d (d i) l) ↔ (∀ j ∈ l, x ≤ f (d j)) ∧ x ≤ f (d i) := by
    induction l with
    | nil => simp [comb]
    | cons _ _ ih => simp [comb,hf,le_inf_iff,ih,and_assoc]
  simp [grove,h,le_iInf_iff]
  exact fun hx => hx i

theorem lit_grove (i : ι) (d : ι → Dial μ) (s : ℝ) :
    (grove i d).lit u F p a s = ⨅ j, (d j).lit u F p a s :=
  grove_min (fun e => e.lit u F p a s) (fun _ _ => Dial.lit_min) ..

theorem ge_grove (c : Cartridge μ L) (i : ι) (d : ι → Dial μ) (s : ℝ) :
    (c.eval (grove i d)).ge s = ⨅ j, (c.eval (d j)).ge s :=
  grove_min (fun e => (c.eval e).ge s) (by simp) ..

namespace Plank

def tree (P : Plank a) (x : K) : Dial μ :=
  grove ⟨0,P.many⟩ (fun j => .site P.i (some (P.twig x j)))

theorem tree_bare (P : Plank a) (x : K) : (P.tree x).Bare :=
  grove_bare _ _ (fun _ => trivial)

theorem lit_tree (P : Plank a) {x : K} (hx : x ≠ 0) (s : ℝ) :
    (P.tree x).lit u F p a s = deck u F p a ⊓ P.leaf u x s :=
  (lit_grove ..).trans (leaf_eq hx)

theorem ge_tree (P : Plank a) (c : Cartridge μ L) (x : K) (s : ℝ) :
    (c.eval (P.tree x)).ge s = ⨅ j, (c.site P.i (some (P.twig x j))).ge s :=
  ge_grove ..

end Plank

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
