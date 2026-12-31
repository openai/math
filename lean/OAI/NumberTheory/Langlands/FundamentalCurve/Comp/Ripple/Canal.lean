module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Span.Rill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Polish

/-!
# Canal: normalized interpolation packets
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple
open ArithmeticIntersections Arith Toric
open scoped Ac

variable {B : Base} [Venue B]
variable {X Y Z : B.R.Bundle}


structure Canal (X : B.R.Bundle) where
  jet : Site → ℝ → X.Cut

variable (s : Span B) (a : Canal X)

namespace Canal

structure Law : Prop where
  mono (P) : Monotone (a.jet P)
  measure (P) {d} : 0 ≤ d → d ≤ 1 → rk (a.jet P d) = d * X.rank
  rat (P d) : X.Rational (a.jet P d)

abbrev wet (P d) := s.sp X (a.jet P d)

-- dot notation argument order: a.wet s
abbrev row (ζ : DyadRoot) := a.jet (.ofDyad ζ)
abbrev head (ζ) (d) := s.sp X (a.row ζ d)

structure Good : Prop extends Law a where
  fill {ι : Type} [Fintype ι] {P : ι → Site} {d : ι → ℝ} :
    (∀ i, Dot (P i)) → Function.Injective P → (∀ i, 0 ≤ d i) → ∑ i, d i = 1 →
    ⨆ i, a.wet s (P i) (d i) = ⊤


namespace Good

variable {s a} (k : a.Good s)
include k

lemma plus {ι : Type} [Fintype ι] {P : ι → Site} {d : ι → ℝ} {t : ℝ}
    (dots : ∀ i, Dot (P i)) (inj : Function.Injective P) (nn : ∀ i, 0 ≤ d i)
    (pos : 0 ≤ t) (sum : ∑ i, d i = 1-t)
    {Q} (dot : Dot Q) (fresh : Q ∉ Set.range P) :
    (⨆ i, a.wet s (P i) (d i)) ⊔ a.wet s Q t = ⊤ := by
  rw [eq_top_iff,←k.fill (P := fun i => Option.elim i Q P) (d := fun i => Option.elim i t d)]
  · refine iSup_le ?_
    rintro (_|i)
    · exact le_sup_right
    · exact le_sup_of_le_left (le_iSup (fun j => a.wet s (P j) (d j)) i)
  · rintro (_|i)
    exact dot
    exact dots _
  · rintro (_|i) (_|j) e
    · rfl
    · exact (fresh ⟨_,e.symm⟩).elim
    · exact (fresh ⟨_,e⟩).elim
    · exact congrArg some (inj e)
  · rintro (_|i)
    exact pos
    exact nn _
  · simp [Fintype.sum_option,sum]

lemma pair {P Q} (dot : Dot P) (dQt : Dot Q) (ne : P ≠ Q)
    {t : ℝ} (p : 0 ≤ t) (u : t ≤ 1) :
    a.wet s P (1-t) ⊔ a.wet s Q t = ⊤ := by
  simpa using k.plus (P:=fun _ : Unit => P) (d:=fun _ => 1-t)
    (fun _ => dot)
    (fun _ _ _ => Subsingleton.elim ..)
    (fun _ => sub_nonneg.mpr u) p (by simp) dQt (by rintro ⟨_,e⟩; exact ne e)

lemma fresh {S : Set Site} (fin : S.Finite) {d : ℝ} (p : 0 < d) :
    (⨆ ζ, ⨆ _ : Site.ofDyad ζ ∉ S, a.head s ζ d) = ⊤ := by
  obtain ⟨n,h⟩ := exists_nat_gt (1/d)
  have pos := (one_div_pos.mpr p).trans h
  let f (i : Fin n) := (fin.preimage Site.ofDyad_injective.injOn).infinite_compl.natEmbedding _ i.val
  have fi : Function.Injective f := Function.Injective.comp (Function.Embedding.injective _) Fin.val_injective
  have j := k.fill (P:=Site.ofDyad ∘ Subtype.val ∘ f) (d:=fun _ => 1/n) (fun _ => dot_root _)
    (Site.ofDyad_injective.comp (Subtype.val_injective.comp fi))
    (fun _ => (one_div_pos.mpr pos).le) (by simp [pos.ne'])
  rw [eq_top_iff,←j]
  have l : 1/(n:ℝ) ≤ d := (div_le_iff₀' pos).mpr ((div_lt_iff₀ p).mp h).le
  exact iSup_le fun i => le_iSup₂_of_le (f i).val (f i).prop (s.mono _ (k.mono _ l))

end Good

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Canal
