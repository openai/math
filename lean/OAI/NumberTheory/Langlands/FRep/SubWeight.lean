module

public import OAI.NumberTheory.Langlands.FRep.FRepSimple
public import OAI.NumberTheory.Langlands.AwayWeightsPurity
import OAI.NumberTheory.Langlands.FRep.UnramifiedAt.FrobRes
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.CompletelySplitBasic
import OAI.NumberTheory.Langlands.FRep.TraceRestriction
import OAI.NumberTheory.Langlands.WDSize

/-!
# Weight blocks after restriction

Accessory to thm:weights: weight decomposition commutes with finite extension of the
base number field. Use with `WeightMonodromy.Away.Weights.weight`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open WeightMonodromy

set_option autoImplicit false

open _root_.Filter

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  {p : ℕ} [Fact p.Prime] (f : ClosureHom F K)
  {X : FRep (QpBar p) (AbsGal F)}

-- We use only common unramified places; the assertion will hold globally,
-- without examining a specific place upstairs.
private lemma restrict_goodWeight {w : ℤ} (fin : X.FinitelyRamified)
    (h : X.GoodWeight w) :
    (X.galRes f).GoodWeight w := by
  change ∀ᶠ v : FinPlace K in cofinite, _
  have t := FinPlace.tendsto_restrict f.base
  filter_upwards [t.eventually fin, t.eventually h] with v unram hv
  intro x hx
  rw [unram.aFrobRoots_galRes f rfl] at hx
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
  have z := (hv y hy).pow (v.inertiaDegOf f.base)
  rwa [Real.rpow_pow_comm (by positivity), ← Nat.cast_pow,
    FinPlace.q_pow_inertiaDegOf rfl] at z

private lemma commute
    {k G H : Type} [Field k] [Group G] [Group H] (R : FRep k G)
    (a : H →* G) (s : R.Subrep) :
    (R.comp a).sub (R.compSub a s) = (R.sub s).comp a := rfl

private lemma restrict_sub {w : ℤ} (fin : X.FinitelyRamified)
    {S : X.Subrep} (h : (X.sub S).GoodWeight w) :
    ((X.galRes f).sub (X.compSub f.galMap.toMonoidHom S)).GoodWeight w := by
  unfold galRes
  rw [commute]
  exact restrict_goodWeight f (fin.sub _) h

private lemma unique_decomposition
    {k : Type} [Field k] {G : Type} [Group G] {R : FRep k G} {n : ℕ}
    (A B : Fin n → R.Subrep)
    (le : ∀ i, A i ≤ B i)
    (decompose : Function.Surjective fun x : ∀ i, A i => ∑ i, (x i).val)
    (independent : Function.Injective fun x : ∀ i, B i => ∑ i, (x i).val)
    (j : Fin n) :
    B j = A j := by
  refine le_antisymm ?_ (le j)
  intro z hz
  obtain ⟨x, rfl⟩ := decompose z
  let v : ∀ i, B i := fun i => ⟨x i, le i (x i).property⟩
  let w : ∀ i, B i := fun i =>
    if h : i = j then ⟨_,h.symm ▸ hz⟩
    else ⟨0,(B i).toSubmodule.zero_mem⟩
  have eq : v = w := independent (by
    symm
    change ∑ i, (w i).val = _
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [w, v]
    · intro i _ ne
      simp [w, ne])
  have eq' := congrFun eq j
  simp only [w, ↓reduceDIte] at eq'
  exact (show (⟨_,hz⟩ : B j).val ∈ A j by rw [← eq']; exact (x j).property)

variable {ι : AlgClosure ℚ →+* QpBar p} {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

theorem weightSub_after_restriction [WeightTheorem]
    (ok : X.TraceOK) (bound : X.ArithmeticBound ι E β) (w : ℕ) :
    (X.galRes f).weightSub w =
      X.compSub f.galMap.toMonoidHom (X.weightSub w) := by
  have W := WeightTheorem.weighted ok bound
  have W' := WeightTheorem.weighted (ok.galRes f)
    (bound.galRes f ok.finitelyRamified)
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2 * β) w)
  obtain ⟨large,greater⟩ := max_lt_iff.mp hn
  refine unique_decomposition (R := X.galRes f)
    (fun i : Fin n => X.compSub f.galMap.toMonoidHom (X.weightSub i))
    (fun i => (X.galRes f).weightSub i)
    ?_ (W.internal n large).2 (W'.internal n large).1 ⟨w, by exact_mod_cast greater⟩
  intro i
  apply le_sSup
  exact restrict_sub f ok.finitelyRamified (W.weight i)

end OAI.NumberTheory.Langlands.FRep
