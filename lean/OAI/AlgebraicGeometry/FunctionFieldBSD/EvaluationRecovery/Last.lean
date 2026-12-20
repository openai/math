module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Bridge
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Links
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.FrobHead

/-!
# Frobenius test

Apply the test on all slots and contract onto the first slot using
the expanded duals at the negative slots. The terms with an input
obstruction in a negative slot cancel, using links and q=0 on
coefficients. The remaining terms isolate the image by Frobenius of
the first-slot obstruction times each of the three coordinate
powers. By detection, the obstruction vanishes upon thinning.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d q n n' : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Board

variable {B : Board k d q} {A T : ℕ} {E : (B.D (q*A)).TB ι}

open Detection Function

variable {σ : Type} [DecidableEq σ] [Fintype σ]


namespace Readers
variable (D : B.Readers A T E σ) (x : B.OffJets ι A σ)

def factors (i : Pos q) (b : Off i → σ) (j : Pos q) :=
  if h : j = i then x i b else D.v (b ⟨j,h⟩)

def contribution (m : ι → ℤ) (w : ℕ) (i) :=
  ∑ b, (finalGraph B).bandGraph (fun j => tip m w (D.factors x i b j))

def readFactor (t) (u : Pos q → σ) (i b) (j : Off (0 : Pos q)) :=
  D.probe t (u j) ⬝ᵥ D.factors x i b j

def term (t u i b) :=
  (∏ j, D.readFactor x t u i b j) • imageJet B (D.factors x i b 0)

private lemma card_neg : Fintype.card (Off (0 : Pos q)) = q := by simp [Off, Pos]

variable (t : Fin 3) (u : Pos q → σ)

omit [Fintype σ] in
private lemma term_match {i b} (h : D.term x t u i b ≠ 0)
    {j : Pos q} (ji : j ≠ i) (j0 : j ≠ 0) :
    b ⟨j,ji⟩ = u j := by
  by_contra ne
  apply h
  rw [term, Finset.prod_eq_zero (Finset.mem_univ (⟨j,j0⟩ : Off 0)), zero_smul]
  simp [readFactor, factors, ji, probe_v, ne]

private lemma term_head :
    ∑ b, D.term x t u 0 b =
      (B.pMu A (3*T) t)^q • imageJet B (x 0 (omitAt 0 u)) := by
  rw [Fintype.sum_eq_single (omitAt 0 u)]
  · simp [term, readFactor, factors, fun (j : Off (0 : Pos q)) => j.property,
      omitAt, probe_v, pMu]
  · intro b ne
    by_contra h
    exact ne (funext (fun j => D.term_match x t u h j.property j.property))

/-- Product surviving when slot i carries the obstruction, after
contracting at all other negative slots. Also used at i=0 as an
auxiliary quantity (then not modeling a contribution directly). -/
private def threaded (i : Pos q) :=
  ∑ a : σ, ((B.pMu A (3*T) t)^(q-1) * D.val x i (update u 0 a) t) •
    imageJet B (D.v a)

private lemma term_neg {i : Pos q} (ne : i ≠ 0) :
    ∑ b, D.term x t u i b = D.threaded x t u i := by
  symm
  refine Fintype.sum_of_injective (fun a => omitAt i (update u 0 a)) ?_ _ _ ?_ ?_
  · intro a b e
    simpa [omitAt] using congrFun e ⟨0,ne.symm⟩
  · intro b he
    by_contra h
    refine he ⟨b ⟨0,ne.symm⟩, ?_⟩
    funext ⟨j,ji⟩
    by_cases j0 : j = 0
    · subst j; simp [omitAt]
    simpa [omitAt, j0] using (D.term_match x t u h ji j0).symm
  intro a
  rw [term, ← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨i,ne⟩ : Off 0)),
    Finset.prod_congr rfl (g := fun _ => B.pMu A (3*T) t)]
  · rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, card_neg]
    simp [readFactor, factors, ne.symm, val, ne, omitAt]
  · intro j hj
    have ji : j.val ≠ i := fun e => (Finset.mem_erase.mp hj).1 (Subtype.ext e)
    simp [readFactor, factors, ji, omitAt, j.property, probe_v, pMu]

private lemma cancel_neg [Panel.ExpansionLaw] (links : D.Linked x) :
    (∑ i : Off (0 : Pos q), ∑ b, D.term x t u i.val b) ∈
      B.vrel (B.more (q*(3*T)) (head B E)) := by
  have q0 : (q : k) = 0 := by
    obtain ⟨p,d,_,hp,e⟩ := B.q_power
    have g := B.q_ge
    cases d
    · rw [pow_zero] at e; omega
    · rw [e, Nat.cast_pow, CharP.cast_eq_zero, pow_succ, mul_zero]
  have z : (∑ _i : Off (0 : Pos q), D.threaded x t u 0) = 0 := by
    rw [Finset.sum_const, Finset.card_univ, card_neg, ← Nat.cast_smul_eq_nsmul k, q0, zero_smul]
  rw [← sub_zero (∑ _ : Off (0 : Pos q), _), ← z, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [D.term_neg x t u i.property, threaded, threaded, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ (fun a _ => ?_)
  rw [← sub_smul]
  apply (D.image_sec a).smul
  have c := Link.cross (links i i.property).2 (update u 0 a) t t
  have e := B.srel_mu c ((q-2)*(3*T)) t
  have sum : 3*T+3*T + (q-2)*(3*T) = q*(3*T) := by
    rw [← two_mul, ← add_mul, Nat.add_sub_of_le B.q_ge]
  rw [sum, ← Jet.pow_mu (3*T) t (q-2), ← mul_sub, ← mul_assoc _ (Jet.mu (3*T) t), ← pow_succ,
    show (q-2)+1 = q-1 by have := B.q_ge; omega, mul_sub] at e
  exact e

lemma thin_last [Panel.ExpansionLaw] [Panel.PrincipalLaw]
    (m : ι → ℤ) (w : ℕ)
    (low : ∀ i, 0 ≤ m i)
    (fit : Fits ((finalGraph B).merge m) (q*A) w)
    (inbd : ∀ i b, x i b ∈ inside m)
    (links : D.Linked x)
    (test : ∀ t, Jet.paint w (((B.pMu A T t)^2)^q) •
      (∑ i, sign k i • D.contribution x m w i) ∈
      (finalGraph B).rel (fun _ => B.slot T m w E)) :
    ThinZero E x := by
  intro u
  apply D.image_detect
  intro t
  have plain : (finalGraph B).Plain 0 := by simp [Warp.Plain, finalGraph]
  have hb (i) : D.Bridge (finalGraph B) 0 t u m w
      (D.contribution x m w i) (∑ b, D.term x t u i b) := by
    refine Bridge.sum fun b => D.bridge_graph _ _ _ _ _ _ plain _ ?_
    intro j
    rw [factors]
    split
    · exact inbd _ _
    · exact D.v_inside low _
  rw [← D.term_head x, ← sub_add_cancel (∑ b, D.term x t u 0 b) (∑ i : Off (0 : Pos q), ∑ b, D.term x t u i.val b)]
  refine add_mem ((Bridge.sub (hb 0) (Bridge.sum fun i : Off (0 : Pos q) => hb i.val)).rel
    _ q card_neg plain low fit (fun _ hz => image_mer B hz) ?_) (D.cancel_neg x t u links)
  specialize test t
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Pos q)),
    Finset.sum_subtype _ (p := fun i : Pos q => i ≠ 0) (F := inferInstance) (by simp)] at test
  simpa [sign, fun i : Off (0 : Pos q) => i.property, sub_eq_add_neg] using test

end Readers
end Board
end OAI.AlgebraicGeometry.FunctionFieldBSD
