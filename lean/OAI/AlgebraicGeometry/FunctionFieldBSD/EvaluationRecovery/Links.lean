module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Readers
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Koszul
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.SlotBasic

/-!
# From links to a common tensor

A link relates two sets of slot obstructions, after applying the
evaluation operators in the second slot. These are what we will
obtain from pair tests, linking all pairs of positive and negative
slots.

Here we see what these links plus positivity in the positive slot
(from the Frobenius test) lead to:

* A link gives a scalar cross-consistency equation.
* By scalar gluing we get a positive symbol fitting all three
  evaluations at slot zero. This works for all basis vectors,
  giving the common tensor.
* These evaluations determine all the linked obstructions in
  negative slots, now reconstructed by the same tensor.
* Thus they are recovered in the positive slot too.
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


variable (B A ι σ) in
/-- Jet inputs for recovery. -/
abbrev OffJets := ∀ i : Pos q, (Off i → σ) → ι → B.RJet A

namespace Readers

variable (D : B.Readers A T E σ) (x : B.OffJets ι A σ)

/-- Scalar evaluations, of degree 3T. -/
def val (i : Pos q) (u : Pos q → σ) (t : Fin 3) : B.RJet A :=
  D.probe t (u i) ⬝ᵥ x i (omitAt i u)

def Link (i j : Pos q) : Prop :=
  ∀ u t,
    B.pMu A (3*T) t • x i (omitAt i u) -
      D.combine (fun a => D.val x j (update u i a) t) ∈ B.vrel (B.more (3*T) E)

def Linked : Prop :=
  ∀ j, j ≠ 0 → D.Link x 0 j ∧ D.Link x j 0

def Reads (f : (Pos q → σ) → B.RJet A) (i : Pos q) : Prop :=
  ∀ u t, D.val x i u t - Jet.mu (3*T) t * f u ∈ B.srel (q*A) (3*T)

def Matches (f : (Pos q → σ) → B.RJet A) (i : Pos q) : Prop :=
  ∀ u, x i (omitAt i u) - D.combine (fun a => f (update u i a)) ∈ B.vrel E

variable {D x} {f : (Pos q → σ) → B.RJet A} {i j : Pos q} [Panel.ExpansionLaw]

lemma Link.cross (h : D.Link x i j) (u a b) :
    Jet.mu (3*T) b * D.val x i u a - Jet.mu (3*T) a * D.val x j u b ∈
      B.srel (q*A) (3*T+3*T) := by
  have e := (D.sec_probe a (u i)).dot_more (h u b)
  rw [dotProduct_sub, dotProduct_smul, probe_combine, update_eq_self] at e
  exact e

lemma Matches.reads (h : D.Matches x f i) : D.Reads x f i := by
  intro u t
  have e := (D.sec_probe t (u i)).dot (h u)
  rw [dotProduct_sub, probe_combine, update_eq_self] at e
  exact e

variable [Panel.PrincipalLaw]

lemma Link.reconstruct (h : D.Link x i j) (reads : D.Reads x f j) : D.Matches x f i := by
  intro u
  apply D.eval.full.jet D.neutral
  intro t
  rw [smul_sub, ← sub_add_sub_cancel _ (D.combine (fun a => D.val x j (update u i a) t))]
  exact add_mem (h u t) (D.combine_cmp (fun _ => reads _ t))

/-- Positivity from the Frobenius test. -/
def ThinZero (E : (B.D (q*A)).TB ι) (x : B.OffJets ι A σ) : Prop :=
  ∀ u, cutVec (B.base_le A) (x 0 (omitAt 0 u)) ∈ B.vrel (B.thin (B.base_le A) E)

variable (s : B.Symbols A)

lemma Linked.common (links : D.Linked x) (pos : ThinZero E x) :
    ∃ c : (Pos q → σ) → s.Z → k, ∀ i, D.Matches x (fun u => s.expand (c u)) i := by
  obtain ⟨j,hj⟩ : ∃ j : Pos q, j ≠ 0 :=
    ⟨⟨1,Nat.succ_lt_succ B.Q.pos⟩,by simp⟩
  have positive (u t) : D.val x 0 u t ∈ B.Positives (B.base_le A) (3*T) :=
    D.probe_cut _ t (u 0) (pos u)
  choose c hc using fun u =>
    ScalarGood.glue D.eval.scalar s (positive u) ((links j hj).1.cross u)
  have neg (i) (hi : i ≠ 0) : D.Matches x (fun u => s.expand (c u)) i :=
    (links i hi).2.reconstruct hc
  refine ⟨c,fun i => ?_⟩
  by_cases hi : i = 0
  · subst i
    exact (links j hj).1.reconstruct (neg j hj).reads
  exact neg i hi

lemma recovered {m : ι → ℤ} {w} (fit : Fits m (q*A) w)
    (inbd : ∀ i b, x i b ∈ inside m) (links : D.Linked x) (pos : ThinZero E x) :
    ∃ c : s.Z → (Pos q → σ) → k, ∀ i u,
      tip m w (x i (omitAt i u)) -
        ∑ z, ∑ a, c z (update u i a) • (Jet.paint w (s.ζ z) • D.label m w a) ∈
      B.horSide m w E ⊔ vertSide m w := by
  obtain ⟨c,hc⟩ := Linked.common s links pos
  refine ⟨fun z u => c u z, fun i u => ?_⟩
  obtain ⟨hin,e⟩ := D.combine_expand_tip s fit.lo w (fun z a => c (update u i a) z)
  rw [← e, ← map_sub]
  exact (B.tip_mem_sup E fit (sub_mem (inbd _ _) hin)).mpr (hc i u)

end Readers
end Board
end OAI.AlgebraicGeometry.FunctionFieldBSD
