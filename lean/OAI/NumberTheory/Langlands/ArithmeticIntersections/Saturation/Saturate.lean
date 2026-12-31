module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Slots
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Theory.Amalgamation

/-!
# Saturation by compactness and greedy recursion

We go through requests in a lexicographic well order on pairs (bound, tag),
adding each request to our requirements if possible. All selected requests
can be realized simultaneously by compactness.

If in some realization there are tokens with a desired diagram over old
variables, we could already have set the fresh slot at the corresponding
request to such tokens, so the request did get selected.
-/

@[expose] public section

noncomputable section

open Set Function Cardinal Filter

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation

namespace Scale

variable {s : Scale}

private def diag (i : s.I) : s.Var := (i, i, i)

private abbrev Req (s : Scale) := s.I ×ₗ s.I

private def atReq (r : Req s) : Slot (ofLex r).1 → s.Var :=
  place (ofLex r).2

/-- Fresh slot is indeed fresh. -/
private theorem patch {α : Type} (y : s.Var → α) (r : Req s)
    (z : Iio (ofLex r).1 → α) :
    ∃ y' : s.Var → α, y' ∘ atReq r = fill y z ∧
      (∀ q < r, y' ∘ atReq q = y ∘ atReq q) ∧ y' ∘ diag = y ∘ diag := by
  let tag := (ofLex r).2
  let b := (ofLex r).1
  let addr (i : Iio b) : s.Var := (b, tag, i)
  have hinj : Injective addr :=
    fun _ _ e => Subtype.ext (congrArg (·.2.2) e)
  let y' := extend addr z y
  have old (v : s.Var) (hv : level v < b) : y' v = y v := by
    apply extend_apply'
    rintro ⟨i, rfl⟩
    exact hv.not_ge (le_max_left _ _)
  refine ⟨y', ?_, ?_, ?_⟩
  · funext v
    cases v with
    | inl w => exact old _ w.2
    | inr i => exact hinj.extend_apply z y i
  · intro q hq
    funext v
    cases v with
    | inl w =>
      have h : (ofLex q).1 ≤ b :=
        (Prod.Lex.lt_iff.mp hq).elim le_of_lt (fun e => e.1.le)
      exact old _ (w.2.trans_le h)
    | inr i =>
      apply extend_apply'
      rintro ⟨j, e⟩
      exact hq.ne' (congrArg (fun v : s.Var => toLex (v.1, v.2.1)) e)
  · funext i
    apply extend_apply'
    rintro ⟨j, e⟩
    have e₁ : b = i := congrArg Prod.fst e
    have e₂ : j.val = i := congrArg (·.2.2) e
    exact (ne_of_lt j.2) (e₂.trans e₁.symm)

end Scale

namespace Theory

open Scale

variable {T : Theory} {s : Scale} {base : T.Model}
variable (start : T.Tok base ↪ s.I)
variable (code : ∀ b : s.I, Code T (Slot b) ↪ s.I)

/-- Eligible assignments realize the diagram of a given model. -/
private def Based {M : T.Model} (x : s.Var → T.Tok M) :=
  Shares (id : T.Tok base → _) (x ∘ diag ∘ start)

/-- The request indexed by `r = (b, t)` is to share the diagram of
any assignment (to slots at `b`) with profile coded by `t`. -/
private def Meets {M : T.Model} (x : s.Var → T.Tok M) (r : Req s) : Prop :=
  ∀ (A : T.Model) (w : Slot (ofLex r).1 → T.Tok A),
    code _ (profile w) = (ofLex r).2 → Shares w (x ∘ atReq r)

private theorem select : ∃ take : Req s → Prop, ∀ r, take r ↔
    ∃ (M : T.Model) (x : s.Var → T.Tok M),
      Based start x ∧ Meets code x r ∧ (∀ q < r, take q → Meets code x q) := by
  let step (r : Req s) (recFn : ∀ q : Req s, q < r → Prop) :=
    ∃ (M : T.Model) (x : s.Var → T.Tok M),
      Based start x ∧ Meets code x r ∧ (∀ q, ∀ h : q < r, recFn q h → Meets code x q)
  exact ⟨wellFounded_lt.fix step, fun r => Iff.of_eq (wellFounded_lt.fix_eq step r)⟩

/-- Compactness for the selected requests. -/
private theorem realize (ultra : Ultracones T)
    (take : Req s → Prop)
    (ht : ∀ r, take r →
      ∃ (M : T.Model) (x : s.Var → T.Tok M),
        Based start x ∧ Meets code x r ∧ (∀ q < r, take q → Meets code x q)) :
    ∃ (M : T.Model) (x : s.Var → T.Tok M),
      Based start x ∧ ∀ r, take r → Meets code x r := by
  by_cases h : ∃ r, take r
  · let I := {r // take r}
    have : Nonempty I := (by obtain ⟨r, hr⟩ := h; exact ⟨⟨r, hr⟩⟩)
    choose M x hb hx hx' using fun i : I => ht i.val i.property
    obtain ⟨c⟩ := ultra.cone atTop M
    refine ⟨_, fun v => c.eval (fun i => x i v), ?_, ?_⟩
    · exact c.shares (fun i => x i ∘ diag ∘ start) (Eventually.of_forall hb)
    · intro r hr A w hw
      apply c.shares (fun i => x i ∘ atReq r)
      refine (eventually_ge_atTop (⟨r, hr⟩ : I)).mono ?_
      intro i hi
      rcases lt_or_eq_of_le (show r ≤ i.val from hi) with e|rfl
      · exact hx' i _ e hr A w hw
      · exact hx i A w hw
  · let x (v : s.Var) := invFun start v.1
    refine ⟨base, x, ?_, fun r hr => (h ⟨r, hr⟩).elim⟩
    have eq : x ∘ diag ∘ start = id := funext (leftInverse_invFun start.injective)
    unfold Based
    rw [eq]
    exact hom_id.shares id

/-- Construct a saturated assignment realizing a given model. -/
theorem exists_saturated (ls : LS T 𝔠) (sig : SmallSignature T)
    (ultra : Ultracones T) (hbase : #(T.Tok base) ≤ s.val) :
    ∃ (M : T.Model) (x : s.Var → T.Tok M), Saturated x ∧
      ∃ f : T.Tok base → T.Tok M, Hom f ∧ ∀ a, f a ∈ range x := by
  obtain ⟨j⟩ : #(T.Tok base) ≤ #s.I := hbase.trans_eq (mk_idx _).symm
  have enc (b : s.I) : Nonempty (Code T (Slot b) ↪ s.I) :=
    (sig.mk_code_lt b).le.trans_eq (mk_idx _).symm
  let code := fun b => (enc b).some
  obtain ⟨take, ht⟩ := select j code
  obtain ⟨M, x, hb, hx⟩ := realize j code ultra take (fun r => (ht r).mp)
  have hf : Hom (x ∘ diag ∘ j) :=
    (Shares.compatible hb).hom ls (fun _ => mem_range_self _)
  refine ⟨M, x, ?_, _, hf, fun _ => mem_range_self _⟩
  intro B y hy b z
  -- Find the request for this diagram
  let tag := code b (profile (fill y z))
  let r : Req s := toLex (b, tag)
  have hr : take r := by
    -- It was feasible, for we can patch y at its fresh variables
    obtain ⟨y', eq, prior, start⟩ := patch y r z
    apply (ht r).mpr
    refine ⟨B, y', ?_, ?_, ?_⟩
    · unfold Based
      rw [← comp_assoc, start]
      exact Shares.trans hb (hy.reindex (diag ∘ j))
    · intro A w hw
      rw [eq]
      exact shares_of_profile (subset_of_eq ((code b).injective hw))
    · intro q hq tq A w hw
      rw [prior q hq]
      exact (hx q tq A w hw).trans (hy.reindex _)
  exact ⟨tag, hx r hr B _ rfl⟩

end Theory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation
